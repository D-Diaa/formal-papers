module

public import PaperLib.NumberTheory.Automorphic.StandardNonvanishing.DegreeEulerProduct
public import PaperLib.NumberTheory.Automorphic.StandardNonvanishing.TuranPowerLower
public import PaperLib.NumberTheory.Automorphic.StandardNonvanishing.RankinLogPositivity
public import PaperLib.NumberTheory.Automorphic.StandardNonvanishing.LandauPoleCancellation
public import PaperLib.NumberTheory.Automorphic.StandardNonvanishing.HigherRankWitnesses
public import PaperLib.NumberTheory.Automorphic.MatrixPoisson.ArchimedeanGammaFactor
public import PaperLib.NumberTheory.Automorphic.MatrixPoisson.SplitZetaIntegral
public import PaperLib.NumberTheory.Automorphic.AdelicMatrixZeta

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Convex.Topology
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Edge-Line Nonvanishing of $\mathrm{GL}_n$ Standard $L$-Functions and Critical-Strip Localization

End-to-end synthesis of the Jacquet–Shalika nonvanishing theorem on $\mathrm{Re}(s) \ge 1$ for
degree-$n$ standard automorphic $L$-functions and Godement–Jacquet critical-strip localization
$0 < \mathrm{Re}(\rho) < 1$ for completed standard $L$-functions, following H. Jacquet and
J. A. Shalika (1976), *A non-vanishing theorem for zeta functions of $\mathrm{GL}_n$*, *Invent.
Math.* 38, 1–16, and R. Godement and H. Jacquet (1972), *Zeta Functions of Simple Algebras*,
Lecture Notes in Mathematics, Vol. 260, Springer:

* **§1. Degree-$n$ Euler product bridges & unitary twists ($\mathrm{Re}(s) > 1$)**: agreement of
  `standardEulerProd` with `standardEulerAway` and `rankinZetaAway` with `zetaEulerAway`, unitary
  twist closure `twistSatake`, standard vertical shift, and Rankin–Selberg twist invariance.
* **§2. Master Jacquet–Shalika closed-half-plane nonvanishing ($\mathrm{Re}(s) \ge 1$)**: Schwarz
  reflection continuation, Turán prime-window divergence at $\sigma = \frac{1}{n + 1}$, vertical
  and closed-half-plane nonvanishing, and ramified local restoration (`restoredStandardL`).
* **§3. Completed Godement–Jacquet critical-strip localization ($0 < \mathrm{Re}(s) < 1$)**:
  pairing `archLocalL` and `unitaryCuspidalZeta_func_eq` with half-plane nonvanishing via
  `completedStandardL`, plus isobaric sum closure and Shahidi's `(3, 4, 1)` upgrade.
* **§4. Concrete rank-$2$ & non-self-dual rank-$3$ instantiations and sharpness**: master theorem
  instantiations in degrees $2$ and $3$, unconditional completed functional equations, and
  sharpness counterexamples across all hypotheses.

## Main declarations

- `Automorphic.EdgeLineNonvanishing.standardEulerProd_eq_standardEulerAway`,
  `Automorphic.EdgeLineNonvanishing.rankinZetaAway_eq_zetaEulerAway`,
  `Automorphic.EdgeLineNonvanishing.twistSatake`,
  `Automorphic.EdgeLineNonvanishing.standardEulerAway_twistSatake`,
  `Automorphic.EdgeLineNonvanishing.rankinEulerAway_twistSatake`
- `Automorphic.EdgeLineNonvanishing.contragredient_conj_eq_on_halfPlane`,
  `Automorphic.EdgeLineNonvanishing.not_summable_jsAuxDirichletSeq_inv_succ`,
  `Automorphic.EdgeLineNonvanishing.jacquet_shalika_edge_line_nonvanishing`,
  `Automorphic.EdgeLineNonvanishing.jacquet_shalika_closed_halfPlane_nonvanishing`,
  `Automorphic.EdgeLineNonvanishing.ramifiedLocalFactor`,
  `Automorphic.EdgeLineNonvanishing.restoredStandardL`,
  `Automorphic.EdgeLineNonvanishing.jacquet_shalika_full_euler_nonvanishing`
- `Automorphic.EdgeLineNonvanishing.completedStandardL`,
  `Automorphic.EdgeLineNonvanishing.completedStandardL_critical_strip_localization`,
  `Automorphic.EdgeLineNonvanishing.unitaryCuspidalZeta_critical_strip_localization`,
  `Automorphic.EdgeLineNonvanishing.isobaric_closed_halfPlane_nonvanishing`,
  `Automorphic.EdgeLineNonvanishing.shahidi_closed_halfPlane_nonvanishing`
- `Automorphic.EdgeLineNonvanishing.rankTwoSimplePoleL_nonvanishing_via_jacquet_shalika`,
  `Automorphic.EdgeLineNonvanishing.rankThreeNonSelfDual_nonvanishing_via_jacquet_shalika`,
  `Automorphic.EdgeLineNonvanishing.unconditional_rankTwo_completed_critical_strip`,
  `Automorphic.EdgeLineNonvanishing.unconditional_rankThree_completed_critical_strip`,
  `Automorphic.EdgeLineNonvanishing.doubleZeroZetaProduct_sharpness`,
  `Automorphic.EdgeLineNonvanishing.shortened_turan_window_sharpness`,
  `Automorphic.EdgeLineNonvanishing.shahidi_exponent_pincer_sharpness`
-/

@[expose] public section

open Complex Filter Finset Set Automorphic.AdelicMatrixZeta
open scoped Topology

namespace Automorphic.EdgeLineNonvanishing

/-! ### §1. Degree-$n$ Euler product bridges, unitary twists, and isobaric multiplicativity -/

/-- Rewriting `satakeLocalFactor S α p s` as a finite product of inverse linear factors. -/
theorem satakeLocalFactor_eq_ite_prod_inv {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ)
    (p : ℕ) (s : ℂ) : satakeLocalFactor S α p s =
      if p ∈ S then 1 else ∏ j : Fin n, (1 - α p j * (p : ℂ) ^ (-s))⁻¹ := by
  by_cases hp : p ∈ S
  · rw [satakeLocalFactor_of_mem α hp, ite_eq_left hp]
  · rw [satakeLocalFactor_of_notMem α hp, ite_eq_right hp, Finset.prod_inv_distrib]
/-- **Standard Euler Product Bridge (`Re(s) > 1`)**: for any tempered Satake family `α`,
`standardEulerProd S α s = standardEulerAway S α s` on `{s : ℂ | 1 < s.re}`. -/
theorem standardEulerProd_eq_standardEulerAway {n : ℕ} (S : Finset ℕ) {α : ℕ → Fin n → ℂ}
    (hα : IsTemperedSatake α) {s : ℂ} (hs : 1 < s.re) :
    standardEulerProd S α s = standardEulerAway S α s := by
  rw [← tprod_satakeLocalFactor_of_isTemperedSatake S hα hs, standardEulerAway_eq_tprod S α hα hs]
  exact tprod_congr fun p ↦ satakeLocalFactor_eq_ite_prod_inv S α p.1 s
/-- Holomorphicity of `standardEulerAway S α` on `{s : ℂ | 1 < s.re}` for tempered `α`. -/
theorem differentiableOn_standardEulerAway_of_isTemperedSatake {n : ℕ} (S : Finset ℕ)
    {α : ℕ → Fin n → ℂ} (hα : IsTemperedSatake α) :
    DifferentiableOn ℂ (standardEulerAway S α) {s : ℂ | 1 < s.re} :=
  (differentiableOn_standardEulerProd_of_isTemperedSatake S hα).congr fun _ hs ↦
    (standardEulerProd_eq_standardEulerAway S hα hs).symm
/-- Contragredient conjugation symmetry of `standardEulerAway S α` on `{s : ℂ | 1 < s.re}`. -/
theorem standardEulerAway_conjSatake {n : ℕ} (S : Finset ℕ) {α : ℕ → Fin n → ℂ}
    (hα : IsTemperedSatake α) {s : ℂ} (hs : 1 < s.re) :
    standardEulerAway S (conjSatake α) (starRingEnd ℂ s) =
      starRingEnd ℂ (standardEulerAway S α s) := by
  have hs_conj : 1 < (starRingEnd ℂ s).re := by simpa using hs
  rw [← standardEulerProd_eq_standardEulerAway S hα.conjSatake hs_conj,
    ← standardEulerProd_eq_standardEulerAway S hα hs, standardEulerProd_conjSatake S α s]
/-- Isobaric direct-sum multiplicativity of `standardEulerAway` on `{s : ℂ | 1 < s.re}`. -/
theorem standardEulerAway_isobaricSumSatake {n₁ n₂ : ℕ} (S : Finset ℕ)
    {α₁ : ℕ → Fin n₁ → ℂ} {α₂ : ℕ → Fin n₂ → ℂ}
    (h₁ : IsTemperedSatake α₁) (h₂ : IsTemperedSatake α₂) {s : ℂ} (hs : 1 < s.re) :
    standardEulerAway S (isobaricSumSatake α₁ α₂) s =
      standardEulerAway S α₁ s * standardEulerAway S α₂ s := by
  rw [← standardEulerProd_eq_standardEulerAway S (h₁.isobaricSumSatake h₂) hs,
    ← standardEulerProd_eq_standardEulerAway S h₁ hs,
    ← standardEulerProd_eq_standardEulerAway S h₂ hs,
    standardEulerProd_isobaricSumSatake_of_isTemperedSatake S h₁ h₂ hs]
/-- Agreement of `rankinZetaAway S s` with `dirichletLAway S (1 : DirichletCharacter ℂ 1) s`. -/
theorem rankinZetaAway_eq_dirichletLAway_modOne (S : Finset ℕ) {s : ℂ} (hs : 1 < s.re) :
    rankinZetaAway S s = dirichletLAway S (1 : DirichletCharacter ℂ 1) s := by
  rw [rankinZetaAway_eq_tprod S hs, ← eulerProduct_dirichletLAway S (1 : DirichletCharacter ℂ 1) hs]
  refine tprod_congr fun p ↦ ?_
  by_cases hp : p.1 ∈ S
  · simp [hp]
  · simp [hp, DirichletCharacter.modOne_eq_one']
/-- **Partial Zeta Bridge**: `rankinZetaAway S s = zetaEulerAway S s` on `{s : ℂ | 1 < s.re}`. -/
theorem rankinZetaAway_eq_zetaEulerAway (S : Finset ℕ) {s : ℂ} (hs : 1 < s.re) :
    rankinZetaAway S s = zetaEulerAway S s := by
  rw [rankinZetaAway_eq_dirichletLAway_modOne S hs, dirichletLAway_modOne_eq S s,
    zetaEulerAway_eq_eulerFactorAway_mul S s]
  rfl
/-- Four-factor Jacquet–Shalika `LSeries` identity via `zetaEulerAway` and `conjSatake`. -/
theorem lSeries_jsAuxDirichletSeq_eq_zetaEulerAway_prod {n : ℕ} (S : Finset ℕ)
    {α : ℕ → Fin n → ℂ} (hα : IsTemperedSatake α) (t : ℝ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun k : ℕ ↦ (jsAuxDirichletSeq S α t k : ℂ)) s =
      zetaEulerAway S s * rankinEulerAway S α s *
        standardEulerAway S α (s + Complex.I * (t : ℂ)) *
        standardEulerAway S (conjSatake α) (s - Complex.I * (t : ℂ)) := by
  have hconj : (fun p j ↦ starRingEnd ℂ (α p j)) = conjSatake α :=
    funext fun p ↦ funext fun j ↦ (conjSatake_apply α p j).symm
  rw [lSeries_jsAuxDirichletSeq_eq_four_euler_prod S α t hα hs,
    rankinZetaAway_eq_zetaEulerAway S hs, hconj]
/-- Unitary imaginary-axis twist $\alpha_t(p, j) := \alpha(p, j)\,p^{-i t}$ of a Satake family. -/
noncomputable def twistSatake {n : ℕ} (α : ℕ → Fin n → ℂ) (t : ℝ) (p : ℕ) (j : Fin n) : ℂ :=
  α p j * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))
/-- Definitional unfolding of `twistSatake`. -/
lemma twistSatake_def {n : ℕ} (α : ℕ → Fin n → ℂ) (t : ℝ) (p : ℕ) (j : Fin n) :
    twistSatake α t p j = α p j * (p : ℂ) ^ (-(Complex.I * (t : ℂ))) := rfl
/-- Twisting by `t = 0` is the identity on Satake parameter families. -/
@[scoped simp]
theorem twistSatake_zero {n : ℕ} (α : ℕ → Fin n → ℂ) : twistSatake α 0 = α := by
  funext p j
  simp [twistSatake_def]
/-- Additive group law of `twistSatake` at every positive integer $p \ge 1$. -/
theorem twistSatake_add_of_pos {n : ℕ} (α : ℕ → Fin n → ℂ) (t₁ t₂ : ℝ) {p : ℕ}
    (hp : 0 < p) (j : Fin n) :
    twistSatake (twistSatake α t₁) t₂ p j = twistSatake α (t₁ + t₂) p j := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [twistSatake_def, twistSatake_def, twistSatake_def, mul_assoc, ← Complex.cpow_add _ _ hp0]
  congr 2
  push_cast
  ring
/-- Unitarity of `twistSatake`: twisting preserves every Satake eigenvalue norm at $p > 0$. -/
theorem norm_twistSatake_of_pos {n : ℕ} (α : ℕ → Fin n → ℂ) (t : ℝ) {p : ℕ}
    (hp : 0 < p) (j : Fin n) : ‖twistSatake α t p j‖ = ‖α p j‖ := by
  rw [twistSatake_def, norm_mul, norm_natCast_cpow_neg_I_mul_ofReal hp t, mul_one]
/-- Closure of `IsBoundedExponentSatake θ` under unitary twists `twistSatake · t`. -/
theorem IsBoundedExponentSatake.twistSatake {n : ℕ} {θ : ℝ} {α : ℕ → Fin n → ℂ}
    (hα : IsBoundedExponentSatake θ α) (t : ℝ) :
    IsBoundedExponentSatake θ (Automorphic.EdgeLineNonvanishing.twistSatake α t) := by
  intro p hp j
  rw [norm_twistSatake_of_pos α t hp.pos j]
  exact hα p hp j
/-- Closure of `IsTemperedSatake` under unitary twists `twistSatake · t`. -/
theorem IsTemperedSatake.twistSatake {n : ℕ} {α : ℕ → Fin n → ℂ}
    (hα : IsTemperedSatake α) (t : ℝ) :
    IsTemperedSatake (Automorphic.EdgeLineNonvanishing.twistSatake α t) := by
  rw [isTemperedSatake_iff_isBoundedExponentSatake_zero] at hα ⊢
  exact hα.twistSatake t
/-- Closure of `IsSubcriticalSatake` under unitary twists `twistSatake · t`. -/
theorem IsSubcriticalSatake.twistSatake {n : ℕ} {α : ℕ → Fin n → ℂ}
    (hα : IsSubcriticalSatake α) (t : ℝ) :
    IsSubcriticalSatake (Automorphic.EdgeLineNonvanishing.twistSatake α t) := by
  rcases hα with ⟨θ, hθ, hb⟩
  exact ⟨θ, hθ, hb.twistSatake t⟩
private lemma conj_natCast_cpow_imag {p : ℕ} (hp : 0 < p) (t : ℝ) :
    starRingEnd ℂ ((p : ℂ) ^ (-(Complex.I * (t : ℂ)))) =
      (p : ℂ) ^ (-(Complex.I * ((-t : ℝ) : ℂ))) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hlog : Complex.log (p : ℂ) = (Real.log (p : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg p)]
  rw [Complex.cpow_def_of_ne_zero hp0, Complex.cpow_def_of_ne_zero hp0, hlog, ← Complex.exp_conj]
  congr 1
  rw [map_mul, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal,
    Complex.ofReal_neg]
  ring
/-- Contragredient conjugation negates the twist parameter at $p > 0$. -/
theorem conjSatake_twistSatake_of_pos {n : ℕ} (α : ℕ → Fin n → ℂ) (t : ℝ) {p : ℕ}
    (hp : 0 < p) (j : Fin n) :
    conjSatake (twistSatake α t) p j = twistSatake (conjSatake α) (-t) p j := by
  rw [conjSatake_apply, twistSatake_def, twistSatake_def, conjSatake_apply, map_mul,
    conj_natCast_cpow_imag hp t]
/-- Local Euler factor shift identity under `twistSatake` for $p > 0$. -/
theorem satakeLocalFactor_twistSatake_of_pos {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ)
    (t : ℝ) {p : ℕ} (hp : 0 < p) (s : ℂ) :
    satakeLocalFactor S (twistSatake α t) p s =
      satakeLocalFactor S α p (s + Complex.I * (t : ℂ)) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  by_cases hpS : p ∈ S
  · rw [satakeLocalFactor_of_mem _ hpS, satakeLocalFactor_of_mem _ hpS]
  · rw [satakeLocalFactor_of_notMem _ hpS, satakeLocalFactor_of_notMem _ hpS]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [twistSatake_def, mul_assoc, ← Complex.cpow_add _ _ hp0]
    congr 3
    ring
/-- Global shift identity for `standardEulerProd` under `twistSatake` on `{s : ℂ | 1 < s.re}`. -/
theorem standardEulerProd_twistSatake {n : ℕ} (S : Finset ℕ) {α : ℕ → Fin n → ℂ}
    (hα : IsTemperedSatake α) (t : ℝ) {s : ℂ} (hs : 1 < s.re) :
    standardEulerProd S (twistSatake α t) s =
      standardEulerProd S α (s + Complex.I * (t : ℂ)) := by
  rw [← tprod_satakeLocalFactor_of_isTemperedSatake S (hα.twistSatake t) hs,
    ← tprod_satakeLocalFactor_of_isTemperedSatake S hα (by simpa using hs)]
  exact tprod_congr fun p ↦ satakeLocalFactor_twistSatake_of_pos S α t p.prop.pos s
private lemma natCast_pow_cpow_mul_eq {p m : ℕ} (hp : 0 < p) (w : ℂ) :
    ((p ^ m : ℕ) : ℂ) ^ w = ((p : ℂ) ^ w) ^ m := by
  have hpm0 : ((p ^ m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero m hp.ne')
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [Complex.cpow_def_of_ne_zero hpm0, Complex.cpow_def_of_ne_zero hp0, ← Complex.exp_nat_mul]
  congr 1
  have hlog1 : Complex.log ((p ^ m : ℕ) : ℂ) = (Real.log ((p : ℝ) ^ m) : ℂ) := by
    rw [← Complex.ofReal_natCast, Nat.cast_pow,
      Complex.ofReal_log (pow_nonneg (Nat.cast_nonneg p) m)]
  have hlog2 : Complex.log (p : ℂ) = (Real.log (p : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg p)]
  rw [hlog1, hlog2, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
  ring
/-- Global shift `standardEulerAway S (twistSatake α t) s = standardEulerAway S α (s + I * t)`. -/
theorem standardEulerAway_twistSatake {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ)
    (t : ℝ) (s : ℂ) : standardEulerAway S (twistSatake α t) s =
      standardEulerAway S α (s + Complex.I * (t : ℂ)) := by
  rw [standardEulerAway_def, standardEulerAway_def]
  congr 1
  change (∑' k, LSeries.term (standardLogCoeffAway S (twistSatake α t)) s k) =
    ∑' k, LSeries.term (standardLogCoeffAway S α) (s + Complex.I * (t : ℂ)) k
  refine tsum_congr fun k ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · rw [LSeries.term_of_ne_zero hk0, LSeries.term_of_ne_zero hk0,
      standardLogCoeffAway_def, standardLogCoeffAway_def]
    by_cases h : IsPrimePow k ∧ k.minFac ∉ S
    · rw [ite_eq_left h, ite_eq_left h]
      set p : ℕ := k.minFac
      set m : ℕ := k.factorization p
      have hp : p.Prime := Nat.minFac_prime h.1.ne_one
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hroot : rankinRootSum (twistSatake α t p) m =
          rankinRootSum (α p) m * ((p : ℂ) ^ (-(Complex.I * (t : ℂ)))) ^ m :=
        rankinRootSum_mul_const (α p) _ m
      rw [hroot, ← h.1.minFac_pow_factorization_eq, div_eq_mul_inv, div_eq_mul_inv,
        div_eq_mul_inv (rankinRootSum (α p) m), div_eq_mul_inv (_ * _),
        ← Complex.cpow_neg ((p ^ m : ℕ) : ℂ) s,
        ← Complex.cpow_neg ((p ^ m : ℕ) : ℂ) (s + Complex.I * (t : ℂ)),
        natCast_pow_cpow_mul_eq hp.pos (-s),
        natCast_pow_cpow_mul_eq hp.pos (-(s + Complex.I * (t : ℂ)))]
      have hpow : ((p : ℂ) ^ (-(Complex.I * (t : ℂ)))) ^ m * ((p : ℂ) ^ (-s)) ^ m =
          ((p : ℂ) ^ (-(s + Complex.I * (t : ℂ)))) ^ m := by
        rw [← mul_pow, ← Complex.cpow_add _ _ hp0]
        congr 2
        ring
      linear_combination rankinRootSum (α p) m * (m : ℂ)⁻¹ * hpow
    · rw [ite_eq_right h, ite_eq_right h, zero_div, zero_div]
/-- Commuted ordinate form `standardEulerAway S (twistSatake α t) s =
standardEulerAway S α (s + t * I)`. -/
theorem standardEulerAway_twistSatake_mul_I {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ)
    (t : ℝ) (s : ℂ) : standardEulerAway S (twistSatake α t) s =
      standardEulerAway S α (s + (t : ℂ) * Complex.I) := by
  rw [standardEulerAway_twistSatake, mul_comm (t : ℂ) Complex.I]
/-- Exact twist invariance of the logarithmic Rankin–Selberg coefficients. -/
theorem rankinLogCoeffAway_twistSatake {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (t : ℝ) :
    rankinLogCoeffAway S (twistSatake α t) = rankinLogCoeffAway S α := by
  funext k
  rw [rankinLogCoeffAway_def, rankinLogCoeffAway_def]
  by_cases h : IsPrimePow k ∧ k.minFac ∉ S
  · rw [ite_eq_left h, ite_eq_left h]
    have hp : k.minFac.Prime := Nat.minFac_prime h.1.ne_one
    congr 1
    rw [rankinTensorPowerSum_eq_norm_sq, rankinTensorPowerSum_eq_norm_sq]
    congr 2
    have hsum : (∑ j : Fin n, twistSatake α t k.minFac j ^ k.factorization k.minFac) =
        (∑ j : Fin n, α k.minFac j ^ k.factorization k.minFac) *
          ((k.minFac : ℂ) ^ (-(Complex.I * (t : ℂ)))) ^ k.factorization k.minFac := by
      simpa only [rankinRootSum_def, twistSatake_def] using
        rankinRootSum_mul_const (α k.minFac) ((k.minFac : ℂ) ^ (-(Complex.I * (t : ℂ))))
          (k.factorization k.minFac)
    rw [hsum, norm_mul, norm_pow, norm_natCast_cpow_neg_I_mul_ofReal hp.pos t, one_pow, mul_one]
  · rw [ite_eq_right h, ite_eq_right h]
/-- **Rankin–Selberg Twist Invariance**: twisting `α` leaves `rankinEulerAway S α` invariant. -/
theorem rankinEulerAway_twistSatake {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ)
    (t : ℝ) (s : ℂ) : rankinEulerAway S (twistSatake α t) s = rankinEulerAway S α s := by
  rw [rankinEulerAway_def, rankinEulerAway_def, rankinLogCoeffAway_twistSatake]
/-- Nonvanishing of `standardEulerAway S (twistSatake α t) s` for every `s : ℂ`. -/
theorem standardEulerAway_twistSatake_ne_zero {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ)
    (t : ℝ) (s : ℂ) : standardEulerAway S (twistSatake α t) s ≠ 0 :=
  standardEulerAway_ne_zero S (twistSatake α t) s

/-! ### §2. End-to-end Jacquet–Shalika closed-half-plane nonvanishing & ramified restoration -/

private lemma isOpen_halfPlane_gt (σ₀ : ℝ) : IsOpen {s : ℂ | σ₀ < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re
private lemma isPreconnected_halfPlane_gt (σ₀ : ℝ) : IsPreconnected {s : ℂ | σ₀ < s.re} := by
  refine Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ ?_
  change σ₀ < x.re at hx
  change σ₀ < y.re at hy
  change σ₀ < (a • x + b • y).re
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  rcases lt_or_eq_of_le ha with ha_pos | rfl
  · calc
      σ₀ = a * σ₀ + b * σ₀ := by rw [← add_mul, hab, one_mul]
      _ < a * x.re + b * y.re := add_lt_add_of_lt_of_le
          (mul_lt_mul_of_pos_left hx ha_pos) (mul_le_mul_of_nonneg_left hy.le hb)
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hy
/-- **Analytic Continuation of Contragredient Schwarz Symmetry** across `{s : ℂ | σ₀ < s.re}`. -/
theorem contragredient_conj_eq_on_halfPlane {n : ℕ} {S : Finset ℕ} {α : ℕ → Fin n → ℂ}
    {σ₀ : ℝ} {L Ldual : ℂ → ℂ} (hσ₀ : σ₀ < 2) (hα : IsTemperedSatake α)
    (hL_holo : DifferentiableOn ℂ L {s : ℂ | σ₀ < s.re})
    (hLdual_holo : DifferentiableOn ℂ Ldual {s : ℂ | σ₀ < s.re})
    (hL_euler : ∀ s : ℂ, 1 < s.re → L s = standardEulerAway S α s)
    (hLdual_euler : ∀ s : ℂ, 1 < s.re → Ldual s = standardEulerAway S (conjSatake α) s)
    {s : ℂ} (hs : σ₀ < s.re) : Ldual (starRingEnd ℂ s) = starRingEnd ℂ (L s) := by
  let U : Set ℂ := {z : ℂ | σ₀ < z.re}
  let g : ℂ → ℂ := starRingEnd ℂ ∘ L ∘ starRingEnd ℂ
  have hU_open : IsOpen U := isOpen_halfPlane_gt σ₀
  have hg_diff : DifferentiableOn ℂ g U := fun z hz ↦
    (differentiableAt_conj_conj_iff.mpr
      (hL_holo.differentiableAt (hU_open.mem_nhds (by simpa [U] using hz)))).differentiableWithinAt
  have h2_mem : (2 : ℂ) ∈ U := by
    change σ₀ < (2 : ℂ).re
    simpa using hσ₀
  have hev : Ldual =ᶠ[𝓝 (2 : ℂ)] g := by
    filter_upwards [(isOpen_halfPlane_gt 1).mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)]
      with z hz
    have hzc : 1 < (starRingEnd ℂ z).re := by simpa using hz
    have heq := standardEulerAway_conjSatake S hα hzc
    rw [starRingEnd_self_apply] at heq
    rw [hLdual_euler z hz, heq]
    simp only [g, Function.comp_apply, hL_euler (starRingEnd ℂ z) hzc]
  simpa [g, Function.comp_apply] using (hLdual_holo.analyticOnNhd
    hU_open).eqOn_of_preconnected_of_eventuallyEq (hg_diff.analyticOnNhd hU_open)
    (isPreconnected_halfPlane_gt σ₀) h2_mem hev (show starRingEnd ℂ s ∈ U by simpa [U] using hs)
/-- Vertical-edge specialization of contragredient Schwarz reflection at `s = 1 + t * I`. -/
theorem contragredient_conj_on_edge_line {n : ℕ} {S : Finset ℕ} {α : ℕ → Fin n → ℂ}
    {σ₀ : ℝ} {L Ldual : ℂ → ℂ} (hσ₀ : σ₀ < 1) (hα : IsTemperedSatake α)
    (hL_holo : DifferentiableOn ℂ L {s : ℂ | σ₀ < s.re})
    (hLdual_holo : DifferentiableOn ℂ Ldual {s : ℂ | σ₀ < s.re})
    (hL_euler : ∀ s : ℂ, 1 < s.re → L s = standardEulerAway S α s)
    (hLdual_euler : ∀ s : ℂ, 1 < s.re → Ldual s = standardEulerAway S (conjSatake α) s) (t : ℝ) :
    Ldual (1 - (t : ℂ) * Complex.I) = starRingEnd ℂ (L (1 + (t : ℂ) * Complex.I)) := by
  rw [← (by simp [sub_eq_add_neg] :
    starRingEnd ℂ (1 + (t : ℂ) * Complex.I) = 1 - (t : ℂ) * Complex.I)]
  exact contragredient_conj_eq_on_halfPlane (by linarith) hα hL_holo hLdual_holo
    hL_euler hLdual_euler (by simpa using hσ₀)
/-- Prime-by-prime identification of `turanPrimeWindow` with `jsIsobaricLogCoeff` at `1/(n+1)`. -/
theorem turanPrimeWindow_eq_jsIsobaricLogCoeff_window {n : ℕ} (S : Finset ℕ)
    (α : ℕ → Fin n → ℂ) (t : ℝ) (p : Nat.Primes) :
    turanPrimeWindow S α t p.1 = if p.1 ∈ S then (0 : ℝ) else ∑ m ∈ Finset.Icc 1 (n + 1),
      jsIsobaricLogCoeff S α t (p.1 ^ m) * ((p.1 : ℝ) ^ (-(m : ℝ) * (1 / (n + 1 : ℝ)))) := by
  by_cases hpS : p.1 ∈ S
  · rw [turanPrimeWindow_of_mem S α t hpS, ite_eq_left hpS]
  · rw [turanPrimeWindow_of_not_mem S α t hpS, ite_eq_right hpS]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [jsIsobaricLogCoeff_prime_pow S α t p.prop hpS (Finset.mem_Icc.mp hm).1]
    have hexp : -(m : ℝ) * (1 / (n + 1 : ℝ)) = -((m : ℝ) / (n + 1 : ℝ)) := by ring
    rw [hexp, Real.rpow_neg (Nat.cast_nonneg p.1), div_mul_eq_div_mul_one_div, one_div]
/-- **Auxiliary Dirichlet Series Divergence at $\sigma = \frac{1}{n + 1}$**. -/
theorem not_summable_jsAuxDirichletSeq_inv_succ {n : ℕ} (S : Finset ℕ)
    (α : ℕ → Fin n → ℂ) (t : ℝ) :
    ¬ Summable (fun k : ℕ ↦ jsAuxDirichletSeq S α t k * (k : ℝ) ^ (-(1 / (n + 1 : ℝ)))) := by
  refine not_summable_jsAuxDirichletSeq_of_prime_window S α t (n + 1) (by omega)
    (1 / (n + 1 : ℝ)) (by positivity) fun hsum ↦ not_summable_turan_prime_window S α t ?_
  exact hsum.congr fun p ↦ (turanPrimeWindow_eq_jsIsobaricLogCoeff_window S α t p).symm
/-- `LSeriesSummable` divergence of `jsAuxDirichletSeq S α t` at abscissa `1 / (n + 1)`. -/
theorem not_lSeriesSummable_jsAuxDirichletSeq_inv_succ {n : ℕ} (S : Finset ℕ)
    (α : ℕ → Fin n → ℂ) (t : ℝ) {s : ℂ} (hs : s.re = 1 / (n + 1 : ℝ)) :
    ¬ LSeriesSummable (fun k : ℕ ↦ (jsAuxDirichletSeq S α t k : ℂ)) s := by
  refine not_lSeriesSummable_jsAuxDirichletSeq_of_prime_window S α t (n + 1) (by omega)
    (1 / (n + 1 : ℝ)) (by positivity) s hs fun hsum ↦ not_summable_turan_prime_window S α t ?_
  exact hsum.congr fun p ↦ (turanPrimeWindow_eq_jsIsobaricLogCoeff_window S α t p).symm
/-- **Master Jacquet–Shalika Vertical-Edge Nonvanishing Theorem** (*Invent. Math.* 38, Thm. 1.1):
for any degree $n \ge 1$ and tempered Satake family `α` outside finite `S`, holomorphic continuation
past $\sigma_0 < \frac{1}{n + 1}$ with `HasAtMostSimplePoleAtOne σ₀ Lrankin` forces
`L (1 + t * I) ≠ 0` and `Ldual (1 - t * I) ≠ 0` for all `t : ℝ`. -/
theorem jacquet_shalika_edge_line_nonvanishing {n : ℕ} (hn : 1 ≤ n) (S : Finset ℕ)
    {α : ℕ → Fin n → ℂ} (hα : IsTemperedSatake α) {σ₀ : ℝ} (hσ₀ : σ₀ < 1 / (n + 1 : ℝ))
    {L Ldual Lrankin : ℂ → ℂ} (hL_holo : DifferentiableOn ℂ L {s : ℂ | σ₀ < s.re})
    (hLdual_holo : DifferentiableOn ℂ Ldual {s : ℂ | σ₀ < s.re})
    (hL_euler : ∀ s : ℂ, 1 < s.re → L s = standardEulerAway S α s)
    (hLdual_euler : ∀ s : ℂ, 1 < s.re → Ldual s = standardEulerAway S (conjSatake α) s)
    (hRankin_pole : HasAtMostSimplePoleAtOne σ₀ Lrankin)
    (hRankin_euler : ∀ s : ℂ, 1 < s.re → Lrankin s = rankinEulerAway S α s) :
    (∀ t : ℝ, L (1 + (t : ℂ) * Complex.I) ≠ 0) ∧
      (∀ t : ℝ, Ldual (1 - (t : ℂ) * Complex.I) ≠ 0) := by
  have hn_cast : (1 : ℝ) < (n : ℝ) + 1 := by
    linarith [show (1 : ℝ) ≤ (n : ℝ) from Nat.one_le_cast.mpr hn]
  have hσc_lt_one : 1 / (n + 1 : ℝ) < 1 := (div_lt_one (by positivity)).mpr hn_cast
  have hσ₀_lt_one : σ₀ < 1 := lt_trans hσ₀ hσc_lt_one
  have hboth : ∀ t : ℝ,
      L (1 + (t : ℂ) * Complex.I) ≠ 0 ∧ Ldual (1 - (t : ℂ) * Complex.I) ≠ 0 := fun t ↦ by
    have hconv : ∀ σ₁ : ℝ, 1 < σ₁ →
        LSeriesSummable (fun k : ℕ ↦ (jsAuxDirichletSeq S α t k : ℂ)) σ₁ :=
      fun σ₁ h1 ↦ lSeriesSummable_jsAuxDirichletSeq S α t hα (by simpa using h1)
    have hsym : Ldual (1 - Complex.I * (t : ℂ)) =
        starRingEnd ℂ (L (1 + Complex.I * (t : ℂ))) := by
      simpa [mul_comm Complex.I (t : ℂ)] using contragredient_conj_on_edge_line hσ₀_lt_one hα
        hL_holo hLdual_holo hL_euler hLdual_euler t
    have heq : ∀ s : ℂ, 1 < s.re →
        LSeries (fun k : ℕ ↦ (jsAuxDirichletSeq S α t k : ℂ)) s =
          zetaEulerAway S s * Lrankin s *
            L (s + Complex.I * (t : ℂ)) * Ldual (s - Complex.I * (t : ℂ)) := fun s hs ↦ by
      rw [lSeries_jsAuxDirichletSeq_eq_zetaEulerAway_prod S hα t hs, ← hRankin_euler s hs,
        ← hL_euler _ (by simpa using hs), ← hLdual_euler _ (by simpa using hs)]
    simpa [mul_comm Complex.I (t : ℂ)] using edge_nonvanishing_of_landau_obstruction hσ₀
      hσc_lt_one (jsAuxDirichletSeq_nonneg S α t) hconv
      (not_summable_jsAuxDirichletSeq_inv_succ S α t)
      (hasAtMostSimplePoleAtOne_riemannZetaAway S σ₀) hRankin_pole hL_holo hLdual_holo hsym heq
  exact ⟨fun t ↦ (hboth t).1, fun t ↦ (hboth t).2⟩
/-- **Master Jacquet–Shalika Closed-Half-Plane Nonvanishing Theorem** (*Invent. Math.* 38,
Thm. 1.1): both `L` and `Ldual` vanish nowhere on `{s : ℂ | 1 ≤ s.re}`. -/
theorem jacquet_shalika_closed_halfPlane_nonvanishing {n : ℕ} (hn : 1 ≤ n) (S : Finset ℕ)
    {α : ℕ → Fin n → ℂ} (hα : IsTemperedSatake α) {σ₀ : ℝ} (hσ₀ : σ₀ < 1 / (n + 1 : ℝ))
    {L Ldual Lrankin : ℂ → ℂ} (hL_holo : DifferentiableOn ℂ L {s : ℂ | σ₀ < s.re})
    (hLdual_holo : DifferentiableOn ℂ Ldual {s : ℂ | σ₀ < s.re})
    (hL_euler : ∀ s : ℂ, 1 < s.re → L s = standardEulerAway S α s)
    (hLdual_euler : ∀ s : ℂ, 1 < s.re → Ldual s = standardEulerAway S (conjSatake α) s)
    (hRankin_pole : HasAtMostSimplePoleAtOne σ₀ Lrankin)
    (hRankin_euler : ∀ s : ℂ, 1 < s.re → Lrankin s = rankinEulerAway S α s) :
    (∀ s : ℂ, 1 ≤ s.re → L s ≠ 0) ∧ (∀ s : ℂ, 1 ≤ s.re → Ldual s ≠ 0) := by
  rcases jacquet_shalika_edge_line_nonvanishing hn S hα hσ₀ hL_holo hLdual_holo
    hL_euler hLdual_euler hRankin_pole hRankin_euler with ⟨hedgeL, hedgeDual⟩
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rcases lt_or_eq_of_le hs with hlt | heq_re
    · exact hL_euler s hlt ▸ standardEulerAway_ne_zero S α s
    · rw [show s = 1 + (s.im : ℂ) * Complex.I from Complex.ext (by simp [← heq_re]) (by simp)]
      exact hedgeL s.im
  · rcases lt_or_eq_of_le hs with hlt | heq_re
    · exact hLdual_euler s hlt ▸ standardEulerAway_ne_zero S (conjSatake α) s
    · rw [show s = 1 - ((-s.im : ℝ) : ℂ) * Complex.I from
        Complex.ext (by simp [← heq_re]) (by simp)]
      exact hedgeDual (-s.im)
/-- Self-dual specialization of `jacquet_shalika_closed_halfPlane_nonvanishing`. -/
theorem jacquet_shalika_selfDual_closed_halfPlane_nonvanishing {n : ℕ} (hn : 1 ≤ n)
    (S : Finset ℕ) {α : ℕ → Fin n → ℂ} (hα : IsTemperedSatake α) (hself : conjSatake α = α)
    {σ₀ : ℝ} (hσ₀ : σ₀ < 1 / (n + 1 : ℝ)) {L Lrankin : ℂ → ℂ}
    (hL_holo : DifferentiableOn ℂ L {s : ℂ | σ₀ < s.re})
    (hL_euler : ∀ s : ℂ, 1 < s.re → L s = standardEulerAway S α s)
    (hRankin_pole : HasAtMostSimplePoleAtOne σ₀ Lrankin)
    (hRankin_euler : ∀ s : ℂ, 1 < s.re → Lrankin s = rankinEulerAway S α s) :
    ∀ s : ℂ, 1 ≤ s.re → L s ≠ 0 :=
  (jacquet_shalika_closed_halfPlane_nonvanishing hn S hα hσ₀ hL_holo hL_holo hL_euler
    (fun s hs ↦ by rw [hself, hL_euler s hs]) hRankin_pole hRankin_euler).1
/-- Multiplying `L` by any finite product of nonzero ramified factors preserves nonvanishing. -/
theorem closed_halfPlane_nonvanishing_mul_ramified (S : Finset ℕ)
    (localRamifiedFactor : ℕ → ℂ → ℂ) {L : ℂ → ℂ}
    (hram : ∀ p ∈ S, ∀ s : ℂ, 1 ≤ s.re → localRamifiedFactor p s ≠ 0)
    (hL : ∀ s : ℂ, 1 ≤ s.re → L s ≠ 0) :
    ∀ s : ℂ, 1 ≤ s.re → (∏ p ∈ S, localRamifiedFactor p s) * L s ≠ 0 :=
  fun s hs ↦ mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp ↦ hram p hp s hs) (hL s hs)
/-- Degree-$n$ local Euler factor $\prod_{j=0}^{n-1} (1 - \beta_{p,j} p^{-s})^{-1}$ at $p$. -/
noncomputable def ramifiedLocalFactor {n : ℕ} (β : ℕ → Fin n → ℂ) (p : ℕ) (s : ℂ) : ℂ :=
  ∏ j : Fin n, (1 - β p j * (p : ℂ) ^ (-s))⁻¹
/-- Definitional unfolding of `ramifiedLocalFactor`. -/
lemma ramifiedLocalFactor_def {n : ℕ} (β : ℕ → Fin n → ℂ) (p : ℕ) (s : ℂ) :
    ramifiedLocalFactor β p s = ∏ j : Fin n, (1 - β p j * (p : ℂ) ^ (-s))⁻¹ := rfl
/-- Vanishing ramified parameters produce the trivial local factor `1`. -/
@[scoped simp]
theorem ramifiedLocalFactor_zero {n : ℕ} (p : ℕ) (s : ℂ) :
    ramifiedLocalFactor (0 : ℕ → Fin n → ℂ) p s = 1 := by simp [ramifiedLocalFactor_def]
/-- Restored global $L$-function multiplying `L` by `ramifiedLocalFactor` across $p \in S$. -/
noncomputable def restoredStandardL {n : ℕ} (S : Finset ℕ) (β : ℕ → Fin n → ℂ)
    (L : ℂ → ℂ) (s : ℂ) : ℂ :=
  (∏ p ∈ S.filter Nat.Prime, ramifiedLocalFactor β p s) * L s
/-- Definitional unfolding of `restoredStandardL`. -/
lemma restoredStandardL_def {n : ℕ} (S : Finset ℕ) (β : ℕ → Fin n → ℂ) (L : ℂ → ℂ) (s : ℂ) :
    restoredStandardL S β L s = (∏ p ∈ S.filter Nat.Prime, ramifiedLocalFactor β p s) * L s := rfl
/-- Restoring over `S = ∅` leaves `L` unchanged. -/
@[scoped simp]
theorem restoredStandardL_empty {n : ℕ} (β : ℕ → Fin n → ℂ) (L : ℂ → ℂ) (s : ℂ) :
    restoredStandardL ∅ β L s = L s := by simp [restoredStandardL_def]
/-- Subcritical local nonvanishing: $\|\beta_{p,j}\| < p$ implies `ramifiedLocalFactor β p s ≠ 0`
for all $1 \le \mathrm{Re}(s)$. -/
theorem ramifiedLocalFactor_ne_zero_of_lt_prime {n : ℕ} {β : ℕ → Fin n → ℂ} {p : ℕ}
    (hp : p.Prime) (hβ : ∀ j : Fin n, ‖β p j‖ < (p : ℝ)) {s : ℂ} (hs : 1 ≤ s.re) :
    ramifiedLocalFactor β p s ≠ 0 := by
  rw [ramifiedLocalFactor_def]
  refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ inv_ne_zero ?_
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hcpow : ‖(p : ℂ) ^ (-s)‖ ≤ (p : ℝ)⁻¹ := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hp.pos) (neg_le_neg hs)
  have hlt1 : ‖β p j * (p : ℂ) ^ (-s)‖ < 1 := calc
    ‖β p j * (p : ℂ) ^ (-s)‖ = ‖β p j‖ * ‖(p : ℂ) ^ (-s)‖ := norm_mul _ _
    _ ≤ ‖β p j‖ * (p : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hcpow (norm_nonneg _)
    _ < (p : ℝ) * (p : ℝ)⁻¹ := mul_lt_mul_of_pos_right (hβ j) (inv_pos.mpr hp_pos)
    _ = 1 := mul_inv_cancel₀ hp_pos.ne'
  exact fun hsub ↦ hlt1.ne' (by rw [← sub_eq_zero.mp hsub, norm_one])
/-- Unitary ramified bound: $\|\beta_{p,j}\| \le p^{1/2}$ implies `ramifiedLocalFactor β p s ≠ 0`
on $1 \le \mathrm{Re}(s)$. -/
theorem ramifiedLocalFactor_ne_zero_of_le_sqrt_prime {n : ℕ} {β : ℕ → Fin n → ℂ} {p : ℕ}
    (hp : p.Prime) (hβ : ∀ j : Fin n, ‖β p j‖ ≤ (p : ℝ) ^ (1 / 2 : ℝ))
    {s : ℂ} (hs : 1 ≤ s.re) : ramifiedLocalFactor β p s ≠ 0 :=
  ramifiedLocalFactor_ne_zero_of_lt_prime hp (fun j ↦ (hβ j).trans_lt (by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt
      (Nat.one_lt_cast.mpr hp.one_lt) (by norm_num : (1 / 2 : ℝ) < 1))) hs
/-- Holomorphicity of `ramifiedLocalFactor β p` on `{s : ℂ | 1 / 2 < s.re}` under
$\|\beta_{p,j}\| \le p^{1/2}$. -/
theorem differentiableOn_ramifiedLocalFactor_of_le_sqrt_prime {n : ℕ} {β : ℕ → Fin n → ℂ}
    {p : ℕ} (hp : p.Prime) (hβ : ∀ j : Fin n, ‖β p j‖ ≤ (p : ℝ) ^ (1 / 2 : ℝ)) :
    DifferentiableOn ℂ (ramifiedLocalFactor β p) {s : ℂ | (1 / 2 : ℝ) < s.re} := by
  have heq : ramifiedLocalFactor β p = fun s ↦ (satakeLocalPoly ∅ β p s)⁻¹ := funext fun s ↦ by
    rw [ramifiedLocalFactor_def, satakeLocalPoly_of_notMem β (Finset.notMem_empty p),
      Finset.prod_inv_distrib]
  rw [heq]
  exact fun s hs ↦ ((differentiable_satakeLocalPoly ∅ β hp.ne_zero s).inv
    (satakeLocalPoly_ne_zero_of_bound ∅ hp.two_le hβ hs)).differentiableWithinAt
/-- Closed-half-plane nonvanishing of `restoredStandardL S β L` under $\|\beta_{p,j}\| < p$. -/
theorem restoredStandardL_ne_zero_of_lt_prime {n : ℕ} (S : Finset ℕ) {β : ℕ → Fin n → ℂ}
    {L : ℂ → ℂ} (hβ : ∀ p ∈ S, p.Prime → ∀ j : Fin n, ‖β p j‖ < (p : ℝ))
    (hL : ∀ s : ℂ, 1 ≤ s.re → L s ≠ 0) :
    ∀ s : ℂ, 1 ≤ s.re → restoredStandardL S β L s ≠ 0 := fun s hs ↦ by
  rw [restoredStandardL_def]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_) (hL s hs)
  rcases Finset.mem_filter.mp hp with ⟨hpS, hprime⟩
  exact ramifiedLocalFactor_ne_zero_of_lt_prime hprime (hβ p hpS hprime) hs
private lemma standardEulerProd_insert_nonPrime {n : ℕ} (T : Finset ℕ) (α : ℕ → Fin n → ℂ)
    {q : ℕ} (hq : ¬ q.Prime) (s : ℂ) :
    standardEulerProd (insert q T) α s = standardEulerProd T α s := by
  rw [standardEulerProd_def, standardEulerProd_def, standardLogSeries_def, standardLogSeries_def]
  congr 1
  refine tsum_congr fun p ↦ ?_
  have hpq : p.1 ≠ q := fun heq ↦ hq (heq ▸ p.prop)
  by_cases hpT : p.1 ∈ T
  · rw [satakeLogPrimeTerm_of_mem α (Finset.mem_insert_of_mem hpT),
      satakeLogPrimeTerm_of_mem α hpT]
  · rw [satakeLogPrimeTerm_of_notMem α (by simp [hpq, hpT]), satakeLogPrimeTerm_of_notMem α hpT]
/-- Global Euler product restoration on `{s : ℂ | 1 < s.re}`: `restoredStandardL S α L s` recovers
`standardEulerProd ∅ α s` over all primes. -/
theorem restoredStandardL_eq_undepleted_eulerProd {n : ℕ} (S : Finset ℕ) {α : ℕ → Fin n → ℂ}
    (hα : IsTemperedSatake α) {L : ℂ → ℂ}
    (hL_euler : ∀ s : ℂ, 1 < s.re → L s = standardEulerAway S α s) {s : ℂ} (hs : 1 < s.re) :
    restoredStandardL S α L s = standardEulerProd ∅ α s := by
  rw [restoredStandardL_def, hL_euler s hs, ← standardEulerProd_eq_standardEulerAway S hα hs]
  have hb0 : IsBoundedExponentSatake 0 α := isTemperedSatake_iff_isBoundedExponentSatake_zero.mp hα
  have hs0 : 1 + (0 : ℝ) < s.re := by simpa using hs
  suffices hrestore : ∀ T : Finset ℕ,
      (∏ p ∈ T.filter Nat.Prime, ramifiedLocalFactor α p s) * standardEulerProd T α s =
        standardEulerProd ∅ α s from hrestore S
  intro T
  induction T using Finset.cons_induction with
  | empty => simp
  | cons q R hqR ih =>
    by_cases hq : q.Prime
    · have hfilt : (Finset.cons q R hqR).filter Nat.Prime = insert q (R.filter Nat.Prime) := by
        rw [Finset.cons_eq_insert, Finset.filter_insert, ite_eq_left hq]
      have hq_not_filt : q ∉ R.filter Nat.Prime := fun hm ↦ hqR (Finset.mem_filter.mp hm).1
      have hstrip := standardEulerProd_eq_mul_insert R hb0 hq hs0
      have hloc : satakeLocalFactor R α q s = ramifiedLocalFactor α q s := by
        rw [satakeLocalFactor_of_notMem α hqR, ramifiedLocalFactor_def, Finset.prod_inv_distrib]
      rw [hfilt, Finset.prod_insert hq_not_filt, Finset.cons_eq_insert]
      calc
        (ramifiedLocalFactor α q s * ∏ p ∈ R.filter Nat.Prime, ramifiedLocalFactor α p s) *
            standardEulerProd (insert q R) α s
          = (∏ p ∈ R.filter Nat.Prime, ramifiedLocalFactor α p s) *
              (satakeLocalFactor R α q s * standardEulerProd (insert q R) α s) := by
                rw [hloc]
                ring
        _ = (∏ p ∈ R.filter Nat.Prime, ramifiedLocalFactor α p s) * standardEulerProd R α s := by
              rw [← hstrip]
        _ = standardEulerProd ∅ α s := ih
    · have hfilt : (Finset.cons q R hqR).filter Nat.Prime = R.filter Nat.Prime := by
        rw [Finset.cons_eq_insert, Finset.filter_insert, ite_eq_right hq]
      rw [hfilt, Finset.cons_eq_insert, standardEulerProd_insert_nonPrime R α hq s, ih]
/-- **Master Jacquet–Shalika Full-Euler-Product Nonvanishing Theorem** under unitary ramified bounds
$\|\beta_{p,j}\| \le p^{1/2}$ ($p \in S$). -/
theorem jacquet_shalika_full_euler_nonvanishing {n : ℕ} (hn : 1 ≤ n) (S : Finset ℕ)
    {α β : ℕ → Fin n → ℂ} (hα : IsTemperedSatake α)
    (hβ : ∀ p ∈ S, p.Prime → ∀ j : Fin n, ‖β p j‖ ≤ (p : ℝ) ^ (1 / 2 : ℝ))
    {σ₀ : ℝ} (hσ₀ : σ₀ < 1 / (n + 1 : ℝ)) {L Ldual Lrankin : ℂ → ℂ}
    (hL_holo : DifferentiableOn ℂ L {s : ℂ | σ₀ < s.re})
    (hLdual_holo : DifferentiableOn ℂ Ldual {s : ℂ | σ₀ < s.re})
    (hL_euler : ∀ s : ℂ, 1 < s.re → L s = standardEulerAway S α s)
    (hLdual_euler : ∀ s : ℂ, 1 < s.re → Ldual s = standardEulerAway S (conjSatake α) s)
    (hRankin_pole : HasAtMostSimplePoleAtOne σ₀ Lrankin)
    (hRankin_euler : ∀ s : ℂ, 1 < s.re → Lrankin s = rankinEulerAway S α s) :
    ∀ s : ℂ, 1 ≤ s.re → restoredStandardL S β L s ≠ 0 := fun s hs ↦ by
  rw [restoredStandardL_def]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_)
    ((jacquet_shalika_closed_halfPlane_nonvanishing hn S hα hσ₀ hL_holo hLdual_holo
      hL_euler hLdual_euler hRankin_pole hRankin_euler).1 s hs)
  rcases Finset.mem_filter.mp hp with ⟨hpS, hprime⟩
  exact ramifiedLocalFactor_ne_zero_of_le_sqrt_prime hprime (hβ p hpS hprime) hs

/-! ### §3. Completed Godement–Jacquet critical-strip localization, isobaric & Shahidi closure -/

/-- Negation preserves tempered archimedean spectral parameters `IsTemperedArchParam`. -/
theorem isTemperedArchParam_neg {n : ℕ} {μ : Fin n → ℂ} (hμ : IsTemperedArchParam μ) :
    IsTemperedArchParam (-μ) := by
  rw [isTemperedArchParam_def] at hμ ⊢
  exact fun j ↦ by simp [hμ j]
/-- Isobaric concatenation via `Fin.append` preserves `IsTemperedArchParam`. -/
theorem isTemperedArchParam_append {n₁ n₂ : ℕ} {μ₁ : Fin n₁ → ℂ} {μ₂ : Fin n₂ → ℂ}
    (h₁ : IsTemperedArchParam μ₁) (h₂ : IsTemperedArchParam μ₂) :
    IsTemperedArchParam (Fin.append μ₁ μ₂) := by
  rw [isTemperedArchParam_def] at h₁ h₂ ⊢
  exact Fin.addCases (fun i ↦ by simpa using h₁ i) (fun j ↦ by simpa using h₂ j)
/-- Isobaric concatenation via `Fin.append` preserves `IsParityVector`. -/
theorem isParityVector_append {n₁ n₂ : ℕ} {δ₁ : Fin n₁ → ℕ} {δ₂ : Fin n₂ → ℕ}
    (h₁ : IsParityVector δ₁) (h₂ : IsParityVector δ₂) :
    IsParityVector (Fin.append δ₁ δ₂) := by
  rw [isParityVector_def] at h₁ h₂ ⊢
  exact Fin.addCases (fun i ↦ by simpa using h₁ i) (fun j ↦ by simpa using h₂ j)
/-- Completed Godement–Jacquet standard $L$-function `archLocalL n μ δ s * L s`. -/
noncomputable def completedStandardL {n : ℕ} (μ : Fin n → ℂ) (δ : Fin n → ℕ)
    (L : ℂ → ℂ) (s : ℂ) : ℂ := archLocalL n μ δ s * L s
/-- Definitional unfolding of `completedStandardL`. -/
lemma completedStandardL_def {n : ℕ} (μ : Fin n → ℂ) (δ : Fin n → ℕ) (L : ℂ → ℂ) (s : ℂ) :
    completedStandardL μ δ L s = archLocalL n μ δ s * L s := rfl
/-- Completing the zero function yields identically zero. -/
@[scoped simp]
theorem completedStandardL_zero_right {n : ℕ} (μ : Fin n → ℂ) (δ : Fin n → ℕ) (s : ℂ) :
    completedStandardL μ δ (0 : ℂ → ℂ) s = 0 := by simp [completedStandardL_def]
/-- Right closed-half-plane nonvanishing of `completedStandardL μ δ L` on `{s : ℂ | 1 ≤ s.re}`. -/
theorem completedStandardL_ne_zero_of_one_le_re {n : ℕ} {μ : Fin n → ℂ}
    (hμ : IsTemperedArchParam μ) (δ : Fin n → ℕ) {L : ℂ → ℂ}
    (hL : ∀ s : ℂ, 1 ≤ s.re → L s ≠ 0) {s : ℂ} (hs : 1 ≤ s.re) :
    completedStandardL μ δ L s ≠ 0 :=
  mul_ne_zero (archLocalL_tempered_ne_zero_of_re_pos hμ δ (lt_of_lt_of_le zero_lt_one hs)) (hL s hs)
/-- Holomorphicity of `completedStandardL μ δ L` on `{s : ℂ | max 0 σ₀ < s.re}`. -/
theorem differentiableOn_completedStandardL {n : ℕ} {μ : Fin n → ℂ}
    (hμ : IsTemperedArchParam μ) (δ : Fin n → ℕ) {σ₀ : ℝ} {L : ℂ → ℂ}
    (hL : DifferentiableOn ℂ L {s : ℂ | σ₀ < s.re}) :
    DifferentiableOn ℂ (completedStandardL μ δ L) {s : ℂ | max 0 σ₀ < s.re} :=
  ((differentiableOn_archLocalL_tempered_rightHalfPlane hμ δ).mono
    fun _ hs ↦ lt_of_le_of_lt (le_max_left 0 σ₀) hs).mul
    (hL.mono fun _ hs ↦ lt_of_le_of_lt (le_max_right 0 σ₀) hs)
/-- Conductor-weighted critical-strip localization under `Λ s = W s * Λdual (1 - s)` (`W ≠ 0`). -/
theorem completed_zeros_in_open_critical_strip {n : ℕ} {μ : Fin n → ℂ} {δ : Fin n → ℕ}
    {L Ldual Λ Λdual W : ℂ → ℂ} (hμ : IsTemperedArchParam μ)
    (hL : ∀ s : ℂ, 1 ≤ s.re → L s ≠ 0) (hLdual : ∀ s : ℂ, 1 ≤ s.re → Ldual s ≠ 0)
    (hΛ_eq : ∀ s : ℂ, 1 ≤ s.re → Λ s = completedStandardL μ δ L s)
    (hΛdual_eq : ∀ s : ℂ, 1 ≤ s.re → Λdual s = completedStandardL (-μ) δ Ldual s)
    (hW : ∀ s : ℂ, W s ≠ 0) (hfe : ∀ s : ℂ, Λ s = W s * Λdual (1 - s)) :
    (∀ s : ℂ, 1 ≤ s.re → Λ s ≠ 0) ∧ (∀ s : ℂ, s.re ≤ 0 → Λ s ≠ 0) ∧
      (∀ ρ : ℂ, Λ ρ = 0 → 0 < ρ.re ∧ ρ.re < 1) := by
  have hright : ∀ s : ℂ, 1 ≤ s.re → Λ s ≠ 0 := fun s hs ↦
    hΛ_eq s hs ▸ completedStandardL_ne_zero_of_one_le_re hμ δ hL hs
  have hleft : ∀ s : ℂ, s.re ≤ 0 → Λ s ≠ 0 := fun s hs ↦ by
    have h1sub : 1 ≤ (1 - s).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    rw [hfe s, hΛdual_eq (1 - s) h1sub]
    exact mul_ne_zero (hW s)
      (completedStandardL_ne_zero_of_one_le_re (isTemperedArchParam_neg hμ) δ hLdual h1sub)
  exact ⟨hright, hleft, fun ρ hρ ↦
    ⟨by_contra fun hle ↦ hleft ρ (le_of_not_gt hle) hρ,
     by_contra fun hge ↦ hright ρ (le_of_not_gt hge) hρ⟩⟩
/-- **Completed Godement–Jacquet Critical-Strip Localization** (*LNM* 260, Thm. 13.8 +
Jacquet–Shalika 1976, Thm. 1.1): every zero of `completedStandardL μ δ L` lies in `0 < ρ.re < 1`. -/
theorem completedStandardL_critical_strip_localization {n : ℕ} {μ : Fin n → ℂ} {δ : Fin n → ℕ}
    {L Ldual : ℂ → ℂ} {ε : ℂ} (hμ : IsTemperedArchParam μ)
    (hL : ∀ s : ℂ, 1 ≤ s.re → L s ≠ 0) (hLdual : ∀ s : ℂ, 1 ≤ s.re → Ldual s ≠ 0) (hε : ε ≠ 0)
    (hfe : ∀ s : ℂ, completedStandardL μ δ L s = ε * completedStandardL (-μ) δ Ldual (1 - s)) :
    (∀ s : ℂ, 1 ≤ s.re → completedStandardL μ δ L s ≠ 0) ∧
      (∀ s : ℂ, s.re ≤ 0 → completedStandardL μ δ L s ≠ 0) ∧
      (∀ ρ : ℂ, completedStandardL μ δ L ρ = 0 → 0 < ρ.re ∧ ρ.re < 1) :=
  completed_zeros_in_open_critical_strip hμ hL hLdual (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ hε) hfe
/-- Local gamma-ratio functional relation inside `0 < s.re < 1` under `IsTemperedArchParam μ` and
`IsParityVector δ`. -/
theorem completedStandardL_gammaRatio_functional_eq {n : ℕ} {μ : Fin n → ℂ} {δ : Fin n → ℕ}
    {L Ldual : ℂ → ℂ} {ε : ℂ} (hμ : IsTemperedArchParam μ) (hδ : IsParityVector δ)
    (hfe : ∀ s : ℂ, completedStandardL μ δ L s = ε * completedStandardL (-μ) δ Ldual (1 - s))
    {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    archRootNumber n δ * L s = ε * archGammaRatio n μ δ s * Ldual (1 - s) ∧
      (∀ j : Fin n, (-1 : ℂ) ^ (δ j) = 1 - 2 * (δ j : ℂ)) := by
  have hpar : ∀ j : Fin n, (-1 : ℂ) ^ (δ j) = 1 - 2 * (δ j : ℂ) := by
    rw [isParityVector_def] at hδ
    exact fun j ↦ (hδ j).elim (fun hj0 ↦ by simp [hj0]) (fun hj1 ↦ by norm_num [hj1])
  have hdual_pos : 0 < (1 - s).re := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hg_ne : ∀ j : Fin n, Complex.Gammaℝ (s + μ j + δ j) ≠ 0 := by
    rw [isTemperedArchParam_def] at hμ
    intro j
    refine Complex.Gammaℝ_ne_zero_of_re_pos ?_
    have hre : (s + μ j + (δ j : ℂ)).re = s.re + (δ j : ℝ) := by simp [hμ j]
    linarith [Nat.cast_nonneg (α := ℝ) (δ j)]
  have hratio := archGammaRatio_mul_archLocalL (μ := μ) (δ := δ) hg_ne
  have hid : (archRootNumber n δ * L s) * archLocalL n (-μ) δ (1 - s) =
      (ε * archGammaRatio n μ δ s * Ldual (1 - s)) * archLocalL n (-μ) δ (1 - s) := calc
    (archRootNumber n δ * L s) * archLocalL n (-μ) δ (1 - s)
      = (archRootNumber n δ * archLocalL n (-μ) δ (1 - s)) * L s := by ring
    _ = (archGammaRatio n μ δ s * archLocalL n μ δ s) * L s := by rw [← hratio]
    _ = archGammaRatio n μ δ s * completedStandardL μ δ L s := by
          rw [completedStandardL_def]
          ring
    _ = (ε * archGammaRatio n μ δ s * Ldual (1 - s)) * archLocalL n (-μ) δ (1 - s) := by
          rw [hfe s, completedStandardL_def]
          ring
  exact ⟨mul_right_cancel₀
    (archLocalL_tempered_ne_zero_of_re_pos (isTemperedArchParam_neg hμ) δ hdual_pos) hid, hpar⟩
/-- **Split-Zeta Matrix-Poisson Critical-Strip Localization** via `unitaryCuspidalZeta_func_eq`. -/
theorem unitaryCuspidalZeta_critical_strip_localization {n : ℕ} {Θ Θdual : ℝ → ℂ}
    {μ : Fin n → ℂ} {δ : Fin n → ℕ} {L Ldual : ℂ → ℂ}
    (htheta : IsMatrixThetaPair (n : ℝ) 0 0 Θ Θdual) (hμ : IsTemperedArchParam μ)
    (hL : ∀ s : ℂ, 1 ≤ s.re → L s ≠ 0) (hLdual : ∀ s : ℂ, 1 ≤ s.re → Ldual s ≠ 0)
    (hZ_eq : ∀ s : ℂ, 1 ≤ s.re → unitaryCuspidalZeta n Θ Θdual s = completedStandardL μ δ L s)
    (hZdual_eq : ∀ s : ℂ, 1 ≤ s.re →
      unitaryCuspidalZeta n Θdual Θ s = completedStandardL (-μ) δ Ldual s) :
    Differentiable ℂ (unitaryCuspidalZeta n Θ Θdual) ∧
      (∀ s : ℂ, unitaryCuspidalZeta n Θ Θdual (1 - s) = unitaryCuspidalZeta n Θdual Θ s) ∧
      (∀ ρ : ℂ, unitaryCuspidalZeta n Θ Θdual ρ = 0 → 0 < ρ.re ∧ ρ.re < 1) := by
  have hfe : ∀ s : ℂ, unitaryCuspidalZeta n Θ Θdual s =
      (1 : ℂ) * unitaryCuspidalZeta n Θdual Θ (1 - s) := fun s ↦ by
    have h1 := unitaryCuspidalZeta_func_eq n Θ Θdual (1 - s)
    rw [show 1 - (1 - s) = s by ring] at h1
    rw [one_mul, h1]
  exact ⟨differentiable_unitaryCuspidalZeta htheta, unitaryCuspidalZeta_func_eq n Θ Θdual,
    (completed_zeros_in_open_critical_strip hμ hL hLdual hZ_eq hZdual_eq
      (fun _ ↦ one_ne_zero) hfe).2.2⟩
/-- **Isobaric Direct-Sum Closure on `1 ≤ s.re`** for `L₁ * L₂` and `isobaricSumSatake α₁ α₂`. -/
theorem isobaric_closed_halfPlane_nonvanishing {n₁ n₂ : ℕ} (S : Finset ℕ)
    {α₁ : ℕ → Fin n₁ → ℂ} {α₂ : ℕ → Fin n₂ → ℂ}
    (h₁ : IsTemperedSatake α₁) (h₂ : IsTemperedSatake α₂) {L₁ L₂ : ℂ → ℂ}
    (hL₁_ne : ∀ s : ℂ, 1 ≤ s.re → L₁ s ≠ 0) (hL₂_ne : ∀ s : ℂ, 1 ≤ s.re → L₂ s ≠ 0)
    (hL₁_euler : ∀ s : ℂ, 1 < s.re → L₁ s = standardEulerAway S α₁ s)
    (hL₂_euler : ∀ s : ℂ, 1 < s.re → L₂ s = standardEulerAway S α₂ s) :
    (∀ s : ℂ, 1 ≤ s.re → L₁ s * L₂ s ≠ 0) ∧
      (∀ s : ℂ, 1 < s.re → L₁ s * L₂ s = standardEulerAway S (isobaricSumSatake α₁ α₂) s) := by
  refine ⟨fun s hs ↦ mul_ne_zero (hL₁_ne s hs) (hL₂_ne s hs), fun s hs ↦ ?_⟩
  rw [hL₁_euler s hs, hL₂_euler s hs, standardEulerAway_isobaricSumSatake S h₁ h₂ hs]
/-- Multiplicativity of `archLocalL` under `Fin.append` isobaric direct sums. -/
theorem archLocalL_append {n₁ n₂ : ℕ} (μ₁ : Fin n₁ → ℂ) (μ₂ : Fin n₂ → ℂ)
    (δ₁ : Fin n₁ → ℕ) (δ₂ : Fin n₂ → ℕ) (s : ℂ) :
    archLocalL (n₁ + n₂) (Fin.append μ₁ μ₂) (Fin.append δ₁ δ₂) s =
      archLocalL n₁ μ₁ δ₁ s * archLocalL n₂ μ₂ δ₂ s := by
  rw [archLocalL_def, archLocalL_def, archLocalL_def, Fin.prod_univ_add]
  congr 1
  · exact Finset.prod_congr rfl fun i _ ↦ by simp [Fin.append_left]
  · exact Finset.prod_congr rfl fun j _ ↦ by simp [Fin.append_right]
/-- Multiplicativity of `completedStandardL` under isobaric direct sums. -/
theorem completedStandardL_isobaric {n₁ n₂ : ℕ} (μ₁ : Fin n₁ → ℂ) (μ₂ : Fin n₂ → ℂ)
    (δ₁ : Fin n₁ → ℕ) (δ₂ : Fin n₂ → ℕ) (L₁ L₂ : ℂ → ℂ) (s : ℂ) :
    completedStandardL (Fin.append μ₁ μ₂) (Fin.append δ₁ δ₂) (fun z ↦ L₁ z * L₂ z) s =
      completedStandardL μ₁ δ₁ L₁ s * completedStandardL μ₂ δ₂ L₂ s := by
  rw [completedStandardL_def, completedStandardL_def, completedStandardL_def, archLocalL_append]
  ring
/-- **Shahidi `(3, 4, 1)` Closed-Half-Plane Upgrade** across `{s : ℂ | 1 ≤ s.re}`. -/
theorem shahidi_closed_halfPlane_nonvanishing {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ)
    {σ₀ c : ℝ} {Z L L₂ : ℂ → ℂ} (hσ₀ : σ₀ < 1) (hc : 0 < c)
    (hZ : HasAtMostSimplePoleAtOne σ₀ Z) (hL_holo : DifferentiableOn ℂ L {s : ℂ | σ₀ < s.re})
    (hL_euler : ∀ s : ℂ, 1 < s.re → L s = standardEulerAway S α s)
    (hL₂_cont : ∀ t : ℝ, ContinuousAt L₂ (1 + 2 * Complex.I * (t : ℂ)))
    (hineq : ∀ (t : ℝ) (σ : ℝ), 1 < σ →
      c ≤ ‖Z σ‖ ^ 3 * ‖L ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 *
        ‖L₂ ((σ : ℂ) + 2 * Complex.I * (t : ℂ))‖) :
    ∀ s : ℂ, 1 ≤ s.re → L s ≠ 0 := fun s hs ↦ by
  rcases lt_or_eq_of_le hs with hlt | heq_re
  · exact hL_euler s hlt ▸ standardEulerAway_ne_zero S α s
  · rw [show s = 1 + Complex.I * (s.im : ℂ) from
      Complex.ext (by simp [← heq_re]) (by simp [mul_comm])]
    exact edge_nonvanishing_of_three_four_one_simplePole hσ₀ hc hZ
      (hL_holo.differentiableAt ((isOpen_halfPlane_gt σ₀).mem_nhds (by simpa using hσ₀)))
      (hL₂_cont s.im) (hineq s.im)

/-! ### §4. Concrete rank-$2$ & non-self-dual rank-$3$ instantiations + sharpness -/

private lemma conj_selfDual_dirichletChar {N : ℕ} {χ : DirichletCharacter ℂ N}
    (hinv : χ⁻¹ = χ) (x : ZMod N) : starRingEnd ℂ (χ x) = χ x := by
  by_cases hx : IsUnit x
  · have hnorm : ‖χ x‖ = 1 := hx.unit_spec ▸ DirichletCharacter.unit_norm_eq_one χ hx.unit
    have hmul : χ x * starRingEnd ℂ (χ x) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]
    have hne : χ x ≠ 0 := fun h0 ↦ by simp [h0] at hnorm
    rw [mul_left_cancel₀ hne (hmul.trans (mul_inv_cancel₀ hne).symm),
      ← MulChar.inv_apply_eq_inv', hinv]
  · rw [χ.map_nonunit hx, map_zero]
private lemma norm_char_mul_pow_inv_lt {N : ℕ} (χ : DirichletCharacter ℂ N) {p k : ℕ}
    (hp : p.Prime) : ‖χ p * ((p : ℂ) ^ k)⁻¹‖ < (p : ℝ) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  exact ((mul_le_of_le_one_left (by positivity) (χ.norm_le_one p)).trans
    (inv_le_one_of_one_le₀ (one_le_pow₀ hp1.le))).trans_lt hp1
/-- **Witness 1a (`n = 2`)**: `rankTwoSimplePoleSatake` satisfies `IsTemperedSatake`. -/
theorem isTemperedSatake_rankTwoSimplePoleSatake : IsTemperedSatake rankTwoSimplePoleSatake :=
  fun _ hp j ↦ norm_rankTwoSimplePoleSatake_le_one hp j
/-- Self-duality `conjSatake rankTwoSimplePoleSatake = rankTwoSimplePoleSatake`. -/
theorem conjSatake_rankTwoSimplePoleSatake :
    conjSatake rankTwoSimplePoleSatake = rankTwoSimplePoleSatake := by
  funext p j
  rw [conjSatake_apply]
  change starRingEnd ℂ ((if p ∈ rankTwoRamifiedSet then (0 : Fin 2 → ℂ)
    else ![primCharModThree p, primCharModFour p * (p : ℂ)⁻¹]) j) =
    (if p ∈ rankTwoRamifiedSet then (0 : Fin 2 → ℂ)
      else ![primCharModThree p, primCharModFour p * (p : ℂ)⁻¹]) j
  by_cases hpS : p ∈ rankTwoRamifiedSet
  · simp [hpS]
  · rw [ite_eq_right hpS]
    refine Fin.cases (conj_selfDual_dirichletChar primCharModThree_inv p)
      (Fin.cases ?_ fun i ↦ Fin.elim0 i) j
    change starRingEnd ℂ (primCharModFour p * (p : ℂ)⁻¹) = primCharModFour p * (p : ℂ)⁻¹
    rw [map_mul, map_inv₀, Complex.conj_natCast, conj_selfDual_dirichletChar primCharModFour_inv]
/-- Euler product agreement for `rankTwoSimplePoleL` on `{s : ℂ | 1 < s.re}`. -/
theorem rankTwoSimplePoleL_eq_standardEulerAway {s : ℂ} (hs : 1 < s.re) :
    rankTwoSimplePoleL s = standardEulerAway rankTwoRamifiedSet rankTwoSimplePoleSatake s := by
  rw [← eulerProduct_rankTwoSimplePoleL hs,
    standardEulerAway_eq_tprod rankTwoRamifiedSet rankTwoSimplePoleSatake
      isTemperedSatake_rankTwoSimplePoleSatake hs]
/-- Rankin–Selberg Euler product agreement for `rankTwoSimplePoleRankinL` on `1 < s.re`. -/
theorem rankTwoSimplePoleRankinL_eq_rankinEulerAway {s : ℂ} (hs : 1 < s.re) :
    rankTwoSimplePoleRankinL s = rankinEulerAway rankTwoRamifiedSet rankTwoSimplePoleSatake s := by
  rw [← eulerProduct_rankTwoSimplePoleRankinL hs,
    rankinEulerAway_eq_tprod rankTwoRamifiedSet rankTwoSimplePoleSatake
      isTemperedSatake_rankTwoSimplePoleSatake hs]
/-- Simple-pole continuation `HasAtMostSimplePoleAtOne 0 rankTwoSimplePoleRankinL`. -/
theorem hasAtMostSimplePoleAtOne_rankTwoSimplePoleRankinL :
    HasAtMostSimplePoleAtOne 0 rankTwoSimplePoleRankinL := by
  rw [hasAtMostSimplePoleAtOne_iff]
  refine ⟨rankTwoRegularizedRankinL, differentiableOn_rankTwoRegularizedRankinL.mono fun _ hs ↦ ?_,
    fun _ _ hne ↦ (rankTwoRegularizedRankinL_eq_of_ne_one hne).symm⟩
  have h0 : (0 : ℝ) < _ := hs
  change (-1 : ℝ) < _
  linarith
/-- **Rank-$2$ Master Theorem Instantiation** at $\sigma_0 = 0 < 1 / 3$. -/
theorem rankTwoSimplePoleL_nonvanishing_via_jacquet_shalika :
    ∀ s : ℂ, 1 ≤ s.re → rankTwoSimplePoleL s ≠ 0 :=
  jacquet_shalika_selfDual_closed_halfPlane_nonvanishing (by decide : 1 ≤ 2) rankTwoRamifiedSet
    isTemperedSatake_rankTwoSimplePoleSatake conjSatake_rankTwoSimplePoleSatake
    (by norm_num : (0 : ℝ) < 1 / (2 + 1 : ℝ)) differentiable_rankTwoSimplePoleL.differentiableOn
    (fun _ hs ↦ rankTwoSimplePoleL_eq_standardEulerAway hs)
    hasAtMostSimplePoleAtOne_rankTwoSimplePoleRankinL
    (fun _ hs ↦ rankTwoSimplePoleRankinL_eq_rankinEulerAway hs)
/-- Ground witness (`deg = 2`) for `twistSatake` temperedness. -/
theorem isTemperedSatake_twistSatake_rankTwo (t : ℝ) :
    IsTemperedSatake (twistSatake rankTwoSimplePoleSatake t) :=
  isTemperedSatake_rankTwoSimplePoleSatake.twistSatake t
/-- Ground witness (`deg = 2`) for `twistSatake` Euler shift on `{s : ℂ | 1 < s.re}`. -/
theorem standardEulerAway_twistSatake_rankTwo (t : ℝ) {s : ℂ} (hs : 1 < s.re) :
    standardEulerAway rankTwoRamifiedSet (twistSatake rankTwoSimplePoleSatake t) s =
      rankTwoSimplePoleL (s + Complex.I * (t : ℂ)) := by
  rw [standardEulerAway_twistSatake, ← rankTwoSimplePoleL_eq_standardEulerAway (by simpa using hs)]
/-- Ground witness (`deg = 2`) for `ramifiedLocalFactor` at $p \in S_2 = \{2, 3\}$. -/
theorem ramifiedLocalFactor_rankTwo_ne_zero {p : ℕ} (hp : p ∈ rankTwoRamifiedSet)
    {s : ℂ} (hs : 1 ≤ s.re) :
    ramifiedLocalFactor (fun q ↦ ![primCharModThree q, primCharModFour q * (q : ℂ)⁻¹]) p s ≠ 0 := by
  have hprime : p.Prime := (Finset.mem_insert.mp hp).elim (fun h ↦ h ▸ Nat.prime_two)
    (fun h ↦ Finset.mem_singleton.mp h ▸ Nat.prime_three)
  refine ramifiedLocalFactor_ne_zero_of_lt_prime hprime
    (Fin.cases ?_ (Fin.cases ?_ fun i ↦ Fin.elim0 i)) hs
  · simpa using norm_char_mul_pow_inv_lt primCharModThree (k := 0) hprime
  · simpa using norm_char_mul_pow_inv_lt primCharModFour (k := 1) hprime
/-- Ground witness (`deg = 2`) for `restoredStandardL` across $S_2 = \{2, 3\}$. -/
theorem restoredStandardL_rankTwo_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    restoredStandardL rankTwoRamifiedSet
      (fun q ↦ ![primCharModThree q, primCharModFour q * (q : ℂ)⁻¹])
      rankTwoSimplePoleL s ≠ 0 :=
  mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ hp ↦
    ramifiedLocalFactor_rankTwo_ne_zero (Finset.mem_filter.mp hp).1 hs)
    (rankTwoSimplePoleL_nonvanishing_via_jacquet_shalika s hs)
/-- Ground witness (`deg = 2`) for `completedStandardL` with Maass archimedean parameters. -/
theorem completedStandardL_rankTwo_maass_ne_zero (r : ℝ) {s : ℂ} (hs : 1 ≤ s.re) :
    completedStandardL (maassSpectralParams r) maassParity rankTwoSimplePoleL s ≠ 0 :=
  completedStandardL_ne_zero_of_one_le_re (isTemperedArchParam_maassSpectralParams r) maassParity
    rankTwoSimplePoleL_nonvanishing_via_jacquet_shalika hs
/-- **Witness 2a (`n = 3`)**: `rankThreeNonSelfDualSatake` satisfies `IsTemperedSatake`. -/
theorem isTemperedSatake_rankThreeNonSelfDualSatake :
    IsTemperedSatake rankThreeNonSelfDualSatake :=
  fun _ hp j ↦ norm_rankThreeNonSelfDualSatake_le_one hp j
/-- Identification `conjSatake rankThreeNonSelfDualSatake = rankThreeNonSelfDualDualSatake`. -/
theorem conjSatake_rankThreeNonSelfDualSatake :
    conjSatake rankThreeNonSelfDualSatake = rankThreeNonSelfDualDualSatake :=
  funext fun p ↦ funext fun j ↦ (conjSatake_apply _ p j).trans
    (rankThreeNonSelfDualDualSatake_eq_conj p j).symm
/-- Strict Satake non-self-duality witnessed at $p = 2$. -/
theorem conjSatake_rankThreeNonSelfDualSatake_ne :
    conjSatake rankThreeNonSelfDualSatake ≠ rankThreeNonSelfDualSatake := fun heq ↦ by
  have h20 : conjSatake rankThreeNonSelfDualSatake 2 0 = rankThreeNonSelfDualSatake 2 0 :=
    congr($heq 2 0)
  rw [conjSatake_apply] at h20
  have hval : rankThreeNonSelfDualSatake 2 0 = Complex.I := by
    change (if (2 : ℕ) ∈ rankThreeRamifiedSet then (0 : Fin 3 → ℂ)
      else ![quarticCharModFive 2, quarticCharModFive⁻¹ 2 * (2 : ℂ)⁻¹,
        primCharModThree 2 * ((2 : ℂ) ^ 2)⁻¹]) 0 = Complex.I
    rw [ite_eq_right (by decide : (2 : ℕ) ∉ rankThreeRamifiedSet), Matrix.cons_val_zero,
      quarticCharModFive_apply_two]
  rw [hval] at h20
  have him := congr_arg Complex.im h20
  norm_num at him
/-- Standard Euler product agreement for `rankThreeNonSelfDualL` on `{s : ℂ | 1 < s.re}`. -/
theorem rankThreeNonSelfDualL_eq_standardEulerAway {s : ℂ} (hs : 1 < s.re) :
    rankThreeNonSelfDualL s =
      standardEulerAway rankThreeRamifiedSet rankThreeNonSelfDualSatake s := by
  rw [← eulerProduct_rankThreeNonSelfDualL hs,
    standardEulerAway_eq_tprod rankThreeRamifiedSet rankThreeNonSelfDualSatake
      isTemperedSatake_rankThreeNonSelfDualSatake hs]
/-- Contragredient Euler product agreement for `rankThreeNonSelfDualDualL` on `1 < s.re`. -/
theorem rankThreeNonSelfDualDualL_eq_standardEulerAway {s : ℂ} (hs : 1 < s.re) :
    rankThreeNonSelfDualDualL s =
      standardEulerAway rankThreeRamifiedSet (conjSatake rankThreeNonSelfDualSatake) s := by
  rw [conjSatake_rankThreeNonSelfDualSatake, ← eulerProduct_rankThreeNonSelfDualDualL hs,
    standardEulerAway_eq_tprod rankThreeRamifiedSet rankThreeNonSelfDualDualSatake
      (conjSatake_rankThreeNonSelfDualSatake ▸
        isTemperedSatake_rankThreeNonSelfDualSatake.conjSatake) hs]
/-- Rankin–Selberg Euler product agreement for `rankThreeSimplePoleRankinL` on `1 < s.re`. -/
theorem rankThreeSimplePoleRankinL_eq_rankinEulerAway {s : ℂ} (hs : 1 < s.re) :
    rankThreeSimplePoleRankinL s =
      rankinEulerAway rankThreeRamifiedSet rankThreeNonSelfDualSatake s := by
  rw [← eulerProduct_rankThreeSimplePoleRankinL hs,
    rankinEulerAway_eq_tprod rankThreeRamifiedSet rankThreeNonSelfDualSatake
      isTemperedSatake_rankThreeNonSelfDualSatake hs]
/-- Simple-pole continuation `HasAtMostSimplePoleAtOne 0 rankThreeSimplePoleRankinL`. -/
theorem hasAtMostSimplePoleAtOne_rankThreeSimplePoleRankinL :
    HasAtMostSimplePoleAtOne 0 rankThreeSimplePoleRankinL := by
  rw [hasAtMostSimplePoleAtOne_iff]
  refine ⟨rankThreeRegularizedRankinL,
    differentiableOn_rankThreeRegularizedRankinL_gt_neg_one.mono fun _ hs ↦ ?_,
    fun _ _ hne ↦ (rankThreeRegularizedRankinL_eq_of_ne_one hne).symm⟩
  have h0 : (0 : ℝ) < _ := hs
  change (-1 : ℝ) < _
  linarith
/-- **Rank-$3$ Non-Self-Dual Master Theorem Instantiation** at $\sigma_0 = 0 < 1 / 4$. -/
theorem rankThreeNonSelfDual_nonvanishing_via_jacquet_shalika :
    (∀ s : ℂ, 1 ≤ s.re → rankThreeNonSelfDualL s ≠ 0) ∧
      (∀ s : ℂ, 1 ≤ s.re → rankThreeNonSelfDualDualL s ≠ 0) ∧
      rankThreeNonSelfDualL ≠ rankThreeNonSelfDualDualL := by
  rcases jacquet_shalika_closed_halfPlane_nonvanishing (by decide : 1 ≤ 3) rankThreeRamifiedSet
    isTemperedSatake_rankThreeNonSelfDualSatake (by norm_num : (0 : ℝ) < 1 / (3 + 1 : ℝ))
    differentiable_rankThreeNonSelfDualL.differentiableOn
    differentiable_rankThreeNonSelfDualDualL.differentiableOn
    (fun _ hs ↦ rankThreeNonSelfDualL_eq_standardEulerAway hs)
    (fun _ hs ↦ rankThreeNonSelfDualDualL_eq_standardEulerAway hs)
    hasAtMostSimplePoleAtOne_rankThreeSimplePoleRankinL
    (fun _ hs ↦ rankThreeSimplePoleRankinL_eq_rankinEulerAway hs) with ⟨hL, hLdual⟩
  exact ⟨hL, hLdual, rankThreeNonSelfDualL_ne_dualL⟩
/-- Ground witness (`deg = 3`) for `twistSatake` temperedness. -/
theorem isTemperedSatake_twistSatake_rankThree (t : ℝ) :
    IsTemperedSatake (twistSatake rankThreeNonSelfDualSatake t) :=
  isTemperedSatake_rankThreeNonSelfDualSatake.twistSatake t
/-- Ground witness (`deg = 3`) for `twistSatake` Euler shift on `{s : ℂ | 1 < s.re}`. -/
theorem standardEulerAway_twistSatake_rankThree (t : ℝ) {s : ℂ} (hs : 1 < s.re) :
    standardEulerAway rankThreeRamifiedSet (twistSatake rankThreeNonSelfDualSatake t) s =
      rankThreeNonSelfDualL (s + Complex.I * (t : ℂ)) := by
  rw [standardEulerAway_twistSatake,
    ← rankThreeNonSelfDualL_eq_standardEulerAway (by simpa using hs)]
/-- Ground witness (`deg = 3`) for `ramifiedLocalFactor` at $p \in S_3 = \{3, 5\}$. -/
theorem ramifiedLocalFactor_rankThree_ne_zero {p : ℕ} (hp : p ∈ rankThreeRamifiedSet)
    {s : ℂ} (hs : 1 ≤ s.re) :
    ramifiedLocalFactor (fun q ↦ ![quarticCharModFive q, quarticCharModFive⁻¹ q * (q : ℂ)⁻¹,
      primCharModThree q * ((q : ℂ) ^ 2)⁻¹]) p s ≠ 0 := by
  have hprime : p.Prime := (Finset.mem_insert.mp hp).elim (fun h ↦ h ▸ Nat.prime_three)
    (fun h ↦ Finset.mem_singleton.mp h ▸ Nat.prime_five)
  refine ramifiedLocalFactor_ne_zero_of_lt_prime hprime
    (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i ↦ Fin.elim0 i))) hs
  · simpa using norm_char_mul_pow_inv_lt quarticCharModFive (k := 0) hprime
  · simpa using norm_char_mul_pow_inv_lt quarticCharModFive⁻¹ (k := 1) hprime
  · simpa using norm_char_mul_pow_inv_lt primCharModThree (k := 2) hprime
/-- Ground witness (`deg = 3`) for `restoredStandardL` across $S_3 = \{3, 5\}$. -/
theorem restoredStandardL_rankThree_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    restoredStandardL rankThreeRamifiedSet
      (fun q ↦ ![quarticCharModFive q, quarticCharModFive⁻¹ q * (q : ℂ)⁻¹,
        primCharModThree q * ((q : ℂ) ^ 2)⁻¹]) rankThreeNonSelfDualL s ≠ 0 :=
  mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ hp ↦
    ramifiedLocalFactor_rankThree_ne_zero (Finset.mem_filter.mp hp).1 hs)
    (rankThreeNonSelfDual_nonvanishing_via_jacquet_shalika.1 s hs)
/-- Ground witness (`deg = 3`) for `completedStandardL` with `rankThreeTemperedParams`. -/
theorem completedStandardL_rankThree_ne_zero {s : ℂ} (hs : 1 ≤ s.re) :
    completedStandardL rankThreeTemperedParams rankThreeParity rankThreeNonSelfDualL s ≠ 0 :=
  completedStandardL_ne_zero_of_one_le_re isTemperedArchParam_rankThreeTemperedParams
    rankThreeParity rankThreeNonSelfDual_nonvanishing_via_jacquet_shalika.1 hs
/-- Contragredient rank-$3$ completed nonvanishing on $\mathrm{Re}(s) \ge 1$. -/
theorem completedStandardL_rankThreeDual_ne_zero {s : ℂ} (hs : 1 ≤ s.re) :
    completedStandardL (-rankThreeTemperedParams) rankThreeParity
      rankThreeNonSelfDualDualL s ≠ 0 :=
  completedStandardL_ne_zero_of_one_le_re
    (isTemperedArchParam_neg isTemperedArchParam_rankThreeTemperedParams)
    rankThreeParity rankThreeNonSelfDual_nonvanishing_via_jacquet_shalika.2.1 hs
/-- Critical-strip localization for completed extensions of `rankThreeNonSelfDualL` paired with
`archLocalL 3 rankThreeTemperedParams rankThreeParity`. -/
theorem completedStandardL_rankThree_critical_strip {Λ Λdual : ℂ → ℂ} {ε : ℂ} (hε : ε ≠ 0)
    (hΛ : ∀ s : ℂ, 1 ≤ s.re → Λ s =
      completedStandardL rankThreeTemperedParams rankThreeParity rankThreeNonSelfDualL s)
    (hΛdual : ∀ s : ℂ, 1 ≤ s.re → Λdual s =
      completedStandardL (-rankThreeTemperedParams) rankThreeParity rankThreeNonSelfDualDualL s)
    (hfe : ∀ s : ℂ, Λ s = ε * Λdual (1 - s)) : ∀ ρ : ℂ, Λ ρ = 0 → 0 < ρ.re ∧ ρ.re < 1 :=
  (completed_zeros_in_open_critical_strip isTemperedArchParam_rankThreeTemperedParams
    rankThreeNonSelfDual_nonvanishing_via_jacquet_shalika.1
    rankThreeNonSelfDual_nonvanishing_via_jacquet_shalika.2.1 hΛ hΛdual
    (fun _ ↦ hε) hfe).2.2

/-! ### Unconditional completed rank-$2$ & non-self-dual rank-$3$ functional equations -/

private lemma odd_primCharModThree : primCharModThree.Odd := by
  change primCharModThree (-1) = -1
  rw [show (-1 : ZMod 3) = 2 from by decide, primCharModThree_apply_two]
private lemma odd_primCharModFour : primCharModFour.Odd := by
  change primCharModFour (-1) = -1
  rw [show (-1 : ZMod 4) = 3 from by decide, primCharModFour_apply_three]
private lemma odd_quarticCharModFive : quarticCharModFive.Odd := by
  change quarticCharModFive (-1) = -1
  rw [show (-1 : ZMod 5) = 2 * 2 from by decide, map_mul, quarticCharModFive_apply_two,
    ← sq, Complex.I_sq]
private lemma odd_quarticCharModFive_inv : (quarticCharModFive⁻¹).Odd := by
  change quarticCharModFive⁻¹ (-1) = -1
  rw [MulChar.inv_apply_eq_inv', show (-1 : ZMod 5) = 2 * 2 from by decide, map_mul,
    quarticCharModFive_apply_two, ← sq, Complex.I_sq]
  norm_num
private lemma diff_completedL {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (h : χ ≠ 1) :
    Differentiable ℂ χ.completedLFunction := DirichletCharacter.differentiable_completedLFunction h
private lemma L_ne_zero {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (h : χ ≠ 1) {s : ℂ}
    (hs : 1 ≤ s.re) : χ.LFunction s ≠ 0 :=
  DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl h) hs
private lemma completedLFunction_eq_gammaR_mul_of_odd {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hodd : χ.Odd) (hN : N ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    χ.completedLFunction s = Complex.Gammaℝ (s + 1) * χ.LFunction s := by
  have hre : 0 < (s + 1).re := by
    simp only [Complex.add_re, Complex.one_re]
    linarith
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inr hN),
    hodd.gammaFactor_def, mul_div_cancel₀ _ (Complex.Gammaℝ_ne_zero_of_re_pos hre)]
private lemma completedLFunction_func_eq_of_isPrimitive {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (s : ℂ) :
    χ.completedLFunction s = (N : ℂ) ^ ((1 / 2 : ℂ) - s) * χ.rootNumber *
      χ⁻¹.completedLFunction (1 - s) := by
  have h := hprim.completedLFunction_one_sub (1 - s)
  rw [show (1 : ℂ) - (1 - s) = s by ring, show (1 - s) - (1 / 2 : ℂ) = (1 / 2 : ℂ) - s by ring] at h
  exact h
private lemma conductorRootFactor_ne_zero {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) (hN : N ≠ 1) (s : ℂ) :
    (N : ℂ) ^ ((1 / 2 : ℂ) - s) * χ.rootNumber ≠ 0 := by
  refine mul_ne_zero ((Complex.cpow_eq_zero_iff _ _).not.mpr
    (not_and_or.mpr (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne N))))) fun hr0 ↦ ?_
  have hfe := hprim.completedLFunction_one_sub (-1 : ℂ)
  rw [hr0, mul_zero, zero_mul, show (1 : ℂ) - (-1 : ℂ) = 2 by ring] at hfe
  exact L_ne_zero hχ (by norm_num : (1 : ℝ) ≤ (2 : ℂ).re) (by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ 2 (Or.inr hN), hfe, zero_div])
/-- **Unconditional Completed Rank-$2$ Functional Equation & Critical-Strip Theorem**. -/
theorem unconditional_rankTwo_completed_critical_strip :
    let Λ₂ : ℂ → ℂ := fun s ↦ primCharModThree.completedLFunction s *
      primCharModFour.completedLFunction s
    let L₂ : ℂ → ℂ := fun s ↦ primCharModThree.LFunction s * primCharModFour.LFunction s
    Differentiable ℂ Λ₂ ∧
      (∀ s : ℂ, 0 < s.re → Λ₂ s = completedStandardL (0 : Fin 2 → ℂ) ![1, 1] L₂ s) ∧
      (∀ s : ℂ, Λ₂ s = (((3 : ℕ) : ℂ) ^ ((1 / 2 : ℂ) - s) * primCharModThree.rootNumber *
        (((4 : ℕ) : ℂ) ^ ((1 / 2 : ℂ) - s) * primCharModFour.rootNumber)) * Λ₂ (1 - s)) ∧
      (∀ ρ : ℂ, Λ₂ ρ = 0 → 0 < ρ.re ∧ ρ.re < 1) := by
  intro Λ₂ L₂
  have hid : ∀ s : ℂ, 0 < s.re → Λ₂ s = completedStandardL (0 : Fin 2 → ℂ) ![1, 1] L₂ s :=
    fun s hs ↦ by
      simp only [Λ₂, L₂, completedStandardL_def, archLocalL_def, Fin.prod_univ_two,
        completedLFunction_eq_gammaR_mul_of_odd odd_primCharModThree (by decide) hs,
        completedLFunction_eq_gammaR_mul_of_odd odd_primCharModFour (by decide) hs,
        Pi.zero_apply, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Nat.cast_one]
      ring
  have hfe : ∀ s : ℂ, Λ₂ s = (((3 : ℕ) : ℂ) ^ ((1 / 2 : ℂ) - s) * primCharModThree.rootNumber *
      (((4 : ℕ) : ℂ) ^ ((1 / 2 : ℂ) - s) * primCharModFour.rootNumber)) * Λ₂ (1 - s) := fun s ↦ by
    simp only [Λ₂, completedLFunction_func_eq_of_isPrimitive isPrimitive_primCharModThree s,
      completedLFunction_func_eq_of_isPrimitive isPrimitive_primCharModFour s,
      primCharModThree_inv, primCharModFour_inv]
    ring
  have hL_ne : ∀ s : ℂ, 1 ≤ s.re → L₂ s ≠ 0 := fun _ hs ↦
    mul_ne_zero (L_ne_zero primCharModThree_ne_one hs) (L_ne_zero primCharModFour_ne_one hs)
  have hW : ∀ s : ℂ, (((3 : ℕ) : ℂ) ^ ((1 / 2 : ℂ) - s) * primCharModThree.rootNumber *
      (((4 : ℕ) : ℂ) ^ ((1 / 2 : ℂ) - s) * primCharModFour.rootNumber)) ≠ 0 := fun s ↦
    mul_ne_zero (conductorRootFactor_ne_zero isPrimitive_primCharModThree primCharModThree_ne_one
      (by decide) s) (conductorRootFactor_ne_zero isPrimitive_primCharModFour
      primCharModFour_ne_one (by decide) s)
  refine ⟨(diff_completedL primCharModThree_ne_one).mul (diff_completedL primCharModFour_ne_one),
    hid, hfe, (completed_zeros_in_open_critical_strip (isTemperedArchParam_zero 2) hL_ne hL_ne
      (fun s hs ↦ hid s (lt_of_lt_of_le zero_lt_one hs)) (fun s hs ↦ ?_) hW hfe).2.2⟩
  rw [neg_zero]
  exact hid s (lt_of_lt_of_le zero_lt_one hs)
/-- Strict global non-self-duality of $\Lambda(s, \chi_3)\,\Lambda(s, \chi_4)\,\Lambda(s, \psi_5)$
against its contragredient. -/
theorem unconditional_rankThree_completed_ne_dual :
    (fun s : ℂ ↦ primCharModThree.completedLFunction s * primCharModFour.completedLFunction s *
        quarticCharModFive.completedLFunction s) ≠
      fun s : ℂ ↦ primCharModThree.completedLFunction s * primCharModFour.completedLFunction s *
        quarticCharModFive⁻¹.completedLFunction s := fun heq ↦ by
  have h5_abs : LSeries.abscissaOfAbsConv (fun n ↦ quarticCharModFive n) < ⊤ :=
    (DirichletCharacter.abscissaOfAbsConv_eq_one (by decide) quarticCharModFive).symm ▸
      EReal.coe_lt_top 1
  have h5i_abs : LSeries.abscissaOfAbsConv (fun n ↦ quarticCharModFive⁻¹ n) < ⊤ :=
    (DirichletCharacter.abscissaOfAbsConv_eq_one (by decide) quarticCharModFive⁻¹).symm ▸
      EReal.coe_lt_top 1
  have hev : (fun x : ℝ ↦ LSeries (fun n ↦ quarticCharModFive n) x) =ᶠ[atTop]
      fun x : ℝ ↦ LSeries (fun n ↦ quarticCharModFive⁻¹ n) x := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx_re : 1 < (x : ℂ).re := by simpa using hx
    have hx0 : 0 < (x : ℂ).re := lt_trans zero_lt_one hx_re
    have hre1 : 0 < ((x : ℂ) + 1).re := by
      simp only [Complex.add_re, Complex.one_re]
      linarith
    rw [← DirichletCharacter.LFunction_eq_LSeries quarticCharModFive hx_re,
      ← DirichletCharacter.LFunction_eq_LSeries quarticCharModFive⁻¹ hx_re]
    have hval := congr($heq x)
    simp only [completedLFunction_eq_gammaR_mul_of_odd odd_primCharModThree (by decide) hx0,
      completedLFunction_eq_gammaR_mul_of_odd odd_primCharModFour (by decide) hx0,
      completedLFunction_eq_gammaR_mul_of_odd odd_quarticCharModFive (by decide) hx0,
      completedLFunction_eq_gammaR_mul_of_odd odd_quarticCharModFive_inv (by decide) hx0] at hval
    have hpref : Complex.Gammaℝ ((x : ℂ) + 1) * primCharModThree.LFunction x *
        (Complex.Gammaℝ ((x : ℂ) + 1) * primCharModFour.LFunction x) *
        Complex.Gammaℝ ((x : ℂ) + 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hre1)
          (L_ne_zero primCharModThree_ne_one hx_re.le))
        (mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hre1)
          (L_ne_zero primCharModFour_ne_one hx_re.le))) (Complex.Gammaℝ_ne_zero_of_re_pos hre1)
    exact mul_left_cancel₀ hpref (by linear_combination hval)
  have h2 := LSeries.eq_of_LSeries_eventually_eq h5_abs h5i_abs hev (by decide : (2 : ℕ) ≠ 0)
  simp only [Nat.cast_ofNat, quarticCharModFive_apply_two, quarticCharModFive_inv_apply_two] at h2
  have him := congr_arg Complex.im h2
  norm_num at him
/-- **Unconditional Completed Non-Self-Dual Rank-$3$ Critical-Strip Theorem**. -/
theorem unconditional_rankThree_completed_critical_strip :
    let Λ₃ : ℂ → ℂ := fun s ↦ primCharModThree.completedLFunction s *
      primCharModFour.completedLFunction s * quarticCharModFive.completedLFunction s
    let Λ₃dual : ℂ → ℂ := fun s ↦ primCharModThree.completedLFunction s *
      primCharModFour.completedLFunction s * quarticCharModFive⁻¹.completedLFunction s
    let L₃ : ℂ → ℂ := fun s ↦ primCharModThree.LFunction s * primCharModFour.LFunction s *
      quarticCharModFive.LFunction s
    Differentiable ℂ Λ₃ ∧ Differentiable ℂ Λ₃dual ∧ Λ₃ ≠ Λ₃dual ∧
      (∀ s : ℂ, 0 < s.re → Λ₃ s = completedStandardL (0 : Fin 3 → ℂ) ![1, 1, 1] L₃ s) ∧
      (∀ s : ℂ, Λ₃ s = (((3 : ℕ) : ℂ) ^ ((1 / 2 : ℂ) - s) * primCharModThree.rootNumber *
        (((4 : ℕ) : ℂ) ^ ((1 / 2 : ℂ) - s) * primCharModFour.rootNumber) *
        (((5 : ℕ) : ℂ) ^ ((1 / 2 : ℂ) - s) * quarticCharModFive.rootNumber)) * Λ₃dual (1 - s)) ∧
      (∀ ρ : ℂ, Λ₃ ρ = 0 → 0 < ρ.re ∧ ρ.re < 1) := by
  intro Λ₃ Λ₃dual L₃
  let L₃dual : ℂ → ℂ := fun s ↦ primCharModThree.LFunction s * primCharModFour.LFunction s *
    quarticCharModFive⁻¹.LFunction s
  have hd2 : (![1, 1, 1] : Fin 3 → ℕ) 2 = 1 := rfl
  have hid : ∀ s : ℂ, 0 < s.re → Λ₃ s = completedStandardL (0 : Fin 3 → ℂ) ![1, 1, 1] L₃ s :=
    fun s hs ↦ by
      simp only [Λ₃, L₃, completedStandardL_def, archLocalL_def, Fin.prod_univ_three,
        completedLFunction_eq_gammaR_mul_of_odd odd_primCharModThree (by decide) hs,
        completedLFunction_eq_gammaR_mul_of_odd odd_primCharModFour (by decide) hs,
        completedLFunction_eq_gammaR_mul_of_odd odd_quarticCharModFive (by decide) hs,
        Pi.zero_apply, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one, hd2, Nat.cast_one]
      ring
  have hid_dual : ∀ s : ℂ, 0 < s.re →
      Λ₃dual s = completedStandardL (-(0 : Fin 3 → ℂ)) ![1, 1, 1] L₃dual s := fun s hs ↦ by
    rw [neg_zero]
    simp only [Λ₃dual, L₃dual, completedStandardL_def, archLocalL_def, Fin.prod_univ_three,
      completedLFunction_eq_gammaR_mul_of_odd odd_primCharModThree (by decide) hs,
      completedLFunction_eq_gammaR_mul_of_odd odd_primCharModFour (by decide) hs,
      completedLFunction_eq_gammaR_mul_of_odd odd_quarticCharModFive_inv (by decide) hs,
      Pi.zero_apply, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one, hd2, Nat.cast_one]
    ring
  have hfe : ∀ s : ℂ, Λ₃ s = (((3 : ℕ) : ℂ) ^ ((1 / 2 : ℂ) - s) * primCharModThree.rootNumber *
      (((4 : ℕ) : ℂ) ^ ((1 / 2 : ℂ) - s) * primCharModFour.rootNumber) *
      (((5 : ℕ) : ℂ) ^ ((1 / 2 : ℂ) - s) * quarticCharModFive.rootNumber)) *
      Λ₃dual (1 - s) := fun s ↦ by
    simp only [Λ₃, Λ₃dual, completedLFunction_func_eq_of_isPrimitive isPrimitive_primCharModThree s,
      completedLFunction_func_eq_of_isPrimitive isPrimitive_primCharModFour s,
      completedLFunction_func_eq_of_isPrimitive isPrimitive_quarticCharModFive s,
      primCharModThree_inv, primCharModFour_inv]
    ring
  have hL_ne : ∀ s : ℂ, 1 ≤ s.re → L₃ s ≠ 0 := fun _ hs ↦ mul_ne_zero
    (mul_ne_zero (L_ne_zero primCharModThree_ne_one hs) (L_ne_zero primCharModFour_ne_one hs))
    (L_ne_zero quarticCharModFive_ne_one hs)
  have hLdual_ne : ∀ s : ℂ, 1 ≤ s.re → L₃dual s ≠ 0 := fun _ hs ↦ mul_ne_zero
    (mul_ne_zero (L_ne_zero primCharModThree_ne_one hs) (L_ne_zero primCharModFour_ne_one hs))
    (L_ne_zero (inv_ne_one.mpr quarticCharModFive_ne_one) hs)
  have hW : ∀ s : ℂ, (((3 : ℕ) : ℂ) ^ ((1 / 2 : ℂ) - s) * primCharModThree.rootNumber *
      (((4 : ℕ) : ℂ) ^ ((1 / 2 : ℂ) - s) * primCharModFour.rootNumber) *
      (((5 : ℕ) : ℂ) ^ ((1 / 2 : ℂ) - s) * quarticCharModFive.rootNumber)) ≠ 0 := fun s ↦
    mul_ne_zero (mul_ne_zero
      (conductorRootFactor_ne_zero isPrimitive_primCharModThree primCharModThree_ne_one
        (by decide) s) (conductorRootFactor_ne_zero isPrimitive_primCharModFour
        primCharModFour_ne_one (by decide) s))
      (conductorRootFactor_ne_zero isPrimitive_quarticCharModFive quarticCharModFive_ne_one
        (by decide) s)
  exact ⟨((diff_completedL primCharModThree_ne_one).mul
      (diff_completedL primCharModFour_ne_one)).mul (diff_completedL quarticCharModFive_ne_one),
    ((diff_completedL primCharModThree_ne_one).mul (diff_completedL primCharModFour_ne_one)).mul
      (diff_completedL (inv_ne_one.mpr quarticCharModFive_ne_one)),
    unconditional_rankThree_completed_ne_dual, hid, hfe,
    (completed_zeros_in_open_critical_strip (isTemperedArchParam_zero 3) hL_ne hLdual_ne
      (fun s hs ↦ hid s (lt_of_lt_of_le zero_lt_one hs))
      (fun s hs ↦ hid_dual s (lt_of_lt_of_le zero_lt_one hs)) hW hfe).2.2⟩

/-! ### Sharpness counterexamples across all hypotheses -/

/-- Sharpness for `twistSatake`: some real twist $t$ negates `rankTwoSimplePoleSatake 5 0` while
leaving `rankinEulerAway` unchanged. -/
theorem twistSatake_rankTwo_shift_ne :
    ∃ t : ℝ, twistSatake rankTwoSimplePoleSatake t 5 0 = -rankTwoSimplePoleSatake 5 0 ∧
      twistSatake rankTwoSimplePoleSatake t 5 0 ≠ rankTwoSimplePoleSatake 5 0 := by
  refine ⟨Real.pi / Real.log 5, ?_⟩
  have hlog_pos : 0 < Real.log (5 : ℝ) := Real.log_pos (by norm_num)
  have hcpow : ((5 : ℕ) : ℂ) ^ (-(Complex.I * ((Real.pi / Real.log 5 : ℝ) : ℂ))) = -1 := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((5 : ℕ) : ℂ) ≠ 0)]
    have hlog5 : Complex.log ((5 : ℕ) : ℂ) = (Real.log (5 : ℝ) : ℂ) := by
      rw [Nat.cast_ofNat, ← Complex.ofReal_ofNat, Complex.ofReal_log (by norm_num)]
    rw [hlog5, Complex.ofReal_div]
    have hl0 : (Real.log (5 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog_pos.ne'
    have hexp : (Real.log (5 : ℝ) : ℂ) *
        -(Complex.I * ((Real.pi : ℂ) / (Real.log (5 : ℝ) : ℂ))) = -(Real.pi * Complex.I) := by
      field_simp [hl0]
    rw [hexp, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have heq : twistSatake rankTwoSimplePoleSatake (Real.pi / Real.log 5) 5 0 =
      -rankTwoSimplePoleSatake 5 0 := by rw [twistSatake_def, hcpow, mul_neg_one]
  exact ⟨heq, heq ▸ fun hneg ↦ rankTwoSimplePoleSatake_zero_ne_zero Nat.prime_five (by decide)
    (CharZero.eq_neg_self_iff.mp hneg.symm)⟩
/-- Sharpness for `ramifiedLocalFactor`: critical norm $\|\beta_{2,0}\| = 2$ vanishes at $s = 1$. -/
theorem ramifiedLocalFactor_critical_eq_zero :
    ramifiedLocalFactor (fun p : ℕ ↦ ![(p : ℂ), 1]) 2 1 = 0 := by
  rw [ramifiedLocalFactor_def, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.cast_ofNat,
    Complex.cpow_neg_one]
  norm_num
/-- Sharpness for `restoredStandardL`: critical boundary parameters create a zero at `s = 1`. -/
theorem restoredStandardL_critical_apply_one_eq_zero :
    restoredStandardL rankTwoRamifiedSet (fun p : ℕ ↦ ![(p : ℂ), 1]) rankTwoSimplePoleL 1 = 0 := by
  rw [restoredStandardL_def, Finset.prod_eq_zero
    (Finset.mem_filter.mpr ⟨by decide, Nat.prime_two⟩) ramifiedLocalFactor_critical_eq_zero,
    zero_mul]
/-- Sharpness for `completedStandardL`: untempered $\mu = (-1, 0)$ creates a zero at $s = 1$. -/
theorem completedStandardL_untempered_apply_one_eq_zero :
    ¬ IsTemperedArchParam (![(-1 : ℂ), 0] : Fin 2 → ℂ) ∧
      completedStandardL (![(-1 : ℂ), 0] : Fin 2 → ℂ) ![0, 0] rankTwoSimplePoleL 1 = 0 := by
  refine ⟨fun htemp ↦ ?_, ?_⟩
  · rw [isTemperedArchParam_def] at htemp
    have h0 := htemp 0
    norm_num at h0
  · rw [completedStandardL_def, archLocalL_def, Fin.prod_univ_two]
    simp [Complex.Gammaℝ_def, Complex.Gamma_zero]
/-- **Sharpness Counterexample (a) — Higher-Pole Failure (`HasAtMostSimplePoleAtOne` dropped)**. -/
theorem doubleZeroZetaProduct_sharpness :
    Differentiable ℂ doubleZeroZetaProduct ∧
      (∀ s : ℂ, 1 < s.re → doubleZeroZetaProduct s ≠ 0) ∧ doubleZeroZetaProduct 1 = 0 ∧
      ¬ HasAtMostSimplePoleAtOne 0 (fun s : ℂ ↦ riemannZeta s ^ 2) ∧
      ¬ ∃ H : ℂ → ℂ, DifferentiableOn ℂ H {s : ℂ | 0 < s.re} ∧
          ∀ s : ℂ, 1 < s.re → H s = riemannZeta s * (riemannZeta s ^ 2) * (s - 1) * (s - 1) := by
  refine ⟨differentiable_doubleZeroZetaProduct, fun s hs ↦ ?_, doubleZeroZetaProduct_apply_one,
    not_hasAtMostSimplePoleAtOne_riemannZeta_sq zero_lt_one,
    (double_pole_not_cancelled_by_two_simple_zeros zero_lt_one).2⟩
  have hne1 : s ≠ 1 := fun heq ↦ by simp [heq] at hs
  rw [doubleZeroZetaProduct_eq_sq_mul_riemannZeta hne1]
  exact mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hne1)) (riemannZeta_ne_zero_of_one_lt_re hs)
/-- Constant cyclotomic assignment `fun _ ↦ nontrivialRootsTuple n` satisfies `IsTemperedSatake`. -/
theorem isTemperedSatake_const_nontrivialRootsTuple (n : ℕ) :
    IsTemperedSatake (fun _ : ℕ ↦ nontrivialRootsTuple n) :=
  fun _ _ j ↦ (norm_nontrivialRootsTuple n j).le
/-- Vanishing of `jsIsobaricLogCoeff S (fun _ ↦ nontrivialRootsTuple n) 0 (p ^ m)` on `1..n`. -/
theorem jsIsobaricLogCoeff_nontrivialRootsTuple_eq_zero_of_le {n : ℕ} (S : Finset ℕ)
    {p m : ℕ} (hp : p.Prime) (hm : m ∈ Finset.Icc 1 n) :
    jsIsobaricLogCoeff S (fun _ : ℕ ↦ nontrivialRootsTuple n) 0 (p ^ m) = 0 := by
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  by_cases hpS : p ∈ S
  · exact jsIsobaricLogCoeff_prime_pow_of_mem S (fun _ ↦ nontrivialRootsTuple n) 0 hp hpS hm1
  · rw [jsIsobaricLogCoeff_prime_pow S (fun _ ↦ nontrivialRootsTuple n) 0 hp hpS hm1]
    have hshift : (1 : ℂ) + ∑ j : Fin n,
        (nontrivialRootsTuple n j * (p : ℂ) ^ (-(Complex.I * ((0 : ℝ) : ℂ)))) ^ m =
        shiftedPowerSum (nontrivialRootsTuple n) m := by simp [shiftedPowerSum_def]
    rw [hshift, shiftedPowerSum_nontrivialRootsTuple_eq_zero n hm, norm_zero, sq, zero_mul,
      zero_div]
/-- **Sharpness Counterexample (b) — Shortened Turán Prime-Power Window `1..n` Fails**. -/
theorem shortened_turan_window_sharpness (n : ℕ) (S : Finset ℕ) (σ : ℝ) :
    (¬ ∀ β : Fin n → ℂ, ∃ m ∈ Finset.Icc 1 n, (1 / (n + 1 : ℝ)) ≤ ‖1 + ∑ j : Fin n, (β j) ^ m‖) ∧
      Summable (fun p : Nat.Primes ↦ if p.1 ∈ S then (0 : ℝ) else ∑ m ∈ Finset.Icc 1 n,
        jsIsobaricLogCoeff S (fun _ ↦ nontrivialRootsTuple n) 0 (p.1 ^ m) *
          ((p.1 : ℝ) ^ (-(m : ℝ) * σ))) ∧
      ¬ Summable (fun p : Nat.Primes ↦
          turanPrimeWindow S (fun _ ↦ nontrivialRootsTuple n) 0 p.1) := by
  refine ⟨not_forall_exists_pos_norm_shiftedPowerSum_Icc_n n (by positivity), ?_,
    not_summable_turan_prime_window S (fun _ ↦ nontrivialRootsTuple n) 0⟩
  have hzero : (fun p : Nat.Primes ↦ if p.1 ∈ S then (0 : ℝ) else ∑ m ∈ Finset.Icc 1 n,
      jsIsobaricLogCoeff S (fun _ ↦ nontrivialRootsTuple n) 0 (p.1 ^ m) *
        ((p.1 : ℝ) ^ (-(m : ℝ) * σ))) = 0 := funext fun p ↦ by
    by_cases hpS : p.1 ∈ S
    · simp [hpS]
    · rw [ite_eq_right hpS]
      exact Finset.sum_eq_zero fun m hm ↦ by
        rw [jsIsobaricLogCoeff_nontrivialRootsTuple_eq_zero_of_le S p.prop hm, zero_mul]
  exact hzero ▸ summable_zero
/-- **Sharpness Counterexample (c) — Shahidi `(3, 4, 1)` Exponent Pincer**. -/
theorem shahidi_exponent_pincer_sharpness :
    2 + 4 * Real.cos Real.pi + Real.cos (2 * Real.pi) < 0 ∧
      ∃ (Z L L₂ : ℂ → ℂ), HasAtMostSimplePoleAtOne 0 Z ∧ Differentiable ℂ L ∧ Continuous L₂ ∧
        (∀ σ : ℝ, 1 < σ → 1 ≤ ‖Z σ‖ ^ 4 * ‖L σ‖ ^ 4 * ‖L₂ σ‖) ∧ L 1 = 0 := by
  refine ⟨?_, ?_⟩
  · rw [Real.cos_pi, show (2 : ℝ) * Real.pi = Real.pi + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi]
    norm_num
  · rcases equal_exponent_four_four_one_allows_zero with ⟨hZ, hL, hL₂, hineq, hzero⟩
    exact ⟨fun s ↦ (s - 1)⁻¹, fun s ↦ s - 1, fun _ ↦ 1, hZ, hL, hL₂, hineq, hzero⟩

end Automorphic.EdgeLineNonvanishing
