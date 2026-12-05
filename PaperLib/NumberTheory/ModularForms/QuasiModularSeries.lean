module

public import PaperLib.Combinatorics.Enumerative.FelPolynomial.RamanujanSeries
public import PaperLib.Combinatorics.SymmetricFunction.GeneratorDerivation
public import PaperLib.NumberTheory.ModularForms.EisensteinBasis
public import PaperLib.NumberTheory.ModularForms.QuasiModular
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.RingTheory.Derivation.Lie
public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion

/-!
# Rational Quasimodular $q$-Series and Their Differential $\mathfrak{sl}_2$-Structure

This module develops the formal $q$-series algebra of level-one rational quasimodular forms
$\mathcal{M} = \mathbb{Q}[G_2, G_4, G_6] = \mathbb{Q}[E_2, E_4, E_6] \subseteq \mathbb{Q}\llbracket
X \rrbracket$, its weight grading and filtration, its integral lattice $\mathcal{M}_{\mathbb{Z}} =
\mathcal{M} \cap \mathbb{Z}\llbracket X \rrbracket$, and its differential $\mathfrak{sl}_2$-triple
$(\mathrm{D}, \mathrm{W}, \delta)$.

## Main declarations

- `QuasimodularSeries.bernoulliEisensteinConst`, `QuasimodularSeries.reNormEisensteinQ`,
  `QuasimodularSeries.reNormEisensteinQ_eq_bernoulliEisensteinConst_mul`,
  `QuasimodularSeries.eisensteinSeriesQ_eq_inv_bernoulliEisensteinConst_mul`,
  `QuasimodularSeries.cast_bernoulliEisensteinConst_eq_riemannZeta_div`:
  constants $\beta_{2r} = -B_{2r} / (2(2r)!)$ and renormalized Eisenstein $q$-series $G_{2r}(q)$.
- `QuasimodularSeries.qExpansion_E2_eq_map_eisensteinSeriesQ`,
  `QuasimodularSeries.qExpansion_E_two_mul_eq_map_eisensteinSeriesQ`,
  `QuasimodularSeries.algebraicIndependent_eisensteinSeriesQ`,
  `QuasimodularSeries.algebraicIndependent_reNormEisensteinQ`:
  analytic $q$-expansion bridges and algebraic independence over $\mathbb{Q}$ in
  $\mathbb{Q}\llbracket X \rrbracket$.
- `QuasimodularSeries.quasimodularQAlg`, `QuasimodularSeries.mvPolyEquivQuasimodularG`,
  `QuasimodularSeries.mvPolyEquivQuasimodularE`, `QuasimodularSeries.quasimodularWeightSubmodule`,
  `QuasimodularSeries.quasimodularWeightComponent`,
  `QuasimodularSeries.quasimodularWeightFiltration`,
  `QuasimodularSeries.isInternal_quasimodularWeightSubmodule`,
  `QuasimodularSeries.reNormEisensteinSeries`,
  `QuasimodularSeries.reNormEisensteinSeries_mem_weightSubmodule`,
  `QuasimodularSeries.integralQuasimodularSubring`:
  graded rational quasimodular algebra, $G_{2r} \in \mathcal{M}_{2r}$, and integral lattice.
- `QuasimodularSeries.qDerivPowerSeries`, `QuasimodularSeries.qDerivDerivation`,
  `QuasimodularSeries.weightDerivation`, `QuasimodularSeries.deltaDerivation`,
  `QuasimodularSeries.IsDerivationSl2Triple`,
  `QuasimodularSeries.isDerivationSl2Triple_iff_isSl2Triple`,
  `QuasimodularSeries.isDerivationSl2Triple_quasimodular`:
  formal Ramanujan differential equations and the $\mathfrak{sl}_2$-triple $(\mathrm{D}, \mathrm{W},
  \delta)$ on $\mathcal{M}$.
-/

public noncomputable section

namespace QuasimodularSeries

open UpperHalfPlane hiding I
open Real Complex EisensteinSeries ModularForm Finset
open scoped DirectSum Manifold MatrixGroups ModularForm PowerSeries Topology

/-! ### 1. Bernoulli–Eisenstein constants and renormalized Eisenstein $q$-series -/

private lemma bernoulli_two : bernoulli 2 = 1 / 6 := by decide +kernel

private lemma bernoulli_four : bernoulli 4 = -1 / 30 := by decide +kernel

private lemma bernoulli_six : bernoulli 6 = 1 / 42 := by decide +kernel

private lemma bernoulli_eight : bernoulli 8 = -1 / 30 := by decide +kernel

private lemma bernoulli_two_mul_ne_zero {r : ℕ} (hr : r ≠ 0) : bernoulli (2 * r) ≠ 0 := by
  intro h0
  have hz := riemannZeta_two_mul_nat hr
  rw [h0, Rat.cast_zero, mul_zero, zero_div] at hz
  have hre : (1 : ℝ) < (2 * (r : ℂ)).re := by
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.natCast_re, Complex.im_ofNat,
      Complex.natCast_im, mul_zero, sub_zero]
    have : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
    linarith
  exact riemannZeta_ne_zero_of_one_lt_re hre hz

/-- The rational Bernoulli–Eisenstein constant $\beta_{2r} := -\frac{B_{2r}}{2(2r)!}$ for $r \ge 1$,
with $\beta_0 := 1$. -/
def bernoulliEisensteinConst (r : ℕ) : ℚ :=
  if r = 0 then 1 else -bernoulli (2 * r) / (2 * ((2 * r).factorial : ℚ))

/-- Unfolding identity for `QuasimodularSeries.bernoulliEisensteinConst`. -/
theorem bernoulliEisensteinConst_def (r : ℕ) :
    bernoulliEisensteinConst r =
      if r = 0 then 1 else -bernoulli (2 * r) / (2 * ((2 * r).factorial : ℚ)) := by
  rw [bernoulliEisensteinConst]

@[simp, grind =]
theorem bernoulliEisensteinConst_zero : bernoulliEisensteinConst 0 = 1 := by
  rw [bernoulliEisensteinConst_def, ite_eq_left rfl]

/-- Formula for `bernoulliEisensteinConst r` when `0 < r`. -/
theorem bernoulliEisensteinConst_of_pos {r : ℕ} (hr : 0 < r) :
    bernoulliEisensteinConst r = -bernoulli (2 * r) / (2 * ((2 * r).factorial : ℚ)) := by
  rw [bernoulliEisensteinConst_def, ite_eq_right hr.ne']

@[simp, grind =]
theorem bernoulliEisensteinConst_one : bernoulliEisensteinConst 1 = -1 / 24 := by
  rw [bernoulliEisensteinConst_of_pos Nat.zero_lt_one, bernoulli_two]
  norm_num [Nat.factorial]

@[simp, grind =]
theorem bernoulliEisensteinConst_two : bernoulliEisensteinConst 2 = 1 / 1440 := by
  rw [bernoulliEisensteinConst_of_pos (by decide), bernoulli_four]
  norm_num [Nat.factorial]

@[simp, grind =]
theorem bernoulliEisensteinConst_three : bernoulliEisensteinConst 3 = -1 / 60480 := by
  rw [bernoulliEisensteinConst_of_pos (by decide), bernoulli_six]
  norm_num [Nat.factorial]

@[simp, grind =]
theorem bernoulliEisensteinConst_four : bernoulliEisensteinConst 4 = 1 / 2419200 := by
  rw [bernoulliEisensteinConst_of_pos (by decide), bernoulli_eight]
  norm_num [Nat.factorial]

/-- For every $r \in \mathbb{N}$, $\beta_{2r} \ne 0$. -/
theorem bernoulliEisensteinConst_ne_zero (r : ℕ) : bernoulliEisensteinConst r ≠ 0 := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rw [bernoulliEisensteinConst_of_pos (Nat.pos_of_ne_zero hr)]
    exact div_ne_zero (neg_ne_zero.mpr (bernoulli_two_mul_ne_zero hr))
      (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))

/-- Complex Euler-zeta identity $\beta_{2r} = \zeta(2r) / (2\pi i)^{2r}$ for $r \ge 1$. -/
theorem cast_bernoulliEisensteinConst_eq_riemannZeta_div {r : ℕ} (hr : 0 < r) :
    (bernoulliEisensteinConst r : ℂ) = riemannZeta (2 * r) / (2 * (π : ℂ) * I) ^ (2 * r) := by
  have h2pow : (2 : ℂ) ^ (2 * r) = 2 * (2 : ℂ) ^ (2 * r - 1) := by
    conv_lhs => rw [show 2 * r = (2 * r - 1) + 1 by omega, pow_succ']
  have hI : (I : ℂ) ^ (2 * r) = (-1 : ℂ) ^ r := by rw [pow_mul, I_sq]
  have h2ne : (2 : ℂ) ^ (2 * r - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hpine : ((π : ℂ)) ^ (2 * r) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have h1ne : (-1 : ℂ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
  have hfacne : ((2 * r).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [riemannZeta_two_mul_nat hr.ne', bernoulliEisensteinConst_of_pos hr]
  push_cast
  rw [mul_pow, mul_pow, hI, h2pow, pow_succ (-1 : ℂ) r]
  field_simp [h2ne, hpine, h1ne, hfacne]

/-- The renormalized weight-$2r$ Eisenstein formal $q$-series
$G_{2r}(q) = \beta_{2r} + \frac{1}{(2r - 1)!} \sum_{n \ge 1} \sigma_{2r - 1}(n) X^n \in \mathbb{Q}
\llbracket X \rrbracket$ for $r \ge 1$, with $G_0(q) = 1$. -/
def reNormEisensteinQ (r : ℕ) : ℚ⟦X⟧ :=
  if r = 0 then 1
  else PowerSeries.C (bernoulliEisensteinConst r) +
    PowerSeries.C (1 / ((2 * r - 1).factorial : ℚ)) *
      (TauCeti.divisorSumSeries (2 * r - 1) : ℚ⟦X⟧)

/-- Unfolding identity for `QuasimodularSeries.reNormEisensteinQ`. -/
theorem reNormEisensteinQ_def (r : ℕ) :
    reNormEisensteinQ r =
      if r = 0 then 1
      else PowerSeries.C (bernoulliEisensteinConst r) +
        PowerSeries.C (1 / ((2 * r - 1).factorial : ℚ)) *
          (TauCeti.divisorSumSeries (2 * r - 1) : ℚ⟦X⟧) := by
  rw [reNormEisensteinQ]

@[simp, grind =]
theorem reNormEisensteinQ_zero : reNormEisensteinQ 0 = 1 := by
  rw [reNormEisensteinQ_def, ite_eq_left rfl]

/-- Formula for `reNormEisensteinQ r` when `0 < r`. -/
theorem reNormEisensteinQ_of_pos {r : ℕ} (hr : 0 < r) :
    reNormEisensteinQ r =
      PowerSeries.C (bernoulliEisensteinConst r) +
        PowerSeries.C (1 / ((2 * r - 1).factorial : ℚ)) *
          (TauCeti.divisorSumSeries (2 * r - 1) : ℚ⟦X⟧) := by
  rw [reNormEisensteinQ_def, ite_eq_right hr.ne']

@[simp, grind =]
theorem constantCoeff_reNormEisensteinQ (r : ℕ) :
    PowerSeries.constantCoeff (reNormEisensteinQ r) = bernoulliEisensteinConst r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rw [reNormEisensteinQ_of_pos (Nat.pos_of_ne_zero hr), map_add, PowerSeries.constantCoeff_C,
      map_mul, TauCeti.constantCoeff_divisorSumSeries, mul_zero, add_zero]

/-- Positive-degree Fourier coefficients $[X^N] G_{2r}(q) = \sigma_{2r - 1}(N) / (2r - 1)!$. -/
theorem coeff_reNormEisensteinQ_of_pos {r N : ℕ} (hr : 0 < r) (hN : 0 < N) :
    PowerSeries.coeff N (reNormEisensteinQ r) =
      (ArithmeticFunction.sigma (2 * r - 1) N : ℚ) / ((2 * r - 1).factorial : ℚ) := by
  rw [reNormEisensteinQ_of_pos hr, map_add, PowerSeries.coeff_C, ite_eq_right hN.ne', zero_add,
    PowerSeries.coeff_C_mul, TauCeti.coeff_divisorSumSeries, one_div_mul_eq_div]

/-- Normalization relation $G_{2r}(q) = \beta_{2r} E_{2r}(q)$ in $\mathbb{Q}\llbracket X \rrbracket$
for all $r \in \mathbb{N}$. -/
theorem reNormEisensteinQ_eq_bernoulliEisensteinConst_mul (r : ℕ) :
    reNormEisensteinQ r =
      PowerSeries.C (bernoulliEisensteinConst r) * PaperLib.PowerSeries.eisensteinSeriesQ ℚ r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have hpos : 0 < r := Nat.pos_of_ne_zero hr
    have hB : bernoulli (2 * r) ≠ 0 := bernoulli_two_mul_ne_zero hr
    have hfac : ((2 * r).factorial : ℚ) = (2 * r : ℚ) * ((2 * r - 1).factorial : ℚ) := by
      conv_lhs => rw [show 2 * r = (2 * r - 1) + 1 by omega, Nat.factorial_succ]
      push_cast
      rw [show ((2 * r - 1 : ℕ) : ℚ) + 1 = 2 * (r : ℚ) by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * r)]; push_cast; ring]
    rw [reNormEisensteinQ_of_pos hpos, PaperLib.PowerSeries.eisensteinSeriesQ_of_pos ℚ hpos,
      bernoulliEisensteinConst_of_pos hpos, mul_sub, mul_one, ← mul_assoc, ← map_mul]
    have hscal :
        (-bernoulli (2 * r) / (2 * ((2 * r).factorial : ℚ))) *
            (4 * (r : ℚ) / bernoulli (2 * r)) =
          -(1 / ((2 * r - 1).factorial : ℚ)) := by
      have hf1 : ((2 * r - 1).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hrq : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr
      rw [hfac]
      field_simp [hB, hf1, hrq]
      ring
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    rw [hscal, map_neg, neg_mul, sub_neg_eq_add]

/-- Inverse normalization relation $E_{2r}(q) = \beta_{2r}^{-1} G_{2r}(q)$ for all $r \in
\mathbb{N}$. -/
theorem eisensteinSeriesQ_eq_inv_bernoulliEisensteinConst_mul (r : ℕ) :
    PaperLib.PowerSeries.eisensteinSeriesQ ℚ r =
      PowerSeries.C (bernoulliEisensteinConst r)⁻¹ * reNormEisensteinQ r := by
  rw [reNormEisensteinQ_eq_bernoulliEisensteinConst_mul, ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ (bernoulliEisensteinConst_ne_zero r), map_one, one_mul]

/-! ### 2. Analytic $q$-expansion bridges and algebraic independence over $\mathbb{Q}$ -/

private lemma periodic_E2_comp_ofComplex : Function.Periodic (E2 ∘ ofComplex) 1 := by
  refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
  have hq : cexp (2 * π * I * (((1 : ℝ) +ᵥ τ : ℍ) : ℂ)) = cexp (2 * π * I * (τ : ℂ)) := by
    rw [UpperHalfPlane.coe_vadd, ofReal_one, mul_add, mul_one, Complex.exp_add,
      Complex.exp_two_pi_mul_I, one_mul]
  have h1 := EisensteinSeries.hasSum_qExpansion_E2 ((1 : ℝ) +ᵥ τ)
  simp only [hq] at h1
  exact h1.unique (EisensteinSeries.hasSum_qExpansion_E2 τ)

private lemma analyticAt_cuspFunction_E2 : AnalyticAt ℂ (cuspFunction 1 E2) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero one_pos periodic_E2_comp_ofComplex
    E2_mdifferentiable EisensteinSeries.isBoundedAtImInfty_E2

/-- Analytic $q$-expansion bridge for $E_2$: `qExpansion 1 E2` is the image of
`PaperLib.PowerSeries.eisensteinSeriesQ ℚ 1` under $\mathbb{Q} \hookrightarrow \mathbb{C}$. -/
theorem qExpansion_E2_eq_map_eisensteinSeriesQ :
    qExpansion 1 E2 =
      PowerSeries.map (algebraMap ℚ ℂ) (PaperLib.PowerSeries.eisensteinSeriesQ ℚ 1) := by
  ext m
  have huniq := TauCeti.UpperHalfPlane.qExpansion_coeff_unique one_pos
    analyticAt_cuspFunction_E2
    (c := fun n : ℕ ↦ (if n = 0 then 1 else -24 * (ArithmeticFunction.sigma 1 n : ℂ)))
    (fun τ ↦ by
      simpa only [Function.Periodic.qParam, ofReal_one, div_one] using
        EisensteinSeries.hasSum_qExpansion_E2 τ) m
  rw [← huniq, PowerSeries.coeff_map]
  rcases eq_or_ne m 0 with rfl | hm
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · rw [ite_eq_right hm, PaperLib.PowerSeries.coeff_eisensteinSeriesQ_of_pos ℚ Nat.zero_lt_one
      (Nat.pos_of_ne_zero hm), bernoulli_two]
    simp only [Algebra.algebraMap_self, eq_ratCast]
    push_cast
    ring

/-- Analytic $q$-expansion bridge for all level-one Eisenstein series $E_{2r}$ ($r \ge 2$). -/
theorem qExpansion_E_two_mul_eq_map_eisensteinSeriesQ {r : ℕ} (hr : 2 ≤ r) :
    qExpansion 1 (E (by omega : 3 ≤ 2 * r)) =
      PowerSeries.map (algebraMap ℚ ℂ) (PaperLib.PowerSeries.eisensteinSeriesQ ℚ r) := by
  have hk : 3 ≤ 2 * r := by omega
  ext m
  rw [E_qExpansion_coeff hk ⟨r, by ring⟩, PowerSeries.coeff_map]
  rcases eq_or_ne m 0 with rfl | hm
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · rw [ite_eq_right hm, PaperLib.PowerSeries.coeff_eisensteinSeriesQ_of_pos ℚ (by omega)
      (Nat.pos_of_ne_zero hm)]
    simp only [Algebra.algebraMap_self, eq_ratCast]
    push_cast
    ring

private lemma qExpansion_E₄_eq_map_eisensteinSeriesQ :
    qExpansion 1 E₄ =
      PowerSeries.map (algebraMap ℚ ℂ) (PaperLib.PowerSeries.eisensteinSeriesQ ℚ 2) :=
  qExpansion_E_two_mul_eq_map_eisensteinSeriesQ (r := 2) le_rfl

private lemma qExpansion_E₆_eq_map_eisensteinSeriesQ :
    qExpansion 1 E₆ =
      PowerSeries.map (algebraMap ℚ ℂ) (PaperLib.PowerSeries.eisensteinSeriesQ ℚ 3) :=
  qExpansion_E_two_mul_eq_map_eisensteinSeriesQ (r := 3) (by decide)

private lemma isBoundedAtImInfty_E₄ : IsBoundedAtImInfty E₄ :=
  (tendsto_E_atImInfty : Filter.Tendsto (⇑E₄) atImInfty (𝓝 1)).isBigO_one ℝ

private lemma isBoundedAtImInfty_E₆ : IsBoundedAtImInfty E₆ :=
  (tendsto_E_atImInfty : Filter.Tendsto (⇑E₆) atImInfty (𝓝 1)).isBigO_one ℝ

private lemma evalE₂E₄E₆_qExpansion_props (P : MvPolynomial (Fin 3) ℂ) :
    Function.Periodic (ModularForm.evalE₂E₄E₆ P ∘ ofComplex) 1 ∧
      MDiff (ModularForm.evalE₂E₄E₆ P) ∧
      IsBoundedAtImInfty (ModularForm.evalE₂E₄E₆ P) ∧
      qExpansion 1 (ModularForm.evalE₂E₄E₆ P) =
        MvPolynomial.aeval ![qExpansion 1 E2, qExpansion 1 E₄, qExpansion 1 E₆] P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hconst : ModularForm.evalE₂E₄E₆ (MvPolynomial.C c) = c • (1 : ℍ → ℂ) := by ext τ; simp
    refine ⟨fun _ ↦ by simp, ?_, ?_, ?_⟩
    · rw [ModularForm.evalE₂E₄E₆_apply, MvPolynomial.aeval_C]
      exact fun _ ↦ mdifferentiableAt_const
    · rw [ModularForm.evalE₂E₄E₆_apply, MvPolynomial.aeval_C]
      exact atImInfty.const_boundedAtFilter c
    · have han1 : AnalyticAt ℂ (cuspFunction 1 (1 : ℍ → ℂ)) 0 :=
        TauCeti.UpperHalfPlane.cuspFunction_one 1 ▸ analyticAt_const
      rw [hconst, UpperHalfPlane.qExpansion_smul han1 c, UpperHalfPlane.qExpansion_one,
        MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
  | add P₁ P₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨hper₁, hhol₁, hbdd₁, hq₁⟩
    rcases ih₂ with ⟨hper₂, hhol₂, hbdd₂, hq₂⟩
    have han₁ := UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hper₁ hhol₁ hbdd₁
    have han₂ := UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hper₂ hhol₂ hbdd₂
    refine ⟨?_, by rw [map_add]; exact hhol₁.add hhol₂, by rw [map_add]; exact hbdd₁.add hbdd₂, ?_⟩
    · intro z
      change ModularForm.evalE₂E₄E₆ (P₁ + P₂) (ofComplex (z + 1)) =
        ModularForm.evalE₂E₄E₆ (P₁ + P₂) (ofComplex z)
      rw [map_add, Pi.add_apply, Pi.add_apply]
      exact congrArg₂ (· + ·) (hper₁ z) (hper₂ z)
    · rw [map_add, UpperHalfPlane.qExpansion_add han₁ han₂, hq₁, hq₂, map_add]
  | mul_X P i ih =>
    rcases ih with ⟨hperP, hholP, hbddP, hqP⟩
    have hanP := UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hperP hholP hbddP
    have hXi :
        Function.Periodic (ModularForm.evalE₂E₄E₆ (MvPolynomial.X i) ∘ ofComplex) 1 ∧
          MDiff (ModularForm.evalE₂E₄E₆ (MvPolynomial.X i)) ∧
          IsBoundedAtImInfty (ModularForm.evalE₂E₄E₆ (MvPolynomial.X i)) ∧
          qExpansion 1 (ModularForm.evalE₂E₄E₆ (MvPolynomial.X i)) =
            ![qExpansion 1 E2, qExpansion 1 E₄, qExpansion 1 E₆] i := by
      fin_cases i
      · exact ⟨(by simpa using periodic_E2_comp_ofComplex), (by simpa using E2_mdifferentiable),
          (by simpa using EisensteinSeries.isBoundedAtImInfty_E2), (by simp)⟩
      · exact ⟨(by simpa using
            SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL),
          (by simpa using E₄.holo'), (by simpa using isBoundedAtImInfty_E₄), (by simp)⟩
      · exact ⟨(by simpa using
            SlashInvariantFormClass.periodic_comp_ofComplex E₆ one_mem_strictPeriods_SL),
          (by simpa using E₆.holo'), (by simpa using isBoundedAtImInfty_E₆), (by simp)⟩
    rcases hXi with ⟨hperX, hholX, hbddX, hqX⟩
    have hanX := UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hperX hholX hbddX
    refine ⟨?_, by rw [map_mul]; exact hholP.mul hholX, by rw [map_mul]; exact hbddP.mul hbddX, ?_⟩
    · intro z
      change ModularForm.evalE₂E₄E₆ (P * MvPolynomial.X i) (ofComplex (z + 1)) =
        ModularForm.evalE₂E₄E₆ (P * MvPolynomial.X i) (ofComplex z)
      rw [map_mul, Pi.mul_apply, Pi.mul_apply]
      exact congrArg₂ (· * ·) (hperP z) (hperX z)
    · rw [map_mul, UpperHalfPlane.qExpansion_mul hanP hanX, hqP, hqX, map_mul, MvPolynomial.aeval_X]

/-- **Algebraic independence of $(E_2(q), E_4(q), E_6(q))$ over $\mathbb{Q}$** in $\mathbb{Q}
\llbracket X \rrbracket$. -/
theorem algebraicIndependent_eisensteinSeriesQ :
    AlgebraicIndependent ℚ
      ![PaperLib.PowerSeries.eisensteinSeriesQ ℚ 1,
        PaperLib.PowerSeries.eisensteinSeriesQ ℚ 2,
        PaperLib.PowerSeries.eisensteinSeriesQ ℚ 3] := by
  rw [algebraicIndependent_iff]
  intro P hP
  let φ : ℚ →+* ℂ := algebraMap ℚ ℂ
  let Pℂ : MvPolynomial (Fin 3) ℂ := MvPolynomial.map φ P
  have hmap :
      (PowerSeries.map φ).comp
          (MvPolynomial.aeval
            ![PaperLib.PowerSeries.eisensteinSeriesQ ℚ 1,
              PaperLib.PowerSeries.eisensteinSeriesQ ℚ 2,
              PaperLib.PowerSeries.eisensteinSeriesQ ℚ 3]).toRingHom =
        (MvPolynomial.aeval ![qExpansion 1 E2, qExpansion 1 E₄, qExpansion 1 E₆]).toRingHom.comp
          (MvPolynomial.map φ) := by
    apply MvPolynomial.ringHom_ext
    · intro q; simp [φ]
    · intro i
      fin_cases i
      · simp [φ, qExpansion_E2_eq_map_eisensteinSeriesQ]
      · simp [φ, qExpansion_E₄_eq_map_eisensteinSeriesQ]
      · simp [φ, qExpansion_E₆_eq_map_eisensteinSeriesQ]
  have hPℂ_ev : MvPolynomial.aeval ![qExpansion 1 E2, qExpansion 1 E₄, qExpansion 1 E₆] Pℂ = 0 := by
    have hstep := DFunLike.congr_fun hmap P
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hstep
    rw [← hstep, hP, map_zero]
  rcases evalE₂E₄E₆_qExpansion_props Pℂ with ⟨hper, hhol, hbdd, hq⟩
  have hq0 : qExpansion 1 (ModularForm.evalE₂E₄E₆ Pℂ) = 0 := hq.trans hPℂ_ev
  have hf0 : ModularForm.evalE₂E₄E₆ Pℂ = 0 :=
    (UpperHalfPlane.qExpansion_eq_zero_iff one_pos hper hhol hbdd).mp hq0
  have hPℂ0 : Pℂ = 0 :=
    ModularForm.evalE₂E₄E₆_injective (hf0.trans (map_zero ModularForm.evalE₂E₄E₆).symm)
  ext d
  apply φ.injective
  simpa [Pℂ, MvPolynomial.coeff_map] using congrArg (fun Q ↦ Q.coeff d) hPℂ0

/-- **Algebraic independence of $(G_2(q), G_4(q), G_6(q))$ over $\mathbb{Q}$** in $\mathbb{Q}
\llbracket X \rrbracket$. -/
theorem algebraicIndependent_reNormEisensteinQ :
    AlgebraicIndependent ℚ
      ![reNormEisensteinQ 1, reNormEisensteinQ 2, reNormEisensteinQ 3] := by
  rw [algebraicIndependent_iff]
  intro P hP
  let scale : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ :=
    MvPolynomial.aeval
      ![(-1 / 24 : ℚ) • MvPolynomial.X 0,
        (1 / 1440 : ℚ) • MvPolynomial.X 1,
        (-1 / 60480 : ℚ) • MvPolynomial.X 2]
  let unscale : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ :=
    MvPolynomial.aeval
      ![(-24 : ℚ) • MvPolynomial.X 0,
        (1440 : ℚ) • MvPolynomial.X 1,
        (-60480 : ℚ) • MvPolynomial.X 2]
  have hunscale_scale : unscale.comp scale = AlgHom.id ℚ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [scale, unscale, smul_smul]
  have hcomp :
      (MvPolynomial.aeval
          ![PaperLib.PowerSeries.eisensteinSeriesQ ℚ 1,
            PaperLib.PowerSeries.eisensteinSeriesQ ℚ 2,
            PaperLib.PowerSeries.eisensteinSeriesQ ℚ 3]).comp scale =
        MvPolynomial.aeval ![reNormEisensteinQ 1, reNormEisensteinQ 2, reNormEisensteinQ 3] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;>
      simp [scale, reNormEisensteinQ_eq_bernoulliEisensteinConst_mul, Algebra.smul_def]
  have hscale0 : scale P = 0 := by
    refine algebraicIndependent_iff.mp algebraicIndependent_eisensteinSeriesQ (scale P) ?_
    rw [← AlgHom.comp_apply, hcomp, hP]
  have hid := AlgHom.congr_fun hunscale_scale P
  simpa [hscale0] using hid.symm

/-! ### 3. Graded rational quasimodular algebra, $G_{2r} \in \mathcal{M}_{2r}$, and lattice -/

/-- The $\mathbb{Q}$-subalgebra $\mathcal{M} := \mathbb{Q}[G_2, G_4, G_6] \subseteq
\mathbb{Q}\llbracket X \rrbracket$ of rational quasimodular formal $q$-series. -/
def quasimodularQAlg : Subalgebra ℚ ℚ⟦X⟧ :=
  Algebra.adjoin ℚ {reNormEisensteinQ 1, reNormEisensteinQ 2, reNormEisensteinQ 3}

/-- Unfolding identity for `QuasimodularSeries.quasimodularQAlg`. -/
theorem quasimodularQAlg_def :
    quasimodularQAlg =
      Algebra.adjoin ℚ {reNormEisensteinQ 1, reNormEisensteinQ 2, reNormEisensteinQ 3} := by
  rw [quasimodularQAlg]

/-- Both $(G_2, G_4, G_6)$ and $(E_2, E_4, E_6)$ generate the same $\mathbb{Q}$-subalgebra
$\mathcal{M} \subseteq \mathbb{Q}\llbracket X \rrbracket$. -/
theorem quasimodularQAlg_eq_adjoin_eisensteinSeriesQ :
    quasimodularQAlg =
      Algebra.adjoin ℚ
        {PaperLib.PowerSeries.eisensteinSeriesQ ℚ 1,
          PaperLib.PowerSeries.eisensteinSeriesQ ℚ 2,
          PaperLib.PowerSeries.eisensteinSeriesQ ℚ 3} := by
  rw [quasimodularQAlg_def]
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro x (rfl | rfl | rfl) <;>
      · rw [reNormEisensteinQ_eq_bernoulliEisensteinConst_mul]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
          (Algebra.subset_adjoin (by simp))
  · rw [Algebra.adjoin_le_iff]
    rintro x (rfl | rfl | rfl) <;>
      · rw [eisensteinSeriesQ_eq_inv_bernoulliEisensteinConst_mul]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
          (Algebra.subset_adjoin (by simp))

private lemma range_fin_three_eq {α : Type*} (a b c : α) :
    Set.range ![a, b, c] = {a, b, c} := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- Canonical $\mathbb{Q}$-algebra isomorphism $\mathbb{Q}[X_0, X_1, X_2] \simeq_{\mathbb{Q}}
\mathcal{M}$ sending $(X_0, X_1, X_2) \mapsto (G_2, G_4, G_6)$. -/
def mvPolyEquivQuasimodularG : MvPolynomial (Fin 3) ℚ ≃ₐ[ℚ] ↥quasimodularQAlg :=
  AlgEquiv.ofBijective
    ((MvPolynomial.aeval
        ![reNormEisensteinQ 1, reNormEisensteinQ 2, reNormEisensteinQ 3]).codRestrict
      quasimodularQAlg fun P ↦ by
        rw [quasimodularQAlg_def, ← range_fin_three_eq, Algebra.adjoin_range_eq_range_aeval]
        exact ⟨P, rfl⟩)
    ⟨fun P₁ P₂ h ↦ sub_eq_zero.mp <|
        algebraicIndependent_iff.mp algebraicIndependent_reNormEisensteinQ (P₁ - P₂)
          (by rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val h),
      fun ⟨f, hf⟩ ↦ by
        rw [quasimodularQAlg_def, ← range_fin_three_eq, Algebra.adjoin_range_eq_range_aeval] at hf
        obtain ⟨P, rfl⟩ := hf
        exact ⟨P, rfl⟩⟩

/-- Underlying power series of `mvPolyEquivQuasimodularG P`. -/
theorem mvPolyEquivQuasimodularG_def (P : MvPolynomial (Fin 3) ℚ) :
    (mvPolyEquivQuasimodularG P : ℚ⟦X⟧) =
      MvPolynomial.aeval ![reNormEisensteinQ 1, reNormEisensteinQ 2, reNormEisensteinQ 3] P := by
  rw [mvPolyEquivQuasimodularG]; rfl

@[simp, grind =]
theorem coe_mvPolyEquivQuasimodularG (P : MvPolynomial (Fin 3) ℚ) :
    (mvPolyEquivQuasimodularG P : ℚ⟦X⟧) =
      MvPolynomial.aeval ![reNormEisensteinQ 1, reNormEisensteinQ 2, reNormEisensteinQ 3] P :=
  mvPolyEquivQuasimodularG_def P

/-- Canonical $\mathbb{Q}$-algebra isomorphism $\mathbb{Q}[X_0, X_1, X_2] \simeq_{\mathbb{Q}}
\mathcal{M}$ sending $(X_0, X_1, X_2) \mapsto (E_2, E_4, E_6)$. -/
def mvPolyEquivQuasimodularE : MvPolynomial (Fin 3) ℚ ≃ₐ[ℚ] ↥quasimodularQAlg :=
  AlgEquiv.ofBijective
    ((MvPolynomial.aeval
        ![PaperLib.PowerSeries.eisensteinSeriesQ ℚ 1,
          PaperLib.PowerSeries.eisensteinSeriesQ ℚ 2,
          PaperLib.PowerSeries.eisensteinSeriesQ ℚ 3]).codRestrict
      quasimodularQAlg fun P ↦ by
        rw [quasimodularQAlg_eq_adjoin_eisensteinSeriesQ, ← range_fin_three_eq,
          Algebra.adjoin_range_eq_range_aeval]
        exact ⟨P, rfl⟩)
    ⟨fun P₁ P₂ h ↦ sub_eq_zero.mp <|
        algebraicIndependent_iff.mp algebraicIndependent_eisensteinSeriesQ (P₁ - P₂)
          (by rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val h),
      fun ⟨f, hf⟩ ↦ by
        rw [quasimodularQAlg_eq_adjoin_eisensteinSeriesQ, ← range_fin_three_eq,
          Algebra.adjoin_range_eq_range_aeval] at hf
        obtain ⟨P, rfl⟩ := hf
        exact ⟨P, rfl⟩⟩

/-- Underlying power series of `mvPolyEquivQuasimodularE P`. -/
theorem mvPolyEquivQuasimodularE_def (P : MvPolynomial (Fin 3) ℚ) :
    (mvPolyEquivQuasimodularE P : ℚ⟦X⟧) =
      MvPolynomial.aeval
        ![PaperLib.PowerSeries.eisensteinSeriesQ ℚ 1,
          PaperLib.PowerSeries.eisensteinSeriesQ ℚ 2,
          PaperLib.PowerSeries.eisensteinSeriesQ ℚ 3] P := by
  rw [mvPolyEquivQuasimodularE]; rfl

@[simp, grind =]
theorem coe_mvPolyEquivQuasimodularE (P : MvPolynomial (Fin 3) ℚ) :
    (mvPolyEquivQuasimodularE P : ℚ⟦X⟧) =
      MvPolynomial.aeval
        ![PaperLib.PowerSeries.eisensteinSeriesQ ℚ 1,
          PaperLib.PowerSeries.eisensteinSeriesQ ℚ 2,
          PaperLib.PowerSeries.eisensteinSeriesQ ℚ 3] P :=
  mvPolyEquivQuasimodularE_def P

/-- Homogeneous weight-$k$ $\mathbb{Q}$-subspace $\mathcal{M}_k \le \mathcal{M}$, defined by
assigning weights $(2, 4, 6)$ to $(G_2, G_4, G_6)$. -/
def quasimodularWeightSubmodule (k : ℕ) : Submodule ℚ ↥quasimodularQAlg :=
  (MvPolynomial.weightedHomogeneousSubmodule ℚ (![2, 4, 6] : Fin 3 → ℕ) k).map
    mvPolyEquivQuasimodularG.toLinearEquiv.toLinearMap

/-- Unfolding identity for `QuasimodularSeries.quasimodularWeightSubmodule`. -/
theorem quasimodularWeightSubmodule_def (k : ℕ) :
    quasimodularWeightSubmodule k =
      (MvPolynomial.weightedHomogeneousSubmodule ℚ (![2, 4, 6] : Fin 3 → ℕ) k).map
        mvPolyEquivQuasimodularG.toLinearEquiv.toLinearMap := by
  rw [quasimodularWeightSubmodule]

@[simp, grind =]
theorem mem_quasimodularWeightSubmodule_iff {k : ℕ} {f : ↥quasimodularQAlg} :
    f ∈ quasimodularWeightSubmodule k ↔
      MvPolynomial.IsWeightedHomogeneous (![2, 4, 6] : Fin 3 → ℕ)
        (mvPolyEquivQuasimodularG.symm f) k := by
  rw [quasimodularWeightSubmodule_def, Submodule.mem_map]
  constructor
  · rintro ⟨P, hP, rfl⟩; simpa using hP
  · intro hf
    exact ⟨mvPolyEquivQuasimodularG.symm f, hf, mvPolyEquivQuasimodularG.apply_symm_apply f⟩

/-- Weight-$k$ homogeneous projection $\pi_k : \mathcal{M} \toₗ[\mathbb{Q}] \mathcal{M}$. -/
def quasimodularWeightComponent (k : ℕ) : ↥quasimodularQAlg →ₗ[ℚ] ↥quasimodularQAlg :=
  mvPolyEquivQuasimodularG.toLinearMap ∘ₗ
    MvPolynomial.weightedHomogeneousComponent (![2, 4, 6] : Fin 3 → ℕ) k ∘ₗ
    mvPolyEquivQuasimodularG.symm.toLinearMap

/-- Unfolding identity for `QuasimodularSeries.quasimodularWeightComponent`. -/
theorem quasimodularWeightComponent_def (k : ℕ) (f : ↥quasimodularQAlg) :
    quasimodularWeightComponent k f =
      mvPolyEquivQuasimodularG
        (MvPolynomial.weightedHomogeneousComponent (![2, 4, 6] : Fin 3 → ℕ) k
          (mvPolyEquivQuasimodularG.symm f)) := by
  rw [quasimodularWeightComponent]; rfl

/-- Every projected component $\pi_k(f)$ lies in $\mathcal{M}_k$. -/
theorem quasimodularWeightComponent_mem (k : ℕ) (f : ↥quasimodularQAlg) :
    quasimodularWeightComponent k f ∈ quasimodularWeightSubmodule k := by
  rw [mem_quasimodularWeightSubmodule_iff, quasimodularWeightComponent_def,
    AlgEquiv.symm_apply_apply]
  exact MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous k _

/-- On $\mathcal{M}_k$, $\pi_k$ acts as the identity and $\pi_m$ ($m \ne k$) vanishes. -/
theorem quasimodularWeightComponent_eq_of_mem {k m : ℕ} {f : ↥quasimodularQAlg}
    (hf : f ∈ quasimodularWeightSubmodule k) :
    quasimodularWeightComponent m f = if m = k then f else 0 := by
  rw [mem_quasimodularWeightSubmodule_iff] at hf
  rw [quasimodularWeightComponent_def]
  split_ifs with hmk
  · subst hmk
    have hself :
        MvPolynomial.weightedHomogeneousComponent (![2, 4, 6] : Fin 3 → ℕ) m
          (mvPolyEquivQuasimodularG.symm f) =
        mvPolyEquivQuasimodularG.symm f := by
      ext d
      rw [MvPolynomial.coeff_weightedHomogeneousComponent]
      split_ifs with hw
      · rfl
      · symm; by_contra hne; exact hw (hf hne)
    rw [hself, AlgEquiv.apply_symm_apply]
  · have h0 :
        MvPolynomial.weightedHomogeneousComponent (![2, 4, 6] : Fin 3 → ℕ) m
          (mvPolyEquivQuasimodularG.symm f) = 0 := by
      ext d
      rw [MvPolynomial.coeff_weightedHomogeneousComponent]
      split_ifs with hw
      · by_contra hne; exact hmk (hw.symm.trans (hf hne))
      · rfl
    rw [h0, map_zero]

/-- **Internal weight grading**: $\mathcal{M} = \bigoplus_{k \ge 0} \mathcal{M}_k$. -/
theorem isInternal_quasimodularWeightSubmodule :
    DirectSum.IsInternal quasimodularWeightSubmodule := by
  let A : ℕ → Submodule ℚ (MvPolynomial (Fin 3) ℚ) :=
    MvPolynomial.weightedHomogeneousSubmodule ℚ (![2, 4, 6] : Fin 3 → ℕ)
  have hpoly : DirectSum.IsInternal A :=
    (MvPolynomial.weightedDecomposition ℚ (![2, 4, 6] : Fin 3 → ℕ)).isInternal
  let e := mvPolyEquivQuasimodularG.toLinearEquiv
  let ek (k : ℕ) : ↥(A k) ≃ₗ[ℚ] ↥(quasimodularWeightSubmodule k) :=
    (e.submoduleMap (A k)).trans
      (LinearEquiv.ofEq _ _ (quasimodularWeightSubmodule_def k).symm)
  let fwd : (⨁ k : ℕ, ↥(A k)) →ₗ[ℚ] ⨁ k : ℕ, ↥(quasimodularWeightSubmodule k) :=
    DirectSum.toModule ℚ ℕ _ fun k ↦
      (DirectSum.lof ℚ ℕ (fun m ↦ ↥(quasimodularWeightSubmodule m)) k).comp (ek k).toLinearMap
  let bwd : (⨁ k : ℕ, ↥(quasimodularWeightSubmodule k)) →ₗ[ℚ] ⨁ k : ℕ, ↥(A k) :=
    DirectSum.toModule ℚ ℕ _ fun k ↦
      (DirectSum.lof ℚ ℕ (fun m ↦ ↥(A m)) k).comp (ek k).symm.toLinearMap
  let mapSummands : (⨁ k : ℕ, ↥(A k)) ≃ₗ[ℚ] ⨁ k : ℕ, ↥(quasimodularWeightSubmodule k) :=
    LinearEquiv.ofLinearMap fwd bwd
      (DirectSum.linearMap_ext _ fun k ↦ LinearMap.ext fun v ↦ by simp [fwd, bwd])
      (DirectSum.linearMap_ext _ fun k ↦ LinearMap.ext fun v ↦ by simp [fwd, bwd])
  have hcomm :
      DirectSum.coeLinearMap quasimodularWeightSubmodule =
        (e.toLinearMap ∘ₗ DirectSum.coeLinearMap A) ∘ₗ mapSummands.symm.toLinearMap :=
    DirectSum.linearMap_ext _ fun k ↦ LinearMap.ext fun v ↦ by
      have hbwd :
          mapSummands.symm (DirectSum.of (fun i ↦ ↥(quasimodularWeightSubmodule i)) k v) =
            DirectSum.of (fun i ↦ ↥(A i)) k ((ek k).symm v) := by
        rw [← DirectSum.lof_eq_of ℚ, ← DirectSum.lof_eq_of ℚ]
        change bwd (DirectSum.lof ℚ ℕ _ k v) = _; simp [bwd]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, DirectSum.lof_eq_of]
      rw [hbwd, DirectSum.coeLinearMap_of, DirectSum.coeLinearMap_of]
      obtain ⟨u, rfl⟩ := (ek k).surjective v
      rw [LinearEquiv.symm_apply_apply]; rfl
  change Function.Bijective ⇑(DirectSum.coeLinearMap quasimodularWeightSubmodule)
  rw [hcomm]
  exact (e.bijective.comp hpoly).comp mapSummands.symm.bijective

/-- Multiplicativity of homogeneous weights: $1 \in \mathcal{M}_0$. -/
theorem one_mem_quasimodularWeightSubmodule_zero :
    (1 : ↥quasimodularQAlg) ∈ quasimodularWeightSubmodule 0 := by
  rw [mem_quasimodularWeightSubmodule_iff, map_one]
  exact MvPolynomial.isWeightedHomogeneous_one ℚ _

/-- Product of homogeneous quasimodular series of weights $k_1$ and $k_2$ has weight $k_1 + k_2$. -/
theorem mul_mem_quasimodularWeightSubmodule {k₁ k₂ : ℕ} {f g : ↥quasimodularQAlg}
    (hf : f ∈ quasimodularWeightSubmodule k₁) (hg : g ∈ quasimodularWeightSubmodule k₂) :
    f * g ∈ quasimodularWeightSubmodule (k₁ + k₂) := by
  rw [mem_quasimodularWeightSubmodule_iff] at hf hg ⊢
  rw [map_mul]
  exact hf.mul hg

/-- Any power $f^n$ of a homogeneous quasimodular series of weight $k$ has weight $n \cdot k$. -/
theorem pow_mem_quasimodularWeightSubmodule {k : ℕ} {f : ↥quasimodularQAlg}
    (hf : f ∈ quasimodularWeightSubmodule k) (n : ℕ) :
    f ^ n ∈ quasimodularWeightSubmodule (n * k) := by
  induction n with
  | zero => simpa using one_mem_quasimodularWeightSubmodule_zero
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact mul_mem_quasimodularWeightSubmodule ih hf

/-- Weight filtration $F_{\le K}\mathcal{M} := \sum_{k \le K} \mathcal{M}_k$ on $\mathcal{M}$. -/
def quasimodularWeightFiltration (K : ℕ) : Submodule ℚ ↥quasimodularQAlg :=
  (Finset.range (K + 1)).sup quasimodularWeightSubmodule

/-- Unfolding identity for `QuasimodularSeries.quasimodularWeightFiltration`. -/
theorem quasimodularWeightFiltration_def (K : ℕ) :
    quasimodularWeightFiltration K =
      (Finset.range (K + 1)).sup quasimodularWeightSubmodule := by
  rw [quasimodularWeightFiltration]

/-- Every homogeneous subspace $\mathcal{M}_k$ ($k \le K$) lies in $F_{\le K}\mathcal{M}$. -/
theorem weightSubmodule_le_weightFiltration {k K : ℕ} (hk : k ≤ K) :
    quasimodularWeightSubmodule k ≤ quasimodularWeightFiltration K := by
  rw [quasimodularWeightFiltration_def]
  exact Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- Monotonicity $F_{\le K_1}\mathcal{M} \le F_{\le K_2}\mathcal{M}$ for $K_1 \le K_2$. -/
theorem quasimodularWeightFiltration_mono {K₁ K₂ : ℕ} (h : K₁ ≤ K₂) :
    quasimodularWeightFiltration K₁ ≤ quasimodularWeightFiltration K₂ := by
  rw [quasimodularWeightFiltration_def, quasimodularWeightFiltration_def]
  exact Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right h 1))

private lemma weightFiltration_zero :
    quasimodularWeightFiltration 0 = quasimodularWeightSubmodule 0 := by
  apply le_antisymm
  · rw [quasimodularWeightFiltration_def]
    refine Finset.sup_le fun k hk ↦ ?_
    obtain rfl : k = 0 := by have := Finset.mem_range.mp hk; omega
    exact le_rfl
  · exact weightSubmodule_le_weightFiltration le_rfl

private lemma weightFiltration_succ (K : ℕ) :
    quasimodularWeightFiltration (K + 1) =
      quasimodularWeightFiltration K ⊔ quasimodularWeightSubmodule (K + 1) := by
  apply le_antisymm
  · rw [quasimodularWeightFiltration_def]
    refine Finset.sup_le fun k hk ↦ ?_
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) with hlt | rfl
    · exact le_sup_of_le_left (weightSubmodule_le_weightFiltration (Nat.le_of_lt_succ hlt))
    · exact le_sup_right
  · exact sup_le (quasimodularWeightFiltration_mono (Nat.le_succ K))
      (weightSubmodule_le_weightFiltration le_rfl)

private lemma mul_mem_weightFiltration_of_mem_sub {k₁ K₂ : ℕ} {f g : ↥quasimodularQAlg}
    (hf : f ∈ quasimodularWeightSubmodule k₁) (hg : g ∈ quasimodularWeightFiltration K₂) :
    f * g ∈ quasimodularWeightFiltration (k₁ + K₂) := by
  induction K₂ generalizing g with
  | zero =>
    rw [weightFiltration_zero] at hg
    exact weightSubmodule_le_weightFiltration le_rfl (mul_mem_quasimodularWeightSubmodule hf hg)
  | succ K₂ ih =>
    rw [weightFiltration_succ, Submodule.mem_sup] at hg
    obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := hg
    rw [mul_add]
    exact Submodule.add_mem _
      (quasimodularWeightFiltration_mono (by omega) (ih hg₁))
      (weightSubmodule_le_weightFiltration le_rfl (mul_mem_quasimodularWeightSubmodule hf hg₂))

/-- Multiplicativity $F_{\le K_1}\mathcal{M} \cdot F_{\le K_2}\mathcal{M} \subseteq
F_{\le K_1 + K_2}\mathcal{M}$. -/
theorem mul_mem_quasimodularWeightFiltration {K₁ K₂ : ℕ} {f g : ↥quasimodularQAlg}
    (hf : f ∈ quasimodularWeightFiltration K₁) (hg : g ∈ quasimodularWeightFiltration K₂) :
    f * g ∈ quasimodularWeightFiltration (K₁ + K₂) := by
  induction K₁ generalizing f with
  | zero =>
    rw [weightFiltration_zero] at hf
    exact mul_mem_weightFiltration_of_mem_sub hf hg
  | succ K₁ ih =>
    rw [weightFiltration_succ, Submodule.mem_sup] at hf
    obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := hf
    rw [add_mul]
    exact Submodule.add_mem _
      (quasimodularWeightFiltration_mono (by omega) (ih hf₁))
      (mul_mem_weightFiltration_of_mem_sub hf₂ hg)

private lemma eisensteinSeriesQ_two_three_mem_weight :
    ∃ e₄ e₆ : ↥quasimodularQAlg,
      (e₄ : ℚ⟦X⟧) = PaperLib.PowerSeries.eisensteinSeriesQ ℚ 2 ∧
      e₄ ∈ quasimodularWeightSubmodule 4 ∧
      (e₆ : ℚ⟦X⟧) = PaperLib.PowerSeries.eisensteinSeriesQ ℚ 3 ∧
      e₆ ∈ quasimodularWeightSubmodule 6 := by
  let e₄ : ↥quasimodularQAlg :=
    mvPolyEquivQuasimodularG ((bernoulliEisensteinConst 2)⁻¹ • MvPolynomial.X 1)
  let e₆ : ↥quasimodularQAlg :=
    mvPolyEquivQuasimodularG ((bernoulliEisensteinConst 3)⁻¹ • MvPolynomial.X 2)
  refine ⟨e₄, e₆, ?_, ?_, ?_, ?_⟩
  · simp [e₄, eisensteinSeriesQ_eq_inv_bernoulliEisensteinConst_mul 2, Algebra.smul_def]
  · rw [mem_quasimodularWeightSubmodule_iff]
    simp only [e₄, AlgEquiv.symm_apply_apply, MvPolynomial.smul_eq_C_mul]
    exact (MvPolynomial.isWeightedHomogeneous_X ℚ (![2, 4, 6] : Fin 3 → ℕ) 1).C_mul _
  · simp [e₆, eisensteinSeriesQ_eq_inv_bernoulliEisensteinConst_mul 3, Algebra.smul_def]
  · rw [mem_quasimodularWeightSubmodule_iff]
    simp only [e₆, AlgEquiv.symm_apply_apply, MvPolynomial.smul_eq_C_mul]
    exact (MvPolynomial.isWeightedHomogeneous_X ℚ (![2, 4, 6] : Fin 3 → ℕ) 2).C_mul _

/-- For every $r \in \mathbb{N}$, $E_{2r}(q) \in \mathcal{M}$ and its bundled element lies in
$\mathcal{M}_{2r}$. -/
theorem eisensteinSeriesQ_mem_quasimodularQAlg (r : ℕ) :
    ∃ e : ↥quasimodularQAlg,
      (e : ℚ⟦X⟧) = PaperLib.PowerSeries.eisensteinSeriesQ ℚ r ∧
        e ∈ quasimodularWeightSubmodule (2 * r) := by
  rcases r with _ | _ | r'
  · exact ⟨1, by simp, one_mem_quasimodularWeightSubmodule_zero⟩
  · refine ⟨mvPolyEquivQuasimodularG ((bernoulliEisensteinConst 1)⁻¹ • MvPolynomial.X 0), ?_, ?_⟩
    · simp [eisensteinSeriesQ_eq_inv_bernoulliEisensteinConst_mul 1, Algebra.smul_def]
    · rw [mem_quasimodularWeightSubmodule_iff]
      simp only [AlgEquiv.symm_apply_apply, MvPolynomial.smul_eq_C_mul]
      exact (MvPolynomial.isWeightedHomogeneous_X ℚ (![2, 4, 6] : Fin 3 → ℕ) 0).C_mul _
  · set r := r' + 2
    have hr : 2 ≤ r := by omega
    have hk : 3 ≤ 2 * r := by omega
    obtain ⟨e₄, e₆, he₄_coe, he₄_wt, he₆_coe, he₆_wt⟩ := eisensteinSeriesQ_two_three_mem_weight
    let f : ModularForm 𝒮ℒ (2 * r : ℕ) := E hk
    have hker : LinearMap.ker (Algebra.linearMap ℚ ℂ) = ⊥ :=
      LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℂ).injective
    let projQ : ℂ →ₗ[ℚ] ℚ := (Algebra.linearMap ℚ ℂ).leftInverse
    have hprojQ : ∀ q : ℚ, projQ (algebraMap ℚ ℂ q) = q :=
      LinearMap.leftInverse_apply_of_inj hker
    have hprojQ_mul : ∀ (z : ℂ) (q : ℚ), projQ (z * algebraMap ℚ ℂ q) = projQ z * q := fun z q ↦ by
      rw [mul_comm z, ← Algebra.smul_def, projQ.map_smul, smul_eq_mul, mul_comm]
    let e : ↥quasimodularQAlg :=
      ∑ ab : ModularForm.monomialBasisFinset (2 * r),
        (projQ ((ModularForm.eisensteinBasis (2 * r)).repr f ab)) • (e₄ ^ ab.1.1 * e₆ ^ ab.1.2)
    have he_wt : e ∈ quasimodularWeightSubmodule (2 * r) := by
      refine Submodule.sum_mem _ fun ab _ ↦ Submodule.smul_mem _ _ ?_
      have hab : 4 * ab.1.1 + 6 * ab.1.2 = 2 * r :=
        ModularForm.mem_monomialBasisFinset_iff.mp ab.2
      have hprod := mul_mem_quasimodularWeightSubmodule
        (pow_mem_quasimodularWeightSubmodule he₄_wt ab.1.1)
        (pow_mem_quasimodularWeightSubmodule he₆_wt ab.1.2)
      have hdeg : ab.1.1 * 4 + ab.1.2 * 6 = 2 * r := by linarith
      rwa [hdeg] at hprod
    refine ⟨e, ?_, he_wt⟩
    have hf_sum := ModularForm.eisensteinBasis_repr_sum (2 * r) f
    have hq_sum :=
      congrArg (TauCeti.ModularForm.qExpansionLinearMap one_pos one_mem_strictPeriods_SL (2 * r))
        hf_sum
    rw [map_sum, TauCeti.ModularForm.qExpansionLinearMap_apply,
      show qExpansion 1 f =
        PowerSeries.map (algebraMap ℚ ℂ) (PaperLib.PowerSeries.eisensteinSeriesQ ℚ r) from
          qExpansion_E_two_mul_eq_map_eisensteinSeriesQ hr] at hq_sum
    have hmon_q (ab : ModularForm.monomialBasisFinset (2 * r)) :
        TauCeti.ModularForm.qExpansionLinearMap one_pos one_mem_strictPeriods_SL (2 * r)
            ((ModularForm.eisensteinBasis (2 * r)).repr f ab •
              ModularForm.eisensteinBasis (2 * r) ab) =
          (ModularForm.eisensteinBasis (2 * r)).repr f ab •
            PowerSeries.map (algebraMap ℚ ℂ) ((e₄ : ℚ⟦X⟧) ^ ab.1.1 * (e₆ : ℚ⟦X⟧) ^ ab.1.2) := by
      rw [map_smul, TauCeti.ModularForm.qExpansionLinearMap_apply,
        ModularForm.coe_eisensteinBasis_apply, ModularForm.coe_mcast]
      have hfn :
          (⇑(ModularForm.eisensteinMonomial ab.1) : ℍ → ℂ) =
            ⇑((E₄.pow ab.1.1).mul (E₆.pow ab.1.2)) := by
        ext τ
        simpa using ModularForm.coe_eisensteinMonomial ab.1 τ
      rw [hfn, ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
        ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
        ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
        qExpansion_E₄_eq_map_eisensteinSeriesQ, qExpansion_E₆_eq_map_eisensteinSeriesQ,
        he₄_coe, he₆_coe, map_mul, map_pow, map_pow]
    rw [Finset.sum_congr rfl fun ab _ ↦ hmon_q ab] at hq_sum
    ext m
    have hm := congrArg (fun s : ℂ⟦X⟧ ↦ projQ (PowerSeries.coeff m s)) hq_sum
    simp only [map_sum, PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_map,
      hprojQ_mul, hprojQ] at hm
    simpa [e, Algebra.smul_def] using hm

/-- Every renormalized Eisenstein $q$-series $G_{2r}(q)$ belongs to `quasimodularQAlg`. -/
theorem reNormEisensteinQ_mem_quasimodularQAlg (r : ℕ) :
    reNormEisensteinQ r ∈ quasimodularQAlg := by
  obtain ⟨e, he, _⟩ := eisensteinSeriesQ_mem_quasimodularQAlg r
  rw [reNormEisensteinQ_eq_bernoulliEisensteinConst_mul, ← he]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) e.2

/-- Bundled renormalized Eisenstein series $G_{2r} \in \mathcal{M}$. -/
def reNormEisensteinSeries (r : ℕ) : ↥quasimodularQAlg :=
  ⟨reNormEisensteinQ r, reNormEisensteinQ_mem_quasimodularQAlg r⟩

/-- Underlying power series of `reNormEisensteinSeries r`. -/
theorem reNormEisensteinSeries_def (r : ℕ) :
    (reNormEisensteinSeries r : ℚ⟦X⟧) = reNormEisensteinQ r := by
  rw [reNormEisensteinSeries]

@[simp, grind =]
theorem coe_reNormEisensteinSeries (r : ℕ) :
    (reNormEisensteinSeries r : ℚ⟦X⟧) = reNormEisensteinQ r :=
  reNormEisensteinSeries_def r

@[simp, grind =]
theorem reNormEisensteinSeries_zero : reNormEisensteinSeries 0 = 1 :=
  Subtype.ext reNormEisensteinQ_zero

@[simp]
theorem mvPolyEquivQuasimodularG_X_zero :
    mvPolyEquivQuasimodularG (MvPolynomial.X 0) = reNormEisensteinSeries 1 :=
  Subtype.ext (by simp)

@[simp]
theorem mvPolyEquivQuasimodularG_X_one :
    mvPolyEquivQuasimodularG (MvPolynomial.X 1) = reNormEisensteinSeries 2 :=
  Subtype.ext (by simp)

@[simp]
theorem mvPolyEquivQuasimodularG_X_two :
    mvPolyEquivQuasimodularG (MvPolynomial.X 2) = reNormEisensteinSeries 3 :=
  Subtype.ext (by simp)

/-- For every $r \in \mathbb{N}$, $G_{2r} \in \mathcal{M}_{2r}$. -/
theorem reNormEisensteinSeries_mem_weightSubmodule (r : ℕ) :
    reNormEisensteinSeries r ∈ quasimodularWeightSubmodule (2 * r) := by
  obtain ⟨e, he_coe, he_wt⟩ := eisensteinSeriesQ_mem_quasimodularQAlg r
  have heq : reNormEisensteinSeries r = bernoulliEisensteinConst r • e := by
    ext : 1
    simp [reNormEisensteinQ_eq_bernoulliEisensteinConst_mul, he_coe, Algebra.smul_def]
  rw [heq]
  exact Submodule.smul_mem _ _ he_wt

/-- The integral quasimodular lattice $\mathcal{M}_{\mathbb{Z}} := \mathcal{M} \cap
\mathbb{Z}\llbracket X \rrbracket$, realized as a subring of $\mathbb{Q}\llbracket X \rrbracket$. -/
def integralQuasimodularSubring : Subring ℚ⟦X⟧ :=
  quasimodularQAlg.toSubring ⊓ (PowerSeries.map (Int.castRingHom ℚ)).range

/-- Unfolding identity for `QuasimodularSeries.integralQuasimodularSubring`. -/
theorem integralQuasimodularSubring_def :
    integralQuasimodularSubring =
      quasimodularQAlg.toSubring ⊓ (PowerSeries.map (Int.castRingHom ℚ)).range := by
  rw [integralQuasimodularSubring]

@[simp, grind =]
theorem mem_integralQuasimodularSubring_iff {f : ℚ⟦X⟧} :
    f ∈ integralQuasimodularSubring ↔
      f ∈ quasimodularQAlg ∧ ∀ n : ℕ, ∃ m : ℤ, PowerSeries.coeff n f = m := by
  rw [integralQuasimodularSubring_def, Subring.mem_inf]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨g, rfl⟩ n
    exact ⟨PowerSeries.coeff n g, by simp⟩
  · intro h
    choose g hg using h
    refine ⟨PowerSeries.mk g, ?_⟩
    ext n; simp [hg n]

/-! ### 4. Formal Ramanujan equations and the $\mathfrak{sl}_2$-triple on $\mathcal{M}$ -/

/-- The Euler formal $q$-derivation $\mathrm{D} = X \frac{d}{dX}$ on $R\llbracket X \rrbracket$. -/
def qDerivPowerSeries (R : Type*) [CommRing R] : Derivation R R⟦X⟧ R⟦X⟧ :=
  (PowerSeries.X : R⟦X⟧) • (PowerSeries.derivative : Derivation R R⟦X⟧ R⟦X⟧)

/-- Unfolding identity for `QuasimodularSeries.qDerivPowerSeries`. -/
theorem qDerivPowerSeries_def (R : Type*) [CommRing R] :
    qDerivPowerSeries R =
      (PowerSeries.X : R⟦X⟧) • (PowerSeries.derivative : Derivation R R⟦X⟧ R⟦X⟧) := by
  rw [qDerivPowerSeries]

@[simp, grind =]
theorem coeff_qDerivPowerSeries {R : Type*} [CommRing R] (n : ℕ) (f : R⟦X⟧) :
    PowerSeries.coeff n (qDerivPowerSeries R f) = (n : R) * PowerSeries.coeff n f := by
  rw [qDerivPowerSeries_def, smul_apply, smul_eq_mul]
  cases n with
  | zero => simp
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast; rw [mul_comm]

@[simp]
theorem map_qDerivPowerSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : R⟦X⟧) :
    PowerSeries.map φ (qDerivPowerSeries R f) = qDerivPowerSeries S (PowerSeries.map φ f) := by
  ext n; simp

private lemma iteratedDeriv_id_mul_deriv {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    iteratedDeriv n (fun q : ℂ ↦ q * deriv g q) 0 = (n : ℂ) * iteratedDeriv n g 0 := by
  cases n with
  | zero => simp
  | succ m =>
    have hmul : (fun q : ℂ ↦ q * deriv g q) = (id : ℂ → ℂ) * deriv g := rfl
    rw [hmul, iteratedDeriv_mul contDiffAt_id hg.deriv.contDiffAt, Finset.sum_eq_single 1]
    · rw [Nat.choose_one_right, iteratedDeriv_one, deriv_id 0, mul_one,
        Nat.add_sub_cancel, ← iteratedDeriv_succ']
    · intro i hi hi1
      rcases i with _ | _ | k
      · simp
      · exact absurd rfl hi1
      · have hid0 : iteratedDeriv (k + 2) (id : ℂ → ℂ) 0 = 0 := by
          rw [iteratedDeriv_succ', funext deriv_id, iteratedDeriv_const,
            ite_eq_right (Nat.succ_ne_zero k)]
        rw [hid0, mul_zero, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot

private lemma qExpansion_normalizedDerivOfComplex {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ ofComplex) 1) (hfhol : MDiff f)
    (hfbdd : IsBoundedAtImInfty f) :
    qExpansion 1 (Derivative.normalizedDerivOfComplex f) =
      qDerivPowerSeries ℂ (qExpansion 1 f) := by
  have han : AnalyticAt ℂ (cuspFunction 1 f) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hfper hfhol hfbdd
  have hev :
      cuspFunction 1 (Derivative.normalizedDerivOfComplex f) =ᶠ[𝓝[≠] (0 : ℂ)]
        fun q ↦ q * deriv (cuspFunction 1 f) q := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with q hq hball
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hq
    rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq]
    set z₀ : ℂ := Function.Periodic.invQParam 1 q
    have him : 0 < z₀.im :=
      Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos (mem_ball_zero_iff.mp hball) hq
    let τ₀ : ℍ := ⟨z₀, him⟩
    have hof : ofComplex z₀ = τ₀ := ofComplex_apply_of_im_pos him
    rw [hof]
    have hloc :
        (f ∘ ofComplex) =ᶠ[𝓝 z₀] fun w ↦ cuspFunction 1 f (Function.Periodic.qParam 1 w) := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds him] with w hw
      have hqw := UpperHalfPlane.eq_cuspFunction ⟨w, hw⟩ one_ne_zero hfper
      simpa [ofComplex_apply_of_im_pos hw] using hqw.symm
    have hqp_eq : Function.Periodic.qParam 1 z₀ = q :=
      Function.Periodic.qParam_right_inv one_ne_zero hq
    have hd_cusp : HasDerivAt (cuspFunction 1 f) (deriv (cuspFunction 1 f) q)
        (Function.Periodic.qParam 1 z₀) := by
      rw [hqp_eq]
      exact (UpperHalfPlane.differentiableAt_cuspFunction one_pos hfper hfhol hfbdd
        (mem_ball_zero_iff.mp hball)).hasDerivAt
    have hd_q : HasDerivAt (Function.Periodic.qParam 1) (2 * π * I * q) z₀ := by
      have heq_q : Function.Periodic.qParam 1 = fun w : ℂ ↦ cexp ((2 * π * I) * w) := by
        ext w; simp [Function.Periodic.qParam]
      rw [heq_q, ← hqp_eq]
      simpa [Function.Periodic.qParam, mul_comm] using
        ((hasDerivAt_id z₀).const_mul (2 * (π : ℂ) * I)).cexp
    have hderiv_f : deriv (f ∘ ofComplex) z₀ = deriv (cuspFunction 1 f) q * (2 * π * I * q) :=
      ((hd_cusp.comp z₀ hd_q).congr_of_eventuallyEq hloc).deriv
    have h2piI : (2 * (π : ℂ) * I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    change (2 * (π : ℂ) * I)⁻¹ * deriv (f ∘ ofComplex) z₀ = q * deriv (cuspFunction 1 f) q
    rw [hderiv_f]
    field_simp [h2piI]
  have hcont : ContinuousAt (fun q : ℂ ↦ q * deriv (cuspFunction 1 f) q) 0 :=
    continuousAt_id.mul han.deriv.continuousAt
  have hnhds := TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt hev hcont
  ext n
  rw [UpperHalfPlane.qExpansion_coeff, hnhds.iteratedDeriv_eq, iteratedDeriv_id_mul_deriv han,
    coeff_qDerivPowerSeries, UpperHalfPlane.qExpansion_coeff]
  ring

/-- Formal Ramanujan identity $\mathrm{D} E_2 = (E_2^2 - E_4) / 12$ in $\mathbb{Q}\llbracket X
\rrbracket$. -/
theorem qDerivPowerSeries_eisensteinSeriesQ_one :
    qDerivPowerSeries ℚ (PaperLib.PowerSeries.eisensteinSeriesQ ℚ 1) =
      (12⁻¹ : ℚ) •
        (PaperLib.PowerSeries.eisensteinSeriesQ ℚ 1 ^ 2 -
          PaperLib.PowerSeries.eisensteinSeriesQ ℚ 2) := by
  let φ : ℚ →+* ℂ := algebraMap ℚ ℂ
  have hinj : Function.Injective (PowerSeries.map φ) := fun a b h ↦ by
    ext n; exact φ.injective (by simpa using congrArg (PowerSeries.coeff n) h)
  apply hinj
  rw [map_qDerivPowerSeries, ← qExpansion_E2_eq_map_eisensteinSeriesQ,
    ← qExpansion_normalizedDerivOfComplex periodic_E2_comp_ofComplex E2_mdifferentiable
      EisensteinSeries.isBoundedAtImInfty_E2,
    Derivative.normalizedDerivOfComplex_E₂]
  rcases evalE₂E₄E₆_qExpansion_props
      ((12⁻¹ : ℂ) • (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1)) with ⟨_, _, _, hq⟩
  have hfn :
      ModularForm.evalE₂E₄E₆ ((12⁻¹ : ℂ) • (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1)) =
        (12⁻¹ : ℂ) • (E2 ^ 2 - ⇑E₄) := by simp
  rw [← hfn, hq]
  simp [φ, qExpansion_E2_eq_map_eisensteinSeriesQ, qExpansion_E₄_eq_map_eisensteinSeriesQ,
    Algebra.smul_def]

/-- Formal Ramanujan identity $\mathrm{D} E_4 = (E_2 E_4 - E_6) / 3$ in $\mathbb{Q}\llbracket X
\rrbracket$. -/
theorem qDerivPowerSeries_eisensteinSeriesQ_two :
    qDerivPowerSeries ℚ (PaperLib.PowerSeries.eisensteinSeriesQ ℚ 2) =
      (3⁻¹ : ℚ) •
        (PaperLib.PowerSeries.eisensteinSeriesQ ℚ 1 *
          PaperLib.PowerSeries.eisensteinSeriesQ ℚ 2 -
          PaperLib.PowerSeries.eisensteinSeriesQ ℚ 3) := by
  let φ : ℚ →+* ℂ := algebraMap ℚ ℂ
  have hinj : Function.Injective (PowerSeries.map φ) := fun a b h ↦ by
    ext n; exact φ.injective (by simpa using congrArg (PowerSeries.coeff n) h)
  apply hinj
  rw [map_qDerivPowerSeries, ← qExpansion_E₄_eq_map_eisensteinSeriesQ,
    ← qExpansion_normalizedDerivOfComplex
      (SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL)
      E₄.holo' isBoundedAtImInfty_E₄,
    Derivative.normalizedDerivOfComplex_E₄]
  rcases evalE₂E₄E₆_qExpansion_props
      ((3⁻¹ : ℂ) • (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2)) with ⟨_, _, _, hq⟩
  have hfn :
      ModularForm.evalE₂E₄E₆
          ((3⁻¹ : ℂ) • (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2)) =
        (3⁻¹ : ℂ) • (E2 * ⇑E₄ - ⇑E₆) := by simp
  rw [← hfn, hq]
  simp [φ, qExpansion_E2_eq_map_eisensteinSeriesQ, qExpansion_E₄_eq_map_eisensteinSeriesQ,
    qExpansion_E₆_eq_map_eisensteinSeriesQ, Algebra.smul_def]

/-- Formal Ramanujan identity $\mathrm{D} E_6 = (E_2 E_6 - E_4^2) / 2$ in $\mathbb{Q}\llbracket X
\rrbracket$. -/
theorem qDerivPowerSeries_eisensteinSeriesQ_three :
    qDerivPowerSeries ℚ (PaperLib.PowerSeries.eisensteinSeriesQ ℚ 3) =
      (2⁻¹ : ℚ) •
        (PaperLib.PowerSeries.eisensteinSeriesQ ℚ 1 *
          PaperLib.PowerSeries.eisensteinSeriesQ ℚ 3 -
          PaperLib.PowerSeries.eisensteinSeriesQ ℚ 2 ^ 2) := by
  let φ : ℚ →+* ℂ := algebraMap ℚ ℂ
  have hinj : Function.Injective (PowerSeries.map φ) := fun a b h ↦ by
    ext n; exact φ.injective (by simpa using congrArg (PowerSeries.coeff n) h)
  apply hinj
  rw [map_qDerivPowerSeries, ← qExpansion_E₆_eq_map_eisensteinSeriesQ,
    ← qExpansion_normalizedDerivOfComplex
      (SlashInvariantFormClass.periodic_comp_ofComplex E₆ one_mem_strictPeriods_SL)
      E₆.holo' isBoundedAtImInfty_E₆,
    Derivative.normalizedDerivOfComplex_E₆]
  rcases evalE₂E₄E₆_qExpansion_props
      ((2⁻¹ : ℂ) • (MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2)) with ⟨_, _, _, hq⟩
  have hfn :
      ModularForm.evalE₂E₄E₆
          ((2⁻¹ : ℂ) • (MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2)) =
        (2⁻¹ : ℂ) • (E2 * ⇑E₆ - ⇑E₄ ^ 2) := by simp
  rw [← hfn, hq]
  simp [φ, qExpansion_E2_eq_map_eisensteinSeriesQ, qExpansion_E₄_eq_map_eisensteinSeriesQ,
    qExpansion_E₆_eq_map_eisensteinSeriesQ, Algebra.smul_def]

private lemma eisensteinSeriesQ_one_eq_smul_reNorm :
    PaperLib.PowerSeries.eisensteinSeriesQ ℚ 1 = (-24 : ℚ) • reNormEisensteinQ 1 := by
  rw [eisensteinSeriesQ_eq_inv_bernoulliEisensteinConst_mul 1, bernoulliEisensteinConst_one,
    Algebra.smul_def, PowerSeries.C_eq_algebraMap]
  norm_num

private lemma eisensteinSeriesQ_two_eq_smul_reNorm :
    PaperLib.PowerSeries.eisensteinSeriesQ ℚ 2 = (1440 : ℚ) • reNormEisensteinQ 2 := by
  rw [eisensteinSeriesQ_eq_inv_bernoulliEisensteinConst_mul 2, bernoulliEisensteinConst_two,
    Algebra.smul_def, PowerSeries.C_eq_algebraMap]
  norm_num

private lemma eisensteinSeriesQ_three_eq_smul_reNorm :
    PaperLib.PowerSeries.eisensteinSeriesQ ℚ 3 = (-60480 : ℚ) • reNormEisensteinQ 3 := by
  rw [eisensteinSeriesQ_eq_inv_bernoulliEisensteinConst_mul 3, bernoulliEisensteinConst_three,
    Algebra.smul_def, PowerSeries.C_eq_algebraMap]
  norm_num

/-- Renormalized Ramanujan identity $\mathrm{D} G_2 = -2 G_2^2 + 5 G_4$. -/
theorem qDerivPowerSeries_reNormEisensteinQ_one :
    qDerivPowerSeries ℚ (reNormEisensteinQ 1) =
      (-2 : ℚ) • reNormEisensteinQ 1 ^ 2 + (5 : ℚ) • reNormEisensteinQ 2 := by
  have hG2 :
      reNormEisensteinQ 1 = (-1 / 24 : ℚ) • PaperLib.PowerSeries.eisensteinSeriesQ ℚ 1 := by
    rw [reNormEisensteinQ_eq_bernoulliEisensteinConst_mul 1, bernoulliEisensteinConst_one,
      Algebra.smul_def, PowerSeries.C_eq_algebraMap]
  conv_lhs =>
    rw [hG2, Derivation.map_smul, qDerivPowerSeries_eisensteinSeriesQ_one,
      eisensteinSeriesQ_one_eq_smul_reNorm, eisensteinSeriesQ_two_eq_smul_reNorm, smul_pow]
  ext n
  simp only [map_add, map_sub, PowerSeries.coeff_smul, smul_eq_mul]
  ring

/-- Renormalized Ramanujan identity $\mathrm{D} G_4 = -8 G_2 G_4 + 14 G_6$. -/
theorem qDerivPowerSeries_reNormEisensteinQ_two :
    qDerivPowerSeries ℚ (reNormEisensteinQ 2) =
      (-8 : ℚ) • (reNormEisensteinQ 1 * reNormEisensteinQ 2) +
        (14 : ℚ) • reNormEisensteinQ 3 := by
  have hG4 :
      reNormEisensteinQ 2 = (1 / 1440 : ℚ) • PaperLib.PowerSeries.eisensteinSeriesQ ℚ 2 := by
    rw [reNormEisensteinQ_eq_bernoulliEisensteinConst_mul 2, bernoulliEisensteinConst_two,
      Algebra.smul_def, PowerSeries.C_eq_algebraMap]
  conv_lhs =>
    rw [hG4, Derivation.map_smul, qDerivPowerSeries_eisensteinSeriesQ_two,
      eisensteinSeriesQ_one_eq_smul_reNorm, eisensteinSeriesQ_two_eq_smul_reNorm,
      eisensteinSeriesQ_three_eq_smul_reNorm, smul_mul_smul_comm]
  ext n
  simp only [map_add, map_sub, PowerSeries.coeff_smul, smul_eq_mul]
  ring

/-- Renormalized Ramanujan identity $\mathrm{D} G_6 = -12 G_2 G_6 + \frac{120}{7} G_4^2$. -/
theorem qDerivPowerSeries_reNormEisensteinQ_three :
    qDerivPowerSeries ℚ (reNormEisensteinQ 3) =
      (-12 : ℚ) • (reNormEisensteinQ 1 * reNormEisensteinQ 3) +
        (120 / 7 : ℚ) • reNormEisensteinQ 2 ^ 2 := by
  have hG6 :
      reNormEisensteinQ 3 = (-1 / 60480 : ℚ) • PaperLib.PowerSeries.eisensteinSeriesQ ℚ 3 := by
    rw [reNormEisensteinQ_eq_bernoulliEisensteinConst_mul 3, bernoulliEisensteinConst_three,
      Algebra.smul_def, PowerSeries.C_eq_algebraMap]
  conv_lhs =>
    rw [hG6, Derivation.map_smul, qDerivPowerSeries_eisensteinSeriesQ_three,
      eisensteinSeriesQ_one_eq_smul_reNorm, eisensteinSeriesQ_two_eq_smul_reNorm,
      eisensteinSeriesQ_three_eq_smul_reNorm, smul_mul_smul_comm, smul_pow]
  ext n
  simp only [map_add, map_sub, PowerSeries.coeff_smul, smul_eq_mul]
  ring

private lemma qDerivPowerSeries_mem_quasimodularQAlg {f : ℚ⟦X⟧} (hf : f ∈ quasimodularQAlg) :
    qDerivPowerSeries ℚ f ∈ quasimodularQAlg := by
  suffices h : ∀ P : MvPolynomial (Fin 3) ℚ,
      qDerivPowerSeries ℚ (mvPolyEquivQuasimodularG P : ℚ⟦X⟧) ∈ quasimodularQAlg by
    obtain ⟨P, hP⟩ := mvPolyEquivQuasimodularG.surjective ⟨f, hf⟩
    have hf_eq : f = (mvPolyEquivQuasimodularG P : ℚ⟦X⟧) := congrArg Subtype.val hP.symm
    rw [hf_eq]; exact h P
  intro P
  induction P using MvPolynomial.induction_on with
  | C q =>
    rw [coe_mvPolyEquivQuasimodularG, MvPolynomial.aeval_C, Derivation.map_algebraMap]
    exact Subalgebra.zero_mem _
  | add P₁ P₂ ih₁ ih₂ =>
    rw [map_add, Subalgebra.coe_add, map_add]; exact Subalgebra.add_mem _ ih₁ ih₂
  | mul_X P i ih =>
    rw [map_mul, Subalgebra.coe_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    refine Subalgebra.add_mem _ (Subalgebra.mul_mem _ (mvPolyEquivQuasimodularG P).2 ?_)
      (Subalgebra.mul_mem _ (mvPolyEquivQuasimodularG (MvPolynomial.X i)).2 ih)
    fin_cases i <;> dsimp
    · rw [mvPolyEquivQuasimodularG_X_zero, coe_reNormEisensteinSeries,
        qDerivPowerSeries_reNormEisensteinQ_one]
      exact Subalgebra.add_mem _
        (Subalgebra.smul_mem _
          (Subalgebra.pow_mem _ (reNormEisensteinQ_mem_quasimodularQAlg 1) 2) _)
        (Subalgebra.smul_mem _ (reNormEisensteinQ_mem_quasimodularQAlg 2) _)
    · rw [mvPolyEquivQuasimodularG_X_one, coe_reNormEisensteinSeries,
        qDerivPowerSeries_reNormEisensteinQ_two]
      exact Subalgebra.add_mem _
        (Subalgebra.smul_mem _ (Subalgebra.mul_mem _ (reNormEisensteinQ_mem_quasimodularQAlg 1)
          (reNormEisensteinQ_mem_quasimodularQAlg 2)) _)
        (Subalgebra.smul_mem _ (reNormEisensteinQ_mem_quasimodularQAlg 3) _)
    · rw [mvPolyEquivQuasimodularG_X_two, coe_reNormEisensteinSeries,
        qDerivPowerSeries_reNormEisensteinQ_three]
      exact Subalgebra.add_mem _
        (Subalgebra.smul_mem _ (Subalgebra.mul_mem _ (reNormEisensteinQ_mem_quasimodularQAlg 1)
          (reNormEisensteinQ_mem_quasimodularQAlg 3)) _)
        (Subalgebra.smul_mem _
          (Subalgebra.pow_mem _ (reNormEisensteinQ_mem_quasimodularQAlg 2) 2) _)

/-- The Euler $q$-derivation $\mathrm{D} = q \frac{d}{dq}$ restricted to $\mathcal{M}$. -/
def qDerivDerivation : Derivation ℚ ↥quasimodularQAlg ↥quasimodularQAlg where
  toFun f := ⟨qDerivPowerSeries ℚ f.1, qDerivPowerSeries_mem_quasimodularQAlg f.2⟩
  map_add' f g := Subtype.ext (map_add (qDerivPowerSeries ℚ) f.1 g.1)
  map_smul' r f := Subtype.ext (Derivation.map_smul (qDerivPowerSeries ℚ) r f.1)
  map_one_eq_zero' := Subtype.ext (Derivation.map_one_eq_zero (qDerivPowerSeries ℚ))
  leibniz' f g := Subtype.ext ((qDerivPowerSeries ℚ).leibniz f.1 g.1)

/-- Underlying power series of `qDerivDerivation f`. -/
theorem qDerivDerivation_def (f : ↥quasimodularQAlg) :
    (qDerivDerivation f : ℚ⟦X⟧) = qDerivPowerSeries ℚ f.1 := by
  rw [qDerivDerivation]; rfl

@[simp, grind =]
theorem coe_qDerivDerivation (f : ↥quasimodularQAlg) :
    (qDerivDerivation f : ℚ⟦X⟧) = qDerivPowerSeries ℚ f.1 :=
  qDerivDerivation_def f

/-- The weight derivation $\mathrm{W}$ on $\mathcal{M}$ sending $G_{2j} \mapsto 2j G_{2j}$ for
$j = 1, 2, 3$. -/
def weightDerivation : Derivation ℚ ↥quasimodularQAlg ↥quasimodularQAlg :=
  SymDerivation.transportDerivation mvPolyEquivQuasimodularG
    (MvPolynomial.mkDerivation ℚ
      ![(2 : ℚ) • MvPolynomial.X 0, (4 : ℚ) • MvPolynomial.X 1, (6 : ℚ) • MvPolynomial.X 2])

/-- Unfolding identity for `QuasimodularSeries.weightDerivation`. -/
theorem weightDerivation_def :
    weightDerivation =
      SymDerivation.transportDerivation mvPolyEquivQuasimodularG
        (MvPolynomial.mkDerivation ℚ
          ![(2 : ℚ) • MvPolynomial.X 0,
            (4 : ℚ) • MvPolynomial.X 1,
            (6 : ℚ) • MvPolynomial.X 2]) := by
  rw [weightDerivation]

@[simp, grind =]
theorem weightDerivation_G₂ :
    weightDerivation (reNormEisensteinSeries 1) = (2 : ℚ) • reNormEisensteinSeries 1 := by
  rw [← mvPolyEquivQuasimodularG_X_zero, weightDerivation_def,
    SymDerivation.transportDerivation_apply, AlgEquiv.symm_apply_apply]
  simp

@[simp, grind =]
theorem weightDerivation_G₄ :
    weightDerivation (reNormEisensteinSeries 2) = (4 : ℚ) • reNormEisensteinSeries 2 := by
  rw [← mvPolyEquivQuasimodularG_X_one, weightDerivation_def,
    SymDerivation.transportDerivation_apply, AlgEquiv.symm_apply_apply]
  simp

@[simp, grind =]
theorem weightDerivation_G₆ :
    weightDerivation (reNormEisensteinSeries 3) = (6 : ℚ) • reNormEisensteinSeries 3 := by
  rw [← mvPolyEquivQuasimodularG_X_two, weightDerivation_def,
    SymDerivation.transportDerivation_apply, AlgEquiv.symm_apply_apply]
  simp

private lemma derivation_X_pow_eq_smul
    (d : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ))
    (i : Fin 3) (w : ℚ) (hX : d (MvPolynomial.X i) = w • MvPolynomial.X i) (n : ℕ) :
    d (MvPolynomial.X i ^ n) = MvPolynomial.C (w * (n : ℚ)) * MvPolynomial.X i ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Derivation.leibniz, ih, hX, MvPolynomial.smul_eq_C_mul, smul_eq_mul,
      smul_eq_mul, Nat.cast_add, Nat.cast_one, mul_add, mul_one, map_add]
    ring

/-- On every homogeneous element $f \in \mathcal{M}_k$, $\mathrm{W}(f) = k \cdot f$. -/
theorem weightDerivation_eq_of_mem_weightSubmodule {k : ℕ} {f : ↥quasimodularQAlg}
    (hf : f ∈ quasimodularWeightSubmodule k) :
    weightDerivation f = (k : ℚ) • f := by
  rw [mem_quasimodularWeightSubmodule_iff] at hf
  rw [weightDerivation_def, SymDerivation.transportDerivation_apply]
  set P : MvPolynomial (Fin 3) ℚ := mvPolyEquivQuasimodularG.symm f
  let d₀ : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) :=
    MvPolynomial.mkDerivation ℚ
      ![(2 : ℚ) • MvPolynomial.X 0, (4 : ℚ) • MvPolynomial.X 1, (6 : ℚ) • MvPolynomial.X 2]
  suffices d₀ P = (k : ℚ) • P by
    change mvPolyEquivQuasimodularG (d₀ P) = (k : ℚ) • f
    rw [this, map_smul, AlgEquiv.apply_symm_apply]
  have hP := MvPolynomial.support_sum_monomial_coeff P
  conv_lhs => rw [← hP]
  conv_rhs => rw [← hP]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hwt : 2 * e 0 + 4 * e 1 + 6 * e 2 = k := by
    have h := hf (MvPolynomial.mem_support_iff.mp he)
    simpa [Finsupp.weight_eq_sum, Fin.sum_univ_three, mul_comm] using h
  have hmon :
      MvPolynomial.monomial e (P.coeff e) =
        P.coeff e • (MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1 * MvPolynomial.X 2 ^ e 2) := by
    ext m
    rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_monomial]
    have hprod :
        (MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1 * MvPolynomial.X 2 ^ e 2 :
            MvPolynomial (Fin 3) ℚ) =
          MvPolynomial.monomial e 1 := by
      have he_eq :
          e = Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) + Finsupp.single 2 (e 2) := by
        ext i; fin_cases i <;> simp
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul,
        MvPolynomial.monomial_mul_monomial, one_mul, ← he_eq]
    rw [hprod, MvPolynomial.coeff_monomial]
    split_ifs <;> simp
  rw [hmon, Derivation.map_smul, smul_comm (k : ℚ)]
  congr 1
  rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    derivation_X_pow_eq_smul d₀ 0 2 (by simp [d₀]) (e 0),
    derivation_X_pow_eq_smul d₀ 1 4 (by simp [d₀]) (e 1),
    derivation_X_pow_eq_smul d₀ 2 6 (by simp [d₀]) (e 2),
    MvPolynomial.smul_eq_C_mul, ← hwt]
  push_cast
  simp only [map_add, map_mul]
  ring

/-- The lowering derivation $\delta := -\frac{1}{2} \frac{\partial}{\partial G_2}$ on
$\mathcal{M}$. -/
def deltaDerivation : Derivation ℚ ↥quasimodularQAlg ↥quasimodularQAlg :=
  SymDerivation.transportDerivation mvPolyEquivQuasimodularG
    (MvPolynomial.mkDerivation ℚ ![MvPolynomial.C (-1 / 2 : ℚ), 0, 0])

/-- Unfolding identity for `QuasimodularSeries.deltaDerivation`. -/
theorem deltaDerivation_def :
    deltaDerivation =
      SymDerivation.transportDerivation mvPolyEquivQuasimodularG
        (MvPolynomial.mkDerivation ℚ ![MvPolynomial.C (-1 / 2 : ℚ), 0, 0]) := by
  rw [deltaDerivation]

@[simp, grind =]
theorem deltaDerivation_G₂ :
    deltaDerivation (reNormEisensteinSeries 1) = algebraMap ℚ ↥quasimodularQAlg (-1 / 2) := by
  rw [← mvPolyEquivQuasimodularG_X_zero, deltaDerivation_def,
    SymDerivation.transportDerivation_apply, AlgEquiv.symm_apply_apply,
    MvPolynomial.mkDerivation_X, Matrix.cons_val_zero, ← MvPolynomial.algebraMap_eq,
    AlgEquiv.commutes]

@[simp, grind =]
theorem deltaDerivation_G₄ : deltaDerivation (reNormEisensteinSeries 2) = 0 := by
  rw [← mvPolyEquivQuasimodularG_X_one, deltaDerivation_def,
    SymDerivation.transportDerivation_apply, AlgEquiv.symm_apply_apply]
  simp

@[simp, grind =]
theorem deltaDerivation_G₆ : deltaDerivation (reNormEisensteinSeries 3) = 0 := by
  rw [← mvPolyEquivQuasimodularG_X_two, deltaDerivation_def,
    SymDerivation.transportDerivation_apply, AlgEquiv.symm_apply_apply]
  simp

private lemma derivation_quasimodular_ext
    {D₁ D₂ : Derivation ℚ ↥quasimodularQAlg ↥quasimodularQAlg}
    (h1 : D₁ (reNormEisensteinSeries 1) = D₂ (reNormEisensteinSeries 1))
    (h2 : D₁ (reNormEisensteinSeries 2) = D₂ (reNormEisensteinSeries 2))
    (h3 : D₁ (reNormEisensteinSeries 3) = D₂ (reNormEisensteinSeries 3)) :
    D₁ = D₂ := by
  have hp :
      SymDerivation.transportDerivation mvPolyEquivQuasimodularG.symm D₁ =
        SymDerivation.transportDerivation mvPolyEquivQuasimodularG.symm D₂ := by
    refine MvPolynomial.derivation_ext fun i ↦ ?_
    fin_cases i <;> simp [h1, h2, h3]
  refine Derivation.ext fun f ↦ ?_
  have hf := DFunLike.congr_fun hp (mvPolyEquivQuasimodularG.symm f)
  simp only [SymDerivation.transportDerivation_apply, AlgEquiv.symm_symm,
    AlgEquiv.apply_symm_apply] at hf
  exact mvPolyEquivQuasimodularG.symm.injective hf

/-- A triple $(d, w, \delta)$ in a Lie ring satisfies the quasimodular $\mathfrak{sl}_2$-relations
$[w, d] = 2d$, $[w, \delta] = -2\delta$, and $[\delta, d] = w$. -/
structure IsDerivationSl2Triple {L : Type*} [LieRing L] (d w δ : L) : Prop where
  lie_w_d : ⁅w, d⁆ = 2 • d
  lie_w_delta : ⁅w, δ⁆ = -(2 • δ)
  lie_delta_d : ⁅δ, d⁆ = w

/-- Equivalence between `IsDerivationSl2Triple d w δ ∧ w ≠ 0` and Mathlib's
`_root_.IsSl2Triple w d (-δ)`. -/
@[simp]
theorem isDerivationSl2Triple_iff_isSl2Triple {L : Type*} [LieRing L] {d w δ : L} :
    (IsDerivationSl2Triple d w δ ∧ w ≠ 0) ↔ _root_.IsSl2Triple w d (-δ) := by
  constructor
  · rintro ⟨⟨hWD, hWδ, hδD⟩, hW0⟩
    refine ⟨hW0, ?_, hWD, ?_⟩
    · rw [lie_neg, ← lie_skew, neg_neg, hδD]
    · rw [lie_neg, hWδ]; abel
  · rintro ⟨hW0, hDδ, hWD, hWδ⟩
    refine ⟨⟨hWD, ?_, ?_⟩, hW0⟩
    · rw [lie_neg] at hWδ
      have h := congrArg Neg.neg hWδ
      simpa [smul_neg] using h
    · rw [lie_neg, ← lie_skew, neg_neg] at hDδ
      exact hDδ

private lemma qDerivDerivation_G₂ :
    qDerivDerivation (reNormEisensteinSeries 1) =
      (-2 : ℚ) • reNormEisensteinSeries 1 ^ 2 + (5 : ℚ) • reNormEisensteinSeries 2 :=
  Subtype.ext qDerivPowerSeries_reNormEisensteinQ_one

private lemma qDerivDerivation_G₄ :
    qDerivDerivation (reNormEisensteinSeries 2) =
      (-8 : ℚ) • (reNormEisensteinSeries 1 * reNormEisensteinSeries 2) +
        (14 : ℚ) • reNormEisensteinSeries 3 :=
  Subtype.ext qDerivPowerSeries_reNormEisensteinQ_two

private lemma qDerivDerivation_G₆ :
    qDerivDerivation (reNormEisensteinSeries 3) =
      (-12 : ℚ) • (reNormEisensteinSeries 1 * reNormEisensteinSeries 3) +
        (120 / 7 : ℚ) • reNormEisensteinSeries 2 ^ 2 :=
  Subtype.ext qDerivPowerSeries_reNormEisensteinQ_three

/-- **The $\mathfrak{sl}_2$-triple on $\mathcal{M}$**: $(\mathrm{D}, \mathrm{W}, \delta)$ satisfies
$[\mathrm{W}, \mathrm{D}] = 2\mathrm{D}$, $[\mathrm{W}, \delta] = -2\delta$, and
$[\delta, \mathrm{D}] = \mathrm{W}$ with $\mathrm{W} \ne 0$. -/
theorem isDerivationSl2Triple_quasimodular :
    IsDerivationSl2Triple qDerivDerivation weightDerivation deltaDerivation ∧
      weightDerivation ≠ 0 := by
  have hhalf : (2 : ↥quasimodularQAlg) * algebraMap ℚ ↥quasimodularQAlg (-1 / 2) = -1 := by
    rw [← map_ofNat (algebraMap ℚ ↥quasimodularQAlg) 2, ← map_mul]; norm_num
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · refine derivation_quasimodular_ext ?_ ?_ ?_
    · rw [Derivation.commutator_apply, two_smul, add_apply]
      simp only [weightDerivation_G₂, qDerivDerivation_G₂, pow_two, map_add,
        Derivation.map_smul, Derivation.leibniz, smul_eq_mul, weightDerivation_G₄]
      simp only [Algebra.smul_def, map_neg, map_ofNat]; ring
    · rw [Derivation.commutator_apply, two_smul, add_apply]
      simp only [weightDerivation_G₄, qDerivDerivation_G₄, map_add,
        Derivation.map_smul, Derivation.leibniz, smul_eq_mul, weightDerivation_G₂,
        weightDerivation_G₆]
      simp only [Algebra.smul_def, map_neg, map_ofNat]; ring
    · rw [Derivation.commutator_apply, two_smul, add_apply]
      simp only [weightDerivation_G₆, qDerivDerivation_G₆, pow_two, map_add,
        Derivation.map_smul, Derivation.leibniz, smul_eq_mul, weightDerivation_G₂,
        weightDerivation_G₄]
      simp only [Algebra.smul_def, map_neg, map_ofNat]; ring
  · refine derivation_quasimodular_ext ?_ ?_ ?_
    · rw [Derivation.commutator_apply, neg_apply, two_smul, add_apply]
      simp only [deltaDerivation_G₂, weightDerivation_G₂, Derivation.map_algebraMap,
        Derivation.map_smul]
      simp only [Algebra.smul_def, map_ofNat]; ring
    · simp [Derivation.commutator_apply]
    · simp [Derivation.commutator_apply]
  · refine derivation_quasimodular_ext ?_ ?_ ?_
    · rw [Derivation.commutator_apply]
      simp only [qDerivDerivation_G₂, deltaDerivation_G₂, weightDerivation_G₂, pow_two,
        map_add, Derivation.map_smul, Derivation.leibniz, smul_eq_mul, deltaDerivation_G₄,
        Derivation.map_algebraMap]
      simp only [Algebra.smul_def, map_neg, map_ofNat, mul_zero, add_zero, sub_zero]
      linear_combination -2 * reNormEisensteinSeries 1 * hhalf
    · rw [Derivation.commutator_apply]
      simp only [qDerivDerivation_G₄, deltaDerivation_G₄, weightDerivation_G₄, map_add,
        Derivation.map_smul, Derivation.leibniz, smul_eq_mul, deltaDerivation_G₂,
        deltaDerivation_G₆, map_zero]
      simp only [Algebra.smul_def, map_neg, map_ofNat, mul_zero, add_zero, sub_zero]
      linear_combination -4 * reNormEisensteinSeries 2 * hhalf
    · rw [Derivation.commutator_apply]
      simp only [qDerivDerivation_G₆, deltaDerivation_G₆, weightDerivation_G₆, pow_two,
        map_add, Derivation.map_smul, Derivation.leibniz, smul_eq_mul, deltaDerivation_G₂,
        deltaDerivation_G₄, map_zero]
      simp only [Algebra.smul_def, map_neg, map_ofNat, mul_zero, add_zero, sub_zero]
      linear_combination -6 * reNormEisensteinSeries 3 * hhalf
  · intro h0
    have hG2 := congrArg (fun d ↦ (d (reNormEisensteinSeries 1) : ℚ⟦X⟧).constantCoeff) h0
    rw [weightDerivation_G₂, zero_apply] at hG2
    change PowerSeries.constantCoeff ((2 : ℚ) • reNormEisensteinQ 1) = 0 at hG2
    rw [Algebra.smul_def, ← PowerSeries.C_eq_algebraMap, map_mul, PowerSeries.constantCoeff_C,
      constantCoeff_reNormEisensteinQ, bernoulliEisensteinConst_one] at hG2
    norm_num at hG2

end QuasimodularSeries
