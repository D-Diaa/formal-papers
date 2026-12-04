module

public import PaperLib.NumberTheory.Iwasawa.MahlerMeasureTransform
public import PaperLib.NumberTheory.Iwasawa.SinnottMeasure.AdditiveRationalSeparation
public import PaperLib.NumberTheory.Iwasawa.SinnottMeasure.BernoulliRationalSeries
public import PaperLib.NumberTheory.Iwasawa.SinnottMeasure.FrobeniusBinomialIndependence
public import PaperLib.NumberTheory.Iwasawa.SinnottMeasure.QuadraticPadicIndependence
public import PaperLib.NumberTheory.Iwasawa.SinnottMeasure.RationalMeasureReduction

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Sinnott's Rational-Function Independence Theorem and $\mu = 0$ for Bernoulli Measures

Following W. Sinnott (1984), *On the $\mu$-invariant of the $\Gamma$-transform of a rational
function*, *Invent. Math.* 75, 273–282, and S. Lang (1990), *Cyclotomic Fields I and II*,
GTM 121, Springer, Ch. 4 and Ch. 16, this headline module synthesizes the algebraic proof of
$\mu = 0$ for linear combinations of multiplicatively dilated rational-function $p$-adic measures:

1. **Additive rational separation and linear independence in `LaurentSeries k`**: combining
   Sinnott–Mahler algebraic independence of $\{t^{\alpha_i}\}$ with multivariate rational
   separation over characteristic-$p$ fields $k$ (including `ZMod p`).
2. **Exact $\mu$-invariant theorem on $O\llbracket X \rrbracket$ and $D(\mathbb{Z}_p,
   \mathbb{Z}_p)$**: reducing `rationalDilationSeries R α` to `ratFuncEval _ R.toResidueRatFunc`,
   deducing residue linear independence, `seriesMu = min v_O(c_i)`, and `seriesMu = 0`.
3. **Bernoulli specializations**: regularized (`bernoulliRationalMeasure`), unit-restricted
   (`bernoulliUnitMeasure`, with $\psi_p(F_c) = F_c$), and Dirichlet-twisted
   (`dirichletBernoulliPair`, constant term $-B_{1, \chi}$).
4. **Unconditional rank-$2$ witnesses and sharpness**: `quadIndepPair p` uniformly for all primes
   $p \ge 2$, concrete witnesses at $p = 2, 3$, and sharpness at `![1, 1]`, `![1, p]`, and $c = 1$.

## Main declarations

* `Iwasawa.sinnott_sum_ratFunc_charPBinomLaurent_mem_range_iff`,
  `Iwasawa.sinnott_sum_smul_ratFunc_charPBinomLaurent_eq_zero_iff`,
  `Iwasawa.sinnott_linearIndependent_ratFunc_charPBinomLaurent`,
  `Iwasawa.sinnott_linearIndependent_frobeniusDiff_charPBinomLaurent`.
* `Iwasawa.rationalDilationSeries`, `Iwasawa.rationalDilationSeries_map_residue_coe_laurentSeries`,
  `Iwasawa.sinnott_residue_linearIndependent_rationalDilationSeries`,
  `Iwasawa.sinnott_coe_seriesMu_sum_rationalDilationSeries`,
  `Iwasawa.sinnott_seriesMu_eq_zero_of_exists_isUnit`, `Iwasawa.rationalDilationMeasure`,
  `Iwasawa.sinnott_measure_seriesMu_eq_zero_of_exists_isUnit`,
  `Iwasawa.sinnott_measureSeriesMu_eq_zero_of_exists_isUnit`.
* `Iwasawa.bernoulliRationalPair`, `Iwasawa.bernoulliRationalMeasure`,
  `Iwasawa.sinnott_bernoulliRational_seriesMu_eq_zero`, `Iwasawa.bernoulliUnitPair`,
  `Iwasawa.bernoulliUnitMeasure`, `Iwasawa.bernoulliUnitPair_toSeries_eq_unitSeriesProj`,
  `Iwasawa.sinnott_bernoulliUnit_seriesMu_eq_zero`, `Iwasawa.dirichletBernoulliPair`,
  `Iwasawa.sinnott_dirichletBernoulli_single_seriesMu_eq_zero`,
  `Iwasawa.sinnott_dirichletBernoulli_seriesMu_eq_zero`.
* `Iwasawa.sinnott_rankTwo_bernoulli_mu_eq_zero`,
  `Iwasawa.sinnott_rankTwo_bernoulliUnit_mu_eq_zero`,
  `Iwasawa.sinnott_rankTwo_bernoulli_dyadic_witness`,
  `Iwasawa.sinnott_rankTwo_bernoulli_ternary_witness`,
  `Iwasawa.sinnott_rankTwo_quadCharModThree_dyadic_witness`,
  `Iwasawa.not_sinnott_mu_zero_dependent_unit_weights`,
  `Iwasawa.not_sinnott_separation_one_prime_exponents`,
  `Iwasawa.not_sinnott_nonzero_bernoulliRational_one`.

*
  (`\label{sec:sinnott-rational-independence}`), W. Sinnott (1984), *Invent. Math.* 75, 273–282,
  and S. Lang (1990), *Cyclotomic Fields I and II*, GTM 121, Ch. 4 and Ch. 16.
-/

@[expose] public section

open scoped AbstractMeasure Polynomial PowerSeries

namespace Iwasawa

/-! ### 1. Sinnott's Additive Rational Separation and Independence in `LaurentSeries k` -/

section LaurentRationalIndependence

variable {p : ℕ} [Fact p.Prime]

/-- **Multivariate Additive Rational Separation in $k((t - 1))$** (Sinnott 1984, Lemma 2.1): for
$\mathbb{Q}$-linearly independent $(\alpha_i)_{i \in \iota} \subseteq \mathbb{Z}_p$,
$\sum_{i \in s} R_i(t^{\alpha_i}) \in k$ iff every $R_i$ ($i \in s$) is constant. -/
theorem sinnott_sum_ratFunc_charPBinomLaurent_mem_range_iff {k : Type*} [Field k] [CharP k p]
    {ι : Type*} {α : ι → ℤ_[p]} (hα : LinearIndependent ℚ (fun i ↦ (α i : ℚ_[p])))
    (s : Finset ι) (R : ι → RatFunc k) :
    (∑ i ∈ s, RationalSeparation.ratFuncEval
        ((FrobeniusBinomial.algebraicIndependent_charPBinomLaurent p k α hα).transcendental i)
        (R i)) ∈ Set.range (algebraMap k (LaurentSeries k)) ↔
      ∀ i ∈ s, R i ∈ Set.range RatFunc.C :=
  RationalSeparation.sum_ratFuncEval_mem_range_iff
    (FrobeniusBinomial.algebraicIndependent_charPBinomLaurent p k α hα) s R

theorem sinnott_sum_ratFunc_charPBinomLaurent_eq_zero_iff {k : Type*} [Field k] [CharP k p]
    {ι : Type*} {α : ι → ℤ_[p]} (hα : LinearIndependent ℚ (fun i ↦ (α i : ℚ_[p])))
    (s : Finset ι) (R : ι → RatFunc k) :
    (∑ i ∈ s, RationalSeparation.ratFuncEval
        ((FrobeniusBinomial.algebraicIndependent_charPBinomLaurent p k α hα).transcendental i)
        (R i)) = 0 ↔
      ∃ a : ι → k, (∀ i ∈ s, R i = RatFunc.C (a i)) ∧ ∑ i ∈ s, a i = 0 :=
  RationalSeparation.sum_ratFuncEval_eq_zero_iff
    (FrobeniusBinomial.algebraicIndependent_charPBinomLaurent p k α hα) s R

private lemma laurent_algebraMap_mul_eq_smul {k : Type*} [Field k] (c : k)
    (x : LaurentSeries k) :
    algebraMap k (LaurentSeries k) c * x = c • x := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_mul_eq_smul]

/-- **Sinnott's Inhomogeneous Vanishing Criterion in $k((t - 1))$** (Sinnott 1984, Theorem 2.1). -/
theorem sinnott_sum_smul_ratFunc_charPBinomLaurent_eq_zero_iff {k : Type*} [Field k] [CharP k p]
    {ι : Type*} {α : ι → ℤ_[p]} (hα : LinearIndependent ℚ (fun i ↦ (α i : ℚ_[p])))
    {R : RatFunc k} (hR : R ∉ Set.range RatFunc.C) (s : Finset ι) (c : ι → k) (c₀ : k) :
    (∑ i ∈ s, c i • RationalSeparation.ratFuncEval
        ((FrobeniusBinomial.algebraicIndependent_charPBinomLaurent p k α hα).transcendental i) R) +
        algebraMap k (LaurentSeries k) c₀ = 0 ↔
      c₀ = 0 ∧ ∀ i ∈ s, c i = 0 := by
  have h := RationalSeparation.sum_smul_ratFuncEval_eq_zero_iff
    (FrobeniusBinomial.algebraicIndependent_charPBinomLaurent p k α hα) hR s c c₀
  have hsum :
      (∑ i ∈ s, c i • RationalSeparation.ratFuncEval
          ((FrobeniusBinomial.algebraicIndependent_charPBinomLaurent p k α hα).transcendental i)
          R) =
        ∑ i ∈ s, algebraMap k (LaurentSeries k) (c i) * RationalSeparation.ratFuncEval
          ((FrobeniusBinomial.algebraicIndependent_charPBinomLaurent p k α hα).transcendental i)
          R :=
    Finset.sum_congr rfl fun i _ ↦ (laurent_algebraMap_mul_eq_smul (c i) _).symm
  rw [hsum]
  exact h

/-- **Sinnott's Linear Independence Theorem in $k((t - 1))$** for $R \notin k$. -/
theorem sinnott_linearIndependent_ratFunc_charPBinomLaurent {k : Type*} [Field k] [CharP k p]
    {ι : Type*} {α : ι → ℤ_[p]} (hα : LinearIndependent ℚ (fun i ↦ (α i : ℚ_[p])))
    {R : RatFunc k} (hR : R ∉ Set.range RatFunc.C) :
    LinearIndependent k (fun i : ι ↦ RationalSeparation.ratFuncEval
      ((FrobeniusBinomial.algebraicIndependent_charPBinomLaurent p k α hα).transcendental i)
      R) := by
  rw [linearIndependent_iff']
  intro s c hsum
  have h0 :
      (∑ i ∈ s, c i • RationalSeparation.ratFuncEval
          ((FrobeniusBinomial.algebraicIndependent_charPBinomLaurent p k α hα).transcendental i)
          R) + algebraMap k (LaurentSeries k) 0 = 0 := by
    rw [map_zero, add_zero, hsum]
  exact ((sinnott_sum_smul_ratFunc_charPBinomLaurent_eq_zero_iff hα hR s c 0).mp h0).2

theorem sinnott_linearIndependent_optionElim_one_ratFunc_charPBinomLaurent {k : Type*} [Field k]
    [CharP k p] {ι : Type*} {α : ι → ℤ_[p]} (hα : LinearIndependent ℚ (fun i ↦ (α i : ℚ_[p])))
    {R : RatFunc k} (hR : R ∉ Set.range RatFunc.C) :
    LinearIndependent k (fun o : Option ι ↦ o.elim (1 : LaurentSeries k)
      (fun i ↦ RationalSeparation.ratFuncEval
        ((FrobeniusBinomial.algebraicIndependent_charPBinomLaurent p k α hα).transcendental i)
        R)) := by
  rw [linearIndependent_option]
  refine ⟨sinnott_linearIndependent_ratFunc_charPBinomLaurent hα hR, ?_⟩
  intro hmem
  obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  simp only [Function.comp_apply, Option.elim_some, Option.elim_none] at hf
  have hzero :
      (∑ i ∈ f.support, f i • RationalSeparation.ratFuncEval
          ((FrobeniusBinomial.algebraicIndependent_charPBinomLaurent p k α hα).transcendental i)
          R) + algebraMap k (LaurentSeries k) (-1) = 0 := by
    change f.sum (fun i a ↦ a • RationalSeparation.ratFuncEval
      ((FrobeniusBinomial.algebraicIndependent_charPBinomLaurent p k α hα).transcendental i) R) +
      algebraMap k (LaurentSeries k) (-1) = 0
    rw [hf, map_neg, map_one, add_neg_cancel]
  exact neg_ne_zero.mpr one_ne_zero
    ((sinnott_sum_smul_ratFunc_charPBinomLaurent_eq_zero_iff hα hR f.support f (-1)).mp hzero).1

/-- **Frobenius-Difference Linear Independence in $k((t - 1))$**: for $R \notin k$,
$\{(R - R^p)(t^{\alpha_i})\}_{i \in \iota}$ is $k$-linearly independent. -/
theorem sinnott_linearIndependent_frobeniusDiff_charPBinomLaurent {k : Type*} [Field k] [CharP k p]
    {ι : Type*} {α : ι → ℤ_[p]} (hα : LinearIndependent ℚ (fun i ↦ (α i : ℚ_[p])))
    {R : RatFunc k} (hR : R ∉ Set.range RatFunc.C) :
    LinearIndependent k (fun i : ι ↦ RationalSeparation.ratFuncEval
      ((FrobeniusBinomial.algebraicIndependent_charPBinomLaurent p k α hα).transcendental i)
      (R - R ^ p)) :=
  sinnott_linearIndependent_ratFunc_charPBinomLaurent hα
    (RationalSeparation.sub_pow_charP_notMem_range_C hR)

theorem sinnott_linearIndependent_sub_pow_charPBinomLaurent {k : Type*} [Field k] [CharP k p]
    {ι : Type*} {α : ι → ℤ_[p]} (hα : LinearIndependent ℚ (fun i ↦ (α i : ℚ_[p])))
    {R : RatFunc k} (hR : R ∉ Set.range RatFunc.C) :
    LinearIndependent k (fun i : ι ↦
      RationalSeparation.ratFuncEval
        ((FrobeniusBinomial.algebraicIndependent_charPBinomLaurent p k α hα).transcendental i) R -
      RationalSeparation.ratFuncEval
        ((FrobeniusBinomial.algebraicIndependent_charPBinomLaurent p k α hα).transcendental i) R ^
          p) := by
  convert sinnott_linearIndependent_frobeniusDiff_charPBinomLaurent hα hR using 2 with i
  rw [map_sub, map_pow]

theorem sinnott_sum_smul_ratFunc_zmod_eq_zero_iff {ι : Type*} {α : ι → ℤ_[p]}
    (hα : LinearIndependent ℚ (fun i ↦ (α i : ℚ_[p]))) {R : RatFunc (ZMod p)}
    (hR : R ∉ Set.range RatFunc.C) (s : Finset ι) (c : ι → ZMod p) (c₀ : ZMod p) :
    (∑ i ∈ s, c i • RationalSeparation.ratFuncEval
        ((FrobeniusBinomial.algebraicIndependent_charPBinomLaurent p (ZMod p) α hα).transcendental
          i) R) + algebraMap (ZMod p) (LaurentSeries (ZMod p)) c₀ = 0 ↔
      c₀ = 0 ∧ ∀ i ∈ s, c i = 0 :=
  sinnott_sum_smul_ratFunc_charPBinomLaurent_eq_zero_iff hα hR s c c₀

theorem sinnott_linearIndependent_ratFunc_zmod {ι : Type*} {α : ι → ℤ_[p]}
    (hα : LinearIndependent ℚ (fun i ↦ (α i : ℚ_[p]))) {R : RatFunc (ZMod p)}
    (hR : R ∉ Set.range RatFunc.C) :
    LinearIndependent (ZMod p) (fun i : ι ↦ RationalSeparation.ratFuncEval
      ((FrobeniusBinomial.algebraicIndependent_charPBinomLaurent p (ZMod p) α hα).transcendental i)
      R) :=
  sinnott_linearIndependent_ratFunc_charPBinomLaurent hα hR

theorem sinnott_linearIndependent_frobeniusDiff_zmod {ι : Type*} {α : ι → ℤ_[p]}
    (hα : LinearIndependent ℚ (fun i ↦ (α i : ℚ_[p]))) {R : RatFunc (ZMod p)}
    (hR : R ∉ Set.range RatFunc.C) :
    LinearIndependent (ZMod p) (fun i : ι ↦ RationalSeparation.ratFuncEval
      ((FrobeniusBinomial.algebraicIndependent_charPBinomLaurent p (ZMod p) α hα).transcendental i)
      (R - R ^ p)) :=
  sinnott_linearIndependent_frobeniusDiff_charPBinomLaurent hα hR

end LaurentRationalIndependence

/-! ### 2. Sinnott's Exact $\mu$-Invariant Theorem for Dilated Series and $\mathbb{Z}_p$-Measures -/

section DilatedRationalSeriesAndMeasures

variable {p : ℕ} [Fact p.Prime]

/-- Formal power-series dilation $F_R\bigl((1 + X)^\alpha - 1\bigr) \in O\llbracket X \rrbracket$
of an $O$-integral rational pair $R = (P, Q)$ by $\alpha \in \mathbb{Z}_p$. -/
noncomputable def rationalDilationSeries {O : Type*} [CommRing O] [Algebra ℤ_[p] O]
    (R : RationalReduction.IntegralRationalPair O) (α : ℤ_[p]) : O⟦X⟧ :=
  R.toSeries.subst (CoordInvariance.binomCoord O α)

theorem rationalDilationSeries_def {O : Type*} [CommRing O] [Algebra ℤ_[p] O]
    (R : RationalReduction.IntegralRationalPair O) (α : ℤ_[p]) :
    rationalDilationSeries R α = R.toSeries.subst (CoordInvariance.binomCoord O α) :=
  rfl

@[simp] theorem rationalDilationSeries_one {O : Type*} [CommRing O] [Algebra ℤ_[p] O]
    (R : RationalReduction.IntegralRationalPair O) :
    rationalDilationSeries R (1 : ℤ_[p]) = R.toSeries := by
  rw [rationalDilationSeries_def, CoordInvariance.binomCoord_one, PowerSeries.X_subst]

theorem rationalDilationSeries_zero {O : Type*} [CommRing O] [Algebra ℤ_[p] O]
    (R : RationalReduction.IntegralRationalPair O) :
    rationalDilationSeries R (0 : ℤ_[p]) = PowerSeries.C R.toSeries.constantCoeff := by
  rw [rationalDilationSeries_def, CoordInvariance.binomCoord_zero]
  simp [PowerSeries.subst_zero_eq_C_constantCoeff, PowerSeries.C_apply]

theorem rationalDilationSeries_natCast {O : Type*} [CommRing O] [Algebra ℤ_[p] O]
    (R : RationalReduction.IntegralRationalPair O) (m : ℕ) :
    rationalDilationSeries R (m : ℤ_[p]) = (R.powComp m).toSeries := by
  rw [rationalDilationSeries_def, CoordInvariance.binomCoord_natCast,
    RationalReduction.toSeries_powComp]

theorem rationalDilationSeries_mul {O : Type*} [CommRing O] [Algebra ℤ_[p] O]
    (R : RationalReduction.IntegralRationalPair O) (α β : ℤ_[p]) :
    (rationalDilationSeries R β).subst (CoordInvariance.binomCoord O α) =
      rationalDilationSeries R (α * β) := by
  rw [rationalDilationSeries_def, rationalDilationSeries_def,
    CoordInvariance.subst_subst_binomCoord]

@[simp] theorem rationalDilationSeries_constantCoeff {O : Type*} [CommRing O] [Algebra ℤ_[p] O]
    (R : RationalReduction.IntegralRationalPair O) (α : ℤ_[p]) :
    (rationalDilationSeries R α).constantCoeff = R.toSeries.constantCoeff := by
  have h0 := CoordInvariance.constantCoeff_binomCoord O α
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, rationalDilationSeries_def,
    PowerSeries.coeff_subst_eq_sum_range R.toSeries h0 0, Finset.sum_range_one, pow_zero]
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_one, smul_eq_mul, mul_one]

theorem rationalDilationSeries_add {O : Type*} [CommRing O] [Algebra ℤ_[p] O]
    (R₁ R₂ : RationalReduction.IntegralRationalPair O) (α : ℤ_[p]) :
    rationalDilationSeries (R₁.add R₂) α =
      rationalDilationSeries R₁ α + rationalDilationSeries R₂ α := by
  rw [rationalDilationSeries_def, RationalReduction.toSeries_add,
    PowerSeries.subst_add (CoordInvariance.hasSubst_binomCoord O α), ← rationalDilationSeries_def,
    ← rationalDilationSeries_def]

theorem rationalDilationSeries_sub {O : Type*} [CommRing O] [Algebra ℤ_[p] O]
    (R₁ R₂ : RationalReduction.IntegralRationalPair O) (α : ℤ_[p]) :
    rationalDilationSeries (R₁.sub R₂) α =
      rationalDilationSeries R₁ α - rationalDilationSeries R₂ α := by
  rw [rationalDilationSeries_def, RationalReduction.toSeries_sub,
    PowerSeries.subst_sub (CoordInvariance.hasSubst_binomCoord O α), ← rationalDilationSeries_def,
    ← rationalDilationSeries_def]

theorem rationalDilationSeries_smul {O : Type*} [CommRing O] [Algebra ℤ_[p] O]
    (c : O) (R : RationalReduction.IntegralRationalPair O) (α : ℤ_[p]) :
    rationalDilationSeries (R.smul c) α = c • rationalDilationSeries R α := by
  rw [rationalDilationSeries_def, RationalReduction.toSeries_smul,
    PowerSeries.subst_smul (CoordInvariance.hasSubst_binomCoord O α), ← rationalDilationSeries_def]

private lemma residueBinomialSeries_eq_charPBinomPow {O : Type*} [CommRing O] [IsLocalRing O]
    [CharP (IsLocalRing.ResidueField O) p] (α : ℤ_[p]) :
    RationalReduction.residueBinomialSeries O α =
      FrobeniusBinomial.charPBinomPow p (IsLocalRing.ResidueField O) α := by
  ext n
  rw [PowerSeries.coeff_map, FrobeniusBinomial.coeff_charPBinomPow,
    FrobeniusBinomial.padicToCharP_apply, PowerSeries.binomialSeries_coeff]
  simp only [smul_eq_mul, mul_one, RingHom.comp_apply]

/-- **Key Residue–Laurent Bridge Lemma**: for $\alpha \neq 0$, reducing `rationalDilationSeries R α`
modulo $\mathfrak{m}_O$ into `LaurentSeries (ResidueField O)` evaluates `R.toResidueRatFunc` at
$t^\alpha$. -/
theorem rationalDilationSeries_map_residue_coe_laurentSeries {O : Type*} [CommRing O]
    [IsLocalRing O] [Algebra ℤ_[p] O] [CharP (IsLocalRing.ResidueField O) p]
    (R : RationalReduction.IntegralRationalPair O) {α : ℤ_[p]} (hα : α ≠ 0) :
    ((PowerSeries.map (IsLocalRing.residue O) (rationalDilationSeries R α) :
        (IsLocalRing.ResidueField O)⟦X⟧) : LaurentSeries (IsLocalRing.ResidueField O)) =
      RationalSeparation.ratFuncEval
        (FrobeniusBinomial.transcendental_charPBinomLaurent p (IsLocalRing.ResidueField O) hα)
        R.toResidueRatFunc := by
  let k := IsLocalRing.ResidueField O
  have htrans : Transcendental k (FrobeniusBinomial.charPBinomLaurent p k α) :=
    FrobeniusBinomial.transcendental_charPBinomLaurent p k hα
  have hbinom_coe :
      (↑(RationalReduction.residueBinomialSeries O α) : LaurentSeries k) =
        FrobeniusBinomial.charPBinomLaurent p k α := by
    rw [residueBinomialSeries_eq_charPBinomPow]
    rfl
  have hden :
      Polynomial.aeval (↑(RationalReduction.residueBinomialSeries O α) : LaurentSeries k)
        (R.den.map (IsLocalRing.residue O)) ≠ 0 := by
    rw [hbinom_coe]
    exact RationalSeparation.aeval_ne_zero_of_transcendental htrans
      (RationalReduction.den_map_residue_ne_zero R)
  rw [rationalDilationSeries_def, CoordInvariance.binomCoord_def,
    RationalReduction.coe_laurentSeries_map_residue_subst_binomialSeries R α hden, hbinom_coe]
  exact (RationalSeparation.ratFuncEval_div_algebraMap htrans
    (R.num.map (IsLocalRing.residue O)) (R.den.map (IsLocalRing.residue O))).symm

private lemma coe_laurentSeries_rationalDilationSeries_family {O : Type*} [CommRing O]
    [IsLocalRing O] [Algebra ℤ_[p] O] [CharP (IsLocalRing.ResidueField O) p]
    (R : RationalReduction.IntegralRationalPair O) {ι : Type*} {α : ι → ℤ_[p]}
    (hα : LinearIndependent ℚ (fun i ↦ (α i : ℚ_[p]))) (i : ι) :
    ((PowerSeries.map (IsLocalRing.residue O) (rationalDilationSeries R (α i)) :
        (IsLocalRing.ResidueField O)⟦X⟧) : LaurentSeries (IsLocalRing.ResidueField O)) =
      RationalSeparation.ratFuncEval
        ((FrobeniusBinomial.algebraicIndependent_charPBinomLaurent p
          (IsLocalRing.ResidueField O) α hα).transcendental i)
        R.toResidueRatFunc := by
  let k := IsLocalRing.ResidueField O
  let htrans :=
    (FrobeniusBinomial.algebraicIndependent_charPBinomLaurent p k α hα).transcendental i
  have hbinom_coe :
      (↑(RationalReduction.residueBinomialSeries O (α i)) : LaurentSeries k) =
        (fun j ↦ FrobeniusBinomial.charPBinomLaurent p k (α j)) i := by
    rw [residueBinomialSeries_eq_charPBinomPow]
    rfl
  have hden :
      Polynomial.aeval (↑(RationalReduction.residueBinomialSeries O (α i)) : LaurentSeries k)
        (R.den.map (IsLocalRing.residue O)) ≠ 0 := by
    rw [hbinom_coe]
    exact RationalSeparation.aeval_ne_zero_of_transcendental htrans
      (RationalReduction.den_map_residue_ne_zero R)
  rw [rationalDilationSeries_def, CoordInvariance.binomCoord_def,
    RationalReduction.coe_laurentSeries_map_residue_subst_binomialSeries R (α i) hden, hbinom_coe]
  exact (RationalSeparation.ratFuncEval_div_algebraMap htrans
    (R.num.map (IsLocalRing.residue O)) (R.den.map (IsLocalRing.residue O))).symm

private lemma laurent_coeff_sum_field {K ι : Type*} [Field K] (s : Finset ι)
    (f : ι → LaurentSeries K) (n : ℤ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, HahnSeries.coeff_add', Pi.add_apply, ih, Finset.sum_insert ha]

/-- **Residue Linear Independence of Dilated Rational Series** in `(ResidueField O)⟦X⟧`. -/
theorem sinnott_residue_linearIndependent_rationalDilationSeries {O : Type*} [CommRing O]
    [IsLocalRing O] [Algebra ℤ_[p] O] [CharP (IsLocalRing.ResidueField O) p] {ι : Type*}
    {R : RationalReduction.IntegralRationalPair O} (hR : R.toResidueRatFunc ∉ Set.range RatFunc.C)
    {α : ι → ℤ_[p]} (hα : LinearIndependent ℚ (fun i ↦ (α i : ℚ_[p]))) :
    LinearIndependent (IsLocalRing.ResidueField O)
      (fun i : ι ↦ PowerSeries.map (IsLocalRing.residue O) (rationalDilationSeries R (α i))) := by
  rw [linearIndependent_iff']
  intro s b hb
  have h0 :
      (∑ i ∈ s, b i • RationalSeparation.ratFuncEval
          ((FrobeniusBinomial.algebraicIndependent_charPBinomLaurent p
            (IsLocalRing.ResidueField O) α hα).transcendental i)
          R.toResidueRatFunc) = 0 := by
    apply HahnSeries.ext
    funext n
    rw [laurent_coeff_sum_field, HahnSeries.coeff_zero]
    by_cases hn : n < 0
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hYi := congrArg (fun z : LaurentSeries (IsLocalRing.ResidueField O) ↦ z.coeff n)
        (coe_laurentSeries_rationalDilationSeries_family R hα i).symm
      rw [PowerSeries.coeff_coe, ite_eq_left hn] at hYi
      rw [HahnSeries.coeff_smul, hYi, smul_zero]
    · have hbm := congrArg (PowerSeries.coeff n.natAbs) hb
      rw [map_zero, map_sum] at hbm
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hbm
      have hYi := congrArg (fun z : LaurentSeries (IsLocalRing.ResidueField O) ↦ z.coeff n)
        (coe_laurentSeries_rationalDilationSeries_family R hα i).symm
      rw [PowerSeries.coeff_coe, ite_eq_right hn] at hYi
      rw [HahnSeries.coeff_smul, hYi, map_smul]
  have h0' :
      (∑ i ∈ s, b i • RationalSeparation.ratFuncEval
          ((FrobeniusBinomial.algebraicIndependent_charPBinomLaurent p
            (IsLocalRing.ResidueField O) α hα).transcendental i)
          R.toResidueRatFunc) +
        algebraMap (IsLocalRing.ResidueField O)
          (LaurentSeries (IsLocalRing.ResidueField O)) 0 = 0 := by
    rw [h0, map_zero, add_zero]
  exact ((sinnott_sum_smul_ratFunc_charPBinomLaurent_eq_zero_iff hα hR s b 0).mp h0').2

theorem sinnott_residue_linearIndependent_optionElim_one_rationalDilationSeries {O : Type*}
    [CommRing O] [IsLocalRing O] [Algebra ℤ_[p] O] [CharP (IsLocalRing.ResidueField O) p]
    {ι : Type*} {R : RationalReduction.IntegralRationalPair O}
    (hR : R.toResidueRatFunc ∉ Set.range RatFunc.C) {α : ι → ℤ_[p]}
    (hα : LinearIndependent ℚ (fun i ↦ (α i : ℚ_[p]))) :
    LinearIndependent (IsLocalRing.ResidueField O)
      (fun o : Option ι ↦ o.elim (1 : (IsLocalRing.ResidueField O)⟦X⟧)
        (fun i ↦ PowerSeries.map (IsLocalRing.residue O) (rationalDilationSeries R (α i)))) := by
  rw [linearIndependent_option]
  refine ⟨sinnott_residue_linearIndependent_rationalDilationSeries hR hα, ?_⟩
  intro hmem
  obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  simp only [Function.comp_apply, Option.elim_some, Option.elim_none] at hf
  have hsum_eq :
      (∑ i ∈ f.support, f i • RationalSeparation.ratFuncEval
          ((FrobeniusBinomial.algebraicIndependent_charPBinomLaurent p
            (IsLocalRing.ResidueField O) α hα).transcendental i)
          R.toResidueRatFunc) = 1 := by
    apply HahnSeries.ext
    funext n
    rw [laurent_coeff_sum_field]
    by_cases hn : n < 0
    · rw [← PowerSeries.coe_one, PowerSeries.coeff_coe, ite_eq_left hn]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hYi := congrArg (fun z : LaurentSeries (IsLocalRing.ResidueField O) ↦ z.coeff n)
        (coe_laurentSeries_rationalDilationSeries_family R hα i).symm
      rw [PowerSeries.coeff_coe, ite_eq_left hn] at hYi
      rw [HahnSeries.coeff_smul, hYi, smul_zero]
    · rw [← PowerSeries.coe_one, PowerSeries.coeff_coe, ite_eq_right hn]
      have hbm :
          PowerSeries.coeff n.natAbs
            (∑ i ∈ f.support, f i • PowerSeries.map (IsLocalRing.residue O)
              (rationalDilationSeries R (α i))) =
            PowerSeries.coeff n.natAbs (1 : (IsLocalRing.ResidueField O)⟦X⟧) :=
        congrArg (PowerSeries.coeff n.natAbs) hf
      rw [map_sum] at hbm
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hbm
      have hYi := congrArg (fun z : LaurentSeries (IsLocalRing.ResidueField O) ↦ z.coeff n)
        (coe_laurentSeries_rationalDilationSeries_family R hα i).symm
      rw [PowerSeries.coeff_coe, ite_eq_right hn] at hYi
      rw [HahnSeries.coeff_smul, hYi, map_smul]
  have hzero :
      (∑ i ∈ f.support, f i • RationalSeparation.ratFuncEval
          ((FrobeniusBinomial.algebraicIndependent_charPBinomLaurent p
            (IsLocalRing.ResidueField O) α hα).transcendental i)
          R.toResidueRatFunc) +
        algebraMap (IsLocalRing.ResidueField O)
          (LaurentSeries (IsLocalRing.ResidueField O)) (-1) = 0 := by
    rw [hsum_eq, map_neg, map_one, add_neg_cancel]
  exact neg_ne_zero.mpr one_ne_zero
    ((sinnott_sum_smul_ratFunc_charPBinomLaurent_eq_zero_iff hα hR f.support f (-1)).mp hzero).1

section DVRSeriesMu

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O]
  [CharP (IsLocalRing.ResidueField O) p]

theorem sinnott_C_pow_dvd_sum_rationalDilationSeries_iff {ι : Type*}
    {R : RationalReduction.IntegralRationalPair O} (hR : R.toResidueRatFunc ∉ Set.range RatFunc.C)
    {α : ι → ℤ_[p]} (hα : LinearIndependent ℚ (fun i ↦ (α i : ℚ_[p])))
    {ϖ : O} (hϖ : Irreducible ϖ) (s : Finset ι) (c : ι → O) (m : ℕ) :
    (PowerSeries.C ϖ : O⟦X⟧) ^ m ∣ ∑ i ∈ s, c i • rationalDilationSeries R (α i) ↔
      ∀ i ∈ s, ϖ ^ m ∣ c i :=
  RationalReduction.C_pow_dvd_sum_smul_iff_forall_pow_dvd s
    (linearIndependent_iff'.mp (sinnott_residue_linearIndependent_rationalDilationSeries hR hα) s)
    hϖ c m

/-- **Sinnott's Exact $\mu$-Valuation Formula for Dilated Rational Series** (`min v_O(c_i)`). -/
theorem sinnott_coe_seriesMu_sum_rationalDilationSeries {ι : Type*}
    {R : RationalReduction.IntegralRationalPair O} (hR : R.toResidueRatFunc ∉ Set.range RatFunc.C)
    {α : ι → ℤ_[p]} (hα : LinearIndependent ℚ (fun i ↦ (α i : ℚ_[p])))
    {s : Finset ι} {c : ι → O} (hc : ∃ i ∈ s, c i ≠ 0) :
    ∑ i ∈ s, c i • rationalDilationSeries R (α i) ≠ 0 ∧
      (TauCeti.Iwasawa.seriesMu O (∑ i ∈ s, c i • rationalDilationSeries R (α i)) : ℕ∞) =
        s.inf fun i ↦ IsDiscreteValuationRing.addVal O (c i) := by
  have hlin := linearIndependent_iff'.mp
    (sinnott_residue_linearIndependent_rationalDilationSeries hR hα) s
  exact ⟨RationalReduction.sum_smul_ne_zero_of_residue_linearIndependent s hlin hc,
    RationalReduction.coe_seriesMu_sum_smul_eq_inf_addVal s hlin hc⟩

/-- **Sinnott's $\mu = 0$ Theorem for Dilated Rational Series** (Sinnott 1984, §3). -/
theorem sinnott_seriesMu_eq_zero_of_exists_isUnit {ι : Type*}
    {R : RationalReduction.IntegralRationalPair O} (hR : R.toResidueRatFunc ∉ Set.range RatFunc.C)
    {α : ι → ℤ_[p]} (hα : LinearIndependent ℚ (fun i ↦ (α i : ℚ_[p])))
    {s : Finset ι} {c : ι → O} (hu : ∃ i ∈ s, IsUnit (c i)) :
    TauCeti.Iwasawa.seriesMu O (∑ i ∈ s, c i • rationalDilationSeries R (α i)) = 0 :=
  RationalReduction.seriesMu_sum_smul_eq_zero_of_exists_isUnit s
    (linearIndependent_iff'.mp (sinnott_residue_linearIndependent_rationalDilationSeries hR hα) s)
    hu

end DVRSeriesMu

/-- Multiplicatively dilated rational-function $p$-adic measure on $\mathbb{Z}_p$, obtained by
pushing forward `amiceTransformEquiv.symm R.toSeries` along $x \mapsto \alpha x$. -/
noncomputable def rationalDilationMeasure (R : RationalReduction.IntegralRationalPair ℤ_[p])
    (α : ℤ_[p]) : D(ℤ_[p], ℤ_[p]) :=
  AbstractMeasure.map (ContinuousMap.mulLeft α)
    (AbstractMeasure.amiceTransformEquiv.symm R.toSeries)

theorem rationalDilationMeasure_def (R : RationalReduction.IntegralRationalPair ℤ_[p])
    (α : ℤ_[p]) :
    rationalDilationMeasure R α =
      AbstractMeasure.map (ContinuousMap.mulLeft α)
        (AbstractMeasure.amiceTransformEquiv.symm R.toSeries) :=
  rfl

@[simp]
theorem rationalDilationMeasure_amiceTransform (R : RationalReduction.IntegralRationalPair ℤ_[p])
    (α : ℤ_[p]) :
    (rationalDilationMeasure R α).amiceTransform = rationalDilationSeries R α := by
  rw [rationalDilationMeasure_def, AbstractMeasure.amiceTransform_map_mulLeft,
    ← AbstractMeasure.amiceTransformEquiv_apply, LinearEquiv.apply_symm_apply,
    ← CoordInvariance.binomCoord_def, ← rationalDilationSeries_def]

theorem rationalDilationMeasure_one (R : RationalReduction.IntegralRationalPair ℤ_[p]) :
    rationalDilationMeasure R (1 : ℤ_[p]) =
      AbstractMeasure.amiceTransformEquiv.symm R.toSeries := by
  apply AbstractMeasure.injective_amiceTransform
  rw [rationalDilationMeasure_amiceTransform, rationalDilationSeries_one,
    ← AbstractMeasure.amiceTransformEquiv_apply, LinearEquiv.apply_symm_apply]

theorem rationalDilationMeasure_sum_smul_amiceTransform {ι : Type*}
    (R : RationalReduction.IntegralRationalPair ℤ_[p]) (s : Finset ι) (c : ι → ℤ_[p])
    (α : ι → ℤ_[p]) :
    (∑ i ∈ s, c i • rationalDilationMeasure R (α i)).amiceTransform =
      ∑ i ∈ s, c i • rationalDilationSeries R (α i) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, rationalDilationMeasure_amiceTransform]

/-- **Measure-Level Sinnott Exact $\mu$-Valuation Theorem** on $D(\mathbb{Z}_p, \mathbb{Z}_p)$. -/
theorem sinnott_measure_coe_seriesMu_sum_rationalDilationMeasure {ι : Type*}
    {R : RationalReduction.IntegralRationalPair ℤ_[p]}
    (hR : R.toResidueRatFunc ∉ Set.range RatFunc.C) {α : ι → ℤ_[p]}
    (hα : LinearIndependent ℚ (fun i ↦ (α i : ℚ_[p]))) {s : Finset ι} {c : ι → ℤ_[p]}
    (hc : ∃ i ∈ s, c i ≠ 0) :
    ∑ i ∈ s, c i • rationalDilationMeasure R (α i) ≠ 0 ∧
      (TauCeti.Iwasawa.seriesMu ℤ_[p]
          (∑ i ∈ s, c i • rationalDilationMeasure R (α i)).amiceTransform : ℕ∞) =
        s.inf fun i ↦ IsDiscreteValuationRing.addVal ℤ_[p] (c i) := by
  have : CharP (IsLocalRing.ResidueField ℤ_[p]) p :=
    RationalReduction.charP_residueField_padicInt p
  obtain ⟨hser_ne, hmu⟩ := sinnott_coe_seriesMu_sum_rationalDilationSeries hR hα hc
  refine ⟨fun hzero ↦ hser_ne ?_, ?_⟩
  · rw [← rationalDilationMeasure_sum_smul_amiceTransform, hzero, map_zero]
  · rw [rationalDilationMeasure_sum_smul_amiceTransform, hmu]

/-- **Measure-Level Sinnott $\mu = 0$ Theorem** on $D(\mathbb{Z}_p, \mathbb{Z}_p)$. -/
theorem sinnott_measure_seriesMu_eq_zero_of_exists_isUnit {ι : Type*}
    {R : RationalReduction.IntegralRationalPair ℤ_[p]}
    (hR : R.toResidueRatFunc ∉ Set.range RatFunc.C) {α : ι → ℤ_[p]}
    (hα : LinearIndependent ℚ (fun i ↦ (α i : ℚ_[p]))) {s : Finset ι} {c : ι → ℤ_[p]}
    (hu : ∃ i ∈ s, IsUnit (c i)) :
    TauCeti.Iwasawa.seriesMu ℤ_[p]
      (∑ i ∈ s, c i • rationalDilationMeasure R (α i)).amiceTransform = 0 := by
  have : CharP (IsLocalRing.ResidueField ℤ_[p]) p :=
    RationalReduction.charP_residueField_padicInt p
  rw [rationalDilationMeasure_sum_smul_amiceTransform]
  exact sinnott_seriesMu_eq_zero_of_exists_isUnit hR hα hu

/-- **Measure-Level Sinnott $\mu = 0$ Theorem via `measureSeriesMu`** on
$D(\mathbb{Z}_p, \mathbb{Z}_p)$. -/
theorem sinnott_measureSeriesMu_eq_zero_of_exists_isUnit {ι : Type*}
    {R : RationalReduction.IntegralRationalPair ℤ_[p]}
    (hR : R.toResidueRatFunc ∉ Set.range RatFunc.C) {α : ι → ℤ_[p]}
    (hα : LinearIndependent ℚ (fun i ↦ (α i : ℚ_[p]))) {s : Finset ι} {c : ι → ℤ_[p]}
    (hu : ∃ i ∈ s, IsUnit (c i)) :
    measureSeriesMu ℤ_[p] (∑ i ∈ s, c i • rationalDilationMeasure R (α i)) = 0 :=
  sinnott_measure_seriesMu_eq_zero_of_exists_isUnit hR hα hu

end DilatedRationalSeriesAndMeasures

/-! ### 3. Regularized, Unit-Restricted, and Dirichlet-Twisted Bernoulli Rational Measures -/

section BernoulliRationalFamilies

/-- The $\mathbb{Z}_p$-integral rational pair $(P_c(Z), G_c(Z))$ representing
$(Z - 1)^{-1} - c / (Z^c - 1)$ whenever $p \nmid c$. -/
noncomputable def bernoulliRationalPair (p : ℕ) [Fact p.Prime] {c : ℕ} (hc : ¬ p ∣ c) :
    RationalReduction.IntegralRationalPair ℤ_[p] where
  num := (BernoulliRational.bernoulliNumPoly c).map (Int.castRingHom ℤ_[p])
  den := (BernoulliRational.bernoulliGeomPoly c).map (Int.castRingHom ℤ_[p])
  isUnit_eval_one := BernoulliRational.isUnit_eval_one_bernoulliGeomPoly_padicInt hc

@[simp]
theorem bernoulliRationalPair_num (p : ℕ) [Fact p.Prime] {c : ℕ} (hc : ¬ p ∣ c) :
    (bernoulliRationalPair p hc).num =
      (BernoulliRational.bernoulliNumPoly c).map (Int.castRingHom ℤ_[p]) :=
  rfl

@[simp]
theorem bernoulliRationalPair_den (p : ℕ) [Fact p.Prime] {c : ℕ} (hc : ¬ p ∣ c) :
    (bernoulliRationalPair p hc).den =
      (BernoulliRational.bernoulliGeomPoly c).map (Int.castRingHom ℤ_[p]) :=
  rfl

/-- The $c$-regularized Bernoulli measure $\mu_{1, c} \in D(\mathbb{Z}_p, \mathbb{Z}_p)$ attached
to `bernoulliRationalPair p hc` for $p \nmid c$. -/
noncomputable def bernoulliRationalMeasure (p : ℕ) [Fact p.Prime] {c : ℕ} (hc : ¬ p ∣ c) :
    D(ℤ_[p], ℤ_[p]) :=
  AbstractMeasure.amiceTransformEquiv.symm (bernoulliRationalPair p hc).toSeries

@[simp]
theorem bernoulliRationalMeasure_amiceTransform (p : ℕ) [Fact p.Prime] {c : ℕ} (hc : ¬ p ∣ c) :
    (bernoulliRationalMeasure p hc).amiceTransform = (bernoulliRationalPair p hc).toSeries := by
  rw [← AbstractMeasure.amiceTransformEquiv_apply, bernoulliRationalMeasure,
    LinearEquiv.apply_symm_apply]

theorem bernoulliRationalMeasure_map_mulLeft (p : ℕ) [Fact p.Prime] {c : ℕ} (hc : ¬ p ∣ c)
    (α : ℤ_[p]) :
    AbstractMeasure.map (ContinuousMap.mulLeft α) (bernoulliRationalMeasure p hc) =
      rationalDilationMeasure (bernoulliRationalPair p hc) α :=
  rfl

theorem bernoulliRationalPair_two_mul_constantCoeff (p : ℕ) [Fact p.Prime] {c : ℕ}
    (hc : ¬ p ∣ c) :
    2 * (bernoulliRationalPair p hc).toSeries.constantCoeff = (c : ℤ_[p]) - 1 := by
  have hmul := RationalReduction.den_eval_one_mul_constantCoeff_toSeries
    (bernoulliRationalPair p hc)
  rw [bernoulliRationalPair_den, BernoulliRational.eval_one_map_bernoulliGeomPoly,
    bernoulliRationalPair_num, ← map_one (Int.castRingHom ℤ_[p]), Polynomial.eval_map_apply] at hmul
  have htwo_int := congrArg (Int.castRingHom ℤ_[p])
    (BernoulliRational.two_mul_eval_one_bernoulliNumPoly c)
  simp only [map_mul, map_ofNat, map_natCast, map_sub, map_one] at htwo_int
  have hc_unit : IsUnit (c : ℤ_[p]) := by
    simpa [BernoulliRational.eval_one_map_bernoulliGeomPoly] using
      BernoulliRational.isUnit_eval_one_bernoulliGeomPoly_padicInt hc
  apply hc_unit.mul_left_cancel
  calc
    (c : ℤ_[p]) * (2 * (bernoulliRationalPair p hc).toSeries.constantCoeff) =
        2 * ((c : ℤ_[p]) * (bernoulliRationalPair p hc).toSeries.constantCoeff) := by ring
    _ = 2 * Int.castRingHom ℤ_[p] ((BernoulliRational.bernoulliNumPoly c).eval 1) := by rw [hmul]
    _ = (c : ℤ_[p]) * ((c : ℤ_[p]) - 1) := htwo_int

theorem bernoulliRationalMeasure_two_mul_apply_one (p : ℕ) [Fact p.Prime] {c : ℕ}
    (hc : ¬ p ∣ c) :
    2 * bernoulliRationalMeasure p hc 1 = (c : ℤ_[p]) - 1 := by
  rw [← IntegralAmice.constantCoeff_amiceTransform_eq_apply_one,
    bernoulliRationalMeasure_amiceTransform, bernoulliRationalPair_two_mul_constantCoeff]

theorem bernoulliRationalPair_toResidueRatFunc (p : ℕ) [Fact p.Prime] {c : ℕ} (hc : ¬ p ∣ c) :
    (bernoulliRationalPair p hc).toResidueRatFunc =
      BernoulliRational.bernoulliRatFunc (IsLocalRing.ResidueField ℤ_[p]) c := by
  have hhom :
      (IsLocalRing.residue ℤ_[p]).comp (Int.castRingHom ℤ_[p]) =
        Int.castRingHom (IsLocalRing.ResidueField ℤ_[p]) :=
    RingHom.ext_int _ _
  change algebraMap _ _ (((BernoulliRational.bernoulliNumPoly c).map (Int.castRingHom ℤ_[p])).map
      (IsLocalRing.residue ℤ_[p])) /
    algebraMap _ _ (((BernoulliRational.bernoulliGeomPoly c).map (Int.castRingHom ℤ_[p])).map
      (IsLocalRing.residue ℤ_[p])) = _
  rw [Polynomial.map_map, Polynomial.map_map, hhom]
  rfl

theorem bernoulliRationalPair_toResidueRatFunc_notMem_range_C (p : ℕ) [Fact p.Prime] {c : ℕ}
    (hc : ¬ p ∣ c) (hc2 : 2 ≤ c) :
    (bernoulliRationalPair p hc).toResidueRatFunc ∉ Set.range RatFunc.C := by
  rw [bernoulliRationalPair_toResidueRatFunc]
  exact BernoulliRational.bernoulliRatFunc_notMem_range_C (IsLocalRing.ResidueField ℤ_[p]) hc2

theorem sinnott_bernoulliRational_coe_seriesMu {p : ℕ} [Fact p.Prime] {c : ℕ} (hc : ¬ p ∣ c)
    (hc2 : 2 ≤ c) {ι : Type*} {α : ι → ℤ_[p]} (hα : LinearIndependent ℚ (fun i ↦ (α i : ℚ_[p])))
    {s : Finset ι} {w : ι → ℤ_[p]} (hw : ∃ i ∈ s, w i ≠ 0) :
    ∑ i ∈ s, w i • rationalDilationMeasure (bernoulliRationalPair p hc) (α i) ≠ 0 ∧
      (TauCeti.Iwasawa.seriesMu ℤ_[p]
          (∑ i ∈ s, w i • rationalDilationMeasure (bernoulliRationalPair p hc) (α i)).amiceTransform
            : ℕ∞) =
        s.inf fun i ↦ IsDiscreteValuationRing.addVal ℤ_[p] (w i) :=
  sinnott_measure_coe_seriesMu_sum_rationalDilationMeasure
    (bernoulliRationalPair_toResidueRatFunc_notMem_range_C p hc hc2) hα hw

/-- **Sinnott's $\mu = 0$ Theorem for Regularized Bernoulli Measures** ($c \ge 2$, $p \nmid c$). -/
theorem sinnott_bernoulliRational_seriesMu_eq_zero {p : ℕ} [Fact p.Prime] {c : ℕ} (hc : ¬ p ∣ c)
    (hc2 : 2 ≤ c) {ι : Type*} {α : ι → ℤ_[p]} (hα : LinearIndependent ℚ (fun i ↦ (α i : ℚ_[p])))
    {s : Finset ι} {w : ι → ℤ_[p]} (hw : ∃ i ∈ s, IsUnit (w i)) :
    TauCeti.Iwasawa.seriesMu ℤ_[p]
      (∑ i ∈ s, w i • rationalDilationMeasure (bernoulliRationalPair p hc) (α i)).amiceTransform =
        0 :=
  sinnott_measure_seriesMu_eq_zero_of_exists_isUnit
    (bernoulliRationalPair_toResidueRatFunc_notMem_range_C p hc hc2) hα hw

/-- The $\mathbb{Z}_p$-integral rational pair $(U_{p, c}(Z), D_{p, c}(Z))$ representing the
unit-restricted Bernoulli rational function $R_c(Z) - R_c(Z^p)$ for $p \nmid c$. -/
noncomputable def bernoulliUnitPair (p : ℕ) [Fact p.Prime] {c : ℕ} (hc : ¬ p ∣ c) :
    RationalReduction.IntegralRationalPair ℤ_[p] where
  num := (BernoulliRational.bernoulliUnitNumPoly p c).map (Int.castRingHom ℤ_[p])
  den := (BernoulliRational.bernoulliUnitDenPoly p c).map (Int.castRingHom ℤ_[p])
  isUnit_eval_one := BernoulliRational.isUnit_eval_one_bernoulliUnitDenPoly_padicInt hc

@[simp]
theorem bernoulliUnitPair_num (p : ℕ) [Fact p.Prime] {c : ℕ} (hc : ¬ p ∣ c) :
    (bernoulliUnitPair p hc).num =
      (BernoulliRational.bernoulliUnitNumPoly p c).map (Int.castRingHom ℤ_[p]) :=
  rfl

@[simp]
theorem bernoulliUnitPair_den (p : ℕ) [Fact p.Prime] {c : ℕ} (hc : ¬ p ∣ c) :
    (bernoulliUnitPair p hc).den =
      (BernoulliRational.bernoulliUnitDenPoly p c).map (Int.castRingHom ℤ_[p]) :=
  rfl

/-- The unit-restricted Bernoulli measure $\mu_{1, c}^* \in D(\mathbb{Z}_p, \mathbb{Z}_p)$
attached to `bernoulliUnitPair p hc`. -/
noncomputable def bernoulliUnitMeasure (p : ℕ) [Fact p.Prime] {c : ℕ} (hc : ¬ p ∣ c) :
    D(ℤ_[p], ℤ_[p]) :=
  AbstractMeasure.amiceTransformEquiv.symm (bernoulliUnitPair p hc).toSeries

@[simp]
theorem bernoulliUnitMeasure_amiceTransform (p : ℕ) [Fact p.Prime] {c : ℕ} (hc : ¬ p ∣ c) :
    (bernoulliUnitMeasure p hc).amiceTransform = (bernoulliUnitPair p hc).toSeries := by
  rw [← AbstractMeasure.amiceTransformEquiv_apply, bernoulliUnitMeasure,
    LinearEquiv.apply_symm_apply]

private lemma bernoulliGeomPoly_mul_comp_pow (p c : ℕ) :
    BernoulliRational.bernoulliGeomPoly c *
        (BernoulliRational.bernoulliGeomPoly p).comp (Polynomial.X ^ c) =
      BernoulliRational.bernoulliGeomPoly (p * c) := by
  have hX1 : (Polynomial.X - 1 : ℤ[X]) ≠ 0 := by
    simpa using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  apply mul_left_cancel₀ hX1
  have hcomp := congrArg (fun P : ℤ[X] ↦ P.comp (Polynomial.X ^ c))
    (BernoulliRational.mul_bernoulliGeomPoly p)
  simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp,
    Polynomial.pow_comp] at hcomp
  calc
    (Polynomial.X - 1) * (BernoulliRational.bernoulliGeomPoly c *
        (BernoulliRational.bernoulliGeomPoly p).comp (Polynomial.X ^ c))
      = ((Polynomial.X - 1) * BernoulliRational.bernoulliGeomPoly c) *
          (BernoulliRational.bernoulliGeomPoly p).comp (Polynomial.X ^ c) := by ring
    _ = (Polynomial.X ^ c - 1) *
          (BernoulliRational.bernoulliGeomPoly p).comp (Polynomial.X ^ c) := by
          rw [BernoulliRational.mul_bernoulliGeomPoly]
    _ = (Polynomial.X ^ c) ^ p - 1 := hcomp
    _ = Polynomial.X ^ (p * c) - 1 := by rw [← pow_mul, mul_comm]
    _ = (Polynomial.X - 1) * BernoulliRational.bernoulliGeomPoly (p * c) :=
          (BernoulliRational.mul_bernoulliGeomPoly (p * c)).symm

private lemma shifted_poly_coe_eq_eval_one_add_X (P : ℤ[X]) (p : ℕ) [Fact p.Prime] :
    (((P.map (Int.castRingHom ℤ_[p])).comp (Polynomial.X + 1) : ℤ_[p][X]) : ℤ_[p]⟦X⟧) =
      Polynomial.aeval (1 + PowerSeries.X : ℤ_[p]⟦X⟧) P := by
  induction P using Polynomial.induction_on' with
  | add Q₁ Q₂ h₁ h₂ =>
      rw [Polynomial.map_add, Polynomial.add_comp, Polynomial.coe_add, map_add, h₁, h₂]
  | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_one,
        map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        add_comm (PowerSeries.X : ℤ_[p]⟦X⟧) 1]
      congr 1
      exact DFunLike.congr_fun
        (RingHom.ext_int (PowerSeries.C.comp (Int.castRingHom ℤ_[p])) (algebraMap ℤ ℤ_[p]⟦X⟧)) a

private lemma aeval_one_add_X_bernoulliGeomPoly (p : ℕ) [Fact p.Prime] (m : ℕ) :
    Polynomial.aeval (1 + PowerSeries.X : ℤ_[p]⟦X⟧) (BernoulliRational.bernoulliGeomPoly m) =
      ∑ j ∈ Finset.range m, (1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ j := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [BernoulliRational.bernoulliGeomPoly_succ, map_add, map_pow, Polynomial.aeval_X, ih,
        Finset.sum_range_succ]

private lemma aeval_one_add_X_comp_bernoulliGeomPoly (p : ℕ) [Fact p.Prime] (c : ℕ) :
    Polynomial.aeval (1 + PowerSeries.X : ℤ_[p]⟦X⟧)
        ((BernoulliRational.bernoulliGeomPoly p).comp (Polynomial.X ^ c)) =
      ∑ k ∈ Finset.range p, (1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ (k * c) := by
  rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X]
  have h1 : ∀ m : ℕ,
      Polynomial.aeval ((1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ c)
          (BernoulliRational.bernoulliGeomPoly m) =
        ∑ k ∈ Finset.range m, (1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ (k * c) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [BernoulliRational.bernoulliGeomPoly_succ, map_add, map_pow, Polynomial.aeval_X, ih,
          Finset.sum_range_succ, pow_mul']
  exact h1 p

private lemma psiSeries_sum_range_mul_prime (p : ℕ) [Fact p.Prime] (c : ℕ) :
    TauCeti.psiSeries p (∑ n ∈ Finset.range (p * c), (1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ n) =
      ∑ m ∈ Finset.range c, (1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ m := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  induction c with
  | zero => simp
  | succ c ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, map_add, ih, Finset.sum_range_succ]
      congr 1
      rw [map_sum, Finset.sum_eq_single 0]
      · rw [add_zero, TauCeti.psiSeries_one_add_X_pow, ite_eq_left (Nat.dvd_mul_right p c),
          Nat.mul_div_cancel_left c hp_pos]
      · intro j hj hj0
        have hj_lt : j < p := Finset.mem_range.mp hj
        have hndvd_j : ¬ p ∣ j := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hj0) hj_lt
        have hndvd : ¬ p ∣ p * c + j := fun hd ↦
          hndvd_j ((Nat.dvd_add_right (Nat.dvd_mul_right p c)).mp hd)
        rw [TauCeti.psiSeries_one_add_X_pow, ite_eq_right hndvd]
      · intro h0
        exact absurd (Finset.mem_range.mpr hp_pos) h0

private lemma psiSeries_sum_range_prime_mul_coprime (p : ℕ) [Fact p.Prime] {c : ℕ}
    (hc : ¬ p ∣ c) :
    TauCeti.psiSeries p (∑ k ∈ Finset.range p, (1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ (k * c)) = 1 := by
  have hp : p.Prime := Fact.out
  rw [map_sum, Finset.sum_eq_single 0]
  · simp
  · intro k hk hk0
    have hk_lt : k < p := Finset.mem_range.mp hk
    have hndvd_k : ¬ p ∣ k := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hk0) hk_lt
    have hndvd_kc : ¬ p ∣ k * c := fun hd ↦ (hp.dvd_mul.mp hd).elim hndvd_k hc
    rw [TauCeti.psiSeries_one_add_X_pow, ite_eq_right hndvd_kc]
  · intro h0
    exact absurd (Finset.mem_range.mpr hp.pos) h0

/-- **Cartier $\psi_p$-Fixed-Point Identity**: `psiSeries p F_c = F_c` whenever $p \nmid c$. -/
theorem bernoulliRationalPair_psiSeries_toSeries (p : ℕ) [Fact p.Prime] {c : ℕ} (hc : ¬ p ∣ c) :
    TauCeti.psiSeries p (bernoulliRationalPair p hc).toSeries =
      (bernoulliRationalPair p hc).toSeries := by
  let F : ℤ_[p]⟦X⟧ := (bernoulliRationalPair p hc).toSeries
  let Gc : ℤ_[p]⟦X⟧ := ((bernoulliRationalPair p hc).shiftedDen : ℤ_[p]⟦X⟧)
  let Pc : ℤ_[p]⟦X⟧ := ((bernoulliRationalPair p hc).shiftedNum : ℤ_[p]⟦X⟧)
  let H : ℤ_[p]⟦X⟧ :=
    Polynomial.aeval (1 + PowerSeries.X : ℤ_[p]⟦X⟧)
      ((BernoulliRational.bernoulliGeomPoly p).comp (Polynomial.X ^ c))
  have hGc_eq : Gc = Polynomial.aeval (1 + PowerSeries.X : ℤ_[p]⟦X⟧)
      (BernoulliRational.bernoulliGeomPoly c) :=
    shifted_poly_coe_eq_eval_one_add_X (BernoulliRational.bernoulliGeomPoly c) p
  have hPc_eq : Pc = Polynomial.aeval (1 + PowerSeries.X : ℤ_[p]⟦X⟧)
      (BernoulliRational.bernoulliNumPoly c) :=
    shifted_poly_coe_eq_eval_one_add_X (BernoulliRational.bernoulliNumPoly c) p
  have hGF : Gc * F = Pc := RationalReduction.shiftedDen_mul_toSeries (bernoulliRationalPair p hc)
  have hXGc : PowerSeries.X * Gc = (1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ c - 1 := by
    have hm := congrArg (Polynomial.aeval (1 + PowerSeries.X : ℤ_[p]⟦X⟧))
      (BernoulliRational.mul_bernoulliGeomPoly c)
    simp only [map_mul, map_sub, map_pow, map_one, Polynomial.aeval_X, add_sub_cancel_left] at hm
    rwa [← hGc_eq] at hm
  have hXPc : PowerSeries.X * Pc = Gc - PowerSeries.C (c : ℤ_[p]) := by
    have hm := congrArg (Polynomial.aeval (1 + PowerSeries.X : ℤ_[p]⟦X⟧))
      (BernoulliRational.mul_bernoulliNumPoly c)
    simp only [map_mul, map_sub, map_one, Polynomial.aeval_X, Polynomial.aeval_C,
      add_sub_cancel_left] at hm
    rw [← hPc_eq, ← hGc_eq] at hm
    simpa [PowerSeries.algebraMap_eq] using hm
  have hGcH : Gc * H =
      ∑ n ∈ Finset.range (p * c), (1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ n := by
    rw [hGc_eq, ← map_mul, bernoulliGeomPoly_mul_comp_pow p c,
      aeval_one_add_X_bernoulliGeomPoly]
  have hfrob : UnitRestriction.frobSubst p ℤ_[p] ((1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ c - 1) =
      (1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ (p * c) - 1 := by
    rw [map_sub, UnitRestriction.frobSubst_one_add_X_pow, map_one]
  have hX_pc : (1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ (p * c) - 1 = PowerSeries.X * (Gc * H) := by
    have hm := congrArg (Polynomial.aeval (1 + PowerSeries.X : ℤ_[p]⟦X⟧))
      (BernoulliRational.mul_bernoulliGeomPoly (p * c))
    simp only [map_mul, map_sub, map_pow, map_one, Polynomial.aeval_X, add_sub_cancel_left] at hm
    rw [aeval_one_add_X_bernoulliGeomPoly, ← hGcH] at hm
    exact hm.symm
  have hprod :
      UnitRestriction.frobSubst p ℤ_[p] ((1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ c - 1) * F =
        Gc * H - PowerSeries.C (c : ℤ_[p]) * H := by
    calc
      UnitRestriction.frobSubst p ℤ_[p] ((1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ c - 1) * F =
          PowerSeries.X * (Gc * H) * F := by rw [hfrob, hX_pc]
      _ = H * (PowerSeries.X * (Gc * F)) := by ring
      _ = H * (PowerSeries.X * Pc) := by rw [hGF]
      _ = H * (Gc - PowerSeries.C (c : ℤ_[p])) := by rw [hXPc]
      _ = Gc * H - PowerSeries.C (c : ℤ_[p]) * H := by ring
  have hpsi_lhs :
      TauCeti.psiSeries p
          (UnitRestriction.frobSubst p ℤ_[p] ((1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ c - 1) * F) =
        PowerSeries.X * (Gc * TauCeti.psiSeries p F) := by
    rw [UnitRestriction.psiSeries_frobSubst_mul, ← hXGc, mul_assoc]
  have hpsi_rhs :
      TauCeti.psiSeries p (Gc * H - PowerSeries.C (c : ℤ_[p]) * H) = PowerSeries.X * Pc := by
    have hsmul : PowerSeries.C (c : ℤ_[p]) * H = (c : ℤ_[p]) • H :=
      (PowerSeries.smul_eq_C_mul H (c : ℤ_[p])).symm
    rw [map_sub, hGcH, psiSeries_sum_range_mul_prime p c, ← aeval_one_add_X_bernoulliGeomPoly,
      ← hGc_eq, hsmul, map_smul]
    have hH_psi : TauCeti.psiSeries p H = 1 := by
      dsimp [H]
      rw [aeval_one_add_X_comp_bernoulliGeomPoly]
      exact psiSeries_sum_range_prime_mul_coprime p hc
    rw [hH_psi, PowerSeries.smul_eq_C_mul, mul_one, ← hXPc]
  have hX_eq : PowerSeries.X * (Gc * TauCeti.psiSeries p F) = PowerSeries.X * Pc := by
    rw [← hpsi_lhs, hprod, hpsi_rhs]
  exact RationalReduction.eq_toSeries_of_shiftedDen_mul_eq (bernoulliRationalPair p hc)
    (mul_left_cancel₀ PowerSeries.X_ne_zero hX_eq)

/-- **Unit-Restriction Rational Identity**: `(bernoulliUnitPair p hc).toSeries` equals
`UnitRestriction.unitSeriesProj p (bernoulliRationalPair p hc).toSeries`. -/
theorem bernoulliUnitPair_toSeries_eq_unitSeriesProj (p : ℕ) [Fact p.Prime] {c : ℕ}
    (hc : ¬ p ∣ c) :
    (bernoulliUnitPair p hc).toSeries =
      UnitRestriction.unitSeriesProj p (bernoulliRationalPair p hc).toSeries := by
  let R := bernoulliRationalPair p hc
  let φ := Int.castRingHom ℤ_[p]
  have hpair : bernoulliUnitPair p hc = R.sub (R.powComp p) := by
    apply RationalReduction.IntegralRationalPair.ext
    · change (BernoulliRational.bernoulliNumPoly c *
          (BernoulliRational.bernoulliGeomPoly c).comp (Polynomial.X ^ p) -
          (BernoulliRational.bernoulliNumPoly c).comp (Polynomial.X ^ p) *
          BernoulliRational.bernoulliGeomPoly c).map φ =
        R.num * (R.den.comp (Polynomial.X ^ p)) - (R.num.comp (Polynomial.X ^ p)) * R.den
      rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_comp,
        Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X, bernoulliRationalPair_num,
        bernoulliRationalPair_den]
    · change (BernoulliRational.bernoulliGeomPoly c *
          (BernoulliRational.bernoulliGeomPoly c).comp (Polynomial.X ^ p)).map φ =
        R.den * (R.den.comp (Polynomial.X ^ p))
      rw [Polynomial.map_mul, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X,
        bernoulliRationalPair_den]
  rw [hpair, RationalReduction.toSeries_sub, RationalReduction.toSeries_powComp,
    UnitRestriction.unitSeriesProj_apply, bernoulliRationalPair_psiSeries_toSeries p hc,
    UnitRestriction.frobSubst_apply]

theorem bernoulliUnitPair_psiSeries_toSeries (p : ℕ) [Fact p.Prime] {c : ℕ} (hc : ¬ p ∣ c) :
    TauCeti.psiSeries p (bernoulliUnitPair p hc).toSeries = 0 := by
  rw [bernoulliUnitPair_toSeries_eq_unitSeriesProj, UnitRestriction.psiSeries_unitSeriesProj]

theorem bernoulliUnitMeasure_eq_unitRestriction (p : ℕ) [Fact p.Prime] {c : ℕ} (hc : ¬ p ∣ c) :
    bernoulliUnitMeasure p hc =
      AbstractMeasure.unitRestriction (bernoulliRationalMeasure p hc) := by
  apply AbstractMeasure.injective_amiceTransform
  rw [bernoulliUnitMeasure_amiceTransform, bernoulliUnitPair_toSeries_eq_unitSeriesProj,
    UnitRestriction.amiceTransform_unitRestriction_eq_unitSeriesProj,
    bernoulliRationalMeasure_amiceTransform]

theorem bernoulliUnitMeasure_restrictMultiples_eq_zero (p : ℕ) [Fact p.Prime] {c : ℕ}
    (hc : ¬ p ∣ c) :
    AbstractMeasure.restrictMultiples (bernoulliUnitMeasure p hc) = 0 := by
  rw [← TauCeti.psiSeries_amiceTransform_eq_zero_iff, bernoulliUnitMeasure_amiceTransform,
    bernoulliUnitPair_psiSeries_toSeries]

theorem bernoulliUnitMeasure_apply_one (p : ℕ) [Fact p.Prime] {c : ℕ} (hc : ¬ p ∣ c) :
    bernoulliUnitMeasure p hc 1 = 0 := by
  rw [← IntegralAmice.constantCoeff_amiceTransform_eq_apply_one,
    bernoulliUnitMeasure_amiceTransform]
  have hmul := RationalReduction.den_eval_one_mul_constantCoeff_toSeries (bernoulliUnitPair p hc)
  have hnum0 : (bernoulliUnitPair p hc).num.eval 1 = 0 := by
    rw [bernoulliUnitPair_num, ← map_one (Int.castRingHom ℤ_[p]), Polynomial.eval_map_apply,
      BernoulliRational.eval_one_bernoulliUnitNumPoly, map_zero]
  rw [hnum0] at hmul
  exact ((bernoulliUnitPair p hc).isUnit_eval_one.mul_right_eq_zero).mp hmul

theorem bernoulliUnitPair_toResidueRatFunc (p : ℕ) [Fact p.Prime] {c : ℕ} (hc : ¬ p ∣ c) :
    (bernoulliUnitPair p hc).toResidueRatFunc =
      BernoulliRational.bernoulliUnitRatFunc (IsLocalRing.ResidueField ℤ_[p]) p c := by
  have hhom :
      (IsLocalRing.residue ℤ_[p]).comp (Int.castRingHom ℤ_[p]) =
        Int.castRingHom (IsLocalRing.ResidueField ℤ_[p]) :=
    RingHom.ext_int _ _
  change algebraMap _ _ (((BernoulliRational.bernoulliUnitNumPoly p c).map
      (Int.castRingHom ℤ_[p])).map (IsLocalRing.residue ℤ_[p])) /
    algebraMap _ _ (((BernoulliRational.bernoulliUnitDenPoly p c).map
      (Int.castRingHom ℤ_[p])).map (IsLocalRing.residue ℤ_[p])) = _
  rw [Polynomial.map_map, Polynomial.map_map, hhom]
  rfl

theorem bernoulliUnitPair_toResidueRatFunc_notMem_range_C (p : ℕ) [Fact p.Prime] {c : ℕ}
    (hc : ¬ p ∣ c) (hc2 : 2 ≤ c) :
    (bernoulliUnitPair p hc).toResidueRatFunc ∉ Set.range RatFunc.C := by
  have : CharP (IsLocalRing.ResidueField ℤ_[p]) p :=
    RationalReduction.charP_residueField_padicInt p
  rw [bernoulliUnitPair_toResidueRatFunc]
  exact BernoulliRational.bernoulliUnitRatFunc_notMem_range_C
    (IsLocalRing.ResidueField ℤ_[p]) p hc2

theorem sinnott_bernoulliUnit_coe_seriesMu {p : ℕ} [Fact p.Prime] {c : ℕ} (hc : ¬ p ∣ c)
    (hc2 : 2 ≤ c) {ι : Type*} {α : ι → ℤ_[p]} (hα : LinearIndependent ℚ (fun i ↦ (α i : ℚ_[p])))
    {s : Finset ι} {w : ι → ℤ_[p]} (hw : ∃ i ∈ s, w i ≠ 0) :
    ∑ i ∈ s, w i • rationalDilationMeasure (bernoulliUnitPair p hc) (α i) ≠ 0 ∧
      (TauCeti.Iwasawa.seriesMu ℤ_[p]
          (∑ i ∈ s, w i • rationalDilationMeasure (bernoulliUnitPair p hc) (α i)).amiceTransform
            : ℕ∞) =
        s.inf fun i ↦ IsDiscreteValuationRing.addVal ℤ_[p] (w i) :=
  sinnott_measure_coe_seriesMu_sum_rationalDilationMeasure
    (bernoulliUnitPair_toResidueRatFunc_notMem_range_C p hc hc2) hα hw

/-- **Sinnott's $\mu = 0$ Theorem for Unit-Restricted Bernoulli Measures** (Sinnott 1984, §4–§5). -/
theorem sinnott_bernoulliUnit_seriesMu_eq_zero {p : ℕ} [Fact p.Prime] {c : ℕ} (hc : ¬ p ∣ c)
    (hc2 : 2 ≤ c) {ι : Type*} {α : ι → ℤ_[p]} (hα : LinearIndependent ℚ (fun i ↦ (α i : ℚ_[p])))
    {s : Finset ι} {w : ι → ℤ_[p]} (hw : ∃ i ∈ s, IsUnit (w i)) :
    TauCeti.Iwasawa.seriesMu ℤ_[p]
      (∑ i ∈ s, w i • rationalDilationMeasure (bernoulliUnitPair p hc) (α i)).amiceTransform = 0 :=
  sinnott_measure_seriesMu_eq_zero_of_exists_isUnit
    (bernoulliUnitPair_toResidueRatFunc_notMem_range_C p hc hc2) hα hw

/-- The $O$-integral rational pair $(P_\chi(Z), G_f(Z))$ attached to a Dirichlet character $\chi$
modulo $f$ when `IsUnit (algebraMap ℤ O f)`. -/
noncomputable def dirichletBernoulliPair {O : Type*} [CommRing O] {f : ℕ}
    (hf : IsUnit (algebraMap ℤ O f)) (χ : DirichletCharacter O f) :
    RationalReduction.IntegralRationalPair O where
  num := BernoulliRational.dirichletNumPoly χ
  den := (BernoulliRational.bernoulliGeomPoly f).map (Int.castRingHom O)
  isUnit_eval_one := by
    rw [BernoulliRational.eval_one_map_bernoulliGeomPoly]
    simpa using hf

@[simp]
theorem dirichletBernoulliPair_num {O : Type*} [CommRing O] {f : ℕ}
    (hf : IsUnit (algebraMap ℤ O f)) (χ : DirichletCharacter O f) :
    (dirichletBernoulliPair hf χ).num = BernoulliRational.dirichletNumPoly χ :=
  rfl

@[simp]
theorem dirichletBernoulliPair_den {O : Type*} [CommRing O] {f : ℕ}
    (hf : IsUnit (algebraMap ℤ O f)) (χ : DirichletCharacter O f) :
    (dirichletBernoulliPair hf χ).den =
      (BernoulliRational.bernoulliGeomPoly f).map (Int.castRingHom O) :=
  rfl

theorem dirichletBernoulliPair_mul_constantCoeff {O : Type*} [CommRing O] {f : ℕ}
    (hf : IsUnit (algebraMap ℤ O f)) (χ : DirichletCharacter O f) :
    (f : O) * (dirichletBernoulliPair hf χ).toSeries.constantCoeff =
      -∑ a ∈ Finset.range f, χ a * (a : O) := by
  have h := RationalReduction.den_eval_one_mul_constantCoeff_toSeries (dirichletBernoulliPair hf χ)
  rwa [dirichletBernoulliPair_den, BernoulliRational.eval_one_map_bernoulliGeomPoly,
    dirichletBernoulliPair_num, BernoulliRational.eval_one_dirichletNumPoly] at h

/-- Constant-term identification with $-B_{1, \chi}$ over any integral domain
$\mathbb{Q}$-algebra. -/
theorem dirichletBernoulliPair_constantCoeff_eq_neg_generalizedBernoulli {K : Type*}
    [CommRing K] [IsDomain K] [Algebra ℚ K] {f : ℕ} [NeZero f]
    (hf : IsUnit (algebraMap ℤ K f)) {χ : DirichletCharacter K f} (hχ : χ ≠ 1) :
    (dirichletBernoulliPair hf χ).toSeries.constantCoeff = -χ.generalizedBernoulli 1 := by
  have hmul := RationalReduction.den_eval_one_mul_constantCoeff_toSeries
    (dirichletBernoulliPair hf χ)
  rw [dirichletBernoulliPair_den, BernoulliRational.eval_one_map_bernoulliGeomPoly,
    dirichletBernoulliPair_num,
    BernoulliRational.eval_one_dirichletNumPoly_eq_neg_mul_generalizedBernoulli_one hχ] at hmul
  have hf_unit : IsUnit (f : K) := by simpa using hf
  apply hf_unit.mul_left_cancel
  rw [hmul, mul_neg]

theorem dirichletBernoulliPair_padicInt_coe_constantCoeff {p f : ℕ} [Fact p.Prime] [NeZero f]
    (hf : IsUnit (algebraMap ℤ ℤ_[p] f)) {χ : DirichletCharacter ℤ_[p] f} (hχ : χ ≠ 1) :
    (((dirichletBernoulliPair hf χ).toSeries.constantCoeff : ℤ_[p]) : ℚ_[p]) =
      -DirichletCharacter.generalizedBernoulli
        (χ.ringHomComp (PadicInt.Coe.ringHom (p := p))) 1 := by
  let j : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom (p := p)
  have hj_inj : Function.Injective j := fun _ _ h ↦ PadicInt.coe_inj.mp h
  let χQ : DirichletCharacter ℚ_[p] f := χ.ringHomComp j
  have hχQ : χQ ≠ 1 := (MulChar.ringHomComp_ne_one_iff hj_inj).mpr hχ
  have hfQ : IsUnit (algebraMap ℤ ℚ_[p] f) := by
    have h := hf.map j
    rwa [show j (algebraMap ℤ ℤ_[p] f) = algebraMap ℤ ℚ_[p] f by simp [j]] at h
  have hmul_qp := congrArg j (dirichletBernoulliPair_mul_constantCoeff hf χ)
  simp only [j, map_mul, map_natCast, map_neg, map_sum] at hmul_qp
  have hsum_eq :
      -(∑ x ∈ Finset.range f, PadicInt.Coe.ringHom (p := p) (χ x) * (x : ℚ_[p])) =
        (dirichletBernoulliPair hfQ χQ).num.eval 1 := by
    rw [dirichletBernoulliPair_num, BernoulliRational.eval_one_dirichletNumPoly]
    rfl
  rw [hsum_eq, dirichletBernoulliPair_num,
    BernoulliRational.eval_one_dirichletNumPoly_eq_neg_mul_generalizedBernoulli_one hχQ,
    PadicInt.Coe.ringHom_apply] at hmul_qp
  have hfQ_unit : IsUnit (f : ℚ_[p]) := by simpa using hfQ
  apply hfQ_unit.mul_left_cancel
  rw [hmul_qp, mul_neg]

theorem dirichletBernoulliPair_toResidueRatFunc_notMem_range_C {O : Type*} [CommRing O]
    [IsDomain O] [IsLocalRing O] {f : ℕ} [NeZero f] (hf : IsUnit (algebraMap ℤ O f))
    {χ : DirichletCharacter O f} (hχ : χ ≠ 1) :
    (dirichletBernoulliPair hf χ).toResidueRatFunc ∉ Set.range RatFunc.C := by
  have hhom :
      (IsLocalRing.residue O).comp (Int.castRingHom O) =
        Int.castRingHom (IsLocalRing.ResidueField O) :=
    RingHom.ext_int _ _
  change algebraMap _ _ ((BernoulliRational.dirichletNumPoly χ).map (IsLocalRing.residue O)) /
    algebraMap _ _ (((BernoulliRational.bernoulliGeomPoly f).map (Int.castRingHom O)).map
      (IsLocalRing.residue O)) ∉ Set.range RatFunc.C
  rw [Polynomial.map_map, hhom]
  exact BernoulliRational.dirichletRatFunc_notMem_range_C hχ (IsLocalRing.residue O)

/-- **Single-Character $\mu = 0$ Theorem** for `dirichletBernoulliPair hf χ` ($\chi \neq 1$). -/
theorem sinnott_dirichletBernoulli_single_seriesMu_eq_zero {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {f : ℕ} [NeZero f] (hf : IsUnit (algebraMap ℤ O f))
    {χ : DirichletCharacter O f} (hχ : χ ≠ 1) :
    (dirichletBernoulliPair hf χ).toSeries ≠ 0 ∧
      TauCeti.Iwasawa.seriesMu O (dirichletBernoulliPair hf χ).toSeries = 0 := by
  rw [RationalReduction.ne_zero_and_seriesMu_toSeries_eq_zero_iff_toResidueRatFunc_ne_zero]
  intro hzero
  exact dirichletBernoulliPair_toResidueRatFunc_notMem_range_C hf hχ
    ⟨0, by rw [map_zero, hzero]⟩

theorem sinnott_dirichletBernoulli_coe_seriesMu {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O]
    [CharP (IsLocalRing.ResidueField O) p] {f : ℕ} [NeZero f] (hf : IsUnit (algebraMap ℤ O f))
    {χ : DirichletCharacter O f} (hχ : χ ≠ 1) {ι : Type*} {α : ι → ℤ_[p]}
    (hα : LinearIndependent ℚ (fun i ↦ (α i : ℚ_[p]))) {s : Finset ι} {w : ι → O}
    (hw : ∃ i ∈ s, w i ≠ 0) :
    ∑ i ∈ s, w i • rationalDilationSeries (dirichletBernoulliPair hf χ) (α i) ≠ 0 ∧
      (TauCeti.Iwasawa.seriesMu O
          (∑ i ∈ s, w i • rationalDilationSeries (dirichletBernoulliPair hf χ) (α i)) : ℕ∞) =
        s.inf fun i ↦ IsDiscreteValuationRing.addVal O (w i) :=
  sinnott_coe_seriesMu_sum_rationalDilationSeries
    (dirichletBernoulliPair_toResidueRatFunc_notMem_range_C hf hχ) hα hw

/-- **Multi-Dilation $\mu = 0$ Theorem** for `dirichletBernoulliPair hf χ` ($\chi \neq 1$). -/
theorem sinnott_dirichletBernoulli_seriesMu_eq_zero {p : ℕ} [Fact p.Prime] {O : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O]
    [CharP (IsLocalRing.ResidueField O) p] {f : ℕ} [NeZero f] (hf : IsUnit (algebraMap ℤ O f))
    {χ : DirichletCharacter O f} (hχ : χ ≠ 1) {ι : Type*} {α : ι → ℤ_[p]}
    (hα : LinearIndependent ℚ (fun i ↦ (α i : ℚ_[p]))) {s : Finset ι} {w : ι → O}
    (hw : ∃ i ∈ s, IsUnit (w i)) :
    TauCeti.Iwasawa.seriesMu O
      (∑ i ∈ s, w i • rationalDilationSeries (dirichletBernoulliPair hf χ) (α i)) = 0 :=
  sinnott_seriesMu_eq_zero_of_exists_isUnit
    (dirichletBernoulliPair_toResidueRatFunc_notMem_range_C hf hχ) hα hw

end BernoulliRationalFamilies

/-! ### 4. Unconditional Rank-2 Sinnott Witnesses and Sharpness Constructions -/

section RankTwoWitnessesAndSharpness

private lemma exists_fin_two_isUnit {R : Type*} [Monoid R] {c₀ c₁ : R}
    (hw : IsUnit c₀ ∨ IsUnit c₁) :
    ∃ i ∈ (Finset.univ : Finset (Fin 2)), IsUnit (![c₀, c₁] i) := by
  rcases hw with h₀ | h₁
  · exact ⟨0, Finset.mem_univ 0, h₀⟩
  · exact ⟨1, Finset.mem_univ 1, h₁⟩

private lemma exists_fin_two_ne_zero {R : Type*} [MonoidWithZero R] [Nontrivial R] {c₀ c₁ : R}
    (hw : IsUnit c₀ ∨ IsUnit c₁) :
    ∃ i ∈ (Finset.univ : Finset (Fin 2)), (![c₀, c₁] i) ≠ 0 := by
  rcases hw with h₀ | h₁
  · exact ⟨0, Finset.mem_univ 0, h₀.ne_zero⟩
  · exact ⟨1, Finset.mem_univ 1, h₁.ne_zero⟩

/-- **Unconditional Rank-2 Sinnott Bernoulli Theorem** for every prime $p \ge 2$ at
`(1, henselQuadUnit p)`. -/
theorem sinnott_rankTwo_bernoulli_mu_eq_zero (p : ℕ) [Fact p.Prime] {c : ℕ} (hc2 : 2 ≤ c)
    (hc : ¬ p ∣ c) {c₀ c₁ : ℤ_[p]} (hw : IsUnit c₀ ∨ IsUnit c₁) :
    c₀ • rationalDilationMeasure (bernoulliRationalPair p hc) 1 +
        c₁ • rationalDilationMeasure (bernoulliRationalPair p hc)
          (QuadraticPadic.henselQuadUnit p) ≠ 0 ∧
      TauCeti.Iwasawa.seriesMu ℤ_[p]
        (c₀ • rationalDilationMeasure (bernoulliRationalPair p hc) 1 +
          c₁ • rationalDilationMeasure (bernoulliRationalPair p hc)
            (QuadraticPadic.henselQuadUnit p)).amiceTransform = 0 := by
  have hsum :
      (∑ i : Fin 2, (![c₀, c₁] i) •
          rationalDilationMeasure (bernoulliRationalPair p hc) (QuadraticPadic.quadIndepPair p i)) =
        c₀ • rationalDilationMeasure (bernoulliRationalPair p hc) 1 +
          c₁ • rationalDilationMeasure (bernoulliRationalPair p hc)
            (QuadraticPadic.henselQuadUnit p) := by
    rw [Fin.sum_univ_two]
    rfl
  rw [← hsum]
  exact ⟨(sinnott_bernoulliRational_coe_seriesMu hc hc2
      (QuadraticPadic.linearIndependent_rat_quadIndepPair p) (exists_fin_two_ne_zero hw)).1,
    sinnott_bernoulliRational_seriesMu_eq_zero hc hc2
      (QuadraticPadic.linearIndependent_rat_quadIndepPair p) (exists_fin_two_isUnit hw)⟩

/-- **Unconditional Rank-2 Sinnott Unit-Restricted Bernoulli Theorem** for every prime $p \ge 2$. -/
theorem sinnott_rankTwo_bernoulliUnit_mu_eq_zero (p : ℕ) [Fact p.Prime] {c : ℕ} (hc2 : 2 ≤ c)
    (hc : ¬ p ∣ c) {c₀ c₁ : ℤ_[p]} (hw : IsUnit c₀ ∨ IsUnit c₁) :
    c₀ • rationalDilationMeasure (bernoulliUnitPair p hc) 1 +
        c₁ • rationalDilationMeasure (bernoulliUnitPair p hc)
          (QuadraticPadic.henselQuadUnit p) ≠ 0 ∧
      TauCeti.Iwasawa.seriesMu ℤ_[p]
        (c₀ • rationalDilationMeasure (bernoulliUnitPair p hc) 1 +
          c₁ • rationalDilationMeasure (bernoulliUnitPair p hc)
            (QuadraticPadic.henselQuadUnit p)).amiceTransform = 0 := by
  have hsum :
      (∑ i : Fin 2, (![c₀, c₁] i) •
          rationalDilationMeasure (bernoulliUnitPair p hc) (QuadraticPadic.quadIndepPair p i)) =
        c₀ • rationalDilationMeasure (bernoulliUnitPair p hc) 1 +
          c₁ • rationalDilationMeasure (bernoulliUnitPair p hc)
            (QuadraticPadic.henselQuadUnit p) := by
    rw [Fin.sum_univ_two]
    rfl
  rw [← hsum]
  exact ⟨(sinnott_bernoulliUnit_coe_seriesMu hc hc2
      (QuadraticPadic.linearIndependent_rat_quadIndepPair p) (exists_fin_two_ne_zero hw)).1,
    sinnott_bernoulliUnit_seriesMu_eq_zero hc hc2
      (QuadraticPadic.linearIndependent_rat_quadIndepPair p) (exists_fin_two_isUnit hw)⟩

theorem sinnott_rankTwo_dirichletBernoulli_mu_eq_zero (p : ℕ) [Fact p.Prime] {O : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O]
    [CharP (IsLocalRing.ResidueField O) p] {f : ℕ} [NeZero f] (hf : IsUnit (algebraMap ℤ O f))
    {χ : DirichletCharacter O f} (hχ : χ ≠ 1) {c₀ c₁ : O} (hw : IsUnit c₀ ∨ IsUnit c₁) :
    c₀ • rationalDilationSeries (dirichletBernoulliPair hf χ) (1 : ℤ_[p]) +
        c₁ • rationalDilationSeries (dirichletBernoulliPair hf χ)
          (QuadraticPadic.henselQuadUnit p) ≠ 0 ∧
      TauCeti.Iwasawa.seriesMu O
        (c₀ • rationalDilationSeries (dirichletBernoulliPair hf χ) (1 : ℤ_[p]) +
          c₁ • rationalDilationSeries (dirichletBernoulliPair hf χ)
            (QuadraticPadic.henselQuadUnit p)) = 0 := by
  have hsum :
      (∑ i : Fin 2, (![c₀, c₁] i) •
          rationalDilationSeries (dirichletBernoulliPair hf χ) (QuadraticPadic.quadIndepPair p i)) =
        c₀ • rationalDilationSeries (dirichletBernoulliPair hf χ) (1 : ℤ_[p]) +
          c₁ • rationalDilationSeries (dirichletBernoulliPair hf χ)
            (QuadraticPadic.henselQuadUnit p) := by
    rw [Fin.sum_univ_two]
    rfl
  rw [← hsum]
  exact ⟨(sinnott_dirichletBernoulli_coe_seriesMu hf hχ
      (QuadraticPadic.linearIndependent_rat_quadIndepPair p) (exists_fin_two_ne_zero hw)).1,
    sinnott_dirichletBernoulli_seriesMu_eq_zero hf hχ
      (QuadraticPadic.linearIndependent_rat_quadIndepPair p) (exists_fin_two_isUnit hw)⟩

/-- Parameter-free dyadic rank-2 Bernoulli witness at $(p = 2, c = 3)$. -/
theorem sinnott_rankTwo_bernoulli_dyadic_witness :
    let hc : ¬ 2 ∣ 3 := by decide
    2 * bernoulliRationalMeasure 2 hc 1 = 2 ∧
      bernoulliUnitMeasure 2 hc 1 = 0 ∧
      TauCeti.Iwasawa.seriesMu ℤ_[2]
        ((1 : ℤ_[2]) • rationalDilationMeasure (bernoulliRationalPair 2 hc) 1 +
          (1 : ℤ_[2]) • rationalDilationMeasure (bernoulliRationalPair 2 hc)
            (QuadraticPadic.henselQuadUnit 2)).amiceTransform = 0 ∧
      TauCeti.Iwasawa.seriesMu ℤ_[2]
        ((1 : ℤ_[2]) • rationalDilationMeasure (bernoulliUnitPair 2 hc) 1 +
          (1 : ℤ_[2]) • rationalDilationMeasure (bernoulliUnitPair 2 hc)
            (QuadraticPadic.henselQuadUnit 2)).amiceTransform = 0 := by
  intro hc
  have hm := bernoulliRationalMeasure_two_mul_apply_one 2 hc
  have h3 : ((3 : ℕ) : ℤ_[2]) - 1 = 2 := by norm_num
  rw [h3] at hm
  exact ⟨hm, bernoulliUnitMeasure_apply_one 2 hc,
    (sinnott_rankTwo_bernoulli_mu_eq_zero 2 (by decide) hc (Or.inl isUnit_one)).2,
    (sinnott_rankTwo_bernoulliUnit_mu_eq_zero 2 (by decide) hc (Or.inl isUnit_one)).2⟩

/-- Parameter-free ternary rank-2 Bernoulli witness at $(p = 3, c = 2)$. -/
theorem sinnott_rankTwo_bernoulli_ternary_witness :
    let hc : ¬ 3 ∣ 2 := by decide
    2 * bernoulliRationalMeasure 3 hc 1 = 1 ∧
      bernoulliUnitMeasure 3 hc 1 = 0 ∧
      TauCeti.Iwasawa.seriesMu ℤ_[3]
        ((1 : ℤ_[3]) • rationalDilationMeasure (bernoulliRationalPair 3 hc) 1 +
          (1 : ℤ_[3]) • rationalDilationMeasure (bernoulliRationalPair 3 hc)
            (QuadraticPadic.henselQuadUnit 3)).amiceTransform = 0 ∧
      TauCeti.Iwasawa.seriesMu ℤ_[3]
        ((1 : ℤ_[3]) • rationalDilationMeasure (bernoulliUnitPair 3 hc) 1 +
          (1 : ℤ_[3]) • rationalDilationMeasure (bernoulliUnitPair 3 hc)
            (QuadraticPadic.henselQuadUnit 3)).amiceTransform = 0 := by
  intro hc
  have hm := bernoulliRationalMeasure_two_mul_apply_one 3 hc
  have h2 : ((2 : ℕ) : ℤ_[3]) - 1 = 1 := by norm_num
  rw [h2] at hm
  exact ⟨hm, bernoulliUnitMeasure_apply_one 3 hc,
    (sinnott_rankTwo_bernoulli_mu_eq_zero 3 (by decide) hc (Or.inl isUnit_one)).2,
    (sinnott_rankTwo_bernoulliUnit_mu_eq_zero 3 (by decide) hc (Or.inl isUnit_one)).2⟩

/-- Parameter-free dyadic Dirichlet-twisted witness for `quadCharModThree` at $p = 2$. -/
theorem sinnott_rankTwo_quadCharModThree_dyadic_witness :
    let hf : IsUnit (algebraMap ℤ ℤ_[2] (3 : ℕ)) := by
      simpa [BernoulliRational.eval_one_map_bernoulliGeomPoly] using
        BernoulliRational.isUnit_eval_one_bernoulliGeomPoly_padicInt (p := 2) (c := 3) (by decide)
    let χ₂ : DirichletCharacter ℤ_[2] 3 :=
      BernoulliRational.quadCharModThree.ringHomComp (Int.castRingHom ℤ_[2])
    χ₂ ≠ 1 ∧
      (dirichletBernoulliPair hf χ₂).toSeries ≠ 0 ∧
      TauCeti.Iwasawa.seriesMu ℤ_[2] (dirichletBernoulliPair hf χ₂).toSeries = 0 ∧
      TauCeti.Iwasawa.seriesMu ℤ_[2]
        ((1 : ℤ_[2]) • rationalDilationSeries (dirichletBernoulliPair hf χ₂) (1 : ℤ_[2]) +
          (1 : ℤ_[2]) • rationalDilationSeries (dirichletBernoulliPair hf χ₂)
            (QuadraticPadic.henselQuadUnit 2)) = 0 := by
  intro hf χ₂
  have : CharP (IsLocalRing.ResidueField ℤ_[2]) 2 :=
    RationalReduction.charP_residueField_padicInt 2
  have hχ₂ : χ₂ ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α := ℤ_[2]))).mpr
      BernoulliRational.quadCharModThree_ne_one
  obtain ⟨hne, hmu1⟩ := sinnott_dirichletBernoulli_single_seriesMu_eq_zero hf hχ₂
  exact ⟨hχ₂, hne, hmu1,
    (sinnott_rankTwo_dirichletBernoulli_mu_eq_zero 2 hf hχ₂ (Or.inl isUnit_one)).2⟩

private lemma isUnit_prime_sub_one_padicInt (p : ℕ) [Fact p.Prime] :
    IsUnit ((p : ℤ_[p]) - 1) := by
  rw [← not_not (a := IsUnit ((p : ℤ_[p]) - 1)), PadicInt.not_isUnit_iff_dvd]
  intro hdvd
  have h1 : (p : ℤ_[p]) ∣ 1 := by
    have hsub := dvd_sub (dvd_refl (p : ℤ_[p])) hdvd
    rwa [sub_sub_cancel] at hsub
  exact PadicInt.irreducible_p.not_isUnit (isUnit_of_dvd_one h1)

/-- **Sharpness of $\mathbb{Q}$-Linear Independence (Dependent Exponents, Unit Weights)**: at
`α = ![1, 1]` and unit weights `![1, p - 1]`, the sum equals `C p * F_c` with `seriesMu = 1 ≠ 0`. -/
theorem not_sinnott_mu_zero_dependent_unit_weights (p : ℕ) [Fact p.Prime] {c : ℕ}
    (hc2 : 2 ≤ c) (hc : ¬ p ∣ c) :
    let w : Fin 2 → ℤ_[p] := ![1, (p : ℤ_[p]) - 1]
    let α : Fin 2 → ℤ_[p] := ![1, 1]
    IsUnit (w 0) ∧ IsUnit (w 1) ∧
      (∑ i : Fin 2, w i • rationalDilationSeries (bernoulliRationalPair p hc) (α i)) =
        PowerSeries.C (p : ℤ_[p]) * (bernoulliRationalPair p hc).toSeries ∧
      TauCeti.Iwasawa.seriesMu ℤ_[p]
        (∑ i : Fin 2, w i • rationalDilationSeries (bernoulliRationalPair p hc) (α i)) = 1 ∧
      TauCeti.Iwasawa.seriesMu ℤ_[p]
        (∑ i : Fin 2, w i • rationalDilationSeries (bernoulliRationalPair p hc) (α i)) ≠ 0 := by
  intro w α
  let F : ℤ_[p]⟦X⟧ := (bernoulliRationalPair p hc).toSeries
  have hsum :
      (∑ i : Fin 2, w i • rationalDilationSeries (bernoulliRationalPair p hc) (α i)) =
        PowerSeries.C (p : ℤ_[p]) * F := by
    rw [Fin.sum_univ_two]
    change (1 : ℤ_[p]) • rationalDilationSeries (bernoulliRationalPair p hc) 1 +
        ((p : ℤ_[p]) - 1) • rationalDilationSeries (bernoulliRationalPair p hc) 1 =
      PowerSeries.C (p : ℤ_[p]) * F
    rw [rationalDilationSeries_one, ← add_smul, add_sub_cancel, PowerSeries.smul_eq_C_mul]
  have hrat_ne : (bernoulliRationalPair p hc).toResidueRatFunc ≠ 0 := fun h0 ↦
    bernoulliRationalPair_toResidueRatFunc_notMem_range_C p hc hc2 ⟨0, by rw [map_zero, h0]⟩
  obtain ⟨hF_ne, hF_mu⟩ :=
    (RationalReduction.ne_zero_and_seriesMu_toSeries_eq_zero_iff_toResidueRatFunc_ne_zero
      (bernoulliRationalPair p hc)).mpr hrat_ne
  have hCp_ne : (PowerSeries.C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ≠ 0 :=
    (map_ne_zero_iff PowerSeries.C PowerSeries.C_injective).mpr PadicInt.irreducible_p.ne_zero
  have hmu1 :
      TauCeti.Iwasawa.seriesMu ℤ_[p] (PowerSeries.C (p : ℤ_[p]) * F) = 1 := by
    rw [TauCeti.Iwasawa.seriesMu_mul hCp_ne hF_ne,
      show (PowerSeries.C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) = (PowerSeries.C (p : ℤ_[p])) ^ 1 from
        (pow_one _).symm,
      TauCeti.Iwasawa.seriesMu_C_pow PadicInt.irreducible_p 1, hF_mu, add_zero]
  refine ⟨isUnit_one, isUnit_prime_sub_one_padicInt p, hsum, ?_, ?_⟩
  · rw [hsum, hmu1]
  · rw [hsum, hmu1]
    exact Nat.one_ne_zero

theorem sinnott_transcendental_one_prime_exponents (p : ℕ) [Fact p.Prime] (i : Fin 2) :
    Transcendental (ZMod p)
      (FrobeniusBinomial.charPBinomLaurent p (ZMod p) (![(1 : ℤ_[p]), (p : ℤ_[p])] i)) := by
  fin_cases i
  · exact FrobeniusBinomial.transcendental_charPBinomLaurent p (ZMod p) one_ne_zero
  · exact FrobeniusBinomial.transcendental_charPBinomLaurent p (ZMod p)
      PadicInt.irreducible_p.ne_zero

/-- **Sharpness of $\mathbb{Q}$-Linear Independence for Distinct Exponents `![1, p]`**: $1 \neq p$,
yet $R_0(Z) = Z^p$ and $R_1(Z) = -Z$ satisfy $R_0(t^1) + R_1(t^p) = 0$ in
`LaurentSeries (ZMod p)`. -/
theorem not_sinnott_separation_one_prime_exponents (p : ℕ) [Fact p.Prime] :
    let R : Fin 2 → RatFunc (ZMod p) := ![RatFunc.X ^ p, -RatFunc.X]
    (1 : ℤ_[p]) ≠ (p : ℤ_[p]) ∧
      R 0 ∉ Set.range RatFunc.C ∧
      R 1 ∉ Set.range RatFunc.C ∧
      (∑ i : Fin 2, RationalSeparation.ratFuncEval
        (sinnott_transcendental_one_prime_exponents p i) (R i)) = 0 := by
  intro R
  have hp : p.Prime := Fact.out
  have h1p : (1 : ℤ_[p]) ≠ (p : ℤ_[p]) := fun h ↦
    PadicInt.irreducible_p.not_isUnit (h ▸ isUnit_one)
  have hR0 : (RatFunc.X : RatFunc (ZMod p)) ^ p ∉ Set.range RatFunc.C := by
    rintro ⟨a, ha⟩
    rw [← RatFunc.algebraMap_C, ← RatFunc.algebraMap_X, ← map_pow] at ha
    have hpoly : (Polynomial.C a : (ZMod p)[X]) = Polynomial.X ^ p :=
      RatFunc.algebraMap_injective (ZMod p) ha
    have hev0 := congrArg (Polynomial.eval 0) hpoly
    have hev1 := congrArg (Polynomial.eval 1) hpoly
    simp only [Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      zero_pow hp.ne_zero, one_pow] at hev0 hev1
    exact zero_ne_one (hev0.symm.trans hev1)
  have hR1 : -(RatFunc.X : RatFunc (ZMod p)) ∉ Set.range RatFunc.C := by
    rintro ⟨a, ha⟩
    refine RationalSeparation.X_notMem_range_C (k := ZMod p) ⟨-a, ?_⟩
    rw [map_neg, ha, neg_neg]
  refine ⟨h1p, hR0, hR1, ?_⟩
  rw [Fin.sum_univ_two]
  change RationalSeparation.ratFuncEval (sinnott_transcendental_one_prime_exponents p 0)
      (RatFunc.X ^ p) +
    RationalSeparation.ratFuncEval (sinnott_transcendental_one_prime_exponents p 1)
      (-RatFunc.X) = 0
  rw [map_pow, map_neg, RationalSeparation.ratFuncEval_X, RationalSeparation.ratFuncEval_X]
  change (FrobeniusBinomial.charPBinomLaurent p (ZMod p) 1) ^ p +
      -(FrobeniusBinomial.charPBinomLaurent p (ZMod p) (p : ℤ_[p])) = 0
  rw [FrobeniusBinomial.charPBinomLaurent_natCast, FrobeniusBinomial.charPBinomLaurent_one,
    add_neg_cancel]

@[simp]
theorem bernoulliRationalPair_one_toSeries (p : ℕ) [Fact p.Prime] :
    (bernoulliRationalPair p (Fact.out : p.Prime).not_dvd_one).toSeries = 0 := by
  rw [RationalReduction.toSeries_eq_zero_iff, bernoulliRationalPair_num,
    BernoulliRational.bernoulliNumPoly_one, Polynomial.map_zero]

@[simp]
theorem bernoulliRationalMeasure_one (p : ℕ) [Fact p.Prime] :
    bernoulliRationalMeasure p (Fact.out : p.Prime).not_dvd_one = 0 := by
  simp [bernoulliRationalMeasure]

/-- **Sharpness of $2 \le c$**: at $c = 1$, every dilated Bernoulli measure sum vanishes. -/
theorem not_sinnott_nonzero_bernoulliRational_one (p : ℕ) [Fact p.Prime] {ι : Type*}
    (s : Finset ι) (w : ι → ℤ_[p]) (α : ι → ℤ_[p]) :
    ∑ i ∈ s, w i • rationalDilationMeasure
      (bernoulliRationalPair p (Fact.out : p.Prime).not_dvd_one) (α i) = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← bernoulliRationalMeasure_map_mulLeft, bernoulliRationalMeasure_one, map_zero, smul_zero]

end RankTwoWitnessesAndSharpness

end Iwasawa
