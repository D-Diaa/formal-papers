module

public import TauCeti.NumberTheory.ModularForms.AtkinLehner.Normalized
public import TauCeti.NumberTheory.ModularForms.Basic
public import TauCeti.NumberTheory.ModularForms.CuspFormSubmodule
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Bernoulli
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.ConstantTerm
public import PaperLib.NumberTheory.ModularForms.EisensteinBasis
public import PaperLib.NumberTheory.ModularForms.AtkinLehnerExtension
public import PaperLib.NumberTheory.Automorphic.RankinCohen.ModularForm

import PaperLib.NumberTheory.Automorphic.RankinCohen.Bracket
import PaperLib.NumberTheory.ModularForms.EisensteinCongruence
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.NumberTheory.ModularForms.Cusps.Basic

/-!
# Cross-Stack Eisenstein, Cusp-Submodule, Rankin–Cohen, and Atkin–Lehner Interoperability

This module unifies the modular-form, Eisenstein-series, cusp-form submodule, Rankin–Cohen
differential bracket, and Atkin–Lehner extension interfaces across `Mathlib`, `TauCeti`, and
`PaperLib`:

1. **Eisenstein Constant-Term, Bernoulli Normalization, and Monomial Basis Bridges**: Connects
   `ModularForm.constantTermAt` at the cusp $\infty$ (`ConstantTerm`) with zeroth $q$-expansion
   coefficients and generalized Bernoulli numbers (`Bernoulli`), proves the exact scalar bridge
   identifying `TauCeti.EisensteinSeries.normalizedCharEisensteinSeriesMF` at trivial modulus-one
   characters with `-B_k / (2k) • ModularForm.E hk` on the upper half-plane $\mathbb{H}$, and
   identifies the zeroth $q$-expansion coefficient of any level-one modular form with the sum of its
   coordinates in `ModularForm.eisensteinBasis`.
2. **Direct-Sum Decomposition $M_k(\mathrm{SL}_2(\mathbb{Z})) = \mathbb{C} E_k \oplus
   S_k(\mathrm{SL}_2(\mathbb{Z}))$**: Proves internal direct-sum complementarity (`IsCompl`) of the
   Eisenstein line $\mathbb{C} \cdot E_k$ and `ModularForm.cuspFormSubmodule` for every even weight
   $k \ge 3$, constructs the canonical $\mathbb{C}$-linear projection onto cusp forms and the
   direct-sum isomorphism $(\mathbb{C} \times S_k(\mathrm{SL}_2(\mathbb{Z}))) \simeq_{\mathbb{C}}
   M_k(\mathrm{SL}_2(\mathbb{Z}))$, and deduces the basis cardinality relation between
   `ModularForm.monomialBasisFinset` and `CuspForm.cuspExponentFinset`.
3. **Rankin–Cohen Cuspidality, Graded Commutativity, and Graded Jacobi Identity**: Proves that for
   every determinant-one subgroup $\Gamma \le \mathrm{GL}_2(\mathbb{R})$ and every positive degree
   $n \ge 1$, the bundled Rankin–Cohen bracket $[F, G]_n^{(k_1, k_2)}$ maps into
   `ModularForm.cuspFormSubmodule` (with sharpness at $n = 0$ witnessed on Eisenstein series), and
   establishes bundled `ModularForm` and `CuspForm` graded skew-symmetry and Zagier's degree-one
   graded Jacobi identity.
4. **Atkin–Lehner and $\Gamma_0(N) + S$ Stability of `cuspFormSubmodule`**: Proves that normalized
   Atkin–Lehner involutions $\mathcal{W}_Q$ (`Q ∥ N`) stabilize `ModularForm.cuspFormSubmodule`
   with equality of image and preimage, proves descent/restriction equivalence and trace stability
   for `ModularForm.atkinLehnerExtension N S`, proves cuspidality of character-weighted Hall-divisor
   sums built from level-one cusp forms, and exhibits a concrete nonzero cusp form on
   $\Gamma_0(6) + w_6$ in weight $12$.

## Main declarations

- `PaperLib.NumberTheory.ModularForms.CrossStackInterop.bernoulli_even_ne_zero`,
  `constantTermAt_one_normalizedCharEisenstein_eq_bernoulli`,
  `PaperLib.NumberTheory.ModularForms.CrossStackInterop.eisensteinConstantTerm_bernoulli_bridge`:
  nonvanishing of even Bernoulli numbers, cusp-$\infty$ constant-term Bernoulli identity, and
  normalization bridge between `TauCeti` character Eisenstein series, `ModularForm.E`, and
  `ModularForm.eisensteinBasis`.
- `PaperLib.NumberTheory.ModularForms.CrossStackInterop.eisensteinLine`,
  `modularSpace_eq_eisenstein_add_cuspSubmodule`,
  `PaperLib.NumberTheory.ModularForms.CrossStackInterop.cuspProjection`,
  `PaperLib.NumberTheory.ModularForms.CrossStackInterop.eisensteinCuspDirectSumEquiv`:
  Eisenstein line, `IsCompl` decomposition onto `ModularForm.cuspFormSubmodule`, linear cusp
  projection, and explicit $\mathbb{C}$-linear direct-sum isomorphism.
- `PaperLib.NumberTheory.ModularForms.CrossStackInterop.rankinCohen_pos_mapsTo_cuspFormSubmodule`,
  `PaperLib.NumberTheory.ModularForms.CrossStackInterop.rankinCohen_gradedComm`,
  `PaperLib.NumberTheory.ModularForms.CrossStackInterop.rankinCohen_gradedJacobi_identity`:
  positive-degree Rankin–Cohen cuspidality into `cuspFormSubmodule`, graded commutativity, and
  bundled degree-one graded Jacobi identity.
- `PaperLib.NumberTheory.ModularForms.CrossStackInterop.atkinLehner_preserves_cuspFormSubmodule`,
  `restrict_atkinLehnerExtension_mem_cuspFormSubmodule_iff`,
  `hallDivisorModularForm_mem_cuspFormSubmodule`,
  `exists_nontrivial_cuspForm_atkinLehnerExtension_six_twelve`:
  Atkin–Lehner stability of `cuspFormSubmodule`, $\Gamma_0(N) + S$ cusp-submodule equivalence,
  Hall-divisor cusp lifting, and level-$6$ weight-$12$ witness.
-/

public noncomputable section

open Complex CongruenceSubgroup EisensteinSeries Matrix Matrix.SpecialLinearGroup ModularForm
  UpperHalfPlane
open PaperLib.NumberTheory.Automorphic.RankinCohen
open scoped MatrixGroups ModularForm Real TauCeti.ExactDivisor

namespace PaperLib.NumberTheory.ModularForms.CrossStackInterop

/-! ### 1. Eisenstein Constant-Term, Bernoulli Normalization, and Monomial Basis Bridges -/

/-- Every positive even Bernoulli number $B_k$ ($k \ge 2$ even) is nonzero in $\mathbb{Q}$. -/
theorem bernoulli_even_ne_zero {k : ℕ} (hk : k ≠ 0) (hk2 : Even k) : bernoulli k ≠ 0 := by
  rcases hk2 with ⟨m, hm⟩
  have hm0 : m ≠ 0 := by omega
  have h2m : k = 2 * m := by omega
  subst h2m
  intro hB
  have hzeta : riemannZeta (2 * (m : ℂ)) ≠ 0 := by
    refine riemannZeta_ne_zero_of_one_lt_re ?_
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.natCast_re, Complex.im_ofNat,
      Complex.natCast_im, mul_zero, sub_zero]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero hm0
    linarith
  have hval := riemannZeta_two_mul_nat hm0
  rw [hB, Rat.cast_zero, mul_zero, zero_div] at hval
  exact hzeta hval

/-- At modulus $1$, the generalized Bernoulli number $B_{k, \chi}$ of any character
$\chi : \mathrm{DirichletCharacter}\;\mathbb{C}\;1$ agrees with the classical Bernoulli number
$B_k$ for all $k \ne 1$. -/
theorem generalizedBernoulli_modOne_eq_bernoulli {k : ℕ} (hk : k ≠ 1)
    (χ : DirichletCharacter ℂ 1) :
    χ.generalizedBernoulli k = (bernoulli k : ℂ) := by
  rw [DirichletCharacter.generalizedBernoulli_modOne, ← bernoulli_eq_bernoulli'_of_ne_one hk]
  simp

/-- For any modular form $f$ of weight $k$ on $\Gamma_1(N)$ ($N \ge 1$), the constant term
`ModularForm.constantTermAt 1 f` at the cusp $\infty$ coincides with the zeroth $q$-expansion
coefficient `(qExpansion 1 f).coeff 0`. -/
theorem constantTermAt_one_eq_qExpansion_coeff_zero {N : ℕ} [NeZero N] {k : ℤ}
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ModularForm.constantTermAt 1 f = (qExpansion 1 f).coeff 0 := by
  have h1 : (1 : ℝ) ∈ ((Gamma1 N).map (mapGL ℝ)).strictPeriods :=
    TauCeti.one_mem_strictPeriods_Gamma1_map N
  have htr : ⇑(ModularForm.translate f (mapGL ℝ (1 : SL(2, ℤ)))) = ⇑f := by
    rw [ModularForm.coe_translate, map_one, SlashAction.slash_one]
  rw [ModularForm.constantTermAt_eq_valueAtInfty, htr,
    qExpansion_coeff_zero one_pos
      (ModularFormClass.analyticAt_cuspFunction_zero f one_pos h1)
      (SlashInvariantFormClass.periodic_comp_ofComplex f h1)]

/-- Cusp-$\infty$ constant-term formula for `TauCeti`'s normalized character Eisenstein series:
for $k \ge 3$, $u v \mid N$, parity $\psi(-1)\varphi(-1) = (-1)^k$, and primitive $\varphi$,
`constantTermAt 1 (normalizedCharEisensteinSeriesMF ψ φ hk huv)` equals
$-B_{k,\varphi}/(2k)$ when $u = 1$ and $0$ otherwise. -/
theorem constantTermAt_one_normalizedCharEisenstein_eq_bernoulli
    {u v N k : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)
    (hk : 3 ≤ (k : ℤ)) (huv : u * v ∣ N)
    (hpar : ψ (-1) * φ (-1) = (-1) ^ (k : ℤ)) (hφ : φ.IsPrimitive)
    (hv : NeZero v := NeZero.of_dvd ((dvd_mul_left v u).trans huv)) :
    ModularForm.constantTermAt 1
        (TauCeti.EisensteinSeries.normalizedCharEisensteinSeriesMF ψ φ hk huv) =
      if u = 1 then -φ.generalizedBernoulli k / (2 * (k : ℂ)) else 0 := by
  let _ := hv
  rw [constantTermAt_one_eq_qExpansion_coeff_zero,
    TauCeti.EisensteinSeries.qExpansion_normalizedCharEisensteinSeriesMF_coeff_zero ψ φ hk huv
      hpar hφ]

/-- Every Eisenstein monomial $E_4^a E_6^b$ (`ModularForm.eisensteinMonomial ab`) has zeroth
$q$-expansion coefficient equal to $1$. -/
theorem qExpansion_coeff_zero_eisensteinMonomial (ab : ℕ × ℕ) :
    (qExpansion 1 (ModularForm.eisensteinMonomial ab)).coeff 0 = 1 := by
  have hcoe : (ModularForm.eisensteinMonomial ab : ℍ → ℂ) =
      (((ModularForm.E₄.pow ab.1).mul (ModularForm.E₆.pow ab.2) :
        ModularForm 𝒮ℒ (ab.1 * 4 + ab.2 * 6 : ℤ)) : ℍ → ℂ) := by
    ext z
    rw [ModularForm.coe_eisensteinMonomial]
    simp
  rw [hcoe, ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  simp [PowerSeries.coeff_mul, PowerSeries.coeff_pow,
    E_qExpansion_coeff_zero _ ⟨2, rfl⟩, E_qExpansion_coeff_zero _ ⟨3, rfl⟩]

/-- Every basis element of `ModularForm.eisensteinBasis k` has zeroth $q$-expansion coefficient
equal to $1$. -/
theorem qExpansion_coeff_zero_eisensteinBasis (k : ℕ) (ab : ModularForm.monomialBasisFinset k) :
    (qExpansion 1 (ModularForm.eisensteinBasis k ab)).coeff 0 = 1 := by
  have hcoe : (ModularForm.eisensteinBasis k ab : ℍ → ℂ) =
      (ModularForm.eisensteinMonomial ab.1 : ℍ → ℂ) := by
    ext z
    simp [ModularForm.coe_eisensteinBasis_apply]
  rw [hcoe, qExpansion_coeff_zero_eisensteinMonomial]

/-- For every level-one modular form $f \in M_k(\mathrm{SL}_2(\mathbb{Z}))$ ($k \in \mathbb{N}$),
its zeroth $q$-expansion coefficient equals the sum of its coordinates in
`ModularForm.eisensteinBasis k`. -/
theorem qExpansion_coeff_zero_eq_sum_eisensteinBasis_repr (k : ℕ) (f : ModularForm 𝒮ℒ k) :
    (qExpansion 1 f).coeff 0 =
      ∑ ab : ModularForm.monomialBasisFinset k, (ModularForm.eisensteinBasis k).repr f ab := by
  have hsum_q : ∀ s : Finset (ModularForm.monomialBasisFinset k),
      (qExpansion 1
        (∑ ab ∈ s, (ModularForm.eisensteinBasis k).repr f ab •
          ModularForm.eisensteinBasis k ab : ModularForm 𝒮ℒ k)).coeff 0 =
      ∑ ab ∈ s, (ModularForm.eisensteinBasis k).repr f ab := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp [UpperHalfPlane.qExpansion_zero]
    | insert a t hat ih =>
      rw [Finset.sum_insert hat, Finset.sum_insert hat]
      have hadd : ((((ModularForm.eisensteinBasis k).repr f a •
            ModularForm.eisensteinBasis k a) +
          ∑ ab ∈ t, (ModularForm.eisensteinBasis k).repr f ab •
            ModularForm.eisensteinBasis k ab : ModularForm 𝒮ℒ k) : ℍ → ℂ) =
          ⇑((ModularForm.eisensteinBasis k).repr f a • ModularForm.eisensteinBasis k a) +
            ⇑(∑ ab ∈ t, (ModularForm.eisensteinBasis k).repr f ab •
              ModularForm.eisensteinBasis k ab) := rfl
      rw [hadd, ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL, map_add, ih,
        FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
        PowerSeries.coeff_smul, qExpansion_coeff_zero_eisensteinBasis, smul_eq_mul, mul_one]
  conv_lhs => rw [← ModularForm.eisensteinBasis_repr_sum k f]
  exact hsum_q Finset.univ

/-- At level $1$, the mapped congruence subgroup `(Gamma1 1).map (mapGL ℝ)` coincides identically
with $\mathcal{S}\mathcal{L} = \mathrm{SL}_2(\mathbb{Z})$. -/
theorem gamma1_one_map_eq_SL2Z :
    (Gamma1 1).map (mapGL ℝ) = 𝒮ℒ := by
  ext g
  simp only [Subgroup.mem_map, MonoidHom.mem_range]
  refine ⟨fun ⟨x, _, hx⟩ ↦ ⟨x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨x, ?_, hx⟩⟩
  rw [CongruenceSubgroup.Gamma1_mem]
  exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

private lemma twistedDivisorSum_modOne_eq_sigma (e m : ℕ) :
    DirichletCharacter.twistedDivisorSum e (1 : DirichletCharacter ℂ 1)
      (1 : DirichletCharacter ℂ 1) m = (ArithmeticFunction.sigma e m : ℂ) := by
  rw [DirichletCharacter.twistedDivisorSum_apply, ArithmeticFunction.sigma_apply]
  push_cast
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have h1 : (1 : DirichletCharacter ℂ 1) (m / d : ℕ) = 1 := by
    rw [MulChar.one_apply (isUnit_of_subsingleton _)]
  have h2 : (1 : DirichletCharacter ℂ 1) (d : ℕ) = 1 := by
    rw [MulChar.one_apply (isUnit_of_subsingleton _)]
  rw [h1, h2, one_mul, one_mul]

/-- Explicit $q$-expansion coefficients of `TauCeti`'s modulus-$1$ normalized character Eisenstein
series for even weight $k \ge 3$: constant term $-B_k / (2k)$ and positive coefficients
$\sigma_{k-1}(m)$. -/
theorem qExpansion_coeff_normalizedCharEisenstein_modOne {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k)
    (m : ℕ) :
    (qExpansion 1
      (TauCeti.EisensteinSeries.normalizedCharEisensteinSeriesMF (N := 1) (k := k)
        (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1)
        (by exact_mod_cast hk) dvd_rfl)).coeff m =
      if m = 0 then -(bernoulli k : ℂ) / (2 * (k : ℂ))
      else (ArithmeticFunction.sigma (k - 1) m : ℂ) := by
  have hkZ : 3 ≤ (k : ℤ) := by exact_mod_cast hk
  have hpar : (1 : DirichletCharacter ℂ 1) (-1) * (1 : DirichletCharacter ℂ 1) (-1) =
      (-1 : ℂ) ^ (k : ℤ) := by
    have h1 : (1 : DirichletCharacter ℂ 1) (-1) = 1 :=
      MulChar.one_apply (isUnit_of_subsingleton _)
    rw [h1, mul_one, zpow_natCast, hk2.neg_one_pow]
  have hprim : (1 : DirichletCharacter ℂ 1).IsPrimitive :=
    DirichletCharacter.isPrimitive_one_level_one
  rcases eq_or_ne m 0 with rfl | hm
  · rw [ite_eq_left rfl,
      TauCeti.EisensteinSeries.qExpansion_normalizedCharEisensteinSeriesMF_coeff_zero
        (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) hkZ dvd_rfl hpar hprim,
      ite_eq_left rfl, generalizedBernoulli_modOne_eq_bernoulli (by omega)]
  · rw [ite_eq_right hm,
      TauCeti.EisensteinSeries.qExpansion_normalizedCharEisensteinSeriesMF_coeff
        (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) hkZ dvd_rfl hpar hprim hm,
      twistedDivisorSum_modOne_eq_sigma]

/-- On $\mathbb{H}$, `TauCeti`'s modulus-$1$ normalized character Eisenstein series (normalized to
first Fourier coefficient $1$) equals $-(B_k / (2k)) \cdot E_k(z)$ for every even $k \ge 3$, where
`ModularForm.E hk` is normalized to constant term $1$. -/
theorem normalizedCharEisenstein_modOne_apply_eq_smul_E {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k)
    (z : ℍ) :
    TauCeti.EisensteinSeries.normalizedCharEisensteinSeriesMF (N := 1) (k := k)
        (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1)
        (by exact_mod_cast hk) dvd_rfl z =
      -((bernoulli k : ℂ) / (2 * (k : ℂ))) * ModularForm.E hk z := by
  let F₀ : ModularForm 𝒮ℒ (k : ℤ) :=
    ModularForm.mcast rfl
      (TauCeti.EisensteinSeries.normalizedCharEisensteinSeriesMF (N := 1) (k := k)
        (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1)
        (by exact_mod_cast hk) dvd_rfl)
      gamma1_one_map_eq_SL2Z.symm
  let c : ℂ := -((bernoulli k : ℂ) / (2 * (k : ℂ)))
  have hBk : (bernoulli k : ℂ) ≠ 0 := by
    exact_mod_cast bernoulli_even_ne_zero (by omega) hk2
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiff : F₀ - c • ModularForm.E hk = 0 := by
    rw [← ModularForm.qExpansion_eq_zero_iff (h := 1) one_pos one_mem_strictPeriods_SL]
    ext m
    have hcoe : (⇑(F₀ - c • ModularForm.E hk) : ℍ → ℂ) =
        ⇑F₀ - ⇑(c • ModularForm.E hk) := rfl
    rw [map_zero, hcoe, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL, map_sub,
      FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
      PowerSeries.coeff_smul, smul_eq_mul]
    have hF₀ : (qExpansion 1 F₀).coeff m =
        (qExpansion 1
          (TauCeti.EisensteinSeries.normalizedCharEisensteinSeriesMF (N := 1) (k := k)
            (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1)
            (by exact_mod_cast hk) dvd_rfl)).coeff m := rfl
    rw [hF₀, qExpansion_coeff_normalizedCharEisenstein_modOne hk hk2 m,
      E_qExpansion_coeff hk hk2 m]
    rcases eq_or_ne m 0 with rfl | hm
    · simp [c, neg_div]
    · simp only [hm, ↓reduceIte, c]
      field_simp [hBk, hk_ne]
      ring
  have hEq : F₀ = c • ModularForm.E hk := sub_eq_zero.mp hdiff
  simpa [F₀, c] using DFunLike.congr_fun hEq z

/-- Dual normalization formula recovering Mathlib's `ModularForm.E hk` from `TauCeti`'s
modulus-$1$ normalized character Eisenstein series via the nonzero scalar $-2k / B_k$. -/
theorem E_apply_eq_smul_normalizedCharEisenstein_modOne {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k)
    (z : ℍ) :
    ModularForm.E hk z =
      -(2 * (k : ℂ) / (bernoulli k : ℂ)) *
        TauCeti.EisensteinSeries.normalizedCharEisensteinSeriesMF (N := 1) (k := k)
          (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1)
          (by exact_mod_cast hk) dvd_rfl z := by
  have hBk : (bernoulli k : ℂ) ≠ 0 := by
    exact_mod_cast bernoulli_even_ne_zero (by omega) hk2
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [normalizedCharEisenstein_modOne_apply_eq_smul_E hk hk2 z]
  field_simp [hBk, hk0]

/-- **Unified Eisenstein constant-term, Bernoulli, and monomial-basis bridge**: for every even
weight $k \ge 3$,
1. the cusp-$\infty$ constant term of `TauCeti`'s modulus-$1$ normalized Eisenstein series equals
   $-B_k / (2k) \ne 0$,
2. its pointwise evaluation on $\mathbb{H}$ equals $-(B_k / (2k)) \cdot E_k(z)$, and
3. the coordinates of $E_k$ in `ModularForm.eisensteinBasis k` sum to $1$. -/
theorem eisensteinConstantTerm_bernoulli_bridge {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) :
    ModularForm.constantTermAt 1
        (TauCeti.EisensteinSeries.normalizedCharEisensteinSeriesMF (N := 1) (k := k)
          (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1)
          (by exact_mod_cast hk) dvd_rfl) = -(bernoulli k : ℂ) / (2 * (k : ℂ)) ∧
      (∀ z : ℍ,
        TauCeti.EisensteinSeries.normalizedCharEisensteinSeriesMF (N := 1) (k := k)
            (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1)
            (by exact_mod_cast hk) dvd_rfl z =
          -((bernoulli k : ℂ) / (2 * (k : ℂ))) * ModularForm.E hk z) ∧
      ∑ ab : ModularForm.monomialBasisFinset k,
        (ModularForm.eisensteinBasis k).repr (ModularForm.E hk) ab = 1 := by
  refine ⟨?_, normalizedCharEisenstein_modOne_apply_eq_smul_E hk hk2, ?_⟩
  · rw [constantTermAt_one_eq_qExpansion_coeff_zero,
      qExpansion_coeff_normalizedCharEisenstein_modOne hk hk2 0, ite_eq_left rfl]
  · rw [← qExpansion_coeff_zero_eq_sum_eisensteinBasis_repr k (ModularForm.E hk),
      E_qExpansion_coeff_zero hk hk2]

/-! ### 2. Direct-Sum Decomposition $M_k(\mathrm{SL}_2(\mathbb{Z})) = \mathbb{C} E_k \oplus S_k$ -/

/-- The one-dimensional Eisenstein line $\mathbb{C} \cdot E_k \le M_k(\mathrm{SL}_2(\mathbb{Z}))$
spanned by Mathlib's normalized level-one Eisenstein series `ModularForm.E hk`. -/
def eisensteinLine {k : ℕ} (hk : 3 ≤ k) : Submodule ℂ (ModularForm 𝒮ℒ (k : ℤ)) :=
  Submodule.span ℂ {ModularForm.E hk}

/-- Explicit definition of `eisensteinLine`. -/
theorem eisensteinLine_def {k : ℕ} (hk : 3 ≤ k) :
    eisensteinLine hk = Submodule.span ℂ {ModularForm.E hk} := by
  rw [eisensteinLine]

/-- Membership in `eisensteinLine hk` holds if and only if the modular form is a $\mathbb{C}$-scalar
multiple of `ModularForm.E hk`. -/
theorem mem_eisensteinLine_iff {k : ℕ} {hk : 3 ≤ k} {f : ModularForm 𝒮ℒ (k : ℤ)} :
    f ∈ eisensteinLine hk ↔ ∃ c : ℂ, c • ModularForm.E hk = f := by
  rw [eisensteinLine, Submodule.mem_span_singleton]

/-- For even weight $k \ge 3$, the Eisenstein line $\mathbb{C} \cdot E_k$ and
`ModularForm.cuspFormSubmodule 𝒮ℒ k` intersect trivially. -/
theorem disjoint_eisensteinLine_cuspFormSubmodule {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) :
    Disjoint (eisensteinLine hk) (ModularForm.cuspFormSubmodule 𝒮ℒ (k : ℤ)) := by
  rw [Submodule.disjoint_def]
  intro f hfE hfcusp
  obtain ⟨c, rfl⟩ := mem_eisensteinLine_iff.mp hfE
  rw [ModularForm.mem_cuspFormSubmodule_iff, ModularForm.isCuspForm_iff_coeffZero_eq_zero,
    FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
    PowerSeries.coeff_smul, E_qExpansion_coeff_zero hk hk2, smul_eq_mul, mul_one] at hfcusp
  rw [hfcusp, zero_smul]

/-- For even weight $k \ge 3$, the Eisenstein line $\mathbb{C} \cdot E_k$ and
`ModularForm.cuspFormSubmodule 𝒮ℒ k` span the full space $M_k(\mathrm{SL}_2(\mathbb{Z}))$. -/
theorem sup_eisensteinLine_cuspFormSubmodule {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) :
    eisensteinLine hk ⊔ ModularForm.cuspFormSubmodule 𝒮ℒ (k : ℤ) = ⊤ := by
  rw [eq_top_iff]
  rintro f -
  have hcusp : f - (qExpansion 1 f).coeff 0 • ModularForm.E hk ∈
      ModularForm.cuspFormSubmodule 𝒮ℒ (k : ℤ) :=
    ModularForm.sub_smul_isCuspForm f (ModularForm.E hk) (E_qExpansion_coeff_zero hk hk2)
  have hE : (qExpansion 1 f).coeff 0 • ModularForm.E hk ∈ eisensteinLine hk :=
    mem_eisensteinLine_iff.mpr ⟨(qExpansion 1 f).coeff 0, rfl⟩
  have hdecomp : f = (qExpansion 1 f).coeff 0 • ModularForm.E hk +
      (f - (qExpansion 1 f).coeff 0 • ModularForm.E hk) := by abel
  rw [hdecomp]
  exact Submodule.add_mem_sup hE hcusp

/-- **Internal direct-sum decomposition $M_k(\mathrm{SL}_2(\mathbb{Z})) = \mathbb{C} \cdot E_k
\oplus S_k(\mathrm{SL}_2(\mathbb{Z}))$**: for every even weight $k \ge 3$, the Eisenstein span
`Submodule.span ℂ {ModularForm.E hk}` and `ModularForm.cuspFormSubmodule 𝒮ℒ k` are
complementary submodules of `ModularForm 𝒮ℒ k`. -/
theorem modularSpace_eq_eisenstein_add_cuspSubmodule {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) :
    IsCompl (Submodule.span ℂ {ModularForm.E hk})
      (ModularForm.cuspFormSubmodule 𝒮ℒ (k : ℤ)) := by
  rw [← eisensteinLine_def hk]
  exact IsCompl.of_eq (disjoint_iff.mp (disjoint_eisensteinLine_cuspFormSubmodule hk hk2))
    (sup_eisensteinLine_cuspFormSubmodule hk hk2)

private lemma coeff_zero_sub_smul_E_eq_zero {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k)
    (f : ModularForm 𝒮ℒ (k : ℤ)) :
    (qExpansion 1 ⇑(f - (qExpansion 1 ⇑f).coeff 0 • ModularForm.E hk)).coeff 0 = 0 := by
  change (qExpansion 1 (⇑f - ⇑((qExpansion 1 ⇑f).coeff 0 • ModularForm.E hk))).coeff 0 = 0
  rw [ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL, map_sub]
  change (qExpansion 1 ⇑f).coeff 0 -
      (qExpansion 1 ((qExpansion 1 ⇑f).coeff 0 • ⇑(ModularForm.E hk))).coeff 0 = 0
  rw [ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, PowerSeries.coeff_smul,
    E_qExpansion_coeff_zero hk hk2, smul_eq_mul, mul_one, sub_self]

/-- Canonical $\mathbb{C}$-linear projection $M_k(\mathrm{SL}_2(\mathbb{Z})) \to
S_k(\mathrm{SL}_2(\mathbb{Z}))$ subtracting $(a_0(f)) \cdot E_k$ along the Eisenstein line. -/
def cuspProjection {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) :
    ModularForm 𝒮ℒ (k : ℤ) →ₗ[ℂ] CuspForm 𝒮ℒ (k : ℤ) where
  toFun f := ModularForm.toCuspForm
    (f - (qExpansion 1 f).coeff 0 • ModularForm.E hk)
    (coeff_zero_sub_smul_E_eq_zero hk hk2 f)
  map_add' f g := by
    ext z
    have hadd : (qExpansion 1 ⇑(f + g)).coeff 0 =
        (qExpansion 1 ⇑f).coeff 0 + (qExpansion 1 ⇑g).coeff 0 := by
      change (qExpansion 1 (⇑f + ⇑g)).coeff 0 = _
      rw [ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL, map_add]
    simp only [ModularForm.toCuspForm_apply, add_apply, sub_apply, smul_apply, smul_eq_mul]
    rw [hadd]
    ring
  map_smul' c f := by
    ext z
    have hsmul : (qExpansion 1 ⇑(c • f)).coeff 0 = c * (qExpansion 1 ⇑f).coeff 0 := by
      change (qExpansion 1 (c • ⇑f)).coeff 0 = _
      rw [ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
        PowerSeries.coeff_smul, smul_eq_mul]
    simp only [ModularForm.toCuspForm_apply, RingHom.id_apply, sub_apply, smul_apply, smul_eq_mul]
    rw [hsmul]
    ring

/-- Pointwise evaluation formula for `cuspProjection hk hk2`. -/
@[simp]
theorem cuspProjection_apply {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k)
    (f : ModularForm 𝒮ℒ (k : ℤ)) (z : ℍ) :
    cuspProjection hk hk2 f z = f z - (qExpansion 1 f).coeff 0 * ModularForm.E hk z := by
  rw [cuspProjection]
  simp

/-- `cuspProjection hk hk2` annihilates `ModularForm.E hk`. -/
@[simp]
theorem cuspProjection_E_eq_zero {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) :
    cuspProjection hk hk2 (ModularForm.E hk) = 0 := by
  ext z
  rw [cuspProjection_apply, E_qExpansion_coeff_zero hk hk2, one_mul, sub_self]
  rfl

/-- `cuspProjection hk hk2` is a left inverse to `CuspForm.toModularFormₗ`. -/
@[simp]
theorem cuspProjection_toModularFormₗ {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k)
    (g : CuspForm 𝒮ℒ (k : ℤ)) :
    cuspProjection hk hk2 (CuspForm.toModularFormₗ g) = g := by
  have hg0 : (qExpansion 1 (CuspForm.toModularFormₗ g)).coeff 0 = 0 :=
    (ModularForm.isCuspForm_iff_coeffZero_eq_zero _).mp (CuspForm.isCuspForm_toModularFormₗ g)
  ext z
  rw [cuspProjection_apply, hg0, zero_mul, sub_zero, CuspForm.toModularFormₗ_apply]

/-- Explicit $\mathbb{C}$-linear direct-sum isomorphism
$(\mathbb{C} \times S_k(\mathrm{SL}_2(\mathbb{Z}))) \simeq_{\mathbb{C}}
M_k(\mathrm{SL}_2(\mathbb{Z}))$ sending $(c, g) \mapsto c \cdot E_k + g$. -/
def eisensteinCuspDirectSumEquiv {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) :
    (ℂ × CuspForm 𝒮ℒ (k : ℤ)) ≃ₗ[ℂ] ModularForm 𝒮ℒ (k : ℤ) where
  toFun p := p.1 • ModularForm.E hk + CuspForm.toModularFormₗ p.2
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, add_smul, map_add]
    abel
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul, _root_.map_smul, smul_add,
      RingHom.id_apply]
  invFun f := ((qExpansion 1 f).coeff 0, cuspProjection hk hk2 f)
  left_inv p := by
    rcases p with ⟨c, g⟩
    have hg0 : (qExpansion 1 ⇑(CuspForm.toModularFormₗ g)).coeff 0 = 0 :=
      (ModularForm.isCuspForm_iff_coeffZero_eq_zero _).mp (CuspForm.isCuspForm_toModularFormₗ g)
    have hcoeff : (qExpansion 1 ⇑(c • ModularForm.E hk + CuspForm.toModularFormₗ g)).coeff 0 =
        c := by
      change (qExpansion 1 (⇑(c • ModularForm.E hk) + ⇑(CuspForm.toModularFormₗ g))).coeff 0 = c
      rw [ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL, map_add]
      change (qExpansion 1 (c • ⇑(ModularForm.E hk))).coeff 0 +
          (qExpansion 1 ⇑(CuspForm.toModularFormₗ g)).coeff 0 = c
      rw [ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
        PowerSeries.coeff_smul, E_qExpansion_coeff_zero hk hk2, hg0, smul_eq_mul, mul_one,
        add_zero]
    refine Prod.ext hcoeff ?_
    dsimp only
    rw [map_add, _root_.map_smul, cuspProjection_E_eq_zero, smul_zero, zero_add,
      cuspProjection_toModularFormₗ]
  right_inv f := by
    ext z
    simp [cuspProjection_apply]

/-- Forward evaluation of `eisensteinCuspDirectSumEquiv`. -/
@[simp]
theorem eisensteinCuspDirectSumEquiv_apply {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k)
    (p : ℂ × CuspForm 𝒮ℒ (k : ℤ)) :
    eisensteinCuspDirectSumEquiv hk hk2 p =
      p.1 • ModularForm.E hk + CuspForm.toModularFormₗ p.2 := by
  rw [eisensteinCuspDirectSumEquiv]
  rfl

/-- Inverse evaluation of `eisensteinCuspDirectSumEquiv`. -/
@[simp]
theorem eisensteinCuspDirectSumEquiv_symm_apply {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k)
    (f : ModularForm 𝒮ℒ (k : ℤ)) :
    (eisensteinCuspDirectSumEquiv hk hk2).symm f =
      ((qExpansion 1 f).coeff 0, cuspProjection hk hk2 f) := by
  rw [eisensteinCuspDirectSumEquiv]
  rfl

/-- Every level-one modular form $f \in M_k(\mathrm{SL}_2(\mathbb{Z}))$ ($k \ge 3$ even) admits a
unique decomposition $f = c \cdot E_k + g$ with $c \in \mathbb{C}$ and
$g \in S_k(\mathrm{SL}_2(\mathbb{Z}))$. -/
theorem existsUnique_eisenstein_add_cuspForm {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k)
    (f : ModularForm 𝒮ℒ (k : ℤ)) :
    ∃! p : ℂ × CuspForm 𝒮ℒ (k : ℤ),
      p.1 • ModularForm.E hk + CuspForm.toModularFormₗ p.2 = f :=
  (eisensteinCuspDirectSumEquiv hk hk2).toEquiv.bijective.existsUnique f

/-- Basis-cardinality bridge between `ModularForm.monomialBasisFinset` and
`CuspForm.cuspExponentFinset`: for every even $k \ge 3$,
$|\mathrm{monomialBasisFinset}(k)| = 1 + |\mathrm{cuspExponentFinset}(k)|$. -/
theorem card_monomialBasisFinset_eq_one_add_card_cuspExponentFinset {k : ℕ} (hk : 3 ≤ k)
    (hk2 : Even k) :
    (ModularForm.monomialBasisFinset k).card = 1 + (CuspForm.cuspExponentFinset k).card := by
  rw [ModularForm.card_monomialBasisFinset_eq_finrank,
    CuspForm.card_cuspExponentFinset_eq_finrank,
    ← (eisensteinCuspDirectSumEquiv hk hk2).finrank_eq, Module.finrank_prod, Module.finrank_self]

/-! ### 3. Rankin–Cohen Cuspidality, Graded Commutativity, and Graded Jacobi Identity -/

/-- **Positive-degree Rankin–Cohen cuspidality into `cuspFormSubmodule`**: for any subgroup
$\Gamma \le \mathrm{GL}_2(\mathbb{R})$ with `Γ.HasDetOne`, weights $k_1, k_2 \in \mathbb{Z}$,
and degree $n \ge 1$, the bundled Rankin–Cohen bracket $[F, G]_n^{(k_1, k_2)}$ lies in
`ModularForm.cuspFormSubmodule Γ (k₁ + k₂ + 2 * n)`. -/
theorem rankinCohen_pos_mapsTo_cuspFormSubmodule {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne]
    (k₁ k₂ : ℤ) {n : ℕ} (hn : 1 ≤ n) (F : ModularForm Γ k₁) (G : ModularForm Γ k₂) :
    rankinCohen k₁ k₂ n F G ∈
      ModularForm.cuspFormSubmodule Γ (k₁ + k₂ + 2 * n) :=
  ⟨rankinCohenCusp k₁ k₂ n hn F G,
    coe_modularForm_rankinCohenCusp k₁ k₂ n hn F G⟩

/-- For every $n \ge 1$ and $F \in M_{k_1}(\Gamma)$, the linear image of
`rankinCohenBilin Γ k₁ k₂ n F` is contained in
`ModularForm.cuspFormSubmodule Γ (k₁ + k₂ + 2 * n)`. -/
theorem range_rankinCohenBilin_le_cuspFormSubmodule {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne]
    (k₁ k₂ : ℤ) {n : ℕ} (hn : 1 ≤ n) (F : ModularForm Γ k₁) :
    LinearMap.range (rankinCohenBilin Γ k₁ k₂ n F) ≤
      ModularForm.cuspFormSubmodule Γ (k₁ + k₂ + 2 * n) := by
  rintro _ ⟨G, rfl⟩
  exact rankinCohen_pos_mapsTo_cuspFormSubmodule k₁ k₂ hn F G

/-- At degree $n = 0$, $[F, G]_0^{(k_1, k_2)}$ belongs to `cuspFormSubmodule` whenever the left
factor $F$ belongs to `cuspFormSubmodule Γ k₁`. -/
theorem rankinCohen_zero_mem_cuspFormSubmodule_left {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne]
    {k₁ k₂ : ℤ} {F : ModularForm Γ k₁} (hF : F ∈ ModularForm.cuspFormSubmodule Γ k₁)
    (G : ModularForm Γ k₂) :
    rankinCohen k₁ k₂ 0 F G ∈
      ModularForm.cuspFormSubmodule Γ (k₁ + k₂ + 2 * (0 : ℕ)) := by
  obtain ⟨F₀, rfl⟩ := hF
  refine ⟨CuspForm.mcast (by ring) (rankinCohenZeroCuspLeft F₀ G), ?_⟩
  ext z
  rw [CuspForm.toModularFormₗ_apply, CuspForm.mcast_apply, rankinCohen_apply]
  exact congrFun (coe_rankinCohenZeroCuspLeft F₀ G) z

/-- At degree $n = 0$, $[F, G]_0^{(k_1, k_2)}$ belongs to `cuspFormSubmodule` whenever the right
factor $G$ belongs to `cuspFormSubmodule Γ k₂`. -/
theorem rankinCohen_zero_mem_cuspFormSubmodule_right {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne]
    {k₁ k₂ : ℤ} (F : ModularForm Γ k₁) {G : ModularForm Γ k₂}
    (hG : G ∈ ModularForm.cuspFormSubmodule Γ k₂) :
    rankinCohen k₁ k₂ 0 F G ∈
      ModularForm.cuspFormSubmodule Γ (k₁ + k₂ + 2 * (0 : ℕ)) := by
  obtain ⟨G₀, rfl⟩ := hG
  refine ⟨CuspForm.mcast (by ring) (rankinCohenZeroCuspRight F G₀), ?_⟩
  ext z
  rw [CuspForm.toModularFormₗ_apply, CuspForm.mcast_apply, rankinCohen_apply]
  exact congrFun (coe_rankinCohenZeroCuspRight F G₀) z

/-- **Hypothesis-sharpness witness at $n = 0$**: for any even weights $k_1, k_2 \ge 3$, the
zeroth Rankin–Cohen bracket $[E_{k_1}, E_{k_2}]_0$ does *not* lie in
`ModularForm.cuspFormSubmodule 𝒮ℒ (k₁ + k₂ + 2 * 0)`, showing that $n \ge 1$ is sharp in
`rankinCohen_pos_mapsTo_cuspFormSubmodule`. -/
theorem rankinCohen_zero_E_not_mem_cuspFormSubmodule {k₁ k₂ : ℕ} (hk₁ : 3 ≤ k₁) (hk₂ : 3 ≤ k₂)
    (he₁ : Even k₁) (he₂ : Even k₂) :
    rankinCohen (k₁ : ℤ) (k₂ : ℤ) 0 (ModularForm.E hk₁) (ModularForm.E hk₂) ∉
      ModularForm.cuspFormSubmodule 𝒮ℒ ((k₁ : ℤ) + (k₂ : ℤ) + 2 * (0 : ℕ)) := by
  rw [ModularForm.mem_cuspFormSubmodule_iff, ModularForm.isCuspForm_iff_coeffZero_eq_zero]
  have hcoe : (⇑(rankinCohen (k₁ : ℤ) (k₂ : ℤ) 0 (ModularForm.E hk₁)
      (ModularForm.E hk₂)) : ℍ → ℂ) =
      ⇑((ModularForm.E hk₁).mul (ModularForm.E hk₂)) := by
    rw [coe_rankinCohen, rankinCohenBracket_zero]
    rfl
  rw [hcoe, ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL]
  simp [PowerSeries.coeff_mul, E_qExpansion_coeff_zero hk₁ he₁, E_qExpansion_coeff_zero hk₂ he₂]

/-- Bundled `ModularForm` graded skew-symmetry of Rankin–Cohen brackets:
$[G, F]_n^{(k_2, k_1)} = (-1)^n [F, G]_n^{(k_1, k_2)}$ after canonical weight commutation. -/
theorem rankinCohen_gradedComm {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne]
    (k₁ k₂ : ℤ) (n : ℕ) (F : ModularForm Γ k₁) (G : ModularForm Γ k₂) :
    ModularForm.mcast (by ring) (rankinCohen k₂ k₁ n G F) =
      (-1 : ℂ) ^ n • rankinCohen k₁ k₂ n F G := by
  ext z
  rw [ModularForm.mcast_apply, rankinCohen_apply, smul_apply, rankinCohen_apply]
  exact congrFun (rankinCohenBracket_comm k₁ k₂ n (F : ℍ → ℂ) (G : ℍ → ℂ)) z

/-- Bundled `CuspForm` graded skew-symmetry of positive-degree Rankin–Cohen brackets ($n \ge 1$):
$[G, F]_n^{(k_2, k_1)} = (-1)^n [F, G]_n^{(k_1, k_2)}$. -/
theorem rankinCohenCusp_gradedComm {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne]
    (k₁ k₂ : ℤ) {n : ℕ} (hn : 1 ≤ n) (F : ModularForm Γ k₁) (G : ModularForm Γ k₂) :
    CuspForm.mcast (by ring) (rankinCohenCusp k₂ k₁ n hn G F) =
      (-1 : ℂ) ^ n • rankinCohenCusp k₁ k₂ n hn F G := by
  ext z
  rw [CuspForm.mcast_apply, rankinCohenCusp_apply, smul_apply, rankinCohenCusp_apply]
  exact congrFun (rankinCohenBracket_comm k₁ k₂ n (F : ℍ → ℂ) (G : ℍ → ℂ)) z

/-- Every odd-degree self-bracket $[F, F]_{2m+1}^{(k, k)}$ vanishes as a bundled `ModularForm`. -/
@[simp]
theorem rankinCohen_self_odd_eq_zero {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne]
    (k : ℤ) (m : ℕ) (F : ModularForm Γ k) :
    rankinCohen k k (2 * m + 1) F F = 0 := by
  ext z
  rw [rankinCohen_apply]
  exact congrFun (rankinCohenBracket_self_odd k m (F : ℍ → ℂ)) z

/-- Every odd-degree self-bracket $[F, F]_{2m+1}^{(k, k)}$ vanishes as a bundled `CuspForm`. -/
@[simp]
theorem rankinCohenCusp_self_odd_eq_zero {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne]
    (k : ℤ) (m : ℕ) (F : ModularForm Γ k) :
    rankinCohenCusp k k (2 * m + 1) (by omega) F F = 0 := by
  ext z
  rw [rankinCohenCusp_apply]
  exact congrFun (rankinCohenBracket_self_odd k m (F : ℍ → ℂ)) z

/-- **Bundled degree-one graded Jacobi identity for `ModularForm`**: for any determinant-one
subgroup $\Gamma \le \mathrm{GL}_2(\mathbb{R})$ and modular forms $F \in M_{k_1}(\Gamma)$,
$G \in M_{k_2}(\Gamma)$, $H \in M_{k_3}(\Gamma)$, the cyclic sum
$[[F, G]_1, H]_1 + [[G, H]_1, F]_1 + [[H, F]_1, G]_1$ vanishes identically in
$M_{k_1 + k_2 + k_3 + 4}(\Gamma)$. -/
theorem rankinCohen_gradedJacobi_identity {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne]
    (k₁ k₂ k₃ : ℤ) (F : ModularForm Γ k₁) (G : ModularForm Γ k₂) (H : ModularForm Γ k₃) :
    ModularForm.mcast (by ring)
        (rankinCohen (k₁ + k₂ + 2 * (1 : ℕ)) k₃ 1
          (rankinCohen k₁ k₂ 1 F G) H) +
      ModularForm.mcast (by ring)
        (rankinCohen (k₂ + k₃ + 2 * (1 : ℕ)) k₁ 1
          (rankinCohen k₂ k₃ 1 G H) F) +
      ModularForm.mcast (by ring)
        (rankinCohen (k₃ + k₁ + 2 * (1 : ℕ)) k₂ 1
          (rankinCohen k₃ k₁ 1 H F) G) =
      (0 : ModularForm Γ (k₁ + k₂ + k₃ + 4)) := by
  ext z
  rw [add_apply, add_apply, ModularForm.mcast_apply, ModularForm.mcast_apply,
    ModularForm.mcast_apply, rankinCohen_apply, rankinCohen_apply,
    rankinCohen_apply, coe_rankinCohen, coe_rankinCohen, coe_rankinCohen]
  exact congrFun (rankinCohenBracket_jacobi_one F.holo' G.holo' H.holo' k₁ k₂ k₃) z

/-- **Bundled degree-one graded Jacobi identity in `CuspForm`**: the cyclic sum of iterated
first-order Rankin–Cohen brackets vanishes identically in $S_{k_1 + k_2 + k_3 + 4}(\Gamma)$. -/
theorem rankinCohenCusp_gradedJacobi_identity {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne]
    (k₁ k₂ k₃ : ℤ) (F : ModularForm Γ k₁) (G : ModularForm Γ k₂) (H : ModularForm Γ k₃) :
    CuspForm.mcast (by ring)
        (rankinCohenCusp (k₁ + k₂ + 2 * (1 : ℕ)) k₃ 1 (le_refl 1)
          (rankinCohen k₁ k₂ 1 F G) H) +
      CuspForm.mcast (by ring)
        (rankinCohenCusp (k₂ + k₃ + 2 * (1 : ℕ)) k₁ 1 (le_refl 1)
          (rankinCohen k₂ k₃ 1 G H) F) +
      CuspForm.mcast (by ring)
        (rankinCohenCusp (k₃ + k₁ + 2 * (1 : ℕ)) k₂ 1 (le_refl 1)
          (rankinCohen k₃ k₁ 1 H F) G) =
      (0 : CuspForm Γ (k₁ + k₂ + k₃ + 4)) := by
  ext z
  rw [add_apply, add_apply, CuspForm.mcast_apply, CuspForm.mcast_apply,
    CuspForm.mcast_apply, rankinCohenCusp_apply, rankinCohenCusp_apply,
    rankinCohenCusp_apply, coe_rankinCohen, coe_rankinCohen, coe_rankinCohen]
  exact congrFun (rankinCohenBracket_jacobi_one F.holo' G.holo' H.holo' k₁ k₂ k₃) z

/-! ### 4. Stability of `cuspFormSubmodule` under `AtkinLehnerExtension` & Non-Vacuity Witnesses -/

/-- **Normalized Atkin–Lehner stability of `cuspFormSubmodule`**: for every exact divisor
$Q \parallel N$ and weight $k \in \mathbb{Z}$, `TauCeti`'s normalized Atkin–Lehner operator
$\mathcal{W}_Q$ maps `ModularForm.cuspFormSubmodule ((Gamma0 N).map (mapGL ℝ)) k` into itself. -/
theorem atkinLehner_preserves_cuspFormSubmodule {N Q : ℕ} (hQ : Q ∥ N) (k : ℤ)
    {f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k}
    (hf : f ∈ ModularForm.cuspFormSubmodule ((Gamma0 N).map (mapGL ℝ)) k) :
    hQ.normalizedAtkinLehnerOperator k f ∈
      ModularForm.cuspFormSubmodule ((Gamma0 N).map (mapGL ℝ)) k := by
  obtain ⟨g, rfl⟩ := hf
  refine ⟨hQ.normalizedAtkinLehnerOperatorCusp k g, ?_⟩
  simp [CuspForm.toModularFormₗ_eq_coe]

/-- Because $\mathcal{W}_Q$ is an involution on $M_k(\Gamma_0(N))$, a modular form $f$ belongs to
`cuspFormSubmodule` if and only if $\mathcal{W}_Q f$ belongs to `cuspFormSubmodule`. -/
theorem normalizedAtkinLehner_mem_cuspFormSubmodule_iff {N Q : ℕ} (hQ : Q ∥ N) (k : ℤ)
    {f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k} :
    hQ.normalizedAtkinLehnerOperator k f ∈
        ModularForm.cuspFormSubmodule ((Gamma0 N).map (mapGL ℝ)) k ↔
      f ∈ ModularForm.cuspFormSubmodule ((Gamma0 N).map (mapGL ℝ)) k := by
  refine ⟨fun h ↦ ?_, atkinLehner_preserves_cuspFormSubmodule hQ k⟩
  simpa using atkinLehner_preserves_cuspFormSubmodule hQ k h

/-- Under `Submodule.map`, the normalized Atkin–Lehner involution fixes
`ModularForm.cuspFormSubmodule ((Gamma0 N).map (mapGL ℝ)) k` setwise. -/
@[simp]
theorem map_normalizedAtkinLehner_cuspFormSubmodule {N Q : ℕ} (hQ : Q ∥ N) (k : ℤ) :
    Submodule.map (hQ.normalizedAtkinLehnerOperator k)
        (ModularForm.cuspFormSubmodule ((Gamma0 N).map (mapGL ℝ)) k) =
      ModularForm.cuspFormSubmodule ((Gamma0 N).map (mapGL ℝ)) k := by
  ext f
  simp only [Submodule.mem_map]
  refine ⟨?_, fun hf ↦ ⟨hQ.normalizedAtkinLehnerOperator k f,
    atkinLehner_preserves_cuspFormSubmodule hQ k hf,
    hQ.normalizedAtkinLehnerOperator_normalizedAtkinLehnerOperator_self k f⟩⟩
  rintro ⟨g, hg, rfl⟩
  exact atkinLehner_preserves_cuspFormSubmodule hQ k hg

/-- **Cusp-submodule descent/restriction equivalence for `atkinLehnerExtension N S`**: for every
nonzero level $N$ and subset $S \subseteq \mathrm{ExactDivisor}(N)$, a modular form
$F \in M_k(\Gamma_0(N) + S)$ lies in `cuspFormSubmodule (atkinLehnerExtension N S) k` if and only
if its restriction to $\Gamma_0(N)$ lies in `cuspFormSubmodule ((Gamma0 N).map (mapGL ℝ)) k`. -/
theorem restrict_atkinLehnerExtension_mem_cuspFormSubmodule_iff (N : ℕ) [NeZero N] (k : ℤ)
    (S : Set (TauCeti.Nat.ExactDivisor N))
    (F : ModularForm (ModularForm.atkinLehnerExtension N S) k) :
    ModularForm.restrict (ModularForm.gamma0_le_atkinLehnerExtension N S) F ∈
        ModularForm.cuspFormSubmodule ((Gamma0 N).map (mapGL ℝ)) k ↔
      F ∈ ModularForm.cuspFormSubmodule (ModularForm.atkinLehnerExtension N S) k := by
  refine ⟨fun hres ↦ ?_,
    ModularForm.restrict_mem_cuspFormSubmodule (ModularForm.gamma0_le_atkinLehnerExtension N S)⟩
  rw [ModularForm.mem_cuspFormSubmodule_iff, ModularForm.isCuspForm_iff] at hres ⊢
  intro c hc
  exact hres (Subgroup.IsArithmetic.isCusp_of_isCusp c hc)

/-- Tracing a cusp form from $\Gamma_0(N)$ up to `ModularForm.atkinLehnerExtension N S`
preserves `ModularForm.cuspFormSubmodule`. -/
theorem trace_atkinLehnerExtension_mem_cuspFormSubmodule (N : ℕ) (k : ℤ)
    (S : Set (TauCeti.Nat.ExactDivisor N))
    {f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k}
    (hf : f ∈ ModularForm.cuspFormSubmodule ((Gamma0 N).map (mapGL ℝ)) k)
    (hfin : ((Gamma0 N).map (mapGL ℝ)).IsFiniteRelIndex
      (ModularForm.atkinLehnerExtension N S) :=
        Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero.mpr
          (by
            rw [Subgroup.relIndex, ModularForm.index_gamma0_in_atkinLehnerExtension]
            let _ := ModularForm.instFintypeExactDivisor N
            exact Nat.card_pos.ne')) :
    ModularForm.traceₗ (ModularForm.atkinLehnerExtension N S) f ∈
      ModularForm.cuspFormSubmodule (ModularForm.atkinLehnerExtension N S) k := by
  let _ := hfin
  exact ModularForm.traceₗ_mem_cuspFormSubmodule hf

private lemma summand_atkinLehnerGL_eq_normalizedOperator {N : ℕ} (k : ℤ)
    (f : ModularForm 𝒮ℒ k) (d : TauCeti.Nat.ExactDivisor N) :
    ((f : ℍ → ℂ) ∣[k] ModularForm.atkinLehnerGL N d.1 (TauCeti.atkinLehnerMatrix N d.1)
      (TauCeti.isAtkinLehnerMatrix_atkinLehnerMatrix d.2) d.2.pos) =
      (d.2.normalizedAtkinLehnerOperator k (f.restrict (Subgroup.map_le_range _ _)) : ℍ → ℂ) := by
  have hEqGL : ModularForm.atkinLehnerGL N d.1 (TauCeti.atkinLehnerMatrix N d.1)
      (TauCeti.isAtkinLehnerMatrix_atkinLehnerMatrix d.2) d.2.pos =
      ModularForm.atkinLehnerUnitGL N d.1 (TauCeti.atkinLehnerMatrix N d.1)
        (TauCeti.isAtkinLehnerMatrix_atkinLehnerMatrix d.2) d.2.pos := by
    refine Units.ext ?_
    ext i j
    simp
  rw [hEqGL, ModularForm.slash_atkinLehnerUnitGL_eq_normalizer_smul_slash,
    d.2.normalizedAtkinLehnerOperator_def, LinearMap.smul_apply, FunLike.coe_smul,
    d.2.atkinLehnerOperator_eq (TauCeti.isAtkinLehnerMatrix_atkinLehnerMatrix d.2)
      (f.restrict (Subgroup.map_le_range _ _)),
    TauCeti.coe_atkinLehnerOperator, ModularForm.coe_restrict]

/-- For any level-one cusp form $f \in S_k(\mathrm{SL}_2(\mathbb{Z}))$, subgroup
$H \le \mathrm{ExactDivisor}(N)$, and character $\chi : H \to^* \mathbb{C}^\times$, the bundled
character-weighted Hall-divisor sum `ModularForm.hallDivisorGamma0ModularForm N k f H χ` lies in
`ModularForm.cuspFormSubmodule ((Gamma0 N).map (mapGL ℝ)) k`. -/
theorem hallDivisorGamma0ModularForm_mem_cuspFormSubmodule (N : ℕ) [NeZero N] (k : ℤ)
    {f : ModularForm 𝒮ℒ k} (hf : f ∈ ModularForm.cuspFormSubmodule 𝒮ℒ k)
    (H : Subgroup (TauCeti.Nat.ExactDivisor N)) (χ : H →* ℂˣ) :
    ModularForm.hallDivisorGamma0ModularForm N k f H χ ∈
      ModularForm.cuspFormSubmodule ((Gamma0 N).map (mapGL ℝ)) k := by
  classical
  let f₀ : ModularForm ((Gamma0 N).map (mapGL ℝ)) k := f.restrict (Subgroup.map_le_range _ _)
  have hf₀ : f₀ ∈ ModularForm.cuspFormSubmodule ((Gamma0 N).map (mapGL ℝ)) k :=
    ModularForm.restrict_mem_cuspFormSubmodule (Subgroup.map_le_range _ _) hf
  have hEq : ModularForm.hallDivisorGamma0ModularForm N k f H χ =
      ∑ d : H, (χ d : ℂ) • d.1.2.normalizedAtkinLehnerOperator k f₀ := by
    ext z
    rw [ModularForm.coe_hallDivisorGamma0ModularForm, ModularForm.hallDivisorSum_apply_eq_sum,
      sum_apply]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [smul_apply, smul_eq_mul,
      ← congrFun (summand_atkinLehnerGL_eq_normalizedOperator k f d.1) z]
  rw [hEq]
  exact Submodule.sum_mem _ fun d _ ↦
    Submodule.smul_mem _ _ (atkinLehner_preserves_cuspFormSubmodule d.1.2 k hf₀)

/-- For any level-one cusp form $f \in S_k(\mathrm{SL}_2(\mathbb{Z}))$ and subset
$S \subseteq \mathrm{ExactDivisor}(N)$ ($N \ne 0$), `ModularForm.hallDivisorModularForm N k f S`
belongs to `ModularForm.cuspFormSubmodule (ModularForm.atkinLehnerExtension N S) k`. -/
theorem hallDivisorModularForm_mem_cuspFormSubmodule (N : ℕ) [NeZero N] (k : ℤ)
    {f : ModularForm 𝒮ℒ k} (hf : f ∈ ModularForm.cuspFormSubmodule 𝒮ℒ k)
    (S : Set (TauCeti.Nat.ExactDivisor N)) :
    ModularForm.hallDivisorModularForm N k f S ∈
      ModularForm.cuspFormSubmodule (ModularForm.atkinLehnerExtension N S) k := by
  rw [← restrict_atkinLehnerExtension_mem_cuspFormSubmodule_iff]
  have hres : ModularForm.restrict (ModularForm.gamma0_le_atkinLehnerExtension N S)
      (ModularForm.hallDivisorModularForm N k f S) =
      ModularForm.hallDivisorGamma0ModularForm N k f (Subgroup.closure S) 1 := by
    ext z
    rw [ModularForm.coe_restrict, ModularForm.coe_hallDivisorModularForm,
      ModularForm.coe_hallDivisorGamma0ModularForm]
  rw [hres]
  exact hallDivisorGamma0ModularForm_mem_cuspFormSubmodule N k hf (Subgroup.closure S) 1

/-- For any level-one cusp form $f \in S_k(\mathrm{SL}_2(\mathbb{Z}))$ ($N \ne 0$),
`ModularForm.hallDivisorMoonshineModularForm N k f` belongs to
`ModularForm.cuspFormSubmodule (ModularForm.moonshineGroup N) k`. -/
theorem hallDivisorMoonshineModularForm_mem_cuspFormSubmodule (N : ℕ) [NeZero N] (k : ℤ)
    {f : ModularForm 𝒮ℒ k} (hf : f ∈ ModularForm.cuspFormSubmodule 𝒮ℒ k) :
    ModularForm.hallDivisorMoonshineModularForm N k f ∈
      ModularForm.cuspFormSubmodule (ModularForm.moonshineGroup N) k := by
  obtain ⟨g, hg⟩ := hallDivisorModularForm_mem_cuspFormSubmodule N k hf Set.univ
  refine ⟨CuspForm.mcast rfl g (ModularForm.atkinLehnerExtension_univ N).symm, ?_⟩
  ext z
  rw [CuspForm.toModularFormₗ_apply,
    CuspForm.mcast_apply rfl g (ModularForm.atkinLehnerExtension_univ N).symm z,
    ← CuspForm.toModularFormₗ_apply, hg,
    congrFun (ModularForm.coe_hallDivisorModularForm N k f Set.univ) z,
    congrFun (ModularForm.coe_hallDivisorMoonshineModularForm N k f) z,
    Subgroup.closure_univ]

/-- **Concrete non-vacuity witness at level $6$, weight $12$**: the Fricke Hall-divisor sum of the
Ramanujan discriminant $\Delta \in S_{12}(\mathrm{SL}_2(\mathbb{Z}))$ on the intermediate
Atkin–Lehner extension $\Gamma_0(6) + w_6$ (`Γ₀(6) < Γ₀(6) + w_6 < Γ₀(6)^+`) is a nonzero element
of `ModularForm.cuspFormSubmodule (atkinLehnerExtension 6 {⟨6, _⟩}) 12`. -/
theorem exists_nontrivial_cuspForm_atkinLehnerExtension_six_twelve :
    let S₆ : Set (TauCeti.Nat.ExactDivisor 6) := {⟨6, ⟨dvd_rfl, by decide⟩⟩}
    ∃ F : ModularForm (ModularForm.atkinLehnerExtension 6 S₆) 12,
      F ∈ ModularForm.cuspFormSubmodule (ModularForm.atkinLehnerExtension 6 S₆) 12 ∧ F ≠ 0 := by
  classical
  intro S₆
  let Δₘ : ModularForm 𝒮ℒ 12 := CuspForm.toModularFormₗ CuspForm.discriminant
  refine ⟨ModularForm.hallDivisorModularForm 6 12 Δₘ S₆,
    hallDivisorModularForm_mem_cuspFormSubmodule 6 12
      (CuspForm.isCuspForm_toModularFormₗ CuspForm.discriminant) S₆, ?_⟩
  intro hzero
  have hq := ModularForm.qExpansion_hallDivisorModularForm_coeff_eq_sum 6 (k := 12) ⟨6, rfl⟩
    Δₘ S₆ 1
  have hzero_q : (qExpansion 1 (ModularForm.hallDivisorModularForm 6 12 Δₘ S₆)).coeff 1 = 0 := by
    rw [hzero, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero, map_zero]
  rw [hzero_q] at hq
  have h1mem : (1 : Subgroup.closure S₆) ∈ (Finset.univ : Finset (Subgroup.closure S₆)) :=
    Finset.mem_univ _
  rw [Finset.sum_eq_single (1 : Subgroup.closure S₆)] at hq
  · have h1val : ((1 : Subgroup.closure S₆).1.1 : ℕ) = 1 := rfl
    simp only [h1val, dvd_refl, ↓reduceIte, Nat.cast_one, _root_.one_zpow, Nat.div_one,
      one_mul] at hq
    have hΔ1 : (qExpansion 1 Δₘ).coeff 1 = 1 := discriminant_qExpansion_coeff_one
    rw [hΔ1] at hq
    exact zero_ne_one hq
  · intro d _ hd1
    rw [ite_eq_right]
    intro hdvd
    have hd_eq1 : d.1.1 = 1 := Nat.eq_one_of_dvd_one hdvd
    apply hd1
    exact Subtype.ext (TauCeti.Nat.ExactDivisor.ext hd_eq1)
  · intro hnot
    exact absurd h1mem hnot

end PaperLib.NumberTheory.ModularForms.CrossStackInterop

end
