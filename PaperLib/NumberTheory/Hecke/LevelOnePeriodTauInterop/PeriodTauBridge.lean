module

public import PaperLib.NumberTheory.ModularForms.RamanujanTau
public import TauCeti.NumberTheory.ModularForms.LevelOne.PeriodPolynomial.CuspForm

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.ModularForms.LevelOne.Basic
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.QExpansion
import TauCeti.NumberTheory.ModularForms.BinaryForms
import TauCeti.NumberTheory.ModularForms.LevelOne.DimensionFormula
import TauCeti.NumberTheory.ModularForms.LevelOne.Eigenbasis
import TauCeti.NumberTheory.ModularForms.LevelOne.PeriodPolynomial.EichlerShimura
import TauCeti.NumberTheory.ModularForms.LevelOne.PeriodPolynomial.Finrank
import TauCeti.NumberTheory.ModularForms.LevelOne.PeriodPolynomial.ParityDimension
import TauCeti.RingTheory.MvPolynomial.LinearSubst

/-!
# Level-One Hecke Operators, Period Polynomials, and Ramanujan's Tau Function

This module bridges three arithmetic and geometric structures attached to level-one cusp forms on
$\mathrm{SL}_2(\mathbb{Z})$ under standard Lean axioms:

1. **Weight-$12$ Hecke action and Ramanujan's tau function**: Using the one-dimensionality of
   $S_{12}(\mathrm{SL}_2(\mathbb{Z}))$, every weight-$12$ cusp form $f$ satisfies
   $f = a_1(f)\,\Delta$, its $n$-th Fourier coefficient satisfies $a_n(f) = a_1(f)\,\tau(n)$, and
   every level-one Hecke operator acts as scalar multiplication $T_n f = \tau(n)\,f$. Comparing
   Fourier expansions yields the full integer divisor-convolution identity
   $\tau(m)\tau(n) = \sum_{d \mid \gcd(m,n)} d^{11}\,\tau(mn/d^2)$ together with low-order values
   $\tau(4), \tau(6), \tau(9), \tau(12)$ and the weight-$12$ trace formula $\mathrm{tr}(T_n) =
   \tau(n)$.
2. **Canonical even/odd direct-sum splitting of period polynomials**: The parity involution
   $P(X, Y) \mapsto P(-X, Y)$ splits the period-polynomial space
   $W_w(\mathbb{C}) \simeq_{\mathbb{C}} W_w^+(\mathbb{C}) \times W_w^-(\mathbb{C})$, sending the
   period polynomial $r_f$ of any cusp form $f \in S_{w+2}(\mathrm{SL}_2(\mathbb{Z}))$ canonically
   to $(r_f^+, r_f^-)$ with unique decomposition, injectivity, and monomial-basis parity vanishing.
3. **Eichler–Shimura period relations and evaluation identities**: Explicit two-term $S$-relations
   $(1 + S) r_f = 0$ and three-term $U$-relations $(1 + U + U^2) r_f = 0$ (for $U = TS$) on
   $r_f$, $r_f^+$, and $r_f^-$, together with pointwise polynomial evaluation identities.
4. **Weight-$12$ Hecke–period compatibility and eigenform predicate**: Weight-$12$ period-space
   dimensions ($\dim W_{10}^- = 1$, $\dim W_{10}^+ = 2$, $\dim W_{10} = 3$), nonvanishing of
   $r_\Delta$, $r_\Delta^+$, and $r_\Delta^-$, Hecke equivariance of period polynomials at
   weight $12$, and the general predicate `IsLevelOneHeckeEigenform` with API and positive and
   negative witnesses.

## Main definitions

- `PaperLib.NumberTheory.LevelOnePeriodTauInterop.periodPolynomialsSplitEquiv`: canonical
  even/odd direct-sum splitting of period polynomials.
- `PaperLib.NumberTheory.LevelOnePeriodTauInterop.IsLevelOneHeckeEigenform`: level-one Hecke
  eigenform predicate with uniqueness, $q$-expansion formula, period-polynomial scaling, and
  positive/negative witnesses.

## Main results

- `PaperLib.NumberTheory.LevelOnePeriodTauInterop.cuspForm_weight12_eq_smul_discriminant`,
  `PaperLib.NumberTheory.LevelOnePeriodTauInterop.qExpansion_coeff_weight12_eq_mul_ramanujanTau`,
  `PaperLib.NumberTheory.LevelOnePeriodTauInterop.heckeTCuspLevelOne_weight12_ramanujanTau`,
  `PaperLib.NumberTheory.LevelOnePeriodTauInterop.heckeTCuspLevelOne_weight12_comp_comm`,
  `PaperLib.NumberTheory.LevelOnePeriodTauInterop.heckeTCuspLevelOne_weight12_mul_of_coprime`,
  `PaperLib.NumberTheory.LevelOnePeriodTauInterop.heckeTCuspLevelOne_weight12_prime_pow_recurrence`:
  weight-$12$ cusp-form proportionality to $\Delta$ and Hecke operator identities.
- `PaperLib.NumberTheory.LevelOnePeriodTauInterop.ramanujanTau_mul_eq_sum_divisors`,
  `PaperLib.NumberTheory.LevelOnePeriodTauInterop.ramanujanTau_four`,
  `PaperLib.NumberTheory.LevelOnePeriodTauInterop.ramanujanTau_six`,
  `PaperLib.NumberTheory.LevelOnePeriodTauInterop.ramanujanTau_nine`: integer divisor-convolution
  identity and concrete values of Ramanujan's tau function.
- `PaperLib.NumberTheory.LevelOnePeriodTauInterop.evenOddPeriodPolynomial_directSum_split`,
  `PaperLib.NumberTheory.LevelOnePeriodTauInterop.periodPolynomial_eichlerShimura_relations`:
  canonical even/odd direct-sum splitting and Eichler–Shimura $S$- and $U$-relations.

## References

- J.-P. Serre, *A Course in Arithmetic*, Graduate Texts in Mathematics 7, Springer (1973), Ch. VII.
- D. Zagier, *Periods of modular forms and Jacobi theta functions*, Invent. Math. 104 (1991),
  449–465.
- F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics 228,
  Springer (2005).
-/

open Matrix ModularForm UpperHalfPlane MulOpposite MvPolynomial

open scoped MatrixGroups ModularForm

namespace PaperLib.NumberTheory.LevelOnePeriodTauInterop

public section

/-! ### Auxiliary private helpers -/

private lemma qExpansion_smul_cuspForm {k : ℤ} (c : ℂ) (f : CuspForm 𝒮ℒ k) :
    qExpansion 1 ⇑(c • f) = c • qExpansion 1 ⇑f :=
  ModularForm.qExpansion_smul zero_lt_one one_mem_strictPeriods_SL c f

private lemma qExpansion_coeff_smul_cuspForm {k : ℤ} (c : ℂ) (f : CuspForm 𝒮ℒ k) (n : ℕ) :
    (qExpansion 1 ⇑(c • f)).coeff n = c * (qExpansion 1 ⇑f).coeff n := by
  rw [qExpansion_smul_cuspForm]
  simp

private lemma qExpansion_discriminant_coeff (n : ℕ) :
    (qExpansion 1 (CuspForm.discriminant : CuspForm 𝒮ℒ 12)).coeff n =
      (ModularForm.ramanujanTau n : ℂ) := by
  change (qExpansion 1 ModularForm.discriminant).coeff n = _
  exact ModularForm.ramanujanTau_spec n

private lemma mem_periodPolynomials_parity_all (w : ℕ)
    {P : homogeneousSubmodule (Fin 2) ℂ w} (hP : P ∈ TauCeti.periodPolynomials ℂ w) :
    TauCeti.binaryFormRep ℂ w (op !![-1, 0; 0, 1]) P ∈ TauCeti.periodPolynomials ℂ w := by
  rcases Nat.even_or_odd w with hw | hw
  · exact TauCeti.mem_periodPolynomials_binaryFormRep_parity hw hP
  · have hbot : TauCeti.periodPolynomials ℂ w = ⊥ :=
      TauCeti.periodPolynomials_eq_bot_of_odd (fun a b h ↦ by simpa using h) hw
    rw [hbot, Submodule.mem_bot] at hP ⊢
    rw [hP, map_zero]

private lemma mem_evenPeriodPolynomials_evenProj (w : ℕ)
    {P : homogeneousSubmodule (Fin 2) ℂ w} (hP : P ∈ TauCeti.periodPolynomials ℂ w) :
    (2 : ℂ)⁻¹ • (P + TauCeti.binaryFormRep ℂ w (op !![-1, 0; 0, 1]) P) ∈
      TauCeti.evenPeriodPolynomials ℂ w := by
  rw [TauCeti.mem_evenPeriodPolynomials_iff]
  refine ⟨Submodule.smul_mem _ _ (Submodule.add_mem _ hP (mem_periodPolynomials_parity_all w hP)),
    ?_⟩
  rw [map_smul, map_add, TauCeti.binaryFormRep_parity_involutive P, add_comm]

private lemma mem_oddPeriodPolynomials_oddProj (w : ℕ)
    {P : homogeneousSubmodule (Fin 2) ℂ w} (hP : P ∈ TauCeti.periodPolynomials ℂ w) :
    (2 : ℂ)⁻¹ • (P - TauCeti.binaryFormRep ℂ w (op !![-1, 0; 0, 1]) P) ∈
      TauCeti.oddPeriodPolynomials ℂ w := by
  rw [TauCeti.mem_oddPeriodPolynomials_iff]
  refine ⟨Submodule.smul_mem _ _ (Submodule.sub_mem _ hP (mem_periodPolynomials_parity_all w hP)),
    ?_⟩
  rw [map_smul, map_sub, TauCeti.binaryFormRep_parity_involutive P, ← smul_neg, neg_sub]

private lemma half_add_sub_cancel {M : Type*} [AddCommGroup M] [Module ℂ M] (x y : M) :
    (2 : ℂ)⁻¹ • (x + y) + (2 : ℂ)⁻¹ • (x - y) = x := by
  rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ x, smul_smul]
  norm_num

/-! ### Weight-12 Cusp Forms and Level-One Hecke Action via Ramanujan's Tau Function -/

/-- The space of level-one cusp forms of weight `12` has complex dimension `1`. -/
theorem finrank_cuspForm_weight12 : Module.finrank ℂ (CuspForm 𝒮ℒ 12) = 1 := by
  have h := CuspForm.dimension_level_one 12 (by decide)
  norm_num [Nat.ModEq] at h
  exact h

/-- The modular discriminant `CuspForm.discriminant` is a nonzero weight-`12` level-one
cusp form. -/
theorem cuspForm_weight12_discriminant_ne_zero :
    (CuspForm.discriminant : CuspForm 𝒮ℒ 12) ≠ 0 := by
  intro h
  have h1 : (qExpansion 1 (CuspForm.discriminant : CuspForm 𝒮ℒ 12)).coeff 1 = 1 := by
    rw [qExpansion_discriminant_coeff, ModularForm.ramanujanTau_one]
    simp
  rw [h] at h1
  have h0 : (qExpansion 1 (0 : CuspForm 𝒮ℒ 12)).coeff 1 = 0 := by
    simpa using qExpansion_coeff_smul_cuspForm (0 : ℂ) (CuspForm.discriminant : CuspForm 𝒮ℒ 12) 1
  exact zero_ne_one (h0.symm.trans h1)

/-- Every level-one cusp form of weight `12` is the scalar multiple of `CuspForm.discriminant`
by its first Fourier coefficient. -/
theorem cuspForm_weight12_eq_smul_discriminant (f : CuspForm 𝒮ℒ 12) :
    f = (qExpansion 1 f).coeff 1 • CuspForm.discriminant := by
  have hspan_dim :
      Module.finrank ℂ (Submodule.span ℂ ({CuspForm.discriminant} : Set (CuspForm 𝒮ℒ 12))) = 1 :=
    finrank_span_singleton cuspForm_weight12_discriminant_ne_zero
  have htop : Submodule.span ℂ ({CuspForm.discriminant} : Set (CuspForm 𝒮ℒ 12)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hspan_dim.trans finrank_cuspForm_weight12.symm)
  have hfmem : f ∈ Submodule.span ℂ ({CuspForm.discriminant} : Set (CuspForm 𝒮ℒ 12)) := by
    rw [htop]
    trivial
  rcases Submodule.mem_span_singleton.mp hfmem with ⟨c, hc⟩
  have hcoeff : (qExpansion 1 f).coeff 1 = c := by
    rw [← hc, qExpansion_coeff_smul_cuspForm, qExpansion_discriminant_coeff,
      ModularForm.ramanujanTau_one]
    simp
  rw [hcoeff, hc]

/-- Every Fourier coefficient of a level-one cusp form of weight `12` is its first Fourier
coefficient multiplied by Ramanujan's tau function. -/
theorem qExpansion_coeff_weight12_eq_mul_ramanujanTau (f : CuspForm 𝒮ℒ 12) (n : ℕ) :
    (qExpansion 1 f).coeff n = (qExpansion 1 f).coeff 1 * (ModularForm.ramanujanTau n : ℂ) := by
  conv_lhs => rw [cuspForm_weight12_eq_smul_discriminant f]
  rw [qExpansion_coeff_smul_cuspForm, qExpansion_discriminant_coeff]

/-- Every level-one Hecke operator `T_n` acts on all weight-`12` level-one cusp forms as scalar
multiplication by Ramanujan's tau value `τ(n)`. -/
theorem heckeTCuspLevelOne_weight12_ramanujanTau (f : CuspForm 𝒮ℒ 12) (n : ℕ) [NeZero n] :
    TauCeti.heckeTCuspLevelOne 12 n f = (ModularForm.ramanujanTau n : ℂ) • f := by
  conv_lhs => rw [cuspForm_weight12_eq_smul_discriminant f]
  rw [map_smul, TauCeti.heckeTCuspLevelOne_discriminant, smul_comm,
    ← cuspForm_weight12_eq_smul_discriminant f]

/-- As an endomorphism of `CuspForm 𝒮ℒ 12`, the level-one Hecke operator `T_n` is scalar
multiplication by `τ(n)`. -/
theorem heckeTCuspLevelOne_weight12_eq_smul_id (n : ℕ) [NeZero n] :
    TauCeti.heckeTCuspLevelOne 12 n =
      (ModularForm.ramanujanTau n : ℂ) • (1 : Module.End ℂ (CuspForm 𝒮ℒ 12)) := by
  apply LinearMap.ext
  intro f
  simpa using heckeTCuspLevelOne_weight12_ramanujanTau f n

/-- Any two level-one Hecke operators commute on weight-`12` cusp forms. -/
theorem heckeTCuspLevelOne_weight12_comp_comm (m n : ℕ) [NeZero m] [NeZero n] :
    TauCeti.heckeTCuspLevelOne 12 m ∘ₗ TauCeti.heckeTCuspLevelOne 12 n =
      TauCeti.heckeTCuspLevelOne 12 n ∘ₗ TauCeti.heckeTCuspLevelOne 12 m := by
  apply LinearMap.ext
  intro f
  simp only [LinearMap.comp_apply, heckeTCuspLevelOne_weight12_ramanujanTau]
  rw [smul_comm]

/-- Coprime multiplicativity of level-one Hecke operators at weight `12`:
`T_{mn} = T_m ∘ T_n` when `Nat.Coprime m n`. -/
theorem heckeTCuspLevelOne_weight12_mul_of_coprime {m n : ℕ} [NeZero m] [NeZero n]
    (hmn : Nat.Coprime m n) :
    TauCeti.heckeTCuspLevelOne 12 (m * n) =
      TauCeti.heckeTCuspLevelOne 12 m ∘ₗ TauCeti.heckeTCuspLevelOne 12 n := by
  apply LinearMap.ext
  intro f
  simp only [LinearMap.comp_apply, heckeTCuspLevelOne_weight12_ramanujanTau,
    ModularForm.ramanujanTau_mul hmn, Int.cast_mul, smul_smul]

/-- Prime-power recurrence for level-one Hecke operators at weight `12`:
`T_{p^{r+2}} = T_p ∘ T_{p^{r+1}} - p^{11} • T_{p^r}`. -/
theorem heckeTCuspLevelOne_weight12_prime_pow_recurrence (p : ℕ) [Fact p.Prime] (r : ℕ) :
    TauCeti.heckeTCuspLevelOne 12 (p ^ (r + 2)) =
      TauCeti.heckeTCuspLevelOne 12 p ∘ₗ TauCeti.heckeTCuspLevelOne 12 (p ^ (r + 1)) -
        (p : ℂ) ^ 11 • TauCeti.heckeTCuspLevelOne 12 (p ^ r) := by
  have hp : p.Prime := Fact.out
  apply LinearMap.ext
  intro f
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    heckeTCuspLevelOne_weight12_ramanujanTau,
    ModularForm.ramanujanTau_prime_pow_add_two hp r, Int.cast_sub, Int.cast_mul,
    Int.cast_pow, Int.cast_natCast, sub_smul, smul_smul]

/-- The trace of the level-one Hecke operator `T_n` on `CuspForm 𝒮ℒ 12` equals Ramanujan's
tau value `τ(n)`. -/
theorem trace_heckeTCuspLevelOne_weight12 (n : ℕ) [NeZero n] :
    LinearMap.trace ℂ (CuspForm 𝒮ℒ 12) (TauCeti.heckeTCuspLevelOne 12 n) =
      (ModularForm.ramanujanTau n : ℂ) := by
  rw [heckeTCuspLevelOne_weight12_eq_smul_id n, map_smul,
    show (1 : Module.End ℂ (CuspForm 𝒮ℒ 12)) = LinearMap.id from rfl, LinearMap.trace_id]
  simp [finrank_cuspForm_weight12]

/-! ### Integer Hecke Divisor-Convolution Identity for Ramanujan's Tau Function -/

/-- Full integer Hecke divisor-convolution identity for Ramanujan's tau function:
`τ(m) * τ(n) = ∑ d ∈ (m.gcd n).divisors, d ^ 11 * τ(m * n / d ^ 2)` for every `m : ℕ` and
nonzero `n : ℕ`. -/
theorem ramanujanTau_mul_eq_sum_divisors (m n : ℕ) [NeZero n] :
    ModularForm.ramanujanTau m * ModularForm.ramanujanTau n =
      ∑ d ∈ (m.gcd n).divisors, (d : ℤ) ^ 11 * ModularForm.ramanujanTau (m * n / d ^ 2) := by
  apply Int.cast_injective (α := ℂ)
  have hlhs :
      (qExpansion 1 (TauCeti.heckeTCuspLevelOne 12 n CuspForm.discriminant)).coeff m =
        (ModularForm.ramanujanTau m : ℂ) * (ModularForm.ramanujanTau n : ℂ) := by
    rw [TauCeti.heckeTCuspLevelOne_discriminant n, qExpansion_coeff_smul_cuspForm,
      qExpansion_discriminant_coeff, mul_comm]
  have hrhs := TauCeti.qExpansion_coeff_heckeTCuspLevelOne (k := 12) (n := n)
    CuspForm.discriminant m
  have heq : (ModularForm.ramanujanTau m : ℂ) * (ModularForm.ramanujanTau n : ℂ) =
      ∑ d ∈ (m.gcd n).divisors,
        (d : ℂ) ^ ((12 : ℤ) - 1) *
          (qExpansion 1 (CuspForm.discriminant : CuspForm 𝒮ℒ 12)).coeff (m * n / d ^ 2) :=
    hlhs.symm.trans hrhs
  push_cast
  rw [heq]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hexp : ((12 : ℤ) - 1 : ℤ) = (11 : ℕ) := by norm_num
  rw [hexp, zpow_natCast, qExpansion_discriminant_coeff]

/-- Prime-square evaluation of Ramanujan's tau function: `τ(p^2) = τ(p)^2 - p^11`. -/
theorem ramanujanTau_prime_sq {p : ℕ} (hp : p.Prime) :
    ModularForm.ramanujanTau (p ^ 2) = ModularForm.ramanujanTau p ^ 2 - (p : ℤ) ^ 11 := by
  simpa [pow_two, ModularForm.ramanujanTau_one] using
    ModularForm.ramanujanTau_prime_pow_add_two hp 0

/-- Exact value `τ(4) = -1472`. -/
theorem ramanujanTau_four : ModularForm.ramanujanTau 4 = -1472 := by
  have h := ramanujanTau_prime_sq Nat.prime_two
  norm_num [ModularForm.ramanujanTau_two] at h
  exact h

/-- Exact value `τ(6) = -6048`. -/
theorem ramanujanTau_six : ModularForm.ramanujanTau 6 = -6048 := by
  have h : ModularForm.ramanujanTau (2 * 3) =
      ModularForm.ramanujanTau 2 * ModularForm.ramanujanTau 3 :=
    ModularForm.ramanujanTau_mul (by decide)
  norm_num [ModularForm.ramanujanTau_two, ModularForm.ramanujanTau_three] at h
  exact h

/-- Exact value `τ(9) = -113643`. -/
theorem ramanujanTau_nine : ModularForm.ramanujanTau 9 = -113643 := by
  have h := ramanujanTau_prime_sq Nat.prime_three
  norm_num [ModularForm.ramanujanTau_three] at h
  exact h

/-- Exact value `τ(12) = -370944`. -/
theorem ramanujanTau_twelve : ModularForm.ramanujanTau 12 = -370944 := by
  have h : ModularForm.ramanujanTau (4 * 3) =
      ModularForm.ramanujanTau 4 * ModularForm.ramanujanTau 3 :=
    ModularForm.ramanujanTau_mul (by decide)
  norm_num [ramanujanTau_four, ModularForm.ramanujanTau_three] at h
  exact h

/-! ### Canonical Even/Odd Direct-Sum Splitting of Period Polynomials -/

/-- Canonical `ℂ`-linear equivalence splitting the space `W_w(ℂ)` of period polynomials of degree
`w` into the direct product `W_w^+(ℂ) × W_w^-(ℂ)` of even and odd period polynomials via the
parity projections `P ↦ (P ± P ∣ diag(-1, 1)) / 2`. -/
noncomputable def periodPolynomialsSplitEquiv (w : ℕ) :
    TauCeti.periodPolynomials ℂ w ≃ₗ[ℂ]
      TauCeti.evenPeriodPolynomials ℂ w × TauCeti.oddPeriodPolynomials ℂ w where
  toFun P :=
    (⟨(2 : ℂ)⁻¹ • (P.1 + TauCeti.binaryFormRep ℂ w (op !![-1, 0; 0, 1]) P.1),
        mem_evenPeriodPolynomials_evenProj w P.2⟩,
      ⟨(2 : ℂ)⁻¹ • (P.1 - TauCeti.binaryFormRep ℂ w (op !![-1, 0; 0, 1]) P.1),
        mem_oddPeriodPolynomials_oddProj w P.2⟩)
  map_add' P Q := by
    apply Prod.ext <;> apply Subtype.ext
    · change (2 : ℂ)⁻¹ • (P.1 + Q.1 +
          TauCeti.binaryFormRep ℂ w (op !![-1, 0; 0, 1]) (P.1 + Q.1)) =
        (2 : ℂ)⁻¹ • (P.1 + TauCeti.binaryFormRep ℂ w (op !![-1, 0; 0, 1]) P.1) +
        (2 : ℂ)⁻¹ • (Q.1 + TauCeti.binaryFormRep ℂ w (op !![-1, 0; 0, 1]) Q.1)
      rw [map_add, ← smul_add]
      congr 1
      abel
    · change (2 : ℂ)⁻¹ • (P.1 + Q.1 -
          TauCeti.binaryFormRep ℂ w (op !![-1, 0; 0, 1]) (P.1 + Q.1)) =
        (2 : ℂ)⁻¹ • (P.1 - TauCeti.binaryFormRep ℂ w (op !![-1, 0; 0, 1]) P.1) +
        (2 : ℂ)⁻¹ • (Q.1 - TauCeti.binaryFormRep ℂ w (op !![-1, 0; 0, 1]) Q.1)
      rw [map_add, ← smul_add]
      congr 1
      abel
  map_smul' c P := by
    apply Prod.ext <;> apply Subtype.ext
    · change (2 : ℂ)⁻¹ • (c • P.1 +
          TauCeti.binaryFormRep ℂ w (op !![-1, 0; 0, 1]) (c • P.1)) =
        c • (2 : ℂ)⁻¹ • (P.1 + TauCeti.binaryFormRep ℂ w (op !![-1, 0; 0, 1]) P.1)
      rw [map_smul, ← smul_add, smul_comm]
    · change (2 : ℂ)⁻¹ • (c • P.1 -
          TauCeti.binaryFormRep ℂ w (op !![-1, 0; 0, 1]) (c • P.1)) =
        c • (2 : ℂ)⁻¹ • (P.1 - TauCeti.binaryFormRep ℂ w (op !![-1, 0; 0, 1]) P.1)
      rw [map_smul, ← smul_sub, smul_comm]
  invFun EO :=
    ⟨EO.1.1 + EO.2.1, Submodule.add_mem _ (TauCeti.mem_evenPeriodPolynomials_iff.mp EO.1.2).1
      (TauCeti.mem_oddPeriodPolynomials_iff.mp EO.2.2).1⟩
  left_inv P := by
    apply Subtype.ext
    exact half_add_sub_cancel P.1 (TauCeti.binaryFormRep ℂ w (op !![-1, 0; 0, 1]) P.1)
  right_inv EO := by
    rcases EO with ⟨⟨E, hE⟩, ⟨O, hO⟩⟩
    have hE' := (TauCeti.mem_evenPeriodPolynomials_iff.mp hE).2
    have hO' := (TauCeti.mem_oddPeriodPolynomials_iff.mp hO).2
    apply Prod.ext <;> apply Subtype.ext <;> dsimp only
    · rw [map_add, hE', hO']
      have hcalc : E + O + (E + -O) = (2 : ℂ) • E := by
        rw [two_smul]
        abel
      rw [hcalc, smul_smul]
      norm_num
    · rw [map_add, hE', hO']
      have hcalc : E + O - (E + -O) = (2 : ℂ) • O := by
        rw [two_smul]
        abel
      rw [hcalc, smul_smul]
      norm_num

/-- First (even) component of `periodPolynomialsSplitEquiv`. -/
@[simp]
theorem periodPolynomialsSplitEquiv_apply_fst (w : ℕ) (P : TauCeti.periodPolynomials ℂ w) :
    ((periodPolynomialsSplitEquiv w P).1 : homogeneousSubmodule (Fin 2) ℂ w) =
      (2 : ℂ)⁻¹ • (P.1 + TauCeti.binaryFormRep ℂ w (op !![-1, 0; 0, 1]) P.1) := by
  rfl

/-- Second (odd) component of `periodPolynomialsSplitEquiv`. -/
@[simp]
theorem periodPolynomialsSplitEquiv_apply_snd (w : ℕ) (P : TauCeti.periodPolynomials ℂ w) :
    ((periodPolynomialsSplitEquiv w P).2 : homogeneousSubmodule (Fin 2) ℂ w) =
      (2 : ℂ)⁻¹ • (P.1 - TauCeti.binaryFormRep ℂ w (op !![-1, 0; 0, 1]) P.1) := by
  rfl

/-- Inverse of `periodPolynomialsSplitEquiv` adds the even and odd components. -/
@[simp]
theorem periodPolynomialsSplitEquiv_symm_apply (w : ℕ)
    (E : TauCeti.evenPeriodPolynomials ℂ w) (O : TauCeti.oddPeriodPolynomials ℂ w) :
    (((periodPolynomialsSplitEquiv w).symm (E, O) : TauCeti.periodPolynomials ℂ w) :
      homogeneousSubmodule (Fin 2) ℂ w) = (E : homogeneousSubmodule (Fin 2) ℂ w) + O := by
  rfl

/-- Definitional characterization of `periodPolynomialsSplitEquiv` on its two components. -/
theorem periodPolynomialsSplitEquiv_def (w : ℕ) (P : TauCeti.periodPolynomials ℂ w) :
    ((periodPolynomialsSplitEquiv w P).1 : homogeneousSubmodule (Fin 2) ℂ w) =
      (2 : ℂ)⁻¹ • (P.1 + TauCeti.binaryFormRep ℂ w (op !![-1, 0; 0, 1]) P.1) ∧
    ((periodPolynomialsSplitEquiv w P).2 : homogeneousSubmodule (Fin 2) ℂ w) =
      (2 : ℂ)⁻¹ • (P.1 - TauCeti.binaryFormRep ℂ w (op !![-1, 0; 0, 1]) P.1) :=
  ⟨periodPolynomialsSplitEquiv_apply_fst w P, periodPolynomialsSplitEquiv_apply_snd w P⟩

/-- `periodPolynomialsSplitEquiv` maps the period polynomial `r_f` of a cusp form to the pair
`(r_f^+, r_f^-)` of its even and odd period polynomials. -/
@[simp]
theorem periodPolynomialsSplitEquiv_periodPolynomial {k : ℤ} {w : ℕ} (hk : k = w + 2)
    (f : CuspForm 𝒮ℒ k) :
    periodPolynomialsSplitEquiv w (TauCeti.periodPolynomial hk f) =
      (TauCeti.evenPeriodPolynomial hk f, TauCeti.oddPeriodPolynomial hk f) := by
  apply Prod.ext <;> apply Subtype.ext
  · rw [periodPolynomialsSplitEquiv_apply_fst, TauCeti.coe_evenPeriodPolynomial hk f]
  · rw [periodPolynomialsSplitEquiv_apply_snd, TauCeti.coe_oddPeriodPolynomial hk f]

/-- Recombining `(r_f^+, r_f^-)` via `(periodPolynomialsSplitEquiv w).symm` recovers `r_f`. -/
@[simp]
theorem periodPolynomialsSplitEquiv_symm_evenOdd {k : ℤ} {w : ℕ} (hk : k = w + 2)
    (f : CuspForm 𝒮ℒ k) :
    (periodPolynomialsSplitEquiv w).symm
        (TauCeti.evenPeriodPolynomial hk f, TauCeti.oddPeriodPolynomial hk f) =
      TauCeti.periodPolynomial hk f := by
  rw [← periodPolynomialsSplitEquiv_periodPolynomial hk f, LinearEquiv.symm_apply_apply]

/-- The pair map `f ↦ (r_f^+, r_f^-)` from level-one cusp forms to `W_w^+(ℂ) × W_w^-(ℂ)` is
injective. -/
theorem evenOddPeriodPolynomial_pair_injective {k : ℤ} {w : ℕ} (hk : k = w + 2) :
    Function.Injective (fun f : CuspForm 𝒮ℒ k ↦
      (TauCeti.evenPeriodPolynomial hk f, TauCeti.oddPeriodPolynomial hk f)) := by
  intro f g hfg
  apply TauCeti.periodPolynomial_injective hk
  apply (periodPolynomialsSplitEquiv w).injective
  simpa [periodPolynomialsSplitEquiv_periodPolynomial] using hfg

/-- Monomial-basis coordinates of the even period polynomial vanish at every odd exponent of
`X_0`. -/
theorem binaryFormMonomialBasis_repr_evenPeriodPolynomial_of_odd {k : ℤ} {w : ℕ} (hk : k = w + 2)
    (f : CuspForm 𝒮ℒ k) {j : Fin (w + 1)} (hj : Odd (j : ℕ)) :
    (TauCeti.binaryFormMonomialBasis ℂ w).repr
        (TauCeti.evenPeriodPolynomial hk f : homogeneousSubmodule (Fin 2) ℂ w) j = 0 := by
  rw [TauCeti.binaryFormMonomialBasis_repr_evenPeriodPolynomial,
    ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hj)]

/-- Monomial-basis coordinates of the odd period polynomial vanish at every even exponent of
`X_0`. -/
theorem binaryFormMonomialBasis_repr_oddPeriodPolynomial_of_even {k : ℤ} {w : ℕ} (hk : k = w + 2)
    (f : CuspForm 𝒮ℒ k) {j : Fin (w + 1)} (hj : Even (j : ℕ)) :
    (TauCeti.binaryFormMonomialBasis ℂ w).repr
        (TauCeti.oddPeriodPolynomial hk f : homogeneousSubmodule (Fin 2) ℂ w) j = 0 := by
  rw [TauCeti.binaryFormMonomialBasis_repr_oddPeriodPolynomial,
    ite_eq_left_iff.mpr fun h ↦ absurd hj h]

/-- Canonical direct-sum splitting `r_f = r_f^+ + r_f^-` of the period polynomial of a level-one
cusp form into its even and odd parts, with parity eigenspace equations and uniqueness in
`W_w^+(ℂ)` and `W_w^-(ℂ)`. -/
theorem evenOddPeriodPolynomial_directSum_split {k : ℤ} {w : ℕ} (hk : k = w + 2)
    (f : CuspForm 𝒮ℒ k) :
    ((TauCeti.evenPeriodPolynomial hk f : homogeneousSubmodule (Fin 2) ℂ w) +
        (TauCeti.oddPeriodPolynomial hk f : homogeneousSubmodule (Fin 2) ℂ w) =
      (TauCeti.periodPolynomial hk f : homogeneousSubmodule (Fin 2) ℂ w)) ∧
    (TauCeti.binaryFormRep ℂ w (op !![-1, 0; 0, 1])
        (TauCeti.evenPeriodPolynomial hk f : homogeneousSubmodule (Fin 2) ℂ w) =
      (TauCeti.evenPeriodPolynomial hk f : homogeneousSubmodule (Fin 2) ℂ w)) ∧
    (TauCeti.binaryFormRep ℂ w (op !![-1, 0; 0, 1])
        (TauCeti.oddPeriodPolynomial hk f : homogeneousSubmodule (Fin 2) ℂ w) =
      -(TauCeti.oddPeriodPolynomial hk f : homogeneousSubmodule (Fin 2) ℂ w)) ∧
    (∀ E ∈ TauCeti.evenPeriodPolynomials ℂ w, ∀ O ∈ TauCeti.oddPeriodPolynomials ℂ w,
      E + O = (TauCeti.periodPolynomial hk f : homogeneousSubmodule (Fin 2) ℂ w) →
        E = (TauCeti.evenPeriodPolynomial hk f : homogeneousSubmodule (Fin 2) ℂ w) ∧
        O = (TauCeti.oddPeriodPolynomial hk f : homogeneousSubmodule (Fin 2) ℂ w)) := by
  refine ⟨TauCeti.coe_evenPeriodPolynomial_add_coe_oddPeriodPolynomial hk f,
    (TauCeti.mem_evenPeriodPolynomials_iff.mp (TauCeti.evenPeriodPolynomial hk f).2).2,
    (TauCeti.mem_oddPeriodPolynomials_iff.mp (TauCeti.oddPeriodPolynomial hk f).2).2, ?_⟩
  intro E hE O hO hsum
  have hsymm :
      (periodPolynomialsSplitEquiv w).symm (⟨E, hE⟩, ⟨O, hO⟩) = TauCeti.periodPolynomial hk f := by
    apply Subtype.ext
    rw [periodPolynomialsSplitEquiv_symm_apply]
    exact hsum
  have hpair :
      ((⟨E, hE⟩ : TauCeti.evenPeriodPolynomials ℂ w),
        (⟨O, hO⟩ : TauCeti.oddPeriodPolynomials ℂ w)) =
      (TauCeti.evenPeriodPolynomial hk f, TauCeti.oddPeriodPolynomial hk f) := by
    calc
      ((⟨E, hE⟩ : TauCeti.evenPeriodPolynomials ℂ w),
          (⟨O, hO⟩ : TauCeti.oddPeriodPolynomials ℂ w))
          = periodPolynomialsSplitEquiv w
              ((periodPolynomialsSplitEquiv w).symm (⟨E, hE⟩, ⟨O, hO⟩)) :=
        ((periodPolynomialsSplitEquiv w).apply_symm_apply _).symm
      _ = periodPolynomialsSplitEquiv w (TauCeti.periodPolynomial hk f) := by rw [hsymm]
      _ = (TauCeti.evenPeriodPolynomial hk f, TauCeti.oddPeriodPolynomial hk f) :=
        periodPolynomialsSplitEquiv_periodPolynomial hk f
  exact ⟨congrArg (fun p ↦ (p.1 : homogeneousSubmodule (Fin 2) ℂ w)) hpair,
    congrArg (fun p ↦ (p.2 : homogeneousSubmodule (Fin 2) ℂ w)) hpair⟩

/-- Dimension additivity `dim W_w(ℂ) = dim W_w^+(ℂ) + dim W_w^-(ℂ)` from the canonical even/odd
direct-sum splitting. -/
theorem finrank_periodPolynomials_eq_add_even_odd (w : ℕ) :
    Module.finrank ℂ (TauCeti.periodPolynomials ℂ w) =
      Module.finrank ℂ (TauCeti.evenPeriodPolynomials ℂ w) +
        Module.finrank ℂ (TauCeti.oddPeriodPolynomials ℂ w) := by
  rw [(periodPolynomialsSplitEquiv w).finrank_eq, Module.finrank_prod]

/-! ### Eichler–Shimura Period Relations (`S` and `U = T * S`) and Evaluation Identities -/

private lemma period_relations_of_mem {w : ℕ} {P : homogeneousSubmodule (Fin 2) ℂ w}
    (hP : P ∈ TauCeti.periodPolynomials ℂ w) :
    (((1 : Module.End ℂ (homogeneousSubmodule (Fin 2) ℂ w)) +
        TauCeti.binaryFormRep ℂ w (op (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ))) P = 0) ∧
    (((1 : Module.End ℂ (homogeneousSubmodule (Fin 2) ℂ w)) +
        TauCeti.binaryFormRep ℂ w
          (op ((ModularGroup.T * ModularGroup.S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) +
        TauCeti.binaryFormRep ℂ w
          (op ((ModularGroup.T * ModularGroup.S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) ^ 2) P =
      0) := by
  rw [TauCeti.periodPolynomials_def, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker] at hP
  exact hP

/-- The period polynomial `r_f` of every level-one cusp form satisfies the Eichler–Shimura
two-term `S`-relation `(1 + S) r_f = 0` and three-term `U`-relation `(1 + U + U^2) r_f = 0`
for `U = T * S`. -/
theorem periodPolynomial_eichlerShimura_relations {k : ℤ} {w : ℕ} (hk : k = w + 2)
    (f : CuspForm 𝒮ℒ k) :
    (((1 : Module.End ℂ (homogeneousSubmodule (Fin 2) ℂ w)) +
        TauCeti.binaryFormRep ℂ w (op (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ)))
        (TauCeti.periodPolynomial hk f : homogeneousSubmodule (Fin 2) ℂ w) = 0) ∧
    (((1 : Module.End ℂ (homogeneousSubmodule (Fin 2) ℂ w)) +
        TauCeti.binaryFormRep ℂ w
          (op ((ModularGroup.T * ModularGroup.S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) +
        TauCeti.binaryFormRep ℂ w
          (op ((ModularGroup.T * ModularGroup.S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) ^ 2)
        (TauCeti.periodPolynomial hk f : homogeneousSubmodule (Fin 2) ℂ w) = 0) :=
  period_relations_of_mem (TauCeti.periodPolynomial hk f).2

/-- The even period polynomial `r_f^+` satisfies both Eichler–Shimura period relations
`(1 + S) r_f^+ = 0` and `(1 + U + U^2) r_f^+ = 0`. -/
theorem evenPeriodPolynomial_eichlerShimura_relations {k : ℤ} {w : ℕ} (hk : k = w + 2)
    (f : CuspForm 𝒮ℒ k) :
    (((1 : Module.End ℂ (homogeneousSubmodule (Fin 2) ℂ w)) +
        TauCeti.binaryFormRep ℂ w (op (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ)))
        (TauCeti.evenPeriodPolynomial hk f : homogeneousSubmodule (Fin 2) ℂ w) = 0) ∧
    (((1 : Module.End ℂ (homogeneousSubmodule (Fin 2) ℂ w)) +
        TauCeti.binaryFormRep ℂ w
          (op ((ModularGroup.T * ModularGroup.S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) +
        TauCeti.binaryFormRep ℂ w
          (op ((ModularGroup.T * ModularGroup.S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) ^ 2)
        (TauCeti.evenPeriodPolynomial hk f : homogeneousSubmodule (Fin 2) ℂ w) = 0) :=
  period_relations_of_mem (TauCeti.mem_evenPeriodPolynomials_iff.mp
    (TauCeti.evenPeriodPolynomial hk f).2).1

/-- The odd period polynomial `r_f^-` satisfies both Eichler–Shimura period relations
`(1 + S) r_f^- = 0` and `(1 + U + U^2) r_f^- = 0`. -/
theorem oddPeriodPolynomial_eichlerShimura_relations {k : ℤ} {w : ℕ} (hk : k = w + 2)
    (f : CuspForm 𝒮ℒ k) :
    (((1 : Module.End ℂ (homogeneousSubmodule (Fin 2) ℂ w)) +
        TauCeti.binaryFormRep ℂ w (op (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ)))
        (TauCeti.oddPeriodPolynomial hk f : homogeneousSubmodule (Fin 2) ℂ w) = 0) ∧
    (((1 : Module.End ℂ (homogeneousSubmodule (Fin 2) ℂ w)) +
        TauCeti.binaryFormRep ℂ w
          (op ((ModularGroup.T * ModularGroup.S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) +
        TauCeti.binaryFormRep ℂ w
          (op ((ModularGroup.T * ModularGroup.S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) ^ 2)
        (TauCeti.oddPeriodPolynomial hk f : homogeneousSubmodule (Fin 2) ℂ w) = 0) :=
  period_relations_of_mem (TauCeti.mem_oddPeriodPolynomials_iff.mp
    (TauCeti.oddPeriodPolynomial hk f).2).1

private lemma eval_binaryFormRep_apply {w : ℕ} (M : Matrix (Fin 2) (Fin 2) ℤ)
    (P : homogeneousSubmodule (Fin 2) ℂ w) (x y : ℂ) :
    eval ![x, y] (TauCeti.binaryFormRep ℂ w (op M) P : MvPolynomial (Fin 2) ℂ) =
      eval ((M.map (Int.cast : ℤ → ℂ)).mulVec ![x, y]) (P : MvPolynomial (Fin 2) ℂ) := by
  rw [TauCeti.coe_binaryFormRep_apply, MvPolynomial.eval_linearSubst]

private lemma S_mulVec (x y : ℂ) :
    ((ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℂ)).mulVec ![x, y] =
      ![-y, x] := by
  ext i
  fin_cases i <;> simp [ModularGroup.S, Matrix.mulVec, dotProduct]

private lemma coe_TS_eq :
    ((ModularGroup.T * ModularGroup.S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, -1; 1, 0] := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ModularGroup.T, ModularGroup.S, Matrix.mul_apply]

private lemma TS_mulVec (x y : ℂ) :
    (((ModularGroup.T * ModularGroup.S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map
      (Int.cast : ℤ → ℂ)).mulVec ![x, y] = ![x - y, x] := by
  rw [coe_TS_eq]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, sub_eq_add_neg]

private lemma parity_mulVec (x y : ℂ) :
    ((!![-1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℂ)).mulVec ![x, y] =
      ![-x, y] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- Pointwise evaluation form of the two-term `S`-relation for `r_f`:
`r_f(x, y) + r_f(-y, x) = 0`. -/
theorem eval_periodPolynomial_S_relation {k : ℤ} {w : ℕ} (hk : k = w + 2)
    (f : CuspForm 𝒮ℒ k) (x y : ℂ) :
    eval ![x, y] ((TauCeti.periodPolynomial hk f : homogeneousSubmodule (Fin 2) ℂ w) :
        MvPolynomial (Fin 2) ℂ) +
      eval ![-y, x] ((TauCeti.periodPolynomial hk f : homogeneousSubmodule (Fin 2) ℂ w) :
        MvPolynomial (Fin 2) ℂ) = 0 := by
  have hS := (periodPolynomial_eichlerShimura_relations hk f).1
  have hS' : (TauCeti.periodPolynomial hk f : homogeneousSubmodule (Fin 2) ℂ w) +
      TauCeti.binaryFormRep ℂ w (op (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ))
        (TauCeti.periodPolynomial hk f : homogeneousSubmodule (Fin 2) ℂ w) = 0 := by
    simpa only [LinearMap.add_apply, one_apply_eq_self] using hS
  have hev := congrArg (fun P : homogeneousSubmodule (Fin 2) ℂ w ↦
    eval ![x, y] (P : MvPolynomial (Fin 2) ℂ)) hS'
  rw [Submodule.coe_add, Submodule.coe_zero, map_add, map_zero, eval_binaryFormRep_apply,
    S_mulVec] at hev
  exact hev

/-- Pointwise evaluation form of the three-term `U`-relation for `r_f`:
`r_f(x, y) + r_f(x - y, x) + r_f(-y, x - y) = 0`. -/
theorem eval_periodPolynomial_U_relation {k : ℤ} {w : ℕ} (hk : k = w + 2)
    (f : CuspForm 𝒮ℒ k) (x y : ℂ) :
    eval ![x, y] ((TauCeti.periodPolynomial hk f : homogeneousSubmodule (Fin 2) ℂ w) :
        MvPolynomial (Fin 2) ℂ) +
      eval ![x - y, x] ((TauCeti.periodPolynomial hk f : homogeneousSubmodule (Fin 2) ℂ w) :
        MvPolynomial (Fin 2) ℂ) +
      eval ![-y, x - y] ((TauCeti.periodPolynomial hk f : homogeneousSubmodule (Fin 2) ℂ w) :
        MvPolynomial (Fin 2) ℂ) = 0 := by
  have hU := (periodPolynomial_eichlerShimura_relations hk f).2
  have hU' : (TauCeti.periodPolynomial hk f : homogeneousSubmodule (Fin 2) ℂ w) +
      TauCeti.binaryFormRep ℂ w
          (op ((ModularGroup.T * ModularGroup.S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))
        (TauCeti.periodPolynomial hk f : homogeneousSubmodule (Fin 2) ℂ w) +
      (TauCeti.binaryFormRep ℂ w
          (op ((ModularGroup.T * ModularGroup.S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) ^ 2)
        (TauCeti.periodPolynomial hk f : homogeneousSubmodule (Fin 2) ℂ w) = 0 := by
    simpa only [LinearMap.add_apply, one_apply_eq_self] using hU
  have hev := congrArg (fun P : homogeneousSubmodule (Fin 2) ℂ w ↦
    eval ![x, y] (P : MvPolynomial (Fin 2) ℂ)) hU'
  have hsq :
      eval ![x, y] ((TauCeti.binaryFormRep ℂ w
          (op ((ModularGroup.T * ModularGroup.S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) ^ 2)
          (TauCeti.periodPolynomial hk f : homogeneousSubmodule (Fin 2) ℂ w) :
          MvPolynomial (Fin 2) ℂ) =
        eval ![-y, x - y] ((TauCeti.periodPolynomial hk f : homogeneousSubmodule (Fin 2) ℂ w) :
          MvPolynomial (Fin 2) ℂ) := by
    rw [pow_two, mul_apply_eq_comp, eval_binaryFormRep_apply, TS_mulVec,
      eval_binaryFormRep_apply, TS_mulVec]
    have hxy : x - y - x = -y := by ring
    rw [hxy]
  rw [Submodule.coe_add, Submodule.coe_add, Submodule.coe_zero, map_add, map_add, map_zero,
    eval_binaryFormRep_apply, TS_mulVec, hsq] at hev
  exact hev

/-- Pointwise even parity of `r_f^+`: `r_f^+(-x, y) = r_f^+(x, y)`. -/
theorem eval_evenPeriodPolynomial_neg_left {k : ℤ} {w : ℕ} (hk : k = w + 2)
    (f : CuspForm 𝒮ℒ k) (x y : ℂ) :
    eval ![-x, y] ((TauCeti.evenPeriodPolynomial hk f : homogeneousSubmodule (Fin 2) ℂ w) :
        MvPolynomial (Fin 2) ℂ) =
      eval ![x, y] ((TauCeti.evenPeriodPolynomial hk f : homogeneousSubmodule (Fin 2) ℂ w) :
        MvPolynomial (Fin 2) ℂ) := by
  have hpar := (evenOddPeriodPolynomial_directSum_split hk f).2.1
  have hev := congrArg (fun P : homogeneousSubmodule (Fin 2) ℂ w ↦
    eval ![x, y] (P : MvPolynomial (Fin 2) ℂ)) hpar
  rw [eval_binaryFormRep_apply, parity_mulVec] at hev
  exact hev

/-- Pointwise odd parity of `r_f^-`: `r_f^-(-x, y) = -r_f^-(x, y)`. -/
theorem eval_oddPeriodPolynomial_neg_left {k : ℤ} {w : ℕ} (hk : k = w + 2)
    (f : CuspForm 𝒮ℒ k) (x y : ℂ) :
    eval ![-x, y] ((TauCeti.oddPeriodPolynomial hk f : homogeneousSubmodule (Fin 2) ℂ w) :
        MvPolynomial (Fin 2) ℂ) =
      -eval ![x, y] ((TauCeti.oddPeriodPolynomial hk f : homogeneousSubmodule (Fin 2) ℂ w) :
        MvPolynomial (Fin 2) ℂ) := by
  have hpar := (evenOddPeriodPolynomial_directSum_split hk f).2.2.1
  have hev := congrArg (fun P : homogeneousSubmodule (Fin 2) ℂ w ↦
    eval ![x, y] (P : MvPolynomial (Fin 2) ℂ)) hpar
  rw [eval_binaryFormRep_apply, parity_mulVec, Submodule.coe_neg, map_neg] at hev
  exact hev

/-! ### Weight-12 Hecke–Period Compatibility, Nonvanishing, and Period-Space Dimensions -/

/-- At weight `12`, applying a level-one Hecke operator `T_n` scales the period polynomial by
Ramanujan's tau value `τ(n)`. -/
theorem periodPolynomial_heckeTCuspLevelOne_weight12 (hk : (12 : ℤ) = (10 : ℕ) + 2)
    (f : CuspForm 𝒮ℒ 12) (n : ℕ) [NeZero n] :
    TauCeti.periodPolynomial hk (TauCeti.heckeTCuspLevelOne 12 n f) =
      (ModularForm.ramanujanTau n : ℂ) • TauCeti.periodPolynomial hk f := by
  rw [heckeTCuspLevelOne_weight12_ramanujanTau, map_smul]

/-- At weight `12`, applying a level-one Hecke operator `T_n` scales the even period polynomial
by Ramanujan's tau value `τ(n)`. -/
theorem evenPeriodPolynomial_heckeTCuspLevelOne_weight12 (hk : (12 : ℤ) = (10 : ℕ) + 2)
    (f : CuspForm 𝒮ℒ 12) (n : ℕ) [NeZero n] :
    TauCeti.evenPeriodPolynomial hk (TauCeti.heckeTCuspLevelOne 12 n f) =
      (ModularForm.ramanujanTau n : ℂ) • TauCeti.evenPeriodPolynomial hk f := by
  rw [heckeTCuspLevelOne_weight12_ramanujanTau, map_smul]

/-- At weight `12`, applying a level-one Hecke operator `T_n` scales the odd period polynomial
by Ramanujan's tau value `τ(n)`. -/
theorem oddPeriodPolynomial_heckeTCuspLevelOne_weight12 (hk : (12 : ℤ) = (10 : ℕ) + 2)
    (f : CuspForm 𝒮ℒ 12) (n : ℕ) [NeZero n] :
    TauCeti.oddPeriodPolynomial hk (TauCeti.heckeTCuspLevelOne 12 n f) =
      (ModularForm.ramanujanTau n : ℂ) • TauCeti.oddPeriodPolynomial hk f := by
  rw [heckeTCuspLevelOne_weight12_ramanujanTau, map_smul]

/-- The period polynomial of the modular discriminant is nonzero. -/
theorem periodPolynomial_discriminant_ne_zero (hk : (12 : ℤ) = (10 : ℕ) + 2) :
    TauCeti.periodPolynomial hk CuspForm.discriminant ≠ 0 := by
  intro h
  exact cuspForm_weight12_discriminant_ne_zero
    (TauCeti.periodPolynomial_injective hk (h.trans (map_zero _).symm))

/-- The even period polynomial of the modular discriminant is nonzero. -/
theorem evenPeriodPolynomial_discriminant_ne_zero (hk : (12 : ℤ) = (10 : ℕ) + 2) :
    TauCeti.evenPeriodPolynomial hk CuspForm.discriminant ≠ 0 := by
  intro h
  exact cuspForm_weight12_discriminant_ne_zero
    (TauCeti.evenPeriodPolynomial_injective hk (h.trans (map_zero _).symm))

/-- The odd period polynomial of the modular discriminant is nonzero. -/
theorem oddPeriodPolynomial_discriminant_ne_zero (hk : (12 : ℤ) = (10 : ℕ) + 2) :
    TauCeti.oddPeriodPolynomial hk CuspForm.discriminant ≠ 0 := by
  intro h
  exact cuspForm_weight12_discriminant_ne_zero
    (TauCeti.oddPeriodPolynomial_injective hk (h.trans (map_zero _).symm))

/-- The space `W_{10}^-(ℂ)` of odd weight-`12` period polynomials has complex dimension `1`. -/
theorem finrank_oddPeriodPolynomials_ten :
    Module.finrank ℂ (TauCeti.oddPeriodPolynomials ℂ 10) = 1 := by
  rw [TauCeti.finrank_oddPeriodPolynomials_eq_finrank_cuspForm 10]
  exact finrank_cuspForm_weight12

/-- The space `W_{10}^+(ℂ)` of even weight-`12` period polynomials has complex dimension `2`. -/
theorem finrank_evenPeriodPolynomials_ten :
    Module.finrank ℂ (TauCeti.evenPeriodPolynomials ℂ 10) = 2 := by
  rw [TauCeti.finrank_evenPeriodPolynomials_eq_finrank_oddPeriodPolynomials_add_one
    (by decide) (by decide), finrank_oddPeriodPolynomials_ten]

/-- The full space `W_{10}(ℂ)` of weight-`12` period polynomials has complex dimension `3`. -/
theorem finrank_periodPolynomials_ten :
    Module.finrank ℂ (TauCeti.periodPolynomials ℂ 10) = 3 := by
  rw [finrank_periodPolynomials_eq_add_even_odd 10, finrank_evenPeriodPolynomials_ten,
    finrank_oddPeriodPolynomials_ten]

/-! ### Level-One Hecke Eigenforms: Predicate, API, and Witnesses -/

/-- A level-one cusp form `f` of weight `k` is a Hecke eigenform with eigenvalue sequence
`ev : ℕ → ℂ` if `f ≠ 0` and `T_n f = ev n • f` for every nonzero `n : ℕ`. -/
def IsLevelOneHeckeEigenform {k : ℤ} (f : CuspForm 𝒮ℒ k) (ev : ℕ → ℂ) : Prop :=
  f ≠ 0 ∧ ∀ (n : ℕ) [NeZero n], TauCeti.heckeTCuspLevelOne k n f = ev n • f

/-- Definitional equality for `IsLevelOneHeckeEigenform`. -/
theorem isLevelOneHeckeEigenform_def {k : ℤ} (f : CuspForm 𝒮ℒ k) (ev : ℕ → ℂ) :
    IsLevelOneHeckeEigenform f ev =
      (f ≠ 0 ∧ ∀ (n : ℕ) [NeZero n], TauCeti.heckeTCuspLevelOne k n f = ev n • f) := by
  rfl

/-- Characterization of `IsLevelOneHeckeEigenform`. -/
theorem isLevelOneHeckeEigenform_iff {k : ℤ} (f : CuspForm 𝒮ℒ k) (ev : ℕ → ℂ) :
    IsLevelOneHeckeEigenform f ev ↔
      f ≠ 0 ∧ ∀ (n : ℕ) [NeZero n], TauCeti.heckeTCuspLevelOne k n f = ev n • f := by
  rfl

/-- Every level-one Hecke eigenform is nonzero. -/
theorem IsLevelOneHeckeEigenform.ne_zero {k : ℤ} {f : CuspForm 𝒮ℒ k} {ev : ℕ → ℂ}
    (hf : IsLevelOneHeckeEigenform f ev) : f ≠ 0 :=
  hf.1

/-- Action of a level-one Hecke operator on an eigenform. -/
theorem IsLevelOneHeckeEigenform.hecke_apply {k : ℤ} {f : CuspForm 𝒮ℒ k} {ev : ℕ → ℂ}
    (hf : IsLevelOneHeckeEigenform f ev) (n : ℕ) [NeZero n] :
    TauCeti.heckeTCuspLevelOne k n f = ev n • f :=
  hf.2 n

/-- The Hecke eigenvalues of a level-one Hecke eigenform are uniquely determined at all nonzero
indices. -/
theorem IsLevelOneHeckeEigenform.eigenvalue_unique {k : ℤ} {f : CuspForm 𝒮ℒ k}
    {ev₁ ev₂ : ℕ → ℂ} (h₁ : IsLevelOneHeckeEigenform f ev₁)
    (h₂ : IsLevelOneHeckeEigenform f ev₂) (n : ℕ) [NeZero n] :
    ev₁ n = ev₂ n := by
  have heq : ev₁ n • f = ev₂ n • f := (h₁.2 n).symm.trans (h₂.2 n)
  have hsub : (ev₁ n - ev₂ n) • f = 0 := by rw [sub_smul, heq, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right h₁.1)

/-- The first Hecke eigenvalue of every level-one Hecke eigenform equals `1`. -/
theorem IsLevelOneHeckeEigenform.eigenvalue_one {k : ℤ} {f : CuspForm 𝒮ℒ k} {ev : ℕ → ℂ}
    (hf : IsLevelOneHeckeEigenform f ev) : ev 1 = 1 := by
  have h1 : ev 1 • f = (1 : ℂ) • f := by
    have hT := hf.2 1
    rw [TauCeti.heckeTCuspLevelOne_one, one_apply_eq_self] at hT
    exact hT.symm.trans (one_smul ℂ f).symm
  have hsub : (ev 1 - 1) • f = 0 := by rw [sub_smul, h1, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hf.1)

/-- For a level-one Hecke eigenform `f` with eigenvalue sequence `ev`, the `n`-th Fourier
coefficient satisfies `a_n(f) = ev(n) * a_1(f)` for every nonzero `n`. -/
theorem IsLevelOneHeckeEigenform.qExpansion_coeff_eq_mul {k : ℤ} {f : CuspForm 𝒮ℒ k}
    {ev : ℕ → ℂ} (hf : IsLevelOneHeckeEigenform f ev) (n : ℕ) [NeZero n] :
    (qExpansion 1 f).coeff n = ev n * (qExpansion 1 f).coeff 1 := by
  rw [← TauCeti.qExpansion_coeff_one_heckeTCuspLevelOne (k := k) (n := n) f, hf.2 n,
    qExpansion_coeff_smul_cuspForm]

/-- Nonzero scalar multiples of a level-one Hecke eigenform remain eigenforms with the same
eigenvalue sequence. -/
theorem IsLevelOneHeckeEigenform.smul {k : ℤ} {f : CuspForm 𝒮ℒ k} {ev : ℕ → ℂ}
    (hf : IsLevelOneHeckeEigenform f ev) {c : ℂ} (hc : c ≠ 0) :
    IsLevelOneHeckeEigenform (c • f) ev := by
  refine ⟨smul_ne_zero hc hf.1, fun n _ ↦ ?_⟩
  rw [map_smul, hf.2 n, smul_comm]

/-- Applying `T_n` to a level-one Hecke eigenform scales its period polynomial by `ev n`. -/
theorem IsLevelOneHeckeEigenform.periodPolynomial_hecke {k : ℤ} {w : ℕ} (hk : k = w + 2)
    {f : CuspForm 𝒮ℒ k} {ev : ℕ → ℂ} (hf : IsLevelOneHeckeEigenform f ev) (n : ℕ) [NeZero n] :
    TauCeti.periodPolynomial hk (TauCeti.heckeTCuspLevelOne k n f) =
      ev n • TauCeti.periodPolynomial hk f := by
  rw [hf.2 n, map_smul]

/-- Applying `T_n` to a level-one Hecke eigenform scales its even period polynomial by `ev n`. -/
theorem IsLevelOneHeckeEigenform.evenPeriodPolynomial_hecke {k : ℤ} {w : ℕ} (hk : k = w + 2)
    {f : CuspForm 𝒮ℒ k} {ev : ℕ → ℂ} (hf : IsLevelOneHeckeEigenform f ev) (n : ℕ) [NeZero n] :
    TauCeti.evenPeriodPolynomial hk (TauCeti.heckeTCuspLevelOne k n f) =
      ev n • TauCeti.evenPeriodPolynomial hk f := by
  rw [hf.2 n, map_smul]

/-- Applying `T_n` to a level-one Hecke eigenform scales its odd period polynomial by `ev n`. -/
theorem IsLevelOneHeckeEigenform.oddPeriodPolynomial_hecke {k : ℤ} {w : ℕ} (hk : k = w + 2)
    {f : CuspForm 𝒮ℒ k} {ev : ℕ → ℂ} (hf : IsLevelOneHeckeEigenform f ev) (n : ℕ) [NeZero n] :
    TauCeti.oddPeriodPolynomial hk (TauCeti.heckeTCuspLevelOne k n f) =
      ev n • TauCeti.oddPeriodPolynomial hk f := by
  rw [hf.2 n, map_smul]

/-- Every level-one Hecke eigenform has a nonzero even period polynomial. -/
theorem IsLevelOneHeckeEigenform.evenPeriodPolynomial_ne_zero {k : ℤ} {w : ℕ} (hk : k = w + 2)
    {f : CuspForm 𝒮ℒ k} {ev : ℕ → ℂ} (hf : IsLevelOneHeckeEigenform f ev) :
    TauCeti.evenPeriodPolynomial hk f ≠ 0 := by
  intro h
  exact hf.1 (TauCeti.evenPeriodPolynomial_injective hk (h.trans (map_zero _).symm))

/-- Every level-one Hecke eigenform has a nonzero odd period polynomial. -/
theorem IsLevelOneHeckeEigenform.oddPeriodPolynomial_ne_zero {k : ℤ} {w : ℕ} (hk : k = w + 2)
    {f : CuspForm 𝒮ℒ k} {ev : ℕ → ℂ} (hf : IsLevelOneHeckeEigenform f ev) :
    TauCeti.oddPeriodPolynomial hk f ≠ 0 := by
  intro h
  exact hf.1 (TauCeti.oddPeriodPolynomial_injective hk (h.trans (map_zero _).symm))

/-- Positive witness: the modular discriminant `CuspForm.discriminant` is a level-one Hecke
eigenform with eigenvalue sequence `n ↦ (τ(n) : ℂ)`. -/
theorem isLevelOneHeckeEigenform_discriminant :
    IsLevelOneHeckeEigenform (CuspForm.discriminant : CuspForm 𝒮ℒ 12)
      (fun n ↦ (ModularForm.ramanujanTau n : ℂ)) :=
  ⟨cuspForm_weight12_discriminant_ne_zero, fun n _ ↦ TauCeti.heckeTCuspLevelOne_discriminant n⟩

/-- Negative witness: the zero cusp form is never a level-one Hecke eigenform for any eigenvalue
sequence. -/
theorem not_isLevelOneHeckeEigenform_zero (k : ℤ) (ev : ℕ → ℂ) :
    ¬ IsLevelOneHeckeEigenform (0 : CuspForm 𝒮ℒ k) ev :=
  fun h ↦ h.1 rfl

/-- Negative witness: the modular discriminant is not a level-one Hecke eigenform for the
constant-`1` eigenvalue sequence (since `τ(2) = -24 ≠ 1`). -/
theorem not_isLevelOneHeckeEigenform_discriminant_const_one :
    ¬ IsLevelOneHeckeEigenform (CuspForm.discriminant : CuspForm 𝒮ℒ 12) (fun _ ↦ 1) := by
  intro h
  have h2 : (ModularForm.ramanujanTau 2 : ℂ) = 1 :=
    isLevelOneHeckeEigenform_discriminant.eigenvalue_unique h 2
  rw [ModularForm.ramanujanTau_two] at h2
  norm_num at h2

end

end PaperLib.NumberTheory.LevelOnePeriodTauInterop
