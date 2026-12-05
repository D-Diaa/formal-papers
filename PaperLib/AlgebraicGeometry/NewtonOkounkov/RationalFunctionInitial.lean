module

public import PaperLib.Algebra.Tropical.MinorCircuit.Counterexample
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.RingTheory.Adjoin.Basic

/-!
# Rational-Function $t$-Adic Initial Forms, Initial Algebras, and Khovanskii Bases

This module develops the $t$-adic valuation, initial forms, initial algebras, moneric generating
families, and rational-function Khovanskii bases for multivariate polynomials over `RatFunc 𝕂`
(for an arbitrary field `𝕂`), following Sturmfels–Xu and Kaveh–Manon:

1. **Integer $t$-adic valuation and evaluation at $t = 0$ on `RatFunc 𝕂`**:
   `RatFunc.ordZero`, `RatFunc.ordZeroInt` (with bridge to `RatFunc.adicXAddValuation 𝕂` and
   uniqueness characterization), `RatFunc.evalZero` (ring hom on `{p | 0 ≤ ordZero 𝕂 p}`), and
   `RatFunc.leadingCoeffAtZero`.
2. **$t$-adic minimum order and initial form on `MvPolynomial σ (RatFunc 𝕂)`**:
   `MvPolynomial.minOrdZero`, `MvPolynomial.minOrdZeroInt`, `MvPolynomial.ratFuncInitialForm`,
   Gauss's lemma, multiplicativity, renaming equivariance, and unique-minimum monomial
   characterization (`MvPolynomial.IsNonzeroMonomial`).
3. **Initial algebras, moneric families, and rational-function Khovanskii bases**:
   `MvPolynomial.ratFuncInitialAlgebra`, `MvPolynomial.IsMonericOfWeight`,
   `MvPolynomial.IsMoneric`, `MvPolynomial.IsRatFuncKhovanskiiBasis`, and renaming equivariance.

## Main declarations

* `RatFunc`: `ordZero`, `adicXAddValuation_eq_map_ordZero`, `adicXAddValuation_apply_eq_ordZero`,
  `ordZero_C_of_ne_zero`, `ordZero_zpow`, `ordZero_add_ge_min`, `ordZero_add_of_lt`,
  `ordZero_add_of_ne`, `ordZero_sub_of_ne`, `ordZeroInt`, `ordZero_eq_coe_ordZeroInt`,
  `ordZeroInt_mul`, `existsUnique_ordZero_zpow_neg_mul_eq_zero`,
  `ordZeroInt_unique_iff_denom_and_eval_ne_zero`, `evalZero`,
  `denom_eval_zero_ne_zero_of_zero_le_ordZero`, `evalZero_eq_zero_of_pos_ordZero`,
  `evalZero_ne_zero_of_ordZero_eq_zero`, `evalZero_add`, `evalZero_mul`, `evalZero_neg`,
  `evalZero_sub`, `evalZero_sum`, `leadingCoeffAtZero`, `leadingCoeffAtZero_ne_zero`,
  `leadingCoeffAtZero_mul`.
* `MvPolynomial`: `IsNonzeroMonomial`, `isNonzeroMonomial_iff_support_card_eq_one`,
  `IsNonzeroMonomial.mul`, `IsNonzeroMonomial.rename`, `IsNonzeroMonomial.smul_C`, `minOrdZero`,
  `minOrdZeroInt`, `minOrdZero_eq_coe_minOrdZeroInt`, `minOrdZero_le_coeff`,
  `exists_mem_support_ordZero_eq_minOrdZero`, `minOrdZero_add_ge_min`, `minOrdZero_mul`,
  `ratFuncInitialForm`, `coeff_ratFuncInitialForm`, `coeff_ratFuncInitialForm_eq_zero_iff`,
  `support_ratFuncInitialForm`, `ratFuncInitialForm_mul`, `ratFuncInitialForm_prod`,
  `ratFuncInitialForm_smul_C`, `minOrdZero_rename`, `ratFuncInitialForm_rename`,
  `isNonzeroMonomial_ratFuncInitialForm_iff`, `ratFuncInitialForm_eq_monomial_of_unique_min`,
  `ratFuncInitialAlgebra`, `ratFuncInitialAlgebra_map_rename`, `IsMonericOfWeight`, `IsMoneric`,
  `isMoneric_iff_exists_weight`, `IsMoneric.rename`, `IsMoneric.of_unique_min`,
  `IsMonericOfWeight.unique_weight`, `IsRatFuncKhovanskiiBasis`,
  `IsRatFuncKhovanskiiBasis.rename`.
-/

public section

namespace RatFunc
section OrdZero

/-- The integer $t$-adic additive valuation `ordZero 𝕂 : AddValuation (RatFunc 𝕂) (WithTop ℤ)`
on `RatFunc 𝕂`, sending `0 ↦ ⊤`, `RatFunc.X ↦ 1`, and nonzero constants `RatFunc.C c ↦ 0`. -/
@[expose]
noncomputable def ordZero (𝕂 : Type*) [Field 𝕂] : AddValuation (RatFunc 𝕂) (WithTop ℤ) :=
  ((Polynomial.idealX 𝕂).valuation (RatFunc 𝕂)).addVal

lemma ordZero_def (𝕂 : Type*) [Field 𝕂] :
    ordZero 𝕂 = ((Polynomial.idealX 𝕂).valuation (RatFunc 𝕂)).addVal := rfl

/-- `RatFunc.adicXAddValuation 𝕂` is the pushforward of `RatFunc.ordZero 𝕂` along
`RatFunc.intToRealWithTopOrderHom`. -/
theorem adicXAddValuation_eq_map_ordZero (𝕂 : Type*) [Field 𝕂] :
    adicXAddValuation 𝕂 =
      (ordZero 𝕂).map intToRealWithTopOrderHom intToRealWithTopOrderHom_top := by
  rw [adicXAddValuation_def, ordZero_def]

variable {𝕂 : Type*} [Field 𝕂]

/-- Pointwise bridge relating `RatFunc.adicXAddValuation 𝕂 p` and `RatFunc.ordZero 𝕂 p`. -/
theorem adicXAddValuation_apply_eq_ordZero (p : RatFunc 𝕂) :
    adicXAddValuation 𝕂 p = intToRealWithTopOrderHom (ordZero 𝕂 p) := by
  rw [adicXAddValuation_eq_map_ordZero, AddValuation.map_apply]

private lemma intToRealWithTopOrderHom_eq_zero_iff {x : WithTop ℤ} :
    intToRealWithTopOrderHom x = 0 ↔ x = 0 := by
  cases x with
  | top => simp
  | coe n =>
    rw [intToRealWithTopOrderHom_coe, ← WithTop.coe_zero, ← WithTop.coe_zero,
      WithTop.coe_eq_coe, WithTop.coe_eq_coe, Int.cast_eq_zero]

@[grind =] theorem ordZero_zero : ordZero 𝕂 0 = ⊤ := (ordZero 𝕂).map_zero

@[grind =] theorem ordZero_one : ordZero 𝕂 1 = 0 := (ordZero 𝕂).map_one

@[simp, grind =] theorem ordZero_X : ordZero 𝕂 RatFunc.X = 1 := by
  rw [ordZero_def, ← WithTop.coe_one, Valuation.addVal_eq_coe, Polynomial.valuation_X_eq_neg_one]

/-- A polynomial `q : Polynomial 𝕂` has $t$-adic order `0` in `RatFunc 𝕂` iff `q.eval 0 ≠ 0`. -/
theorem ordZero_algebraMap_eq_zero_iff (q : Polynomial 𝕂) :
    ordZero 𝕂 (algebraMap (Polynomial 𝕂) (RatFunc 𝕂) q) = 0 ↔ q.eval 0 ≠ 0 := by
  rw [← intToRealWithTopOrderHom_eq_zero_iff, ← adicXAddValuation_apply_eq_ordZero,
    adicXAddValuation_algebraMap_eq_zero_iff]

/-- Every polynomial `q : Polynomial 𝕂` has nonnegative $t$-adic order in `RatFunc 𝕂`. -/
theorem zero_le_ordZero_algebraMap (q : Polynomial 𝕂) :
    0 ≤ ordZero 𝕂 (algebraMap (Polynomial 𝕂) (RatFunc 𝕂) q) := by
  rw [ordZero_def, Valuation.addVal_apply,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, ← WithZero.negLog_one,
    WithZero.negLog_le_negLog]
  exact (Polynomial.idealX 𝕂).intValuation_le_one q

/-- A polynomial `q : Polynomial 𝕂` has strictly positive $t$-adic order iff `q.eval 0 = 0`. -/
theorem pos_ordZero_algebraMap_iff (q : Polynomial 𝕂) :
    0 < ordZero 𝕂 (algebraMap (Polynomial 𝕂) (RatFunc 𝕂) q) ↔ q.eval 0 = 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (zero_le_ordZero_algebraMap q), ne_comm,
    ne_eq, ordZero_algebraMap_eq_zero_iff, not_not]

@[simp] theorem ordZero_C_of_ne_zero {c : 𝕂} (hc : c ≠ 0) : ordZero 𝕂 (RatFunc.C c) = 0 := by
  rw [← RatFunc.algebraMap_C, ordZero_algebraMap_eq_zero_iff, Polynomial.eval_C]; exact hc

@[grind =] theorem ordZero_mul (p q : RatFunc 𝕂) :
    ordZero 𝕂 (p * q) = ordZero 𝕂 p + ordZero 𝕂 q := (ordZero 𝕂).map_mul p q

@[grind =] theorem ordZero_pow (p : RatFunc 𝕂) (n : ℕ) :
    ordZero 𝕂 (p ^ n) = n • ordZero 𝕂 p := (ordZero 𝕂).map_pow p n

@[grind =] theorem ordZero_inv (p : RatFunc 𝕂) :
    ordZero 𝕂 p⁻¹ = -(ordZero 𝕂 p) := (ordZero 𝕂).map_inv

@[grind =] theorem ordZero_div (p q : RatFunc 𝕂) :
    ordZero 𝕂 (p / q) = ordZero 𝕂 p - ordZero 𝕂 q := (ordZero 𝕂).map_div

@[grind =] theorem ordZero_neg (p : RatFunc 𝕂) :
    ordZero 𝕂 (-p) = ordZero 𝕂 p := (ordZero 𝕂).map_neg p

@[grind =] theorem ordZero_eq_top_iff {p : RatFunc 𝕂} :
    ordZero 𝕂 p = ⊤ ↔ p = 0 := (ordZero 𝕂).top_iff

/-- Ultrametric inequality for `RatFunc.ordZero`. -/
theorem ordZero_add_ge_min (p q : RatFunc 𝕂) :
    min (ordZero 𝕂 p) (ordZero 𝕂 q) ≤ ordZero 𝕂 (p + q) := (ordZero 𝕂).map_add p q

/-- Strict ultrametric equality when `ordZero 𝕂 p < ordZero 𝕂 q`. -/
theorem ordZero_add_of_lt {p q : RatFunc 𝕂} (h : ordZero 𝕂 p < ordZero 𝕂 q) :
    ordZero 𝕂 (p + q) = ordZero 𝕂 p := (ordZero 𝕂).map_add_eq_of_lt_left h

/-- Distinct-order ultrametric equality for addition. -/
theorem ordZero_add_of_ne {p q : RatFunc 𝕂} (h : ordZero 𝕂 p ≠ ordZero 𝕂 q) :
    ordZero 𝕂 (p + q) = min (ordZero 𝕂 p) (ordZero 𝕂 q) := (ordZero 𝕂).map_add_of_distinct_val h

/-- Distinct-order ultrametric equality for subtraction. -/
theorem ordZero_sub_of_ne {p q : RatFunc 𝕂} (h : ordZero 𝕂 p ≠ ordZero 𝕂 q) :
    ordZero 𝕂 (p - q) = min (ordZero 𝕂 p) (ordZero 𝕂 q) := by
  rw [sub_eq_add_neg, ordZero_add_of_ne (by rwa [ordZero_neg]), ordZero_neg]

/-- Integer extraction of the $t$-adic order, defaulting to `0` at `p = 0`. -/
@[expose]
noncomputable def ordZeroInt (p : RatFunc 𝕂) : ℤ := (ordZero 𝕂 p).untopD 0

lemma ordZeroInt_def (p : RatFunc 𝕂) : ordZeroInt p = (ordZero 𝕂 p).untopD 0 := rfl

/-- For `p ≠ 0`, `ordZero 𝕂 p` equals the coercion of `ordZeroInt p` to `WithTop ℤ`. -/
theorem ordZero_eq_coe_ordZeroInt {p : RatFunc 𝕂} (hp : p ≠ 0) :
    ordZero 𝕂 p = (ordZeroInt p : WithTop ℤ) := by
  cases hv : ordZero 𝕂 p with
  | top => exact absurd (ordZero_eq_top_iff.mp hv) hp
  | coe n => simp [ordZeroInt_def, hv]

/-- `RatFunc.ordZero` of an integer power of a nonzero rational function `p`. -/
theorem ordZero_zpow {p : RatFunc 𝕂} (hp : p ≠ 0) (n : ℤ) :
    ordZero 𝕂 (p ^ n) = ((n * ordZeroInt p : ℤ) : WithTop ℤ) := by
  cases n with
  | ofNat k =>
    change ordZero 𝕂 (p ^ (k : ℤ)) = (((k : ℤ) * ordZeroInt p : ℤ) : WithTop ℤ)
    rw [zpow_natCast, ordZero_pow, ordZero_eq_coe_ordZeroInt hp, ← WithTop.coe_nsmul]; simp
  | negSucc k =>
    rw [zpow_negSucc, ordZero_inv, ordZero_pow, ordZero_eq_coe_ordZeroInt hp, ← WithTop.coe_nsmul]
    change (((-((k + 1) • ordZeroInt p) : ℤ) : WithTop ℤ)) = _
    congr 1; simp only [Int.negSucc_eq, nsmul_eq_mul]; push_cast; ring

@[simp, grind =] theorem ordZero_zpow_X (n : ℤ) :
    ordZero 𝕂 ((RatFunc.X : RatFunc 𝕂) ^ n) = (n : WithTop ℤ) := by
  have h1 : ordZeroInt (RatFunc.X : RatFunc 𝕂) = 1 := by simp [ordZeroInt_def]
  rw [ordZero_zpow RatFunc.X_ne_zero n, h1, mul_one]

@[simp, grind =] theorem ordZeroInt_zero :
    ordZeroInt (0 : RatFunc 𝕂) = 0 := by simp [ordZeroInt_def]

@[simp, grind =] theorem ordZeroInt_one :
    ordZeroInt (1 : RatFunc 𝕂) = 0 := by simp [ordZeroInt_def]

@[simp, grind =] theorem ordZeroInt_X :
    ordZeroInt (RatFunc.X : RatFunc 𝕂) = 1 := by simp [ordZeroInt_def]

@[simp, grind =] theorem ordZeroInt_zpow_X (n : ℤ) :
    ordZeroInt ((RatFunc.X : RatFunc 𝕂) ^ n) = n := by simp [ordZeroInt_def]

@[simp] theorem ordZeroInt_C_of_ne_zero {c : 𝕂} (hc : c ≠ 0) :
    ordZeroInt (RatFunc.C c) = 0 := by simp [ordZeroInt_def, ordZero_C_of_ne_zero hc]

/-- `ordZeroInt` is additive on products of nonzero rational functions. -/
theorem ordZeroInt_mul {p q : RatFunc 𝕂} (hp : p ≠ 0) (hq : q ≠ 0) :
    ordZeroInt (p * q) = ordZeroInt p + ordZeroInt q := WithTop.coe_injective (by
  rw [WithTop.coe_add, ← ordZero_eq_coe_ordZeroInt hp, ← ordZero_eq_coe_ordZeroInt hq,
    ← ordZero_eq_coe_ordZeroInt (mul_ne_zero hp hq), ordZero_mul])

/-- Shifting a nonzero rational function `p` by `RatFunc.X ^ (-ω)` produces $t$-adic order `0`
if and only if `ω = ordZeroInt p`. -/
theorem ordZero_zpow_neg_mul_eq_zero_iff {p : RatFunc 𝕂} (hp : p ≠ 0) (ω : ℤ) :
    ordZero 𝕂 (RatFunc.X ^ (-ω) * p) = 0 ↔ ω = ordZeroInt p := by
  rw [ordZero_mul, ordZero_zpow_X, ordZero_eq_coe_ordZeroInt hp, ← WithTop.coe_add,
    ← WithTop.coe_zero, WithTop.coe_eq_coe]; omega

/-- Shifting a nonzero `p` by `RatFunc.X ^ (-ordZeroInt p)` gives $t$-adic order `0`. -/
theorem ordZero_zpow_neg_ordZeroInt_mul {p : RatFunc 𝕂} (hp : p ≠ 0) :
    ordZero 𝕂 (RatFunc.X ^ (-ordZeroInt p) * p) = 0 :=
  (ordZero_zpow_neg_mul_eq_zero_iff hp (ordZeroInt p)).mpr rfl

/-- Uniqueness of the integer $t$-adic order: for `p ≠ 0`, `ordZeroInt p` is the unique integer
`ω` such that `ordZero 𝕂 (RatFunc.X ^ (-ω) * p) = 0`. -/
theorem existsUnique_ordZero_zpow_neg_mul_eq_zero {p : RatFunc 𝕂} (hp : p ≠ 0) :
    ∃! ω : ℤ, ordZero 𝕂 (RatFunc.X ^ (-ω) * p) = 0 :=
  ⟨ordZeroInt p, ordZero_zpow_neg_ordZeroInt_mul hp,
    fun ω hω ↦ (ordZero_zpow_neg_mul_eq_zero_iff hp ω).mp hω⟩

/-- Evaluation of a rational function `p : RatFunc 𝕂` at `t = 0`. -/
@[expose]
noncomputable def evalZero (p : RatFunc 𝕂) : 𝕂 := RatFunc.eval (RingHom.id 𝕂) 0 p

lemma evalZero_def (p : RatFunc 𝕂) : evalZero p = RatFunc.eval (RingHom.id 𝕂) 0 p := rfl

private lemma algebraMap_num_eq_mul_denom (p : RatFunc 𝕂) :
    algebraMap (Polynomial 𝕂) (RatFunc 𝕂) p.num =
      p * algebraMap (Polynomial 𝕂) (RatFunc 𝕂) p.denom :=
  (div_eq_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero p))).mp (RatFunc.num_div_denom p)

/-- If `0 ≤ ordZero 𝕂 p`, then the reduced denominator of `p` does not vanish at `0`. -/
theorem denom_eval_zero_ne_zero_of_zero_le_ordZero {p : RatFunc 𝕂} (h : 0 ≤ ordZero 𝕂 p) :
    p.denom.eval 0 ≠ 0 := by
  intro hd0
  have hnum_ne : p.num.eval 0 ≠ 0 := fun hn0 ↦ Polynomial.not_isUnit_X
    ((RatFunc.isCoprime_num_denom p).isUnit_of_dvd'
      (Polynomial.X_dvd_iff.mpr (Polynomial.coeff_zero_eq_eval_zero p.num ▸ hn0))
      (Polynomial.X_dvd_iff.mpr (Polynomial.coeff_zero_eq_eval_zero p.denom ▸ hd0)))
  have hsum_pos : 0 < ordZero 𝕂 (algebraMap (Polynomial 𝕂) (RatFunc 𝕂) p.num) := by
    rw [algebraMap_num_eq_mul_denom, ordZero_mul]
    calc (0 : WithTop ℤ) = 0 + 0 := (zero_add 0).symm
      _ < 0 + ordZero 𝕂 (algebraMap (Polynomial 𝕂) (RatFunc 𝕂) p.denom) := by
        simpa using (pos_ordZero_algebraMap_iff p.denom).mpr hd0
      _ ≤ ordZero 𝕂 p + ordZero 𝕂 (algebraMap (Polynomial 𝕂) (RatFunc 𝕂) p.denom) :=
        add_le_add_left h _
  exact hsum_pos.ne' ((ordZero_algebraMap_eq_zero_iff p.num).mpr hnum_ne)

/-- If `0 < ordZero 𝕂 p`, then `evalZero p = 0`. -/
theorem evalZero_eq_zero_of_pos_ordZero {p : RatFunc 𝕂} (h : 0 < ordZero 𝕂 p) :
    evalZero p = 0 := by
  have hd0 : p.denom.eval 0 ≠ 0 := denom_eval_zero_ne_zero_of_zero_le_ordZero h.le
  have hnum_pos : 0 < ordZero 𝕂 (algebraMap (Polynomial 𝕂) (RatFunc 𝕂) p.num) := by
    rw [algebraMap_num_eq_mul_denom, ordZero_mul, (ordZero_algebraMap_eq_zero_iff p.denom).mpr hd0,
      add_zero]; exact h
  rw [evalZero_def, RatFunc.eval, Polynomial.eval₂_id, Polynomial.eval₂_id,
    (pos_ordZero_algebraMap_iff p.num).mp hnum_pos, zero_div]

/-- If `ordZero 𝕂 p = 0`, then `evalZero p ≠ 0`. -/
theorem evalZero_ne_zero_of_ordZero_eq_zero {p : RatFunc 𝕂} (h : ordZero 𝕂 p = 0) :
    evalZero p ≠ 0 := by
  have hd0 : p.denom.eval 0 ≠ 0 := denom_eval_zero_ne_zero_of_zero_le_ordZero h.ge
  have hnum0 : p.num.eval 0 ≠ 0 := (ordZero_algebraMap_eq_zero_iff p.num).mp (by
    rw [algebraMap_num_eq_mul_denom, ordZero_mul, h,
      (ordZero_algebraMap_eq_zero_iff p.denom).mpr hd0, add_zero])
  rw [evalZero_def, RatFunc.eval, Polynomial.eval₂_id, Polynomial.eval₂_id]
  exact div_ne_zero hnum0 hd0

/-- `ordZero 𝕂 p = 0` iff the reduced denominator and value at `0` of `p` are both nonzero. -/
theorem ordZero_eq_zero_iff_denom_eval_ne_zero_and_evalZero_ne_zero {p : RatFunc 𝕂} :
    ordZero 𝕂 p = 0 ↔ p.denom.eval 0 ≠ 0 ∧ evalZero p ≠ 0 := by
  refine ⟨fun h ↦ ⟨denom_eval_zero_ne_zero_of_zero_le_ordZero h.ge,
    evalZero_ne_zero_of_ordZero_eq_zero h⟩, fun ⟨hd0, hev⟩ ↦ ?_⟩
  have hnum0 : p.num.eval 0 ≠ 0 := fun hn0 ↦ hev (by
    rw [evalZero_def, RatFunc.eval, Polynomial.eval₂_id, Polynomial.eval₂_id, hn0, zero_div])
  rw [← RatFunc.num_div_denom p, ordZero_div, (ordZero_algebraMap_eq_zero_iff p.num).mpr hnum0,
    (ordZero_algebraMap_eq_zero_iff p.denom).mpr hd0]; rfl

/-- Uniqueness characterization of `ordZeroInt p` via nonvanishing of the reduced denominator
and evaluation at `0` of `RatFunc.X ^ (-ω) * p`. -/
theorem ordZeroInt_unique_iff_denom_and_eval_ne_zero {p : RatFunc 𝕂} (hp : p ≠ 0) (ω : ℤ) :
    ω = ordZeroInt p ↔
      (RatFunc.X ^ (-ω) * p).denom.eval 0 ≠ 0 ∧
        RatFunc.eval (RingHom.id 𝕂) 0 (RatFunc.X ^ (-ω) * p) ≠ 0 := by
  rw [← ordZero_zpow_neg_mul_eq_zero_iff hp ω,
    ordZero_eq_zero_iff_denom_eval_ne_zero_and_evalZero_ne_zero, evalZero_def]

@[simp, grind =] theorem evalZero_C (c : 𝕂) : evalZero (RatFunc.C c) = c := by simp [evalZero_def]

@[simp, grind =] theorem evalZero_zero : evalZero (0 : RatFunc 𝕂) = 0 := by simp [evalZero_def]

@[simp, grind =] theorem evalZero_one : evalZero (1 : RatFunc 𝕂) = 1 := by simp [evalZero_def]

@[simp, grind =] theorem evalZero_X : evalZero (RatFunc.X : RatFunc 𝕂) = 0 := by simp [evalZero_def]

private lemma eval₂_id_denom_ne_zero {p : RatFunc 𝕂} (hp : 0 ≤ ordZero 𝕂 p) :
    Polynomial.eval₂ (RingHom.id 𝕂) 0 p.denom ≠ 0 := by
  rw [Polynomial.eval₂_id]; exact denom_eval_zero_ne_zero_of_zero_le_ordZero hp

/-- `evalZero` is additive on `{p | 0 ≤ ordZero 𝕂 p}`. -/
theorem evalZero_add {p q : RatFunc 𝕂} (hp : 0 ≤ ordZero 𝕂 p) (hq : 0 ≤ ordZero 𝕂 q) :
    evalZero (p + q) = evalZero p + evalZero q :=
  RatFunc.eval_add (RingHom.id 𝕂) 0 (eval₂_id_denom_ne_zero hp) (eval₂_id_denom_ne_zero hq)

/-- `evalZero` is multiplicative on `{p | 0 ≤ ordZero 𝕂 p}`. -/
theorem evalZero_mul {p q : RatFunc 𝕂} (hp : 0 ≤ ordZero 𝕂 p) (hq : 0 ≤ ordZero 𝕂 q) :
    evalZero (p * q) = evalZero p * evalZero q :=
  RatFunc.eval_mul (RingHom.id 𝕂) 0 (eval₂_id_denom_ne_zero hp) (eval₂_id_denom_ne_zero hq)

/-- `evalZero` preserves negation on `{p | 0 ≤ ordZero 𝕂 p}`. -/
theorem evalZero_neg {p : RatFunc 𝕂} (hp : 0 ≤ ordZero 𝕂 p) : evalZero (-p) = -evalZero p := by
  have h := evalZero_add hp (by rwa [ordZero_neg])
  rw [add_neg_cancel, evalZero_zero] at h; exact eq_neg_of_add_eq_zero_right h.symm

/-- `evalZero` preserves subtraction on `{p | 0 ≤ ordZero 𝕂 p}`. -/
theorem evalZero_sub {p q : RatFunc 𝕂} (hp : 0 ≤ ordZero 𝕂 p) (hq : 0 ≤ ordZero 𝕂 q) :
    evalZero (p - q) = evalZero p - evalZero q := by
  rw [sub_eq_add_neg, evalZero_add hp (by rwa [ordZero_neg]), evalZero_neg hq, sub_eq_add_neg]

/-- `evalZero` commutes with finite sums of elements with nonnegative $t$-adic order. -/
theorem evalZero_sum {ι : Type*} (s : Finset ι) (f : ι → RatFunc 𝕂)
    (hf : ∀ i ∈ s, 0 ≤ ordZero 𝕂 (f i)) :
    evalZero (∑ i ∈ s, f i) = ∑ i ∈ s, evalZero (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfs : ∀ i ∈ s, 0 ≤ ordZero 𝕂 (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      evalZero_add (hf a (Finset.mem_insert_self a s)) ((ordZero 𝕂).map_le_sum hfs), ih hfs]

/-- The leading coefficient of `p : RatFunc 𝕂` in its $t$-adic Laurent expansion at `t = 0`,
defined by `evalZero (X ^ (-ordZeroInt p) * p)` (which vanishes iff `p = 0`). -/
@[expose]
noncomputable def leadingCoeffAtZero (p : RatFunc 𝕂) : 𝕂 :=
  evalZero (RatFunc.X ^ (-ordZeroInt p) * p)

lemma leadingCoeffAtZero_def (p : RatFunc 𝕂) :
    leadingCoeffAtZero p = evalZero (RatFunc.X ^ (-ordZeroInt p) * p) := rfl

@[simp, grind =] theorem leadingCoeffAtZero_zero :
    leadingCoeffAtZero (0 : RatFunc 𝕂) = 0 := by simp [leadingCoeffAtZero_def]

/-- The leading coefficient at `t = 0` of any nonzero rational function is nonzero. -/
theorem leadingCoeffAtZero_ne_zero {p : RatFunc 𝕂} (hp : p ≠ 0) : leadingCoeffAtZero p ≠ 0 :=
  evalZero_ne_zero_of_ordZero_eq_zero (ordZero_zpow_neg_ordZeroInt_mul hp)

@[simp, grind =] theorem leadingCoeffAtZero_eq_zero_iff {p : RatFunc 𝕂} :
    leadingCoeffAtZero p = 0 ↔ p = 0 :=
  ⟨fun h ↦ by_contradiction fun hp ↦ leadingCoeffAtZero_ne_zero hp h,
    fun h ↦ h ▸ leadingCoeffAtZero_zero⟩

/-- `leadingCoeffAtZero` is multiplicative on `RatFunc 𝕂`. -/
@[simp, grind =] theorem leadingCoeffAtZero_mul (p q : RatFunc 𝕂) :
    leadingCoeffAtZero (p * q) = leadingCoeffAtZero p * leadingCoeffAtZero q := by
  by_cases hp : p = 0; · simp [hp]
  by_cases hq : q = 0; · simp [hq]
  rw [leadingCoeffAtZero_def, leadingCoeffAtZero_def, leadingCoeffAtZero_def, ordZeroInt_mul hp hq,
    neg_add, zpow_add₀ RatFunc.X_ne_zero,
    show (RatFunc.X : RatFunc 𝕂) ^ (-ordZeroInt p) * RatFunc.X ^ (-ordZeroInt q) * (p * q) =
      (RatFunc.X ^ (-ordZeroInt p) * p) * (RatFunc.X ^ (-ordZeroInt q) * q) by ring]
  exact evalZero_mul (ordZero_zpow_neg_ordZeroInt_mul hp).ge
    (ordZero_zpow_neg_ordZeroInt_mul hq).ge

@[simp, grind =] theorem leadingCoeffAtZero_C (c : 𝕂) : leadingCoeffAtZero (RatFunc.C c) = c := by
  by_cases hc : c = 0; · simp [hc]
  rw [leadingCoeffAtZero_def, ordZeroInt_C_of_ne_zero hc, neg_zero, zpow_zero, one_mul, evalZero_C]

@[simp, grind =] theorem leadingCoeffAtZero_one :
    leadingCoeffAtZero (1 : RatFunc 𝕂) = 1 := by simpa using leadingCoeffAtZero_C (1 : 𝕂)

@[simp, grind =] theorem leadingCoeffAtZero_zpow_X (n : ℤ) :
    leadingCoeffAtZero ((RatFunc.X : RatFunc 𝕂) ^ n) = 1 := by
  rw [leadingCoeffAtZero_def, ordZeroInt_zpow_X, ← zpow_add₀ RatFunc.X_ne_zero, neg_add_cancel,
    zpow_zero, evalZero_one]

@[simp, grind =] theorem leadingCoeffAtZero_X :
    leadingCoeffAtZero (RatFunc.X : RatFunc 𝕂) = 1 := by
  simpa using leadingCoeffAtZero_zpow_X (𝕂 := 𝕂) 1

end OrdZero
end RatFunc

namespace MvPolynomial

section MonomialPoly
variable {σ R : Type*} [CommSemiring R]

/-- A multivariate polynomial `g : MvPolynomial σ R` is a nonzero monomial if it equals
`monomial m c` for some exponent `m : σ →₀ ℕ` and nonzero coefficient `c : R`. -/
@[expose]
def IsNonzeroMonomial (g : MvPolynomial σ R) : Prop :=
  ∃ m : σ →₀ ℕ, ∃ c : R, c ≠ 0 ∧ g = monomial m c

lemma isNonzeroMonomial_def (g : MvPolynomial σ R) :
    IsNonzeroMonomial g ↔ ∃ m : σ →₀ ℕ, ∃ c : R, c ≠ 0 ∧ g = monomial m c := Iff.rfl

/-- A multivariate polynomial is a nonzero monomial iff its support has cardinality `1`. -/
theorem isNonzeroMonomial_iff_support_card_eq_one {g : MvPolynomial σ R} :
    IsNonzeroMonomial g ↔ g.support.card = 1 := by
  classical
  refine ⟨fun ⟨m, c, hc, h⟩ ↦ h ▸ by rw [support_monomial, ite_eq_right hc, Finset.card_singleton],
    fun hcard ↦ ?_⟩
  obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hcard
  refine ⟨m, g.coeff m, mem_support_iff.mp (by rw [hm]; exact Finset.mem_singleton_self m), ?_⟩
  ext n; rw [coeff_monomial]
  by_cases hnm : m = n
  · subst hnm; simp
  · rw [ite_eq_right hnm]
    exact notMem_support_iff.mp (by rw [hm]; exact Finset.notMem_singleton.mpr (Ne.symm hnm))

/-- Every monomial polynomial is nonzero. -/
theorem IsNonzeroMonomial.ne_zero {g : MvPolynomial σ R} (hg : IsNonzeroMonomial g) : g ≠ 0 := by
  classical
  rintro rfl; obtain ⟨m, c, hc, h⟩ := hg
  have hcm := congrArg (fun p : MvPolynomial σ R ↦ p.coeff m) h
  simp at hcm; exact hc hcm.symm

@[simp, grind =] theorem isNonzeroMonomial_monomial_iff (m : σ →₀ ℕ) (c : R) :
    IsNonzeroMonomial (monomial m c) ↔ c ≠ 0 :=
  ⟨fun h hc ↦ h.ne_zero (by simp [hc]), fun hc ↦ ⟨m, c, hc, rfl⟩⟩

@[simp, grind =] theorem isNonzeroMonomial_C_iff (c : R) :
    IsNonzeroMonomial (C c : MvPolynomial σ R) ↔ c ≠ 0 := by
  rw [C_apply, isNonzeroMonomial_monomial_iff]

@[simp] theorem isNonzeroMonomial_X [Nontrivial R] (i : σ) :
    IsNonzeroMonomial (X i : MvPolynomial σ R) := ⟨Finsupp.single i 1, 1, one_ne_zero, rfl⟩

/-- Renaming variables preserves `IsNonzeroMonomial`. -/
theorem IsNonzeroMonomial.rename {τ : Type*} (e : σ → τ) {g : MvPolynomial σ R}
    (hg : IsNonzeroMonomial g) : IsNonzeroMonomial (rename e g) := by
  obtain ⟨m, c, hc, rfl⟩ := hg; exact ⟨Finsupp.mapDomain e m, c, hc, rename_monomial e m c⟩

/-- Products of monomial polynomials over a ring without zero divisors are monomial polynomials. -/
theorem IsNonzeroMonomial.mul [NoZeroDivisors R] {g₁ g₂ : MvPolynomial σ R}
    (h₁ : IsNonzeroMonomial g₁) (h₂ : IsNonzeroMonomial g₂) : IsNonzeroMonomial (g₁ * g₂) := by
  obtain ⟨m₁, c₁, hc₁, rfl⟩ := h₁; obtain ⟨m₂, c₂, hc₂, rfl⟩ := h₂
  exact ⟨m₁ + m₂, c₁ * c₂, mul_ne_zero hc₁ hc₂, monomial_mul_monomial⟩

/-- Scaling a monomial polynomial by a nonzero constant preserves `IsNonzeroMonomial`. -/
theorem IsNonzeroMonomial.smul_C [NoZeroDivisors R] {c : R} (hc : c ≠ 0) {g : MvPolynomial σ R}
    (hg : IsNonzeroMonomial g) : IsNonzeroMonomial (C c * g) :=
  ((isNonzeroMonomial_C_iff c).mpr hc).mul hg

end MonomialPoly

section RatFuncInitial
variable {σ 𝕂 : Type*} [Field 𝕂]

/-- The minimum $t$-adic order among all coefficients of `f : MvPolynomial σ (RatFunc 𝕂)`,
equal to `⊤` when `f = 0`. -/
@[expose]
noncomputable def minOrdZero (f : MvPolynomial σ (RatFunc 𝕂)) : WithTop ℤ :=
  f.support.inf (fun m ↦ RatFunc.ordZero 𝕂 (f.coeff m))

lemma minOrdZero_def (f : MvPolynomial σ (RatFunc 𝕂)) :
    minOrdZero f = f.support.inf (fun m ↦ RatFunc.ordZero 𝕂 (f.coeff m)) := rfl

/-- Integer extraction of `minOrdZero f`, defaulting to `0` at `f = 0`. -/
@[expose]
noncomputable def minOrdZeroInt (f : MvPolynomial σ (RatFunc 𝕂)) : ℤ := (minOrdZero f).untopD 0

lemma minOrdZeroInt_def (f : MvPolynomial σ (RatFunc 𝕂)) :
    minOrdZeroInt f = (minOrdZero f).untopD 0 := rfl

@[simp, grind =] theorem minOrdZero_zero : minOrdZero (0 : MvPolynomial σ (RatFunc 𝕂)) = ⊤ := by
  simp [minOrdZero_def]

/-- `minOrdZero f` bounds the $t$-adic order of every coefficient of `f` from below. -/
theorem minOrdZero_le_coeff (f : MvPolynomial σ (RatFunc 𝕂)) (m : σ →₀ ℕ) :
    minOrdZero f ≤ RatFunc.ordZero 𝕂 (f.coeff m) := by
  by_cases hm : m ∈ f.support
  · exact Finset.inf_le hm
  · rw [notMem_support_iff.mp hm, RatFunc.ordZero_zero]; exact le_top

/-- Every nonzero `f : MvPolynomial σ (RatFunc 𝕂)` attains `minOrdZero f` on `f.support`. -/
theorem exists_mem_support_ordZero_eq_minOrdZero {f : MvPolynomial σ (RatFunc 𝕂)} (hf : f ≠ 0) :
    ∃ m ∈ f.support, RatFunc.ordZero 𝕂 (f.coeff m) = minOrdZero f := by
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image f.support
    (fun n ↦ RatFunc.ordZero 𝕂 (f.coeff n)) (support_nonempty.mpr hf)
  exact ⟨m, hm, le_antisymm (Finset.le_inf hmin) (minOrdZero_le_coeff f m)⟩

@[simp, grind =] theorem minOrdZero_eq_top_iff {f : MvPolynomial σ (RatFunc 𝕂)} :
    minOrdZero f = ⊤ ↔ f = 0 := by
  refine ⟨fun h ↦ by_contradiction fun hf ↦ ?_, fun h ↦ h ▸ minOrdZero_zero⟩
  obtain ⟨m, hm, hmeq⟩ := exists_mem_support_ordZero_eq_minOrdZero hf
  rw [h, RatFunc.ordZero_eq_top_iff] at hmeq; exact mem_support_iff.mp hm hmeq

/-- For `f ≠ 0`, `minOrdZero f` equals `(minOrdZeroInt f : WithTop ℤ)`. -/
theorem minOrdZero_eq_coe_minOrdZeroInt {f : MvPolynomial σ (RatFunc 𝕂)} (hf : f ≠ 0) :
    minOrdZero f = (minOrdZeroInt f : WithTop ℤ) := by
  cases hv : minOrdZero f with
  | top => exact absurd (minOrdZero_eq_top_iff.mp hv) hf
  | coe n => simp [minOrdZeroInt_def, hv]

@[simp, grind =] theorem minOrdZero_monomial (m : σ →₀ ℕ) (a : RatFunc 𝕂) :
    minOrdZero (monomial m a) = RatFunc.ordZero 𝕂 a := by
  classical
  by_cases ha : a = 0; · simp [ha]
  rw [minOrdZero_def, support_monomial, ite_eq_right ha]; simp

@[simp, grind =] theorem minOrdZero_C (a : RatFunc 𝕂) :
    minOrdZero (C a : MvPolynomial σ (RatFunc 𝕂)) = RatFunc.ordZero 𝕂 a := by
  rw [C_apply, minOrdZero_monomial]

@[simp, grind =] theorem minOrdZero_one : minOrdZero (1 : MvPolynomial σ (RatFunc 𝕂)) = 0 := by
  rw [← C_1, minOrdZero_C, RatFunc.ordZero_one]

@[simp, grind =] theorem minOrdZero_X (i : σ) :
    minOrdZero (X i : MvPolynomial σ (RatFunc 𝕂)) = 0 := by
  rw [X, minOrdZero_monomial, RatFunc.ordZero_one]

/-- Ultrametric inequality for `MvPolynomial.minOrdZero`. -/
theorem minOrdZero_add_ge_min (f g : MvPolynomial σ (RatFunc 𝕂)) :
    min (minOrdZero f) (minOrdZero g) ≤ minOrdZero (f + g) := by
  rw [minOrdZero_def]
  refine Finset.le_inf fun m _ ↦ ?_
  rw [show (f + g).coeff m = f.coeff m + g.coeff m by simp]
  exact le_trans (min_le_min (minOrdZero_le_coeff f m) (minOrdZero_le_coeff g m))
    (RatFunc.ordZero_add_ge_min _ _)

/-- The $t$-adic initial form of `f : MvPolynomial σ (RatFunc 𝕂)` in `MvPolynomial σ 𝕂`, obtained
by rescaling `f` by `t ^ (-minOrdZeroInt f)` and evaluating every coefficient at `t = 0`. -/
@[expose]
noncomputable def ratFuncInitialForm (f : MvPolynomial σ (RatFunc 𝕂)) : MvPolynomial σ 𝕂 :=
  ∑ m ∈ f.support, monomial m (RatFunc.evalZero (RatFunc.X ^ (-minOrdZeroInt f) * f.coeff m))

lemma ratFuncInitialForm_def (f : MvPolynomial σ (RatFunc 𝕂)) :
    ratFuncInitialForm f =
      ∑ m ∈ f.support,
        monomial m (RatFunc.evalZero (RatFunc.X ^ (-minOrdZeroInt f) * f.coeff m)) := rfl

@[simp, grind =] theorem ratFuncInitialForm_zero :
    ratFuncInitialForm (0 : MvPolynomial σ (RatFunc 𝕂)) = 0 := by simp [ratFuncInitialForm_def]

/-- Coefficient formula for `ratFuncInitialForm f` (valid for all `f`, including `f = 0`). -/
theorem coeff_ratFuncInitialForm (f : MvPolynomial σ (RatFunc 𝕂)) (m : σ →₀ ℕ) :
    (ratFuncInitialForm f).coeff m =
      RatFunc.evalZero (RatFunc.X ^ (-minOrdZeroInt f) * f.coeff m) := by
  classical
  rw [ratFuncInitialForm_def, coeff_sum]; simp only [coeff_monomial]
  by_cases hm : m ∈ f.support
  · rw [Finset.sum_eq_single m (fun b _ hbm ↦ by simp [hbm]) (fun h ↦ absurd hm h)]; simp
  · rw [Finset.sum_eq_zero fun b hb ↦ by simp [show b ≠ m from fun h ↦ hm (h ▸ hb)]]
    simp [notMem_support_iff.mp hm]

private lemma zero_le_ordZero_shifted_coeff {f : MvPolynomial σ (RatFunc 𝕂)} (hf : f ≠ 0)
    (m : σ →₀ ℕ) : 0 ≤ RatFunc.ordZero 𝕂 (RatFunc.X ^ (-minOrdZeroInt f) * f.coeff m) := by
  rw [RatFunc.ordZero_mul, RatFunc.ordZero_zpow_X]
  have hle : (minOrdZeroInt f : WithTop ℤ) ≤ RatFunc.ordZero 𝕂 (f.coeff m) := by
    rw [← minOrdZero_eq_coe_minOrdZeroInt hf]; exact minOrdZero_le_coeff f m
  calc (0 : WithTop ℤ) = ((-minOrdZeroInt f : ℤ) : WithTop ℤ) + (minOrdZeroInt f : WithTop ℤ) := by
        rw [← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero]
    _ ≤ ((-minOrdZeroInt f : ℤ) : WithTop ℤ) + RatFunc.ordZero 𝕂 (f.coeff m) :=
        add_le_add_right hle _

/-- A coefficient of `ratFuncInitialForm f` vanishes if and only if `f = 0` or the corresponding
coefficient of `f` has $t$-adic order strictly greater than `minOrdZero f`. -/
theorem coeff_ratFuncInitialForm_eq_zero_iff (f : MvPolynomial σ (RatFunc 𝕂)) (m : σ →₀ ℕ) :
    (ratFuncInitialForm f).coeff m = 0 ↔
      f = 0 ∨ minOrdZero f < RatFunc.ordZero 𝕂 (f.coeff m) := by
  by_cases hf : f = 0; · subst hf; simp
  rw [coeff_ratFuncInitialForm f m, or_iff_right hf]
  refine ⟨fun hev ↦ by_contradiction fun hnotlt ↦ ?_, fun hlt ↦ ?_⟩
  · have heq : RatFunc.ordZero 𝕂 (f.coeff m) = minOrdZero f :=
      le_antisymm (not_lt.mp hnotlt) (minOrdZero_le_coeff f m)
    exact RatFunc.evalZero_ne_zero_of_ordZero_eq_zero (by
      rw [RatFunc.ordZero_mul, RatFunc.ordZero_zpow_X, heq, minOrdZero_eq_coe_minOrdZeroInt hf,
        ← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero]) hev
  · apply RatFunc.evalZero_eq_zero_of_pos_ordZero
    rw [RatFunc.ordZero_mul, RatFunc.ordZero_zpow_X]
    rw [minOrdZero_eq_coe_minOrdZeroInt hf] at hlt
    cases hv : RatFunc.ordZero 𝕂 (f.coeff m) with
    | top => simp
    | coe k =>
      rw [hv, WithTop.coe_lt_coe] at hlt
      rw [← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_lt_coe]; omega

/-- Membership criterion for the support of `ratFuncInitialForm f`. -/
theorem mem_support_ratFuncInitialForm_iff (f : MvPolynomial σ (RatFunc 𝕂)) (m : σ →₀ ℕ) :
    m ∈ (ratFuncInitialForm f).support ↔
      m ∈ f.support ∧ RatFunc.ordZero 𝕂 (f.coeff m) = minOrdZero f := by
  rw [mem_support_iff, ne_eq, coeff_ratFuncInitialForm_eq_zero_iff, not_or, not_lt]
  refine ⟨fun ⟨hf, hle⟩ ↦ ?_, fun ⟨hm, heq⟩ ↦ ⟨fun hf ↦ by simp [hf] at hm, heq.le⟩⟩
  have heq : RatFunc.ordZero 𝕂 (f.coeff m) = minOrdZero f :=
    le_antisymm hle (minOrdZero_le_coeff f m)
  refine ⟨mem_support_iff.mpr fun h0 ↦ hf ?_, heq⟩
  rw [h0, RatFunc.ordZero_zero] at heq; exact minOrdZero_eq_top_iff.mp heq.symm

/-- The support of `ratFuncInitialForm f` consists precisely of the exponents in `f.support`
attaining `minOrdZero f`. -/
theorem support_ratFuncInitialForm (f : MvPolynomial σ (RatFunc 𝕂)) :
    (ratFuncInitialForm f).support =
      {m ∈ f.support | RatFunc.ordZero 𝕂 (f.coeff m) = minOrdZero f} := by
  ext m; rw [Finset.mem_filter, mem_support_ratFuncInitialForm_iff]

@[simp, grind =] theorem ratFuncInitialForm_eq_zero_iff {f : MvPolynomial σ (RatFunc 𝕂)} :
    ratFuncInitialForm f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ by_contradiction fun hf ↦ ?_, fun h ↦ h ▸ ratFuncInitialForm_zero⟩
  obtain ⟨m, hm, hmeq⟩ := exists_mem_support_ordZero_eq_minOrdZero hf
  have hmem : m ∈ (ratFuncInitialForm f).support :=
    (mem_support_ratFuncInitialForm_iff f m).mpr ⟨hm, hmeq⟩
  rw [h] at hmem; simp at hmem

private lemma minOrdZero_mul_and_initialForm_mul {f g : MvPolynomial σ (RatFunc 𝕂)}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    minOrdZero (f * g) = minOrdZero f + minOrdZero g ∧
      ratFuncInitialForm (f * g) = ratFuncInitialForm f * ratFuncInitialForm g := by
  classical
  set ωf := minOrdZeroInt f; set ωg := minOrdZeroInt g
  have hterm : ∀ x : (σ →₀ ℕ) × (σ →₀ ℕ), 0 ≤ RatFunc.ordZero 𝕂
      ((RatFunc.X ^ (-ωf) * f.coeff x.1) * (RatFunc.X ^ (-ωg) * g.coeff x.2)) := fun x ↦ by
    rw [RatFunc.ordZero_mul]
    exact add_nonneg (zero_le_ordZero_shifted_coeff hf x.1) (zero_le_ordZero_shifted_coeff hg x.2)
  have hshift : ∀ m : σ →₀ ℕ, RatFunc.X ^ (-(ωf + ωg)) * (f * g).coeff m =
      ∑ x ∈ Finset.antidiagonal m,
        (RatFunc.X ^ (-ωf) * f.coeff x.1) * (RatFunc.X ^ (-ωg) * g.coeff x.2) := fun m ↦ by
    rw [coeff_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [neg_add, zpow_add₀ RatFunc.X_ne_zero]; ring
  have hnonneg : ∀ m : σ →₀ ℕ, 0 ≤ RatFunc.ordZero 𝕂 (RatFunc.X ^ (-(ωf + ωg)) * (f * g).coeff m) :=
    fun m ↦ hshift m ▸ (RatFunc.ordZero 𝕂).map_le_sum fun x _ ↦ hterm x
  have hge : minOrdZero f + minOrdZero g ≤ minOrdZero (f * g) := by
    rw [minOrdZero_eq_coe_minOrdZeroInt hf, minOrdZero_eq_coe_minOrdZeroInt hg, minOrdZero_def]
    refine Finset.le_inf fun m _ ↦ ?_
    have h0 := hnonneg m; rw [RatFunc.ordZero_mul, RatFunc.ordZero_zpow_X] at h0
    calc (ωf : WithTop ℤ) + (ωg : WithTop ℤ)
      _ = ((ωf + ωg : ℤ) : WithTop ℤ) + 0 := by rw [WithTop.coe_add, add_zero]
      _ ≤ ((ωf + ωg : ℤ) : WithTop ℤ) +
            (((-(ωf + ωg) : ℤ) : WithTop ℤ) + RatFunc.ordZero 𝕂 ((f * g).coeff m)) :=
          add_le_add_right h0 _
      _ = RatFunc.ordZero 𝕂 ((f * g).coeff m) := by
          rw [← add_assoc, ← WithTop.coe_add, add_neg_cancel, WithTop.coe_zero, zero_add]
  have heval_eq : ∀ m : σ →₀ ℕ, RatFunc.evalZero (RatFunc.X ^ (-(ωf + ωg)) * (f * g).coeff m) =
      (ratFuncInitialForm f * ratFuncInitialForm g).coeff m := fun m ↦ by
    rw [hshift m, RatFunc.evalZero_sum _ _ (fun x _ ↦ hterm x), coeff_mul]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [RatFunc.evalZero_mul (zero_le_ordZero_shifted_coeff hf x.1)
        (zero_le_ordZero_shifted_coeff hg x.2), coeff_ratFuncInitialForm, coeff_ratFuncInitialForm]
  obtain ⟨m₀, hm₀⟩ := support_nonempty.mpr (mul_ne_zero
    (mt ratFuncInitialForm_eq_zero_iff.mp hf) (mt ratFuncInitialForm_eq_zero_iff.mp hg))
  have hord0 : RatFunc.ordZero 𝕂 (RatFunc.X ^ (-(ωf + ωg)) * (f * g).coeff m₀) = 0 :=
    le_antisymm (not_lt.mp fun hpos ↦ (mem_support_iff.mp hm₀)
      ((heval_eq m₀).symm.trans (RatFunc.evalZero_eq_zero_of_pos_ordZero hpos))) (hnonneg m₀)
  have hord_m₀ : RatFunc.ordZero 𝕂 ((f * g).coeff m₀) = minOrdZero f + minOrdZero g := by
    rw [minOrdZero_eq_coe_minOrdZeroInt hf, minOrdZero_eq_coe_minOrdZeroInt hg, ← WithTop.coe_add]
    rw [RatFunc.ordZero_mul, RatFunc.ordZero_zpow_X] at hord0
    cases hv : RatFunc.ordZero 𝕂 ((f * g).coeff m₀) with
    | top => simp [hv] at hord0
    | coe k =>
      rw [hv, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_eq_coe] at hord0
      rw [WithTop.coe_eq_coe]; omega
  have hmin_eq : minOrdZero (f * g) = minOrdZero f + minOrdZero g :=
    le_antisymm (hord_m₀ ▸ minOrdZero_le_coeff (f * g) m₀) hge
  have hint_eq : minOrdZeroInt (f * g) = ωf + ωg := WithTop.coe_injective (by
    rw [← minOrdZero_eq_coe_minOrdZeroInt (mul_ne_zero hf hg), hmin_eq,
      minOrdZero_eq_coe_minOrdZeroInt hf, minOrdZero_eq_coe_minOrdZeroInt hg, WithTop.coe_add])
  exact ⟨hmin_eq, by ext m; rw [coeff_ratFuncInitialForm (f * g) m, hint_eq, heval_eq m]⟩

/-- **Gauss's lemma**: `minOrdZero (f * g) = minOrdZero f + minOrdZero g`. -/
@[simp, grind =] theorem minOrdZero_mul (f g : MvPolynomial σ (RatFunc 𝕂)) :
    minOrdZero (f * g) = minOrdZero f + minOrdZero g := by
  by_cases hf : f = 0; · simp [hf]
  by_cases hg : g = 0; · simp [hg]
  exact (minOrdZero_mul_and_initialForm_mul hf hg).1

/-- `minOrdZeroInt` is additive on products of nonzero polynomials. -/
theorem minOrdZeroInt_mul {f g : MvPolynomial σ (RatFunc 𝕂)} (hf : f ≠ 0) (hg : g ≠ 0) :
    minOrdZeroInt (f * g) = minOrdZeroInt f + minOrdZeroInt g := WithTop.coe_injective (by
  rw [← minOrdZero_eq_coe_minOrdZeroInt (mul_ne_zero hf hg), minOrdZero_mul,
    minOrdZero_eq_coe_minOrdZeroInt hf, minOrdZero_eq_coe_minOrdZeroInt hg, WithTop.coe_add])

/-- Multiplicativity of the $t$-adic initial form. -/
@[simp, grind =] theorem ratFuncInitialForm_mul (f g : MvPolynomial σ (RatFunc 𝕂)) :
    ratFuncInitialForm (f * g) = ratFuncInitialForm f * ratFuncInitialForm g := by
  by_cases hf : f = 0; · simp [hf]
  by_cases hg : g = 0; · simp [hg]
  exact (minOrdZero_mul_and_initialForm_mul hf hg).2

@[simp, grind =] theorem ratFuncInitialForm_monomial (m : σ →₀ ℕ) (a : RatFunc 𝕂) :
    ratFuncInitialForm (monomial m a) = monomial m (RatFunc.leadingCoeffAtZero a) := by
  classical
  ext n; rw [coeff_ratFuncInitialForm, coeff_monomial, coeff_monomial, minOrdZeroInt_def,
    minOrdZero_monomial, ← RatFunc.ordZeroInt_def]
  split_ifs <;> simp [RatFunc.leadingCoeffAtZero_def]

@[simp, grind =] theorem ratFuncInitialForm_C (a : RatFunc 𝕂) :
    ratFuncInitialForm (C a : MvPolynomial σ (RatFunc 𝕂)) = C (RatFunc.leadingCoeffAtZero a) := by
  rw [C_apply, C_apply, ratFuncInitialForm_monomial]

@[simp, grind =] theorem ratFuncInitialForm_one :
    ratFuncInitialForm (1 : MvPolynomial σ (RatFunc 𝕂)) = 1 := by
  rw [← C_1, ratFuncInitialForm_C, RatFunc.leadingCoeffAtZero_one, C_1]

@[simp, grind =] theorem ratFuncInitialForm_X (i : σ) :
    ratFuncInitialForm (X i : MvPolynomial σ (RatFunc 𝕂)) = X i := by
  rw [X, X, ratFuncInitialForm_monomial, RatFunc.leadingCoeffAtZero_one]

@[simp, grind =] theorem ratFuncInitialForm_pow (f : MvPolynomial σ (RatFunc 𝕂)) (n : ℕ) :
    ratFuncInitialForm (f ^ n) = ratFuncInitialForm f ^ n := by
  induction n with | zero => simp | succ n ih => rw [pow_succ, pow_succ, ratFuncInitialForm_mul, ih]

/-- The $t$-adic initial form commutes with finite products. -/
theorem ratFuncInitialForm_prod {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ (RatFunc 𝕂)) :
    ratFuncInitialForm (∏ i ∈ s, f i) = ∏ i ∈ s, ratFuncInitialForm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ratFuncInitialForm_mul, ih]

/-- Scaling `f` by `C a` shifts `minOrdZero` and scales `ratFuncInitialForm`. -/
theorem ratFuncInitialForm_smul_C (a : RatFunc 𝕂) (f : MvPolynomial σ (RatFunc 𝕂)) :
    minOrdZero (C a * f) = RatFunc.ordZero 𝕂 a + minOrdZero f ∧
      ratFuncInitialForm (C a * f) = C (RatFunc.leadingCoeffAtZero a) * ratFuncInitialForm f :=
  ⟨by rw [minOrdZero_mul, minOrdZero_C], by rw [ratFuncInitialForm_mul, ratFuncInitialForm_C]⟩

/-- Injectively renaming variables preserves `minOrdZero`. -/
theorem minOrdZero_rename {τ : Type*} {e : σ → τ} (he : Function.Injective e)
    (f : MvPolynomial σ (RatFunc 𝕂)) : minOrdZero (rename e f) = minOrdZero f := by
  apply le_antisymm
  · rw [minOrdZero_def]; refine Finset.le_inf fun m _ ↦ ?_
    have hle := minOrdZero_le_coeff (rename e f) (Finsupp.mapDomain e m)
    rwa [coeff_rename_mapDomain e he f m] at hle
  · rw [minOrdZero_def]; refine Finset.le_inf fun n hn ↦ ?_
    obtain ⟨m, rfl, _⟩ := coeff_rename_ne_zero e f n (mem_support_iff.mp hn)
    rw [coeff_rename_mapDomain e he f m]; exact minOrdZero_le_coeff f m

/-- Injectively renaming variables commutes with `ratFuncInitialForm`. -/
theorem ratFuncInitialForm_rename {τ : Type*} {e : σ → τ} (he : Function.Injective e)
    (f : MvPolynomial σ (RatFunc 𝕂)) :
    ratFuncInitialForm (rename e f) = rename e (ratFuncInitialForm f) := by
  have hint : minOrdZeroInt (rename e f) = minOrdZeroInt f := by
    simp [minOrdZeroInt_def, minOrdZero_rename he f]
  ext n; by_cases hn : ∃ m : σ →₀ ℕ, Finsupp.mapDomain e m = n
  · obtain ⟨m, rfl⟩ := hn
    rw [coeff_ratFuncInitialForm, coeff_rename_mapDomain e he,
      coeff_rename_mapDomain e he, coeff_ratFuncInitialForm, hint]
  · rw [coeff_ratFuncInitialForm,
      coeff_rename_eq_zero e f n (fun m hm ↦ (hn ⟨m, hm⟩).elim), mul_zero, RatFunc.evalZero_zero,
      coeff_rename_eq_zero e (ratFuncInitialForm f) n (fun m hm ↦ (hn ⟨m, hm⟩).elim)]

private lemma minOrdZero_eq_of_unique_min {f : MvPolynomial σ (RatFunc 𝕂)} {m : σ →₀ ℕ}
    (hmin : ∀ m' ∈ f.support, m' ≠ m →
      RatFunc.ordZero 𝕂 (f.coeff m) < RatFunc.ordZero 𝕂 (f.coeff m')) :
    minOrdZero f = RatFunc.ordZero 𝕂 (f.coeff m) :=
  le_antisymm (minOrdZero_le_coeff f m) (Finset.le_inf fun m' hm' ↦ by
    by_cases h : m' = m; · subst h; exact le_rfl
    · exact (hmin m' hm' h).le)

/-- **Unique minimum monomial characterization**: `ratFuncInitialForm f` is a nonzero monomial
if and only if `f.support` contains a unique exponent attaining the strict minimum $t$-adic
order. -/
theorem isNonzeroMonomial_ratFuncInitialForm_iff (f : MvPolynomial σ (RatFunc 𝕂)) :
    IsNonzeroMonomial (ratFuncInitialForm f) ↔
      ∃ m ∈ f.support, ∀ m' ∈ f.support, m' ≠ m →
        RatFunc.ordZero 𝕂 (f.coeff m) < RatFunc.ordZero 𝕂 (f.coeff m') := by
  rw [isNonzeroMonomial_iff_support_card_eq_one, Finset.card_eq_one]
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨m, hm_supp, hstrict⟩ ↦ ?_⟩
  · obtain ⟨hm_supp, hm_min⟩ := (mem_support_ratFuncInitialForm_iff f m).mp
      (by rw [hm]; exact Finset.mem_singleton_self m)
    refine ⟨m, hm_supp, fun m' hm' hne ↦ ?_⟩
    have hneq : RatFunc.ordZero 𝕂 (f.coeff m') ≠ minOrdZero f := fun heq ↦
      (by rw [hm]; exact Finset.notMem_singleton.mpr hne : m' ∉ (ratFuncInitialForm f).support)
        ((mem_support_ratFuncInitialForm_iff f m').mpr ⟨hm', heq⟩)
    rw [hm_min]; exact lt_of_le_of_ne (minOrdZero_le_coeff f m') hneq.symm
  · refine ⟨m, ?_⟩
    ext m'; rw [mem_support_ratFuncInitialForm_iff, Finset.mem_singleton,
      minOrdZero_eq_of_unique_min hstrict]
    exact ⟨fun ⟨hm', heq⟩ ↦ by_contradiction fun hne ↦ (hstrict m' hm' hne).ne' heq,
      fun h ↦ by subst h; exact ⟨hm_supp, rfl⟩⟩

/-- When `m ∈ f.support` achieves the unique strict minimum $t$-adic order among all terms of `f`,
`minOrdZero f = RatFunc.ordZero 𝕂 (f.coeff m)` and
`ratFuncInitialForm f = monomial m (RatFunc.leadingCoeffAtZero (f.coeff m))`. -/
theorem ratFuncInitialForm_eq_monomial_of_unique_min {f : MvPolynomial σ (RatFunc 𝕂)}
    {m : σ →₀ ℕ} (hm : m ∈ f.support)
    (hmin : ∀ m' ∈ f.support, m' ≠ m →
      RatFunc.ordZero 𝕂 (f.coeff m) < RatFunc.ordZero 𝕂 (f.coeff m')) :
    minOrdZero f = RatFunc.ordZero 𝕂 (f.coeff m) ∧
      ratFuncInitialForm f = monomial m (RatFunc.leadingCoeffAtZero (f.coeff m)) := by
  classical
  have hmin_eq : minOrdZero f = RatFunc.ordZero 𝕂 (f.coeff m) := minOrdZero_eq_of_unique_min hmin
  refine ⟨hmin_eq, ?_⟩
  have hcm : f.coeff m ≠ 0 := mem_support_iff.mp hm
  have hint : minOrdZeroInt f = RatFunc.ordZeroInt (f.coeff m) := by
    rw [minOrdZeroInt_def, RatFunc.ordZeroInt_def, hmin_eq]
  ext n; rw [coeff_monomial]
  by_cases hmn : m = n
  · subst hmn
    rw [ite_eq_left rfl, coeff_ratFuncInitialForm f m, hint, RatFunc.leadingCoeffAtZero_def]
  · rw [ite_eq_right hmn, coeff_ratFuncInitialForm_eq_zero_iff]; right; rw [hmin_eq]
    by_cases hn : n ∈ f.support
    · exact hmin n hn (Ne.symm hmn)
    · rw [notMem_support_iff.mp hn, RatFunc.ordZero_zero]
      exact lt_top_iff_ne_top.mpr (mt RatFunc.ordZero_eq_top_iff.mp hcm)

end RatFuncInitial

section InitialAlgebraKhovanskii
variable {σ 𝕂 : Type*} [Field 𝕂]

/-- The $t$-adic initial `𝕂`-subalgebra of `U`, generated by `{ratFuncInitialForm f | f ∈ U}`. -/
@[expose]
noncomputable def ratFuncInitialAlgebra
    (U : Subalgebra (RatFunc 𝕂) (MvPolynomial σ (RatFunc 𝕂))) : Subalgebra 𝕂 (MvPolynomial σ 𝕂) :=
  Algebra.adjoin 𝕂 {ratFuncInitialForm f | f ∈ U}

lemma ratFuncInitialAlgebra_def (U : Subalgebra (RatFunc 𝕂) (MvPolynomial σ (RatFunc 𝕂))) :
    ratFuncInitialAlgebra U = Algebra.adjoin 𝕂 {ratFuncInitialForm f | f ∈ U} := rfl

/-- The $t$-adic initial form of every `f ∈ U` lies in `ratFuncInitialAlgebra U`. -/
theorem ratFuncInitialForm_mem_ratFuncInitialAlgebra
    {U : Subalgebra (RatFunc 𝕂) (MvPolynomial σ (RatFunc 𝕂))} {f : MvPolynomial σ (RatFunc 𝕂)}
    (hf : f ∈ U) : ratFuncInitialForm f ∈ ratFuncInitialAlgebra U :=
  Algebra.subset_adjoin ⟨f, hf, rfl⟩

/-- `ratFuncInitialAlgebra` is monotone with respect to subalgebra inclusion. -/
theorem ratFuncInitialAlgebra_mono {U V : Subalgebra (RatFunc 𝕂) (MvPolynomial σ (RatFunc 𝕂))}
    (h : U ≤ V) : ratFuncInitialAlgebra U ≤ ratFuncInitialAlgebra V :=
  Algebra.adjoin_mono fun _ ⟨f, hf, heq⟩ ↦ ⟨f, h hf, heq⟩

/-- Injectively renaming variables commutes with taking the $t$-adic initial algebra. -/
theorem ratFuncInitialAlgebra_map_rename {τ : Type*} {e : σ → τ} (he : Function.Injective e)
    (U : Subalgebra (RatFunc 𝕂) (MvPolynomial σ (RatFunc 𝕂))) :
    ratFuncInitialAlgebra (U.map (rename e)) = (ratFuncInitialAlgebra U).map (rename e) := by
  rw [ratFuncInitialAlgebra_def, ratFuncInitialAlgebra_def, AlgHom.map_adjoin]; congr 1; ext g
  exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, h⟩ ↦ ⟨_, ⟨f, hf, rfl⟩, h ▸ (ratFuncInitialForm_rename he f).symm⟩,
    fun ⟨_, ⟨f, hf, rfl⟩, h⟩ ↦ ⟨rename e f, ⟨f, hf, rfl⟩, h ▸ ratFuncInitialForm_rename he f⟩⟩

/-- A family `F` is moneric of weight `ω : ι → ℤ` if every `F i` is nonzero with
`minOrdZero (F i) = ω i` and monomial $t$-adic initial form. -/
@[expose]
def IsMonericOfWeight {ι : Type*} (F : ι → MvPolynomial σ (RatFunc 𝕂)) (ω : ι → ℤ) : Prop :=
  ∀ i, F i ≠ 0 ∧ minOrdZero (F i) = (ω i : WithTop ℤ) ∧ IsNonzeroMonomial (ratFuncInitialForm (F i))

lemma isMonericOfWeight_def {ι : Type*} (F : ι → MvPolynomial σ (RatFunc 𝕂)) (ω : ι → ℤ) :
    IsMonericOfWeight F ω ↔
      ∀ i, F i ≠ 0 ∧ minOrdZero (F i) = (ω i : WithTop ℤ) ∧
        IsNonzeroMonomial (ratFuncInitialForm (F i)) := Iff.rfl

/-- A family `F` is moneric if every member has a nonzero monomial $t$-adic initial form. -/
@[expose]
def IsMoneric {ι : Type*} (F : ι → MvPolynomial σ (RatFunc 𝕂)) : Prop :=
  ∀ i, IsNonzeroMonomial (ratFuncInitialForm (F i))

lemma isMoneric_def {ι : Type*} (F : ι → MvPolynomial σ (RatFunc 𝕂)) :
    IsMoneric F ↔ ∀ i, IsNonzeroMonomial (ratFuncInitialForm (F i)) := Iff.rfl

/-- A family `F` is moneric if and only if it is moneric of some integer weight `ω : ι → ℤ`. -/
theorem isMoneric_iff_exists_weight {ι : Type*} {F : ι → MvPolynomial σ (RatFunc 𝕂)} :
    IsMoneric F ↔ ∃ ω : ι → ℤ, IsMonericOfWeight F ω :=
  ⟨fun hF ↦ ⟨fun i ↦ minOrdZeroInt (F i), fun i ↦
    let hne : F i ≠ 0 := mt ratFuncInitialForm_eq_zero_iff.mpr (hF i).ne_zero
    ⟨hne, minOrdZero_eq_coe_minOrdZeroInt hne, hF i⟩⟩, fun ⟨_, hω⟩ i ↦ (hω i).2.2⟩

/-- The weight function `ω` of a moneric family `F` is uniquely determined. -/
theorem IsMonericOfWeight.unique_weight {ι : Type*} {F : ι → MvPolynomial σ (RatFunc 𝕂)}
    {ω₁ ω₂ : ι → ℤ} (h₁ : IsMonericOfWeight F ω₁) (h₂ : IsMonericOfWeight F ω₂) :
    ω₁ = ω₂ := funext fun i ↦ WithTop.coe_injective ((h₁ i).2.1.symm.trans (h₂ i).2.1)

/-- Injectively renaming variables preserves `IsMoneric`. -/
theorem IsMoneric.rename {ι τ : Type*} {e : σ → τ} (he : Function.Injective e)
    {F : ι → MvPolynomial σ (RatFunc 𝕂)} (hF : IsMoneric F) :
    IsMoneric (fun i ↦ rename e (F i)) := fun i ↦ by
  rw [ratFuncInitialForm_rename he]; exact (hF i).rename e

/-- Injectively renaming variables preserves `IsMonericOfWeight` with the same weight. -/
theorem IsMonericOfWeight.rename {ι τ : Type*} {e : σ → τ} (he : Function.Injective e)
    {F : ι → MvPolynomial σ (RatFunc 𝕂)} {ω : ι → ℤ} (hF : IsMonericOfWeight F ω) :
    IsMonericOfWeight (fun i ↦ rename e (F i)) ω := fun i ↦
  ⟨fun h ↦ (hF i).1 (rename_injective e he (by simpa using h)),
    (minOrdZero_rename he (F i)).trans (hF i).2.1,
    by rw [ratFuncInitialForm_rename he]; exact (hF i).2.2.rename e⟩

/-- A family whose every member has a unique strict minimum $t$-adic order term is moneric. -/
theorem IsMoneric.of_unique_min {ι : Type*} {F : ι → MvPolynomial σ (RatFunc 𝕂)}
    (h : ∀ i, ∃ m ∈ (F i).support, ∀ m' ∈ (F i).support, m' ≠ m →
      RatFunc.ordZero 𝕂 ((F i).coeff m) < RatFunc.ordZero 𝕂 ((F i).coeff m')) :
    IsMoneric F := fun i ↦ (isNonzeroMonomial_ratFuncInitialForm_iff (F i)).mpr (h i)

/-- A family `F` is a rational-function Khovanskii basis of `U` if `F i ∈ U` for all `i`, `F` is
moneric, and `{ratFuncInitialForm (F i)}` generates `ratFuncInitialAlgebra U` over `𝕂`. -/
@[expose]
def IsRatFuncKhovanskiiBasis {ι : Type*}
    (U : Subalgebra (RatFunc 𝕂) (MvPolynomial σ (RatFunc 𝕂)))
    (F : ι → MvPolynomial σ (RatFunc 𝕂)) : Prop :=
  (∀ i, F i ∈ U) ∧ IsMoneric F ∧
    ratFuncInitialAlgebra U = Algebra.adjoin 𝕂 (Set.range (fun i ↦ ratFuncInitialForm (F i)))

lemma isRatFuncKhovanskiiBasis_def {ι : Type*}
    (U : Subalgebra (RatFunc 𝕂) (MvPolynomial σ (RatFunc 𝕂)))
    (F : ι → MvPolynomial σ (RatFunc 𝕂)) :
    IsRatFuncKhovanskiiBasis U F ↔ (∀ i, F i ∈ U) ∧ IsMoneric F ∧
      ratFuncInitialAlgebra U =
        Algebra.adjoin 𝕂 (Set.range (fun i ↦ ratFuncInitialForm (F i))) := Iff.rfl

/-- Injectively renaming variables preserves `IsRatFuncKhovanskiiBasis`. -/
theorem IsRatFuncKhovanskiiBasis.rename {ι τ : Type*} {e : σ → τ} (he : Function.Injective e)
    {U : Subalgebra (RatFunc 𝕂) (MvPolynomial σ (RatFunc 𝕂))}
    {F : ι → MvPolynomial σ (RatFunc 𝕂)} (h : IsRatFuncKhovanskiiBasis U F) :
    IsRatFuncKhovanskiiBasis (U.map (rename e)) (fun i ↦ rename e (F i)) := by
  refine ⟨fun i ↦ ⟨F i, h.1 i, rfl⟩, h.2.1.rename he, ?_⟩
  rw [ratFuncInitialAlgebra_map_rename he, h.2.2, AlgHom.map_adjoin, ← Set.range_comp]
  congr 1; ext g; simp [Function.comp_def, ratFuncInitialForm_rename he]

end InitialAlgebraKhovanskii

end MvPolynomial
