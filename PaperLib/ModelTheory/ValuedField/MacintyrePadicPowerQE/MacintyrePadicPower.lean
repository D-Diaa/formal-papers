module

public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Complexity
public import TauCeti.NumberTheory.Padics.UnitsDecomposition.Logarithm

import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Types
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.Padics.DyadicUnits
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.PrincipalUnits
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Macintyre's p-Adic Power Predicates, Hensel–Krasner Clopenness, and Coset Index

This module develops the first-order theory and $p$-adic arithmetic of Macintyre's language under
standard Lean axioms:

1. **Macintyre's language and quantifier-free definability of `ℤ_[p]`** (`macintyreLanguage`,
   `macintyreStructure`, `macintyreLanguage_nthPowerOpen_henselRadius`): defines `macintyreLanguage`
   by adjoining unary $n$-th power predicates $P_n$ ($n \ge 2$) to `Language.ring`, proves
   Hensel–Krasner clopenness of `macintyreNthPower n` on `ℚ_[p]ˣ` via `hensels_lemma`, and gives
   explicit quantifier-free formulas `macintyreValuationRingFormulaOdd` ($P_2(1 + p x^2)$) and
   `macintyreValuationRingFormulaTwo` ($P_3(1 + 2 x^3)$) defining `ℤ_[p]`.
2. **Finite-index coset decomposition of `(ℚ_[p]ˣ)^n`** (`padicPowerSubgroup`,
   `index_padicPowerSubgroup`, `padicSquares_openIndexFour_oddPrime_witness`): computes the exact
   index `[ℚ_[p]ˣ : (ℚ_[p]ˣ)^n] = n * p^{v_p(n)} * gcd(n, φ(p^{d_p}))` via `TauCeti`'s
   $p$-adic unit logarithm decomposition, proving index `4` and explicit 4-coset decompositions at
   `p = 3, 5` for odd-prime squares and index `8` for `p = 2`.
-/

public section

namespace SetTheory.ErdosRadoSelectiveMacint

open Filter FirstOrder FirstOrder.Language Polynomial

/-! ### Section 1: Macintyre's p-Adic Language, Clopenness of Powers & QF Definability of ℤ_p -/

/-- Relation symbol family for Macintyre's `n`-th power predicates (`n ≥ 2`) in arity `1`. -/
inductive macintyrePowerRel : ℕ → Type
  | powerPred (n : {k : ℕ // 2 ≤ k}) : macintyrePowerRel 1
  deriving DecidableEq

/-- Macintyre's language of `p`-adic fields: rings expanded by `n`-th power predicates `P_n`. -/
abbrev macintyreLanguage : Language.{0, 0} :=
  Language.ring.sum ⟨fun _ ↦ Empty, macintyrePowerRel⟩

/-- Canonical inclusion of `Language.ring` into `macintyreLanguage`. -/
@[expose] def ringToMacintyreLHom : Language.ring →ᴸ macintyreLanguage := LHom.sumInl

/-- The unary relation symbol `P_n` in `macintyreLanguage` for `n ≥ 2`. -/
@[expose] def macintyrePowerRelSym (n : ℕ) (hn : 2 ≤ n) : macintyreLanguage.Relations 1 :=
  Sum.inr (macintyrePowerRel.powerPred ⟨n, hn⟩)

/-- Atomic formula `P_n(t)` in `macintyreLanguage`. -/
@[expose] def macintyrePowerFormula {α : Type*} {l : ℕ} (n : ℕ) (hn : 2 ≤ n)
    (t : macintyreLanguage.Term (α ⊕ Fin l)) : macintyreLanguage.BoundedFormula α l :=
  Relations.boundedFormula₁ (macintyrePowerRelSym n hn) t

/-- `macintyrePowerFormula` is quantifier-free. -/
theorem isQF_macintyrePowerFormula {α : Type*} {l : ℕ} (n : ℕ) (hn : 2 ≤ n)
    (t : macintyreLanguage.Term (α ⊕ Fin l)) : (macintyrePowerFormula n hn t).IsQF :=
  (BoundedFormula.IsAtomic.rel _ _).isQF

/-- Semantic `n`-th power predicate on a field `K`. -/
@[expose] def macintyreNthPower {K : Type*} [Field K] (n : ℕ) (x : K) : Prop :=
  ∃ y : K, y ^ n = x

/-- Definitional unfolding of `macintyreNthPower`. -/
theorem macintyreNthPower_def {K : Type*} [Field K] (n : ℕ) (x : K) :
    macintyreNthPower n x = ∃ y : K, y ^ n = x := rfl

/-- Equivalence characterizing `macintyreNthPower`. -/
@[simp, grind =] theorem macintyreNthPower_iff {K : Type*} [Field K] {n : ℕ} {x : K} :
    macintyreNthPower n x ↔ ∃ y : K, y ^ n = x := Iff.rfl

/-- Concrete positive/negative witness in `ℚ_[3]`: `1` is a square while `3` is not. -/
theorem macintyreNthPower_padicThree_witness :
    macintyreNthPower 2 (1 : ℚ_[3]) ∧ ¬ macintyreNthPower 2 (3 : ℚ_[3]) := by
  refine ⟨⟨1, one_pow 2⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  have hval := congrArg Padic.valuation hy
  rw [Padic.valuation_pow] at hval
  have hvp : Padic.valuation (3 : ℚ_[3]) = 1 := by simp
  rw [hvp] at hval
  omega

/-- Canonical `macintyreLanguage`-structure on a field `K` with `CompatibleRing K`. -/
@[expose, instance_reducible]
def macintyreStructure (K : Type*) [Field K] [FirstOrder.Ring.CompatibleRing K] :
    macintyreLanguage.Structure K where
  funMap {_} f x := match f with
    | Sum.inl g => Structure.funMap g x
    | Sum.inr g => Empty.elim g
  RelMap {n} r x := match n, r with
    | _, Sum.inl r => Empty.elim r
    | 1, Sum.inr (.powerPred k) => macintyreNthPower (k : ℕ) (x 0)

/-- Evaluation of ring function symbols in `macintyreStructure K`. -/
@[simp] theorem macintyreStructure_funMap_inl {K : Type*} [Field K]
    [FirstOrder.Ring.CompatibleRing K] {n : ℕ} (f : Language.ring.Functions n) (x : Fin n → K) :
    @Structure.funMap _ _ (macintyreStructure K) n (Sum.inl f) x =
      @Structure.funMap _ _ FirstOrder.Ring.CompatibleRing.toStructure n f x := rfl

/-- Evaluation of `macintyrePowerRelSym` in `macintyreStructure K`. -/
@[simp] theorem macintyreStructure_relMap_powerPred {K : Type*} [Field K]
    [FirstOrder.Ring.CompatibleRing K] (n : ℕ) (hn : 2 ≤ n) (x : Fin 1 → K) :
    @Structure.RelMap _ _ (macintyreStructure K) 1 (macintyrePowerRelSym n hn) x ↔
      ∃ y : K, y ^ n = x 0 := Iff.rfl

private lemma macintyreStructure_isExpansionOn (K : Type*) [Field K]
    [FirstOrder.Ring.CompatibleRing K] : @LHom.IsExpansionOn _ _ ringToMacintyreLHom K
      FirstOrder.Ring.CompatibleRing.toStructure (macintyreStructure K) :=
  let _ := macintyreStructure K
  { map_onFunction := fun _ _ ↦ rfl, map_onRelation := fun r _ ↦ Empty.elim r }

/-- Realization of a lifted `Language.ring`-term in `macintyreStructure K`. -/
@[simp] theorem realize_ringToMacintyreLHom_onTerm {K : Type*} [Field K]
    [FirstOrder.Ring.CompatibleRing K] {α : Type*} (t : Language.ring.Term α) (v : α → K) :
    @Term.realize _ K (macintyreStructure K) _ v (ringToMacintyreLHom.onTerm t) =
      Term.realize v t :=
  let _ := macintyreStructure K; have _ := macintyreStructure_isExpansionOn K
  ringToMacintyreLHom.realize_onTerm t v

/-- Realization of a lifted `Language.ring`-formula in `macintyreStructure K`. -/
@[simp] theorem realize_ringToMacintyreLHom_onFormula {K : Type*} [Field K]
    [FirstOrder.Ring.CompatibleRing K] {α : Type*} (φ : Language.ring.Formula α) (v : α → K) :
    @Formula.Realize _ K (macintyreStructure K) _ (ringToMacintyreLHom.onFormula φ) v ↔
      Formula.Realize φ v :=
  let _ := macintyreStructure K; have _ := macintyreStructure_isExpansionOn K
  ringToMacintyreLHom.realize_onFormula φ

/-- Realization of `macintyrePowerFormula` in `macintyreStructure K`. -/
@[simp] theorem realize_macintyrePowerFormula {K : Type*} [Field K]
    [FirstOrder.Ring.CompatibleRing K] {α : Type*} {l : ℕ} (n : ℕ) (hn : 2 ≤ n)
    (t : macintyreLanguage.Term (α ⊕ Fin l)) (v : α → K) (xs : Fin l → K) :
    @BoundedFormula.Realize _ K (macintyreStructure K) _ _ (macintyrePowerFormula n hn t) v xs ↔
      ∃ y : K, y ^ n = @Term.realize _ K (macintyreStructure K) _ (Sum.elim v xs) t := by
  let _ := macintyreStructure K; simp [macintyrePowerFormula, BoundedFormula.realize_rel₁]

/-- Embedding natural numbers as `Language.ring` terms. -/
@[expose] def ringTermOfNat {α : Type*} : ℕ → Language.ring.Term α
  | 0 => 0
  | n + 1 => ringTermOfNat n + 1

/-- Realization of `ringTermOfNat n` in any compatible ring equals `(n : R)`. -/
@[simp] theorem realize_ringTermOfNat {R : Type*} [CommRing R] [FirstOrder.Ring.CompatibleRing R]
    {α : Type*} (n : ℕ) (v : α → R) : (ringTermOfNat n).realize v = (n : R) := by
  induction n with
  | zero => simp [ringTermOfNat]
  | succ n ih => simp [ringTermOfNat, ih]

private lemma padic_norm_nat_sq_le_one (p : ℕ) [Fact p.Prime] (n : ℕ) : ‖(n : ℚ_[p])‖ ^ 2 ≤ 1 :=
  pow_le_one₀ (norm_nonneg _) (by simpa using Padic.norm_int_le_one (p := p) (n : ℤ))

private lemma padic_ball_radius_pos {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) {x : ℚ_[p]}
    (hx : x ≠ 0) : 0 < ‖(n : ℚ_[p])‖ ^ 2 * ‖x‖ :=
  mul_pos (sq_pos_of_pos (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (by omega))))
    (norm_pos_iff.mpr hx)

private lemma padic_nthPower_forward {p : ℕ} [Fact p.Prime] {n : ℕ} {x y : ℚ_[p]} (hx : x ≠ 0)
    (hdist : ‖y - x‖ < ‖(n : ℚ_[p])‖ ^ 2 * ‖x‖) (hpow : macintyreNthPower n x) :
    macintyreNthPower n y := by
  obtain ⟨z, rfl⟩ := hpow; let u : ℚ_[p] := y / z ^ n
  have hu_lt : ‖u - 1‖ < ‖(n : ℚ_[p])‖ ^ 2 := by
    rw [show u - 1 = (y - z ^ n) / z ^ n by simp [u, div_sub_one hx], norm_div]
    exact (div_lt_iff₀ (norm_pos_iff.mpr hx)).mpr hdist
  have hu_norm : ‖u‖ = 1 := (Padic.norm_eq_of_norm_sub_lt_right <| by
    simpa [norm_one] using hu_lt.trans_le (padic_norm_nat_sq_le_one p n)).trans norm_one
  let u₀ : ℤ_[p] := ⟨u, hu_norm.le⟩; let F : ℤ_[p][X] := X ^ n - C u₀
  have hF_norm : ‖F.aeval (1 : ℤ_[p])‖ < ‖F.derivative.aeval (1 : ℤ_[p])‖ ^ 2 := by
    rw [show F.aeval (1 : ℤ_[p]) = 1 - u₀ by simp [F],
      show F.derivative.aeval (1 : ℤ_[p]) = (n : ℤ_[p]) by simp [F, derivative_X_pow],
      PadicInt.norm_def, PadicInt.norm_def]
    change ‖PadicInt.Coe.ringHom (1 - u₀)‖ < ‖PadicInt.Coe.ringHom (n : ℤ_[p])‖ ^ 2
    rw [map_sub, map_one, map_natCast, norm_sub_rev]; exact hu_lt
  obtain ⟨r, hr, -, -, -⟩ := hensels_lemma hF_norm
  have h := congrArg PadicInt.Coe.ringHom
    (show (r : ℤ_[p]) ^ n = u₀ by simpa [F, sub_eq_zero] using hr)
  rw [map_pow] at h
  exact ⟨z * (r : ℚ_[p]), by
    rw [mul_pow, (show (r : ℚ_[p]) ^ n = u from h), mul_div_cancel₀ y hx]⟩

/-- **Hensel–Krasner power-radius invariance in `ℚ_[p]`**: for every `n : ℕ` and `x ≠ 0`, `P_n`
is locally constant on `‖y - x‖ < ‖n‖² ‖x‖`. -/
theorem macintyreLanguage_nthPowerOpen_henselRadius {p : ℕ} [Fact p.Prime] {n : ℕ}
    {x y : ℚ_[p]} (hx : x ≠ 0) (hdist : ‖y - x‖ < ‖(n : ℚ_[p])‖ ^ 2 * ‖x‖) :
    macintyreNthPower n x ↔ macintyreNthPower n y := by
  have hyn : ‖y‖ = ‖x‖ := Padic.norm_eq_of_norm_sub_lt_right <|
    hdist.trans_le (mul_le_of_le_one_left (norm_nonneg x) (padic_norm_nat_sq_le_one p n))
  exact ⟨padic_nthPower_forward hx hdist, padic_nthPower_forward
    (norm_ne_zero_iff.mp (hyn ▸ norm_ne_zero_iff.mpr hx)) (by rwa [norm_sub_rev, hyn])⟩

/-- For every `n ≥ 1`, the set of nonzero `n`-th powers in `ℚ_[p]` is open in `ℚ_[p]`. -/
theorem isOpen_macintyreNthPower_ne_zero {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    IsOpen {x : ℚ_[p] | x ≠ 0 ∧ macintyreNthPower n x} :=
  Metric.isOpen_iff.mpr fun x ⟨hx0, hxpow⟩ ↦
    ⟨‖(n : ℚ_[p])‖ ^ 2 * ‖x‖, padic_ball_radius_pos hn hx0, fun y hy ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have hyn : ‖y‖ = ‖x‖ := Padic.norm_eq_of_norm_sub_lt_right <|
        hy.trans_le (mul_le_of_le_one_left (norm_nonneg x) (padic_norm_nat_sq_le_one p n))
      exact ⟨norm_ne_zero_iff.mp (hyn ▸ norm_ne_zero_iff.mpr hx0),
        (macintyreLanguage_nthPowerOpen_henselRadius hx0 hy).mp hxpow⟩⟩

/-- For every `n ≥ 1`, the set of all `n`-th powers in `ℚ_[p]` is closed in `ℚ_[p]`. -/
theorem isClosed_macintyreNthPower {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    IsClosed {x : ℚ_[p] | macintyreNthPower n x} :=
  isOpen_compl_iff.mp <| Metric.isOpen_iff.mpr fun x hx ↦ by
    have hx0 : x ≠ 0 := by rintro rfl; exact hx ⟨0, zero_pow (by omega)⟩
    refine ⟨‖(n : ℚ_[p])‖ ^ 2 * ‖x‖, padic_ball_radius_pos hn hx0, fun y hy hpow ↦ hx ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hy
    exact (macintyreLanguage_nthPowerOpen_henselRadius hx0 hy).mpr hpow

private lemma mem_padicInt_of_exists_pow_one_add_p_mul_pow {p : ℕ} [Fact p.Prime]
    {k : ℕ} (hk : 2 ≤ k) {x : ℚ_[p]} (h : macintyreNthPower k (1 + (p : ℚ_[p]) * x ^ k)) :
    x ∈ PadicInt.subring p := by
  rw [PadicInt.mem_subring_iff]; obtain ⟨y, hy⟩ := h; by_contra! hx1
  have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx1
  have hvx : x.valuation < 0 := by
    rwa [← not_le, Padic.norm_le_one_iff_val_nonneg, not_le] at hx1
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpxk : (p : ℚ_[p]) * x ^ k ≠ 0 := mul_ne_zero hp0 (pow_ne_zero k hx0)
  have hv_pxk : ((p : ℚ_[p]) * x ^ k).valuation = 1 + (k : ℤ) * x.valuation := by
    rw [Padic.valuation_mul hp0 (pow_ne_zero k hx0), Padic.valuation_p, Padic.valuation_pow]
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hnpxk : 1 < ‖(p : ℚ_[p]) * x ^ k‖ := by
    rw [Padic.norm_eq_zpow_neg_valuation hpxk, hv_pxk, ← _root_.zpow_zero (p : ℝ),
      zpow_lt_zpow_iff_right₀ hp1]; nlinarith
  have hsn : ‖1 + (p : ℚ_[p]) * x ^ k‖ = ‖(p : ℚ_[p]) * x ^ k‖ := by
    rw [Padic.add_eq_max_of_ne (by rw [norm_one]; exact hnpxk.ne), norm_one,
      max_eq_right hnpxk.le]
  have hval_eq : (1 + (p : ℚ_[p]) * x ^ k).valuation = ((p : ℚ_[p]) * x ^ k).valuation :=
    neg_inj.mp ((zpow_right_strictMono₀ hp1).injective <| by
      rw [← Padic.norm_eq_zpow_neg_valuation (norm_ne_zero_iff.mp
        (hsn ▸ (zero_lt_one.trans hnpxk).ne')), ← Padic.norm_eq_zpow_neg_valuation hpxk, hsn])
  have heq := congrArg Padic.valuation hy; rw [Padic.valuation_pow, hval_eq, hv_pxk] at heq
  have := Int.le_of_dvd one_pos (⟨y.valuation - x.valuation, by linarith⟩ : (k : ℤ) ∣ 1); omega

private lemma padic_one_add_p_mul_pow_nthPower {p : ℕ} [Fact p.Prime] {k : ℕ}
    (hcop : ¬ p ∣ k) {x : ℚ_[p]} (hx : x ∈ PadicInt.subring p) :
    macintyreNthPower k (1 + (p : ℚ_[p]) * x ^ k) := by
  rw [PadicInt.mem_subring_iff] at hx
  let x₀ : ℤ_[p] := ⟨x, hx⟩; let F : ℤ_[p][X] := X ^ k - C (1 + (p : ℤ_[p]) * x₀ ^ k)
  have hk_norm : ‖(k : ℤ_[p])‖ = 1 := PadicInt.isUnit_iff.mp <|
    PadicInt.isUnit_natCast_of_coprime ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hcop)
  have hder : F.derivative.aeval (1 : ℤ_[p]) = (k : ℤ_[p]) := by
    simp only [F, derivative_sub, derivative_X_pow, derivative_C, sub_zero, aeval_mul,
      aeval_C, aeval_X_pow, one_pow, mul_one]; rfl
  have hF_norm : ‖F.aeval (1 : ℤ_[p])‖ < ‖F.derivative.aeval (1 : ℤ_[p])‖ ^ 2 := by
    rw [show F.aeval (1 : ℤ_[p]) = -((p : ℤ_[p]) * x₀ ^ k) by simp [F], hder,
      hk_norm, one_pow, norm_neg, norm_mul, PadicInt.norm_p]
    have hp1 : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    exact (mul_le_of_le_one_right (by positivity)
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (PadicInt.norm_le_one x₀))).trans_lt
      (inv_lt_one_of_one_lt₀ hp1)
  obtain ⟨y, hy, -, -, -⟩ := hensels_lemma hF_norm
  have h := congrArg PadicInt.Coe.ringHom
    (show (y : ℤ_[p]) ^ k = 1 + (p : ℤ_[p]) * x₀ ^ k by simpa [F, sub_eq_zero] using hy)
  simp only [map_pow, map_add, map_one, map_mul, map_natCast] at h; exact ⟨(y : ℚ_[p]), h⟩

/-- For an odd prime `p ≠ 2`, `ℤ_[p]` is defined in `ℚ_[p]` by `∃ y, y ^ 2 = 1 + p * x ^ 2`. -/
theorem mem_padicInt_iff_exists_sq_odd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (x : ℚ_[p]) :
    x ∈ PadicInt.subring p ↔ macintyreNthPower 2 (1 + (p : ℚ_[p]) * x ^ 2) :=
  ⟨padic_one_add_p_mul_pow_nthPower fun h ↦
      hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h),
    mem_padicInt_of_exists_pow_one_add_p_mul_pow (by decide)⟩

/-- For `p ≠ 3`, `ℤ_[p]` is defined in `ℚ_[p]` by `∃ y, y ^ 3 = 1 + p * x ^ 3`. -/
theorem mem_padicInt_iff_exists_cube_ne_three {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3) (x : ℚ_[p]) :
    x ∈ PadicInt.subring p ↔ macintyreNthPower 3 (1 + (p : ℚ_[p]) * x ^ 3) :=
  ⟨padic_one_add_p_mul_pow_nthPower fun h ↦
      hp3 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).mp h),
    mem_padicInt_of_exists_pow_one_add_p_mul_pow (by decide)⟩

/-- Explicit quantifier-free `macintyreLanguage` formula defining `ℤ_[p]` for odd `p ≠ 2`. -/
@[expose] noncomputable def macintyreValuationRingFormulaOdd (p : ℕ) :
    macintyreLanguage.Formula (Fin 1) :=
  let x : Language.ring.Term (Fin 1 ⊕ Fin 0) := Term.var (Sum.inl 0)
  macintyrePowerFormula 2 (by decide) (ringToMacintyreLHom.onTerm (1 + ringTermOfNat p * (x * x)))

/-- `macintyreValuationRingFormulaOdd p` is quantifier-free. -/
theorem isQF_macintyreValuationRingFormulaOdd (p : ℕ) :
    (macintyreValuationRingFormulaOdd p).IsQF := isQF_macintyrePowerFormula 2 (by decide) _

/-- `macintyreValuationRingFormulaOdd p` defines `ℤ_[p]` in `ℚ_[p]` for odd `p ≠ 2`. -/
theorem realize_macintyreValuationRingFormulaOdd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (x : ℚ_[p]) :
    let _ := FirstOrder.Ring.compatibleRingOfRing ℚ_[p]
    @Formula.Realize _ ℚ_[p] (macintyreStructure ℚ_[p]) _
        (macintyreValuationRingFormulaOdd p) ![x] ↔ x ∈ PadicInt.subring p := by
  let _ := FirstOrder.Ring.compatibleRingOfRing ℚ_[p]; let _ := macintyreStructure ℚ_[p]
  rw [mem_padicInt_iff_exists_sq_odd hp2 x]
  dsimp [Formula.Realize, macintyreValuationRingFormulaOdd]; simp [pow_two]

/-- Explicit quantifier-free `macintyreLanguage` formula defining `ℤ_[2]` in `ℚ_[2]`. -/
@[expose] noncomputable def macintyreValuationRingFormulaTwo :
    macintyreLanguage.Formula (Fin 1) :=
  let x : Language.ring.Term (Fin 1 ⊕ Fin 0) := Term.var (Sum.inl 0)
  macintyrePowerFormula 3 (by decide)
    (ringToMacintyreLHom.onTerm (1 + ringTermOfNat 2 * (x * (x * x))))

/-- `macintyreValuationRingFormulaTwo` is quantifier-free. -/
theorem isQF_macintyreValuationRingFormulaTwo :
    macintyreValuationRingFormulaTwo.IsQF := isQF_macintyrePowerFormula 3 (by decide) _

/-- `macintyreValuationRingFormulaTwo` defines `ℤ_[2]` inside `ℚ_[2]`. -/
theorem realize_macintyreValuationRingFormulaTwo (x : ℚ_[2]) :
    let _ := FirstOrder.Ring.compatibleRingOfRing ℚ_[2]
    @Formula.Realize _ ℚ_[2] (macintyreStructure ℚ_[2]) _
        macintyreValuationRingFormulaTwo ![x] ↔ x ∈ PadicInt.subring 2 := by
  let _ := FirstOrder.Ring.compatibleRingOfRing ℚ_[2]; let _ := macintyreStructure ℚ_[2]
  rw [mem_padicInt_iff_exists_cube_ne_three (p := 2) (by decide) x]
  dsimp [Formula.Realize, macintyreValuationRingFormulaTwo]; simp [pow_succ, mul_assoc]

/-! ### Section 2: Finite-Index Coset Decomposition of `(ℚ_[p]ˣ)^n` -/

/-- The subgroup of `n`-th powers in `ℚ_[p]ˣ`. -/
@[expose] noncomputable def padicPowerSubgroup (p : ℕ) [Fact p.Prime] (n : ℕ) : Subgroup ℚ_[p]ˣ :=
  (powMonoidHom n : ℚ_[p]ˣ →* ℚ_[p]ˣ).range

/-- Definitional unfolding of `padicPowerSubgroup`. -/
theorem padicPowerSubgroup_def (p : ℕ) [Fact p.Prime] (n : ℕ) :
    padicPowerSubgroup p n = (powMonoidHom n : ℚ_[p]ˣ →* ℚ_[p]ˣ).range := rfl

/-- Membership characterization for `padicPowerSubgroup p n`. -/
@[simp, grind =] theorem mem_padicPowerSubgroup_iff {p : ℕ} [Fact p.Prime] {n : ℕ}
    {x : ℚ_[p]ˣ} : x ∈ padicPowerSubgroup p n ↔ ∃ y : ℚ_[p]ˣ, y ^ n = x := Iff.rfl

/-- For `n ≥ 1`, `x : ℚ_[p]ˣ` lies in `padicPowerSubgroup p n` iff `macintyreNthPower n x`. -/
theorem mem_padicPowerSubgroup_iff_macintyreNthPower {p : ℕ} [Fact p.Prime] {n : ℕ}
    (hn : 1 ≤ n) {x : ℚ_[p]ˣ} : x ∈ padicPowerSubgroup p n ↔ macintyreNthPower n (x : ℚ_[p]) :=
  ⟨fun ⟨y, hy⟩ ↦ ⟨(y : ℚ_[p]), by simpa [powMonoidHom_apply] using congrArg Units.val hy⟩,
    fun ⟨y, hy⟩ ↦ ⟨Units.mk0 y
      (by rintro rfl; rw [zero_pow (by omega)] at hy; exact x.ne_zero hy.symm),
      Units.ext (by simpa using hy)⟩⟩

private noncomputable def padicUnitsMulEquivProd (p : ℕ) [Fact p.Prime] :
    ℚ_[p]ˣ ≃* Multiplicative ℤ × ℤ_[p]ˣ :=
  let π : ℚ_[p]ˣ := Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  let ι : ℤ_[p]ˣ →* ℚ_[p]ˣ := Units.map PadicInt.Coe.ringHom.toMonoidHom
  let f : Multiplicative ℤ × ℤ_[p]ˣ →* ℚ_[p]ˣ :=
    { toFun := fun ⟨k, u⟩ ↦ π ^ k.toAdd * ι u
      map_one' := by simp
      map_mul' := fun _ _ ↦ by simp only [toAdd_mul, zpow_add, map_mul]; ac_rfl }
  (MulEquiv.ofBijective f ⟨(injective_iff_map_eq_one f).mpr fun ⟨k, u⟩ hku ↦ by
      have hnu : ‖((u : ℤ_[p]) : ℚ_[p])‖ = 1 := by rw [← PadicInt.norm_def, PadicInt.norm_units]
      have hp1 : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
      have hvu : ((u : ℤ_[p]) : ℚ_[p]).valuation = 0 := by
        rw [Padic.norm_eq_zpow_neg_valuation (norm_ne_zero_iff.mp (hnu ▸ one_ne_zero))] at hnu
        have := (zpow_eq_one_iff_right₀ (by positivity) hp1.ne').mp hnu; omega
      have hcoe : (p : ℚ_[p]) ^ k.toAdd * ((u : ℤ_[p]) : ℚ_[p]) = 1 := by
        simpa [f, π, ι] using congrArg Units.val hku
      have hv := congrArg Padic.valuation hcoe
      rw [Padic.valuation_p_zpow_mul k.toAdd (by simp), hvu, add_zero, Padic.valuation_one] at hv
      obtain rfl : k = 1 := Multiplicative.toAdd.injective hv
      exact Prod.ext rfl (Units.ext (PadicInt.ext (by simpa using hcoe))),
    fun x ↦ let ⟨u, hu⟩ := Padic.exists_eq_zpow_valuation_mul x.ne_zero
      ⟨(Multiplicative.ofAdd (x : ℚ_[p]).valuation, u),
        Units.ext (by simpa [f, π, ι] using hu.symm)⟩⟩).symm

private lemma index_prod {G H : Type*} [CommGroup G] [CommGroup H] (A : Subgroup G)
    (B : Subgroup H) : (A.prod B).index = A.index * B.index := by
  let q := (QuotientGroup.mk' A).prodMap (QuotientGroup.mk' B)
  have hker : q.ker = A.prod B := by
    ext ⟨x, y⟩; simp [q, MonoidHom.mem_ker, Subgroup.mem_prod, QuotientGroup.eq_one_iff]
  rw [← hker, Subgroup.index_ker, q.range_eq_top_of_surjective
    ((QuotientGroup.mk'_surjective A).prodMap (QuotientGroup.mk'_surjective B)),
    Subgroup.card_top, Nat.card_prod]; rfl

private lemma index_powMonoidHom_multInt {n : ℕ} (hn : 1 ≤ n) :
    (powMonoidHom n : Multiplicative ℤ →* Multiplicative ℤ).range.index = n := by
  have : NeZero n := ⟨by omega⟩
  let φ : Multiplicative ℤ →* Multiplicative (ZMod n) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (x.toAdd : ZMod n)
      map_one' := by simp
      map_mul' := fun _ _ ↦ by simp }
  have hker : φ.ker = (powMonoidHom n : Multiplicative ℤ →* Multiplicative ℤ).range := by
    ext x; change Multiplicative.ofAdd (x.toAdd : ZMod n) = 1 ↔ x ∈ (powMonoidHom n).range
    rw [← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff, ZMod.intCast_zmod_eq_zero_iff_dvd,
      MonoidHom.mem_range]; simp only [powMonoidHom_apply]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨Multiplicative.ofAdd k,
        Multiplicative.toAdd.injective (by simp [hk, mul_comm])⟩,
      fun ⟨y, hy⟩ ↦ ⟨y.toAdd, by simp [← hy]⟩⟩
  rw [← hker, Subgroup.index_ker, φ.range_eq_top_of_surjective fun z ↦
    ⟨Multiplicative.ofAdd (Multiplicative.toAdd z).val, by simp [φ]⟩, Subgroup.card_top]
  exact (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod n)

private lemma index_powMonoidHom_multPadicInt {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    (powMonoidHom n : Multiplicative ℤ_[p] →* Multiplicative ℤ_[p]).range.index =
      p ^ padicValNat p n := by
  let I : Ideal ℤ_[p] := Ideal.span {(n : ℤ_[p])}
  let φ : Multiplicative ℤ_[p] →* Multiplicative (ℤ_[p] ⧸ I) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (Ideal.Quotient.mk I x.toAdd)
      map_one' := by simp
      map_mul' := fun _ _ ↦ by simp }
  have hker : φ.ker = (powMonoidHom n : Multiplicative ℤ_[p] →* Multiplicative ℤ_[p]).range := by
    ext x; change Multiplicative.ofAdd (Ideal.Quotient.mk I x.toAdd) = 1 ↔ _
    rw [← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton, MonoidHom.mem_range]; simp only [powMonoidHom_apply]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨Multiplicative.ofAdd y,
        Multiplicative.toAdd.injective (by simp [hy, nsmul_eq_mul])⟩,
      fun ⟨y, hy⟩ ↦ ⟨y.toAdd, by simp [← hy, nsmul_eq_mul]⟩⟩
  rw [← hker, Subgroup.index_ker, φ.range_eq_top_of_surjective fun z ↦
    let ⟨a, ha⟩ := Ideal.Quotient.mk_surjective z.toAdd
    ⟨Multiplicative.ofAdd a, Multiplicative.toAdd.injective ha⟩, Subgroup.card_top]
  simpa [I, PadicInt.valuation_natCast] using
    (Nat.card_congr (Multiplicative.toAdd : Multiplicative (ℤ_[p] ⧸ I) ≃ ℤ_[p] ⧸ I)).trans
      (PadicInt.natCard_quotient_span (Nat.cast_ne_zero.mpr (by omega)))

private lemma powMonoidHom_range_prod {G H : Type*} [CommGroup G] [CommGroup H] (n : ℕ) :
    (powMonoidHom n : G × H →* G × H).range =
      (powMonoidHom n : G →* G).range.prod (powMonoidHom n : H →* H).range := by
  ext ⟨a, b⟩
  exact ⟨fun ⟨⟨x, y⟩, h⟩ ↦ ⟨⟨x, (Prod.ext_iff.mp h).1⟩, ⟨y, (Prod.ext_iff.mp h).2⟩⟩,
    fun ⟨⟨x, h1⟩, ⟨y, h2⟩⟩ ↦ ⟨(x, y), Prod.ext h1 h2⟩⟩

private lemma index_powMonoidHom_cyclic {C : Type*} [CommGroup C] [IsCyclic C] [Finite C]
    (n : ℕ) : (powMonoidHom n : C →* C).range.index = Nat.gcd n (Nat.card C) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C)
  have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun x _ ↦ hg x
  have hord : orderOf g = Nat.card C := by rw [← Nat.card_zpowers, htop, Subgroup.card_top]
  have hrange : (powMonoidHom n : C →* C).range = Subgroup.zpowers (g ^ n) := by
    ext x; simp only [MonoidHom.mem_range, powMonoidHom_apply, Subgroup.mem_zpowers_iff]
    exact ⟨fun ⟨y, hy⟩ ↦ let ⟨k, hk⟩ := hg y
        ⟨k, by rw [← hy, ← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]⟩,
      fun ⟨k, hk⟩ ↦
        ⟨g ^ k, by rw [← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]⟩⟩
  have hmul := Subgroup.index_mul_card (powMonoidHom n : C →* C).range
  have hcard : Nat.card (powMonoidHom n : C →* C).range = Nat.card C / Nat.gcd n (Nat.card C) :=
    by rw [hrange, Nat.card_zpowers, orderOf_pow, hord, Nat.gcd_comm]
  rw [hcard] at hmul
  have hdvd : Nat.gcd n (Nat.card C) ∣ Nat.card C := Nat.gcd_dvd_right _ _
  exact Nat.eq_of_mul_eq_mul_right
    (Nat.div_pos (Nat.le_of_dvd Nat.card_pos hdvd) (Nat.gcd_pos_of_pos_right n Nat.card_pos))
    (hmul.trans (Nat.mul_div_cancel' hdvd).symm)

/-- Exact subgroup index of `(ℚ_[p]ˣ)^n` in `ℚ_[p]ˣ` for every prime `p` and `n ≥ 1`. -/
theorem index_padicPowerSubgroup {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    (padicPowerSubgroup p n).index =
      n * p ^ padicValNat p n * Nat.gcd n (Nat.totient (p ^ TauCeti.padicUnitsDepth p)) := by
  let G' := Multiplicative ℤ × (ZMod (p ^ TauCeti.padicUnitsDepth p))ˣ × Multiplicative ℤ_[p]
  let e : ℚ_[p]ˣ ≃* G' := (padicUnitsMulEquivProd p).trans
    (MulEquiv.prodCongr (MulEquiv.refl _) (TauCeti.padicIntUnitsEquivZModUnitsProd p).toMulEquiv)
  have hmap : (padicPowerSubgroup p n).map (e : ℚ_[p]ˣ →* G') =
      (powMonoidHom n).range.prod ((powMonoidHom n).range.prod (powMonoidHom n).range) := by
    rw [← powMonoidHom_range_prod, ← powMonoidHom_range_prod]; ext y
    simp only [padicPowerSubgroup, Subgroup.mem_map, MonoidHom.mem_range, powMonoidHom_apply]
    exact ⟨fun ⟨_, ⟨z, hz⟩, hxy⟩ ↦ ⟨e z, by simpa [← hz, map_pow] using hxy⟩,
      fun ⟨w, hw⟩ ↦ ⟨e.symm w ^ n, ⟨e.symm w, rfl⟩, by simpa [map_pow] using hw⟩⟩
  rw [← (padicPowerSubgroup p n).index_map_equiv e, show (padicPowerSubgroup p n).map ↑e =
    (padicPowerSubgroup p n).map (e : ℚ_[p]ˣ →* G') from rfl, hmap, index_prod, index_prod,
    index_powMonoidHom_multInt hn, index_powMonoidHom_multPadicInt hn]
  have : IsCyclic (ZMod (p ^ TauCeti.padicUnitsDepth p))ˣ := by
    by_cases hp2 : p = 2
    · subst hp2; rw [TauCeti.padicUnitsDepth_two]; exact ZMod.isCyclic_units_four
    · rw [TauCeti.padicUnitsDepth_of_ne_two hp2, pow_one]
      exact ZMod.isCyclic_units_prime Fact.out
  rw [index_powMonoidHom_cyclic n, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]; ring

/-- For odd primes `p ≠ 2` and `n ≥ 1`, `[(ℚ_[p]ˣ):(ℚ_[p]ˣ)^n] = n * p^{v_p(n)} * gcd(n, p-1)`. -/
theorem index_padicPowerSubgroup_odd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {n : ℕ} (hn : 1 ≤ n) :
    (padicPowerSubgroup p n).index = n * p ^ padicValNat p n * Nat.gcd n (p - 1) := by
  rw [index_padicPowerSubgroup hn, TauCeti.padicUnitsDepth_of_ne_two hp2, pow_one,
    Nat.totient_prime Fact.out]

/-- For `p = 2` and `n ≥ 1`, `[(ℚ_[2]ˣ) : (ℚ_[2]ˣ)^n] = n * 2^{v_2(n)} * gcd(n, 2)`. -/
theorem index_padicPowerSubgroup_two {n : ℕ} (hn : 1 ≤ n) :
    (padicPowerSubgroup 2 n).index = n * 2 ^ padicValNat 2 n * Nat.gcd n 2 := by
  rw [index_padicPowerSubgroup hn, TauCeti.padicUnitsDepth_two,
    show Nat.totient (2 ^ 2) = 2 by decide]

/-- `(ℚ_[p]ˣ)^n` has finite index in `ℚ_[p]ˣ` for every prime `p` and `n ≥ 1`. -/
theorem finiteIndex_padicPowerSubgroup {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    (padicPowerSubgroup p n).FiniteIndex := ⟨by
  rw [index_padicPowerSubgroup hn]
  have : 0 < p ^ padicValNat p n := pow_pos (Fact.out : p.Prime).pos _
  have : 0 < Nat.gcd n (Nat.totient (p ^ TauCeti.padicUnitsDepth p)) :=
    Nat.gcd_pos_of_pos_left _ (by omega)
  positivity⟩

/-- `(ℚ_[p]ˣ)^n` is open in `ℚ_[p]ˣ` for every prime `p` and `n ≥ 1`. -/
theorem isOpen_padicPowerSubgroup {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    IsOpen (padicPowerSubgroup p n : Set ℚ_[p]ˣ) :=
  (by ext x; simp [mem_padicPowerSubgroup_iff_macintyreNthPower hn] :
      Units.val ⁻¹' {x : ℚ_[p] | x ≠ 0 ∧ macintyreNthPower n x} =
        (padicPowerSubgroup p n : Set ℚ_[p]ˣ)) ▸
    (isOpen_macintyreNthPower_ne_zero hn).preimage Units.continuous_val

/-- `(ℚ_[p]ˣ)^n` is closed in `ℚ_[p]ˣ` for every prime `p` and `n ≥ 1`. -/
theorem isClosed_padicPowerSubgroup {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    IsClosed (padicPowerSubgroup p n : Set ℚ_[p]ˣ) :=
  (padicPowerSubgroup p n).isClosed_of_isOpen (isOpen_padicPowerSubgroup hn)

private lemma oddPrime_fourCosets {p : ℕ} [Fact p.Prime]
    (hidx : (padicPowerSubgroup p 2).index = 4) {u : ℕ} (hu : ¬ p ∣ u)
    (hnsq : ¬ IsSquare ((u : ℤ) : ZMod (p ^ 1))) :
    let uu := Units.mk0 (u : ℚ_[p]) (Nat.cast_ne_zero.mpr fun h ↦ hu (h ▸ dvd_zero p))
    let up := Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    let cosets : Fin 4 → ℚ_[p]ˣ := ![1, uu, up, up * uu]
    (∀ i j, i ≠ j → cosets i * (cosets j)⁻¹ ∉ padicPowerSubgroup p 2) ∧
    (∀ x : ℚ_[p]ˣ, ∃ i, x * (cosets i)⁻¹ ∈ padicPowerSubgroup p 2) := by
  intro uu up c
  have hnot_u : uu ∉ padicPowerSubgroup p 2 := fun h ↦
    Padic.not_isSquare_intCast_of_not_isSquare_zmod hnsq <| by
      obtain ⟨y, hy⟩ := (mem_padicPowerSubgroup_iff_macintyreNthPower (by decide)).mp h
      exact ⟨y, by simpa [uu, sq] using hy.symm⟩
  have hnot_u_inv : uu⁻¹ ∉ padicPowerSubgroup p 2 :=
    fun h ↦ hnot_u (by simpa using (padicPowerSubgroup p 2).inv_mem h)
  have hodd_val (x : ℚ_[p]ˣ) (hx : (x : ℚ_[p]).valuation % 2 ≠ 0) :
      x ∉ padicPowerSubgroup p 2 := fun ⟨y, hy⟩ ↦ by
    have hv := congrArg (fun z : ℚ_[p]ˣ ↦ (z : ℚ_[p]).valuation) hy
    rw [powMonoidHom_apply, Units.val_pow_eq_pow_val, Padic.valuation_pow] at hv; omega
  have hvu : (uu : ℚ_[p]).valuation = 0 := by
    have hu_unit : ‖(u : ℤ_[p])‖ = 1 := PadicInt.isUnit_iff.mp <|
      PadicInt.isUnit_natCast_of_coprime ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hu)
    have hnu : ‖(uu : ℚ_[p])‖ = 1 := by simpa [uu, PadicInt.norm_def] using hu_unit
    have hp1 : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    rw [Padic.norm_eq_zpow_neg_valuation uu.ne_zero] at hnu
    have := (zpow_eq_one_iff_right₀ (by positivity) hp1.ne').mp hnu; omega
  have hvp : (up : ℚ_[p]).valuation = 1 := Padic.valuation_p
  have hvpu : ((up * uu : ℚ_[p]ˣ) : ℚ_[p]).valuation = 1 := by
    rw [Units.val_mul, Padic.valuation_mul up.ne_zero uu.ne_zero, hvp, hvu, add_zero]
  have hval_diff (i j : Fin 4) : ((c i * (c j)⁻¹ : ℚ_[p]ˣ) : ℚ_[p]).valuation =
      (c i : ℚ_[p]).valuation - (c j : ℚ_[p]).valuation := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val,
      Padic.valuation_mul (c i).ne_zero (inv_ne_zero (c j).ne_zero),
      Padic.valuation_inv, sub_eq_add_neg]
  have hsep : ∀ i j : Fin 4, i ≠ j → c i * (c j)⁻¹ ∉ padicPowerSubgroup p 2 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij
    all_goals try (apply hodd_val; rw [hval_diff]; dsimp [c]; norm_num [hvu, hvp, hvpu]; done)
    · simpa [c] using hnot_u_inv
    · simpa [c] using hnot_u
    · simpa [c, mul_inv_rev, mul_left_comm] using hnot_u_inv
    · simpa [c, mul_inv_cancel_comm] using hnot_u
  have : (padicPowerSubgroup p 2).FiniteIndex := finiteIndex_padicPowerSubgroup (by decide)
  have : Fintype (ℚ_[p]ˣ ⧸ padicPowerSubgroup p 2) := Fintype.ofFinite _
  let f : Fin 4 → ℚ_[p]ˣ ⧸ padicPowerSubgroup p 2 := fun i ↦ QuotientGroup.mk (c i)
  have hsurj : Function.Surjective f := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun i j hij ↦ by
        by_contra hne; exact hsep i j hne (mul_comm (c i) (c j)⁻¹ ▸ QuotientGroup.eq.mp hij.symm),
      by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; exact hidx.symm⟩).2
  exact ⟨hsep, fun x ↦ let ⟨i, hi⟩ := hsurj (QuotientGroup.mk x)
    ⟨i, mul_comm (c i)⁻¹ x ▸ QuotientGroup.eq.mp hi⟩⟩

/-- **Finite-index square coset theorem (`ℚ_[p]ˣ`):**
for odd `p ≠ 2`, `(ℚ_[p]ˣ)^2` is clopen of index `4` with explicit cosets `{1, 2, p, 2p}` at
`p = 3, 5`; for `p = 2`, index `8`. -/
theorem padicSquares_openIndexFour_oddPrime_witness :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let cosets₃ : Fin 4 → ℚ_[3]ˣ :=
      ![1, Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num), Units.mk0 6 (by norm_num)]
    let cosets₅ : Fin 4 → ℚ_[5]ˣ :=
      ![1, Units.mk0 2 (by norm_num), Units.mk0 5 (by norm_num), Units.mk0 10 (by norm_num)]
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → (padicPowerSubgroup p 2).index = 4 ∧
        IsOpen (padicPowerSubgroup p 2 : Set ℚ_[p]ˣ) ∧
        IsClosed (padicPowerSubgroup p 2 : Set ℚ_[p]ˣ)) ∧
    (padicPowerSubgroup 2 2).index = 8 ∧
    ((∀ i j, i ≠ j → cosets₃ i * (cosets₃ j)⁻¹ ∉ padicPowerSubgroup 3 2) ∧
      (∀ x : ℚ_[3]ˣ, ∃ i, x * (cosets₃ i)⁻¹ ∈ padicPowerSubgroup 3 2)) ∧
    ((∀ i j, i ≠ j → cosets₅ i * (cosets₅ j)⁻¹ ∉ padicPowerSubgroup 5 2) ∧
      (∀ x : ℚ_[5]ˣ, ∃ i, x * (cosets₅ i)⁻¹ ∈ padicPowerSubgroup 5 2)) := by
  intro _ cosets₃ cosets₅
  have hodd : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → (padicPowerSubgroup p 2).index = 4 ∧
      IsOpen (padicPowerSubgroup p 2 : Set ℚ_[p]ˣ) ∧
      IsClosed (padicPowerSubgroup p 2 : Set ℚ_[p]ˣ) := fun p hp hp2 ↦ by
    have hidx : (padicPowerSubgroup p 2).index = 4 := by
      rw [index_padicPowerSubgroup_odd hp2 (by decide), Nat.padicValNat_def,
        multiplicity_eq_zero_of_not_dvd fun h ↦
          hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h)]
      obtain ⟨k, _⟩ := hp.out.eq_two_or_odd'.resolve_left hp2
      rw [pow_zero, mul_one, Nat.gcd_eq_left ⟨k, by omega⟩]
    exact ⟨hidx, isOpen_padicPowerSubgroup (by decide), isClosed_padicPowerSubgroup (by decide)⟩
  refine ⟨hodd, ?_, ?_, ?_⟩
  · rw [index_padicPowerSubgroup_two (by decide), Nat.padicValNat_def,
      Nat.multiplicity_self (by decide)]; norm_num
  · have h3 := oddPrime_fourCosets (p := 3) (hodd 3 (by decide)).1 (u := 2) (by decide) (by decide)
    dsimp only at h3
    have hc3 (i : Fin 4) : cosets₃ i =
        ![1, Units.mk0 ((2 : ℕ) : ℚ_[3]) (by norm_num),
          Units.mk0 ((3 : ℕ) : ℚ_[3]) (by norm_num),
          Units.mk0 ((3 : ℕ) : ℚ_[3]) (by norm_num) *
            Units.mk0 ((2 : ℕ) : ℚ_[3]) (by norm_num)] i := by
      (fin_cases i <;> apply Units.ext <;>
        simp only [cosets₃, Fin.reduceFinMk, Matrix.cons_val, Units.val_one, Units.val_mul,
          Units.val_mk0, Nat.cast_ofNat]); norm_num
    exact ⟨fun i j hij ↦ by simpa only [← hc3] using h3.1 i j hij,
      fun x ↦ let ⟨i, hi⟩ := h3.2 x; ⟨i, by simpa only [← hc3] using hi⟩⟩
  · have h5 := oddPrime_fourCosets (p := 5) (hodd 5 (by decide)).1 (u := 2) (by decide) (by decide)
    dsimp only at h5
    have hc5 (i : Fin 4) : cosets₅ i =
        ![1, Units.mk0 ((2 : ℕ) : ℚ_[5]) (by norm_num),
          Units.mk0 ((5 : ℕ) : ℚ_[5]) (by norm_num),
          Units.mk0 ((5 : ℕ) : ℚ_[5]) (by norm_num) *
            Units.mk0 ((2 : ℕ) : ℚ_[5]) (by norm_num)] i := by
      (fin_cases i <;> apply Units.ext <;>
        simp only [cosets₅, Fin.reduceFinMk, Matrix.cons_val, Units.val_one, Units.val_mul,
          Units.val_mk0, Nat.cast_ofNat]); norm_num
    exact ⟨fun i j hij ↦ by simpa only [← hc5] using h5.1 i j hij,
      fun x ↦ let ⟨i, hi⟩ := h5.2 x; ⟨i, by simpa only [← hc5] using hi⟩⟩

end SetTheory.ErdosRadoSelectiveMacint
