/-
Copyright (c) 2026 PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib Contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.SerreTateCompletion.GrossHopkinsPeriod
public import PaperLib.Algebra.Module.FormalGroupsModules.FrobeniusSeries
public import TauCeti.RingTheory.FormalGroup.Logarithm.Basic
public import TauCeti.RingTheory.PowerSeries.Radius
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import TauCeti.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Restricted
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Sharp `p`-adic Logarithm and Exponential Bounds for Height-2 Lubin–Tate Formal Groups

This module proves sharp `p`-adic valuation and norm bounds for the coefficients of the formal
logarithm `log_F(T)` and formal exponential `exp_F(T)` of any height-`2` Lubin–Tate formal group
law `F` over `ℤ_[p]`, determines the exact convergence radius `p ^ (-(1 / (p ^ 2 - 1)))` of
`exp_F(T)`, and bridges these estimates to `GrossHopkinsPeriod`.

## Main Results

* `subst_formalGroupHom_log`, `strictIso_log_eq`, `strictIso_exp_eq`: functoriality under formal
  group homomorphisms and strict isomorphisms.
* `heightTwo_formalLog_valuation_sharp`, `norm_heightTwo_formalLog_sharp`: sharp bounds
  `‖coeff n F.log‖ ≤ p ^ (Nat.log (p ^ 2) n)` and exactness at `n = p ^ (2 * k)`.
* `norm_ltLogCoeff_heightTwo_sharp`: uniform height-`2` bounds for deformed Gross–Hopkins
  logarithm coefficients over `‖u 0‖ ≤ p⁻¹`.
* `norm_heightTwo_formalExp_sharp`, `heightTwo_formalExp_convergence_radius`: sharp exponential
  coefficient bounds and exact convergence radius `p ^ (-(1 / (p ^ 2 - 1)))`.
* Closed `0`-binder evaluations over `ℚ_[2]` and `ℚ_[3]` and drop-one sharpness counterexamples.

## References

* J. Lubin and J. Tate, *Formal Complex Multiplication in Local Fields*, Ann. of Math. (2) 81
  (1965), no. 2, 380–387, MR0172878.
* N. M. Katz, *p-adic properties of modular schemes and modular forms*, Lecture Notes in Math. 350,
  Springer (1973), 69–190, MR0447119.
* B. H. Gross and M. J. Hopkins, *Equivariant vector bundles on the Lubin–Tate moduli space*,
  Contemp. Math. 158 (1994), 23–88, MR1263712.
-/

open scoped ENNReal NNReal PowerSeries
open Filter Topology

namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.SerreTateCompletion

public section

/-! ### Section 1: Height-2 Lubin–Tate Frobenius Series and Functional Equations -/

/-- `(p : ℤ_[p])` is a height-`2` Lubin–Tate uniformizer in `ℤ_[p]`. -/
instance padicInt_isLubinTateUniformizer_two (p : ℕ) [Fact p.Prime] :
    PaperLib.IsLubinTateUniformizer p 2 (p : ℤ_[p]) := by
  simpa only [one_mul] using (PaperLib.PadicInt.instIsLubinTateUniformizer p).mul_right 2

/-- The canonical height-`2` Frobenius series `f₀(T) = p T + T ^ (p ^ 2)` over `ℤ_[p]`. -/
@[expose] noncomputable def canonicalHeightTwoFrobenius (p : ℕ) [Fact p.Prime] :
    PaperLib.FrobeniusSeries p 2 (p : ℤ_[p]) :=
  PaperLib.FrobeniusSeries.polynomial p 2 (by decide) (p : ℤ_[p])

/-- The canonical ring homomorphism `ℤ_[p] →+* K` into a `ℚ_[p]`-algebra `K`. -/
@[expose] noncomputable def padicIntToField (p : ℕ) [Fact p.Prime] (K : Type*) [CommRing K]
    [Algebra ℚ_[p] K] : ℤ_[p] →+* K :=
  (algebraMap ℚ_[p] K).comp PadicInt.Coe.ringHom

/-- Evaluation of `padicIntToField p K` on a `p`-adic integer. -/
@[simp] theorem padicIntToField_apply (p : ℕ) [Fact p.Prime] (K : Type*) [CommRing K]
    [Algebra ℚ_[p] K] (x : ℤ_[p]) : padicIntToField p K x = algebraMap ℚ_[p] K (x : ℚ_[p]) := by
  rfl

private noncomputable abbrev canonicalF₀ (p : ℕ) [Fact p.Prime] : FormalGroup ℚ_[p] :=
  (canonicalHeightTwoFrobenius p).formalGroup.map PadicInt.Coe.ringHom

private noncomputable abbrev canonicalG (p : ℕ) [Fact p.Prime] : ℚ_[p]⟦X⟧ :=
  (p : ℚ_[p]) • (PowerSeries.X : ℚ_[p]⟦X⟧) + (PowerSeries.X : ℚ_[p]⟦X⟧) ^ p ^ 2

/-- Composing a formal group homomorphism `φ : F → G` with `log_G` scales `log_F` by `φ'(0)`:
`log_G(φ(T)) = φ'(0) · log_F(T)`. -/
theorem subst_formalGroupHom_log {R : Type*} [CommRing R] [Algebra ℚ R]
    {F G : FormalGroup R} (φ : TauCeti.FormalGroupHom F G) :
    PowerSeries.subst φ.toPowerSeries G.log = PowerSeries.coeff 1 φ.toPowerSeries • F.log := by
  have hcomp := (G.logHom.comp φ).toPowerSeries_eq_coeff_one_smul_log
  have h1 : PowerSeries.coeff 1 (G.logHom.comp φ).toPowerSeries =
      PowerSeries.coeff 1 φ.toPowerSeries := by
    rw [TauCeti.FormalGroupHom.comp_toPowerSeries, FormalGroup.logHom_toPowerSeries,
      PowerSeries.coeff_subst_eq_sum_range _ φ.zero_constantCoeff 1, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp [FormalGroup.constantCoeff_log, FormalGroup.coeff_one_log]
  rw [h1, TauCeti.FormalGroupHom.comp_toPowerSeries, FormalGroup.logHom_toPowerSeries] at hcomp
  exact hcomp

/-- A strict isomorphism `e : F ≃ G` of formal groups over a `ℚ`-algebra intertwines logarithms:
`log_F(T) = log_G(e(T))`. -/
theorem strictIso_log_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    {F G : FormalGroup R} (e : TauCeti.FormalGroupIso F G) [e.IsStrict] :
    F.log = PowerSeries.subst e.toHom.toPowerSeries G.log := by
  rw [subst_formalGroupHom_log e.toHom,
    TauCeti.FormalGroupIso.IsStrict.coeff_one (f := e), one_smul]

/-- A strict isomorphism `e : F ≃ G` of formal groups over a `ℚ`-algebra intertwines exponentials:
`exp_F(T) = e⁻¹(exp_G(T))`. -/
theorem strictIso_exp_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    {F G : FormalGroup R} (e : TauCeti.FormalGroupIso F G) [e.IsStrict] :
    F.exp = PowerSeries.subst G.exp e.invHom.toPowerSeries := by
  have hG : PowerSeries.HasSubst G.exp := .of_constantCoeff_zero' G.constantCoeff_exp
  have hto : PowerSeries.HasSubst e.toHom.toPowerSeries :=
    .of_constantCoeff_zero' e.toHom.zero_constantCoeff
  have hinv : PowerSeries.HasSubst e.invHom.toPowerSeries :=
    .of_constantCoeff_zero' e.invHom.zero_constantCoeff
  have he_sub : PowerSeries.HasSubst (PowerSeries.subst G.exp e.invHom.toPowerSeries) := by
    apply PowerSeries.HasSubst.of_constantCoeff_zero'
    rw [← PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.coeff_subst_eq_sum_range _ G.constantCoeff_exp 0]
    simp [e.invHom.zero_constantCoeff]
  refine (F.eq_exp_of_subst_log_eq_X he_sub ?_).symm
  rw [strictIso_log_eq e, PowerSeries.subst_comp_subst_apply hto he_sub,
    ← PowerSeries.subst_comp_subst_apply hinv hG, e.subst_invHom_toHom,
    PowerSeries.subst_X hG, G.subst_exp_log]

/-- Functional equation for the canonical height-`2` Lubin–Tate formal logarithm:
`log_{F₀}(p T + T ^ (p ^ 2)) = p · log_{F₀}(T)`. -/
theorem subst_canonicalHeightTwo_log (p : ℕ) [hp : Fact p.Prime] :
    let F₀ := (canonicalHeightTwoFrobenius p).formalGroup.map PadicInt.Coe.ringHom
    PowerSeries.subst ((p : ℚ_[p]) • PowerSeries.X + PowerSeries.X ^ p ^ 2) F₀.log =
      (p : ℚ_[p]) • F₀.log := by
  intro F₀
  let f₀ := canonicalHeightTwoFrobenius p
  let φ : TauCeti.FormalGroupHom F₀ F₀ :=
    (f₀.intertwineHom f₀ (p : ℤ_[p])).map PadicInt.Coe.ringHom
  have hφ : φ.toPowerSeries = (p : ℚ_[p]) • PowerSeries.X + PowerSeries.X ^ p ^ 2 := by
    simp only [φ, f₀, canonicalHeightTwoFrobenius, TauCeti.FormalGroupHom.map_toPowerSeries,
      PaperLib.FrobeniusSeries.intertwineHom_pi, PaperLib.FrobeniusSeries.polynomial_toPowerSeries,
      PowerSeries.smul_eq_C_mul, map_add, map_mul, PowerSeries.map_X, map_pow, map_natCast]
  have h1 : PowerSeries.coeff 1 φ.toPowerSeries = (p : ℚ_[p]) := by
    rw [hφ, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_one_X, smul_eq_mul, mul_one,
      PowerSeries.coeff_X_pow]
    have hlt : 1 < p ^ 2 := by have := hp.out.two_le; nlinarith
    simp [hlt.ne]
  have h := subst_formalGroupHom_log φ
  rw [h1, hφ] at h
  exact h

/-- Functional equation for the canonical height-`2` Lubin–Tate formal exponential:
`exp_{F₀}(p T) = p · exp_{F₀}(T) + exp_{F₀}(T) ^ (p ^ 2)`. -/
theorem subst_canonicalHeightTwo_exp (p : ℕ) [hp : Fact p.Prime] :
    let F₀ := (canonicalHeightTwoFrobenius p).formalGroup.map PadicInt.Coe.ringHom
    PowerSeries.subst ((p : ℚ_[p]) • PowerSeries.X) F₀.exp =
      (p : ℚ_[p]) • F₀.exp + F₀.exp ^ p ^ 2 := by
  intro F₀
  have hg : PowerSeries.constantCoeff (canonicalG p) = 0 := by
    simp [canonicalG, zero_pow (pow_ne_zero 2 hp.out.ne_zero)]
  have he_sub : PowerSeries.HasSubst F₀.exp := .of_constantCoeff_zero' F₀.constantCoeff_exp
  have hg_sub : PowerSeries.HasSubst (canonicalG p) := .of_constantCoeff_zero' hg
  have hlog := congrArg (PowerSeries.subst F₀.exp) (subst_canonicalHeightTwo_log p)
  change PowerSeries.subst F₀.exp (PowerSeries.subst (canonicalG p) F₀.log) =
    PowerSeries.subst F₀.exp ((p : ℚ_[p]) • F₀.log) at hlog
  rw [PowerSeries.subst_comp_subst_apply hg_sub he_sub, PowerSeries.subst_smul he_sub,
    F₀.subst_exp_log] at hlog
  have hge : PowerSeries.subst F₀.exp (canonicalG p) = (p : ℚ_[p]) • F₀.exp + F₀.exp ^ p ^ 2 := by
    simp [canonicalG, PowerSeries.subst_add he_sub, PowerSeries.subst_smul he_sub,
      PowerSeries.subst_pow he_sub, PowerSeries.subst_X he_sub]
  rw [hge] at hlog
  have hpe_sub : PowerSeries.HasSubst ((p : ℚ_[p]) • F₀.exp + F₀.exp ^ p ^ 2) := by
    apply PowerSeries.HasSubst.of_constantCoeff_zero'
    simp [F₀.constantCoeff_exp, zero_pow (pow_ne_zero 2 hp.out.ne_zero)]
  have hexp := congrArg (fun s ↦ PowerSeries.subst s F₀.exp) hlog
  rw [F₀.subst_subst_log_exp hpe_sub] at hexp
  exact hexp.symm

/-! ### Section 2: Sharp `p`-adic Logarithm Bounds -/

private lemma norm_sub_eq_max_of_ne {K : Type*} [SeminormedAddCommGroup K] [IsUltrametricDist K]
    {x y : K} (h : ‖x‖ ≠ ‖y‖) : ‖x - y‖ = max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simpa using h), norm_neg]

private lemma norm_sum_lt_of_forall_lt {ι K : Type*} [SeminormedAddCommGroup K]
    [IsUltrametricDist K] {s : Finset ι} {f : ι → K} {c : ℝ} (hc : 0 < c)
    (hf : ∀ i ∈ s, ‖f i‖ < c) : ‖∑ i ∈ s, f i‖ < c := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa
  · obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs f
    exact hle.trans_lt (hf i hi)

private lemma sub_one_dvd_pow_sub_one (q k : ℕ) : (q - 1) ∣ (q ^ k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    · obtain ⟨c, hc⟩ := ih
      refine ⟨q * c + 1, ?_⟩
      zify [hq, Nat.one_le_pow k q hq, Nat.one_le_pow (k + 1) q hq] at hc ⊢
      rw [pow_succ']; nlinarith

private lemma norm_padic_natCast_le_one (p : ℕ) [Fact p.Prime] (n : ℕ) : ‖(n : ℚ_[p])‖ ≤ 1 :=
  isUltrametricDist_iff_forall_norm_natCast_le_one.mp inferInstance n

private lemma norm_padic_p_pow_sub_p (p : ℕ) [hp : Fact p.Prime] {n : ℕ} (hn : 2 ≤ n) :
    ‖(p : ℚ_[p]) - (p : ℚ_[p]) ^ n‖ = (p : ℝ)⁻¹ := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hinv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (by linarith)
  have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hlt : ‖(p : ℚ_[p]) ^ n‖ < ‖(p : ℚ_[p])‖ := by
    rw [norm_pow, Padic.norm_p]
    exact (pow_le_pow_of_le_one hinv_pos.le hinv_lt.le hn).trans_lt
      (by rw [pow_two]; simpa only [mul_one] using mul_lt_mul_of_pos_left hinv_lt hinv_pos)
  rw [norm_sub_eq_max_of_ne (ne_of_gt hlt), max_eq_left hlt.le, Padic.norm_p]

private lemma coeff_pow_canonicalG (p : ℕ) [Fact p.Prime] (m n : ℕ) :
    PowerSeries.coeff n (canonicalG p ^ m) =
      ∑ j ∈ Finset.range (m + 1),
        if m - j + p ^ 2 * j = n then (m.choose j : ℚ_[p]) * (p : ℚ_[p]) ^ (m - j) else 0 := by
  rw [canonicalG, add_comm, add_pow, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm : ((PowerSeries.X : ℚ_[p]⟦X⟧) ^ p ^ 2) ^ j *
      ((p : ℚ_[p]) • (PowerSeries.X : ℚ_[p]⟦X⟧)) ^ (m - j) * (m.choose j : ℚ_[p]⟦X⟧) =
      ((m.choose j : ℚ_[p]) * (p : ℚ_[p]) ^ (m - j)) •
        (PowerSeries.X : ℚ_[p]⟦X⟧) ^ (m - j + p ^ 2 * j) := by
    rw [smul_pow, ← pow_mul, mul_smul_comm, ← pow_add, add_comm (p ^ 2 * j) (m - j),
      PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul,
      show (m.choose j : ℚ_[p]⟦X⟧) = PowerSeries.C (m.choose j : ℚ_[p]) by simp, map_mul]; ring
  rw [hterm, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow, smul_eq_mul]
  by_cases h : m - j + p ^ 2 * j = n <;> simp [h, Ne.symm]

private lemma coeff_canonicalG_pow_self (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    PowerSeries.coeff n (canonicalG p ^ n) = (p : ℚ_[p]) ^ n := by
  rw [coeff_pow_canonicalG, Finset.sum_eq_single 0]
  · simp
  · intro j hj hne
    have hjm : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h4j : 4 * j ≤ p ^ 2 * j := Nat.mul_le_mul_right j (by have := hp.out.two_le; nlinarith)
    have hgt : n < n - j + p ^ 2 * j := by omega
    simp [hgt.ne']
  · simp

private lemma canonical_log_recurrence (p : ℕ) [hp : Fact p.Prime] (n : ℕ) (hn : 2 ≤ n) :
    ((p : ℚ_[p]) - (p : ℚ_[p]) ^ n) * PowerSeries.coeff n (canonicalF₀ p).log =
      ∑ m ∈ Finset.Ico 1 n,
        PowerSeries.coeff m (canonicalF₀ p).log * PowerSeries.coeff n (canonicalG p ^ m) := by
  have hg : PowerSeries.constantCoeff (canonicalG p) = 0 := by
    simp [canonicalG, zero_pow (pow_ne_zero 2 hp.out.ne_zero)]
  have h := congrArg (PowerSeries.coeff n) (subst_canonicalHeightTwo_log p)
  change PowerSeries.coeff n (PowerSeries.subst (canonicalG p) (canonicalF₀ p).log) =
    PowerSeries.coeff n ((p : ℚ_[p]) • (canonicalF₀ p).log) at h
  rw [PowerSeries.coeff_subst_eq_sum_range _ hg n, PowerSeries.coeff_smul, smul_eq_mul,
    Finset.sum_range_succ, coeff_canonicalG_pow_self,
    show Finset.range n = insert 0 (Finset.Ico 1 n) by ext m; simp; omega,
    Finset.sum_insert (by simp)] at h
  simp only [smul_eq_mul, PowerSeries.coeff_zero_eq_constantCoeff,
    (canonicalF₀ p).constantCoeff_log, zero_mul, zero_add] at h
  linear_combination -h

private lemma norm_coeff_pow_canonicalG_le_inv (p : ℕ) [hp : Fact p.Prime] {m n : ℕ}
    (hne : p ^ 2 * m ≠ n) :
    ‖PowerSeries.coeff n (canonicalG p ^ m)‖ ≤ (p : ℝ)⁻¹ := by
  rw [coeff_pow_canonicalG]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (inv_nonneg.mpr hp_pos.le)
    fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  split_ifs with heq
  · have hpos : 1 ≤ m - j := by
      rcases eq_or_lt_of_le hjm with rfl | hlt
      · exact absurd (by omega) hne
      · omega
    rw [norm_mul, norm_pow, Padic.norm_p]
    have h2 : (p : ℝ)⁻¹ ^ (m - j) ≤ (p : ℝ)⁻¹ := by
      simpa only [pow_one] using pow_le_pow_of_le_one (inv_nonneg.mpr hp_pos.le)
        (inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_lt.le)) hpos
    simpa only [one_mul] using
      mul_le_mul (norm_padic_natCast_le_one p (m.choose j)) h2 (by positivity) zero_le_one
  · simp [inv_nonneg.mpr hp_pos.le]

private lemma coeff_pow_canonicalG_mul_self (p : ℕ) [hp : Fact p.Prime] (m : ℕ) :
    PowerSeries.coeff (p ^ 2 * m) (canonicalG p ^ m) = 1 := by
  rw [coeff_pow_canonicalG, Finset.sum_eq_single m]
  · simp
  · intro j hj hne
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hq : 4 ≤ p ^ 2 := by have := hp.out.two_le; nlinarith
    have hsub : p ^ 2 * m = p ^ 2 * (m - j) + p ^ 2 * j := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hjm]
    have hpos : 0 < m - j := by omega
    have hlt : m - j + p ^ 2 * j < p ^ 2 * m := by nlinarith
    simp [hlt.ne]
  · simp

/-- Sharp upper bound on the `p`-adic norm of the `n`-th coefficient of the canonical height-`2`
Lubin–Tate formal logarithm: `‖coeff n F₀.log‖ ≤ p ^ (Nat.log (p ^ 2) n)` for all `n ≥ 1`. -/
theorem norm_canonicalHeightTwo_log_le (p : ℕ) [hp : Fact p.Prime] :
    let F₀ := (canonicalHeightTwoFrobenius p).formalGroup.map PadicInt.Coe.ringHom
    ∀ n : ℕ, 1 ≤ n → ‖PowerSeries.coeff n F₀.log‖ ≤ (p : ℝ) ^ (Nat.log (p ^ 2) n) := by
  change ∀ n : ℕ, 1 ≤ n → ‖PowerSeries.coeff n (canonicalF₀ p).log‖ ≤ (p : ℝ) ^ (Nat.log (p ^ 2) n)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
    have hq1 : 1 < p ^ 2 := by have := hp.out.two_le; nlinarith
    rcases eq_or_lt_of_le hn with rfl | hgt
    · simp [(canonicalF₀ p).coeff_one_log]
    · have hrec := congrArg norm (canonical_log_recurrence p n hgt)
      rw [norm_mul, norm_padic_p_pow_sub_p p hgt] at hrec
      have hsum_le : ‖∑ m ∈ Finset.Ico 1 n,
            PowerSeries.coeff m (canonicalF₀ p).log * PowerSeries.coeff n (canonicalG p ^ m)‖ ≤
            (p : ℝ) ^ (Nat.log (p ^ 2) n) * (p : ℝ)⁻¹ := by
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun m hm ↦ ?_
        obtain ⟨hm1, hmn⟩ := Finset.mem_Ico.mp hm
        have ihm := ih m hmn hm1; rw [norm_mul]
        by_cases hdiv : p ^ 2 * m = n
        · have hlog : Nat.log (p ^ 2) (p ^ 2 * m) = Nat.log (p ^ 2) m + 1 := by
            rw [mul_comm, Nat.log_mul_base hq1 (by omega)]
          rw [← hdiv, coeff_pow_canonicalG_mul_self, norm_one, mul_one, hlog, pow_succ,
            mul_inv_cancel_right₀ hp_pos.ne']; exact ihm
        · exact (mul_le_mul ihm (norm_coeff_pow_canonicalG_le_inv p hdiv) (norm_nonneg _)
            (by positivity)).trans (mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ hp1.le (Nat.log_mono_right hmn.le)) (by positivity))
      rw [← hrec] at hsum_le
      nlinarith [mul_le_mul_of_nonneg_left hsum_le hp_pos.le,
        mul_inv_cancel_left₀ hp_pos.ne' ‖PowerSeries.coeff n (canonicalF₀ p).log‖,
        mul_inv_cancel_right₀ hp_pos.ne' ((p : ℝ) ^ Nat.log (p ^ 2) n)]

/-- Exact `p`-adic norm of the `p ^ (2 * k)`-th coefficient of the canonical height-`2` Lubin–Tate
formal logarithm: `‖coeff (p ^ (2 * k)) F₀.log‖ = p ^ k` for every `k : ℕ`. -/
theorem norm_canonicalHeightTwo_log_pow_two_mul (p : ℕ) [hp : Fact p.Prime] :
    let F₀ := (canonicalHeightTwoFrobenius p).formalGroup.map PadicInt.Coe.ringHom
    ∀ k : ℕ, ‖PowerSeries.coeff (p ^ (2 * k)) F₀.log‖ = (p : ℝ) ^ k := by
  change ∀ k : ℕ, ‖PowerSeries.coeff (p ^ (2 * k)) (canonicalF₀ p).log‖ = (p : ℝ) ^ k
  intro k
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hq1 : 1 < p ^ 2 := by have := hp.out.two_le; nlinarith
  induction k with
  | zero => simp [(canonicalF₀ p).coeff_one_log]
  | succ k ih =>
    have hpow_eq : p ^ (2 * (k + 1)) = p ^ 2 * p ^ (2 * k) := by
      rw [mul_add, mul_one, pow_add, mul_comm]
    have h1pk : 1 ≤ p ^ (2 * k) := Nat.one_le_pow _ _ hp.out.pos
    have hge2 : 2 ≤ p ^ (2 * (k + 1)) := by
      have : 4 ≤ p ^ 2 := by have := hp.out.two_le; nlinarith
      nlinarith
    have hrec := canonical_log_recurrence p (p ^ (2 * (k + 1))) hge2
    have hm₀_mem : p ^ (2 * k) ∈ Finset.Ico 1 (p ^ (2 * (k + 1))) :=
      Finset.mem_Ico.mpr ⟨h1pk, by rw [hpow_eq]; nlinarith⟩
    rw [← Finset.add_sum_erase _ _ hm₀_mem] at hrec
    have hmain : ‖PowerSeries.coeff (p ^ (2 * k)) (canonicalF₀ p).log *
        PowerSeries.coeff (p ^ (2 * (k + 1))) (canonicalG p ^ p ^ (2 * k))‖ = (p : ℝ) ^ k := by
      rw [hpow_eq, coeff_pow_canonicalG_mul_self, mul_one]; exact ih
    have hrest : ‖∑ m ∈ (Finset.Ico 1 (p ^ (2 * (k + 1)))).erase (p ^ (2 * k)),
        PowerSeries.coeff m (canonicalF₀ p).log *
          PowerSeries.coeff (p ^ (2 * (k + 1))) (canonicalG p ^ m)‖ < (p : ℝ) ^ k := by
      refine norm_sum_lt_of_forall_lt (by positivity) fun m hm ↦ ?_
      obtain ⟨hm_ne, hm_ico⟩ := Finset.mem_erase.mp hm
      obtain ⟨hm1, hmlt⟩ := Finset.mem_Ico.mp hm_ico
      have hne_mul : p ^ 2 * m ≠ p ^ (2 * (k + 1)) := fun heq ↦
        hm_ne (Nat.eq_of_mul_eq_mul_left (by positivity) (hpow_eq ▸ heq))
      have hlog_le : Nat.log (p ^ 2) m ≤ k := Nat.lt_succ_iff.mp <|
        (Nat.log_lt_iff_lt_pow hq1 (by omega)).mpr (by simpa [← pow_mul] using hmlt)
      rw [norm_mul]
      exact (mul_le_mul ((norm_canonicalHeightTwo_log_le p m hm1).trans
        (pow_le_pow_right₀ hp1.le hlog_le)) (norm_coeff_pow_canonicalG_le_inv p hne_mul)
        (norm_nonneg _) (by positivity)).trans_lt (by
          simpa only [mul_one] using mul_lt_mul_of_pos_left (inv_lt_one_of_one_lt₀ hp1)
            (show (0 : ℝ) < (p : ℝ) ^ k by positivity))
    have hnorm_eq := congrArg norm hrec
    rw [norm_mul, norm_padic_p_pow_sub_p p hge2,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hmain]; exact ne_of_gt hrest),
      hmain, max_eq_left hrest.le] at hnorm_eq
    have hmul := congrArg ((p : ℝ) * ·) hnorm_eq
    rw [mul_inv_cancel_left₀ hp_pos.ne', ← pow_succ'] at hmul; exact hmul

private lemma norm_coeff_pow_le_one_of_int {p : ℕ} [Fact p.Prime] (ψ : ℤ_[p]⟦X⟧) (m r : ℕ) :
    ‖PowerSeries.coeff r ((ψ.map PadicInt.Coe.ringHom) ^ m)‖ ≤ 1 := by
  rw [← map_pow, PowerSeries.coeff_map]; exact PadicInt.norm_le_one _

private lemma coeff_pow_lt_zero_and_self {R : Type*} [CommRing R]
    {ψ : R⟦X⟧} (h0 : PowerSeries.constantCoeff ψ = 0) :
    ∀ m : ℕ, (∀ r < m, PowerSeries.coeff r (ψ ^ m) = 0) ∧
      PowerSeries.coeff m (ψ ^ m) = (PowerSeries.coeff 1 ψ) ^ m := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    constructor
    · intro r hr
      rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hsum : x.1 + x.2 = r := Finset.mem_antidiagonal.mp hx
      by_cases hx2 : x.2 = 0
      · rw [hx2, PowerSeries.coeff_zero_eq_constantCoeff, h0, mul_zero]
      · rw [ih.1 x.1 (by omega), zero_mul]
    · rw [pow_succ, pow_succ, PowerSeries.coeff_mul, Finset.sum_eq_single (m, 1)]
      · rw [ih.2]
      · rintro ⟨a, b⟩ hx hne
        have hsum : a + b = m + 1 := Finset.mem_antidiagonal.mp hx
        by_cases hb : b = 0
        · rw [hb, PowerSeries.coeff_zero_eq_constantCoeff, h0, mul_zero]
        · have ha : a < m := by
            by_contra hge
            have : a = m ∧ b = 1 := by omega
            exact hne (Prod.ext this.1 this.2)
          rw [ih.1 a ha, zero_mul]
      · intro h; exact absurd (Finset.mem_antidiagonal.mpr (rfl : m + 1 = m + 1)) h

/-- **Sharp `p`-adic valuation and norm bounds for height-`2` Lubin–Tate formal logarithms**
(Lubin–Tate 1965; Katz 1973; Gross–Hopkins 1994).

For every height-`2` Lubin–Tate Frobenius series `f` over `ℤ_[p]` with associated formal group law
`F = f.formalGroup.map PadicInt.Coe.ringHom` over `ℚ_[p]`:
1. `‖coeff n F.log‖ ≤ p ^ (Nat.log (p ^ 2) n)` for all `n ≥ 1`.
2. `-(Nat.log (p ^ 2) n : ℤ) ≤ (coeff n F.log).valuation` whenever `n ≥ 1` and `coeff n F.log ≠ 0`.
3. Exact sharpness along `n = p ^ (2 * k)`: `‖coeff (p ^ (2 * k)) F.log‖ = p ^ k`,
   `coeff (p ^ (2 * k)) F.log ≠ 0`, and `(coeff (p ^ (2 * k)) F.log).valuation = -(k : ℤ)`. -/
theorem heightTwo_formalLog_valuation_sharp (p : ℕ) [hp : Fact p.Prime]
    (f : PaperLib.FrobeniusSeries p 2 (p : ℤ_[p])) :
    let F := f.formalGroup.map PadicInt.Coe.ringHom
    (∀ n : ℕ, 1 ≤ n → ‖PowerSeries.coeff n F.log‖ ≤ (p : ℝ) ^ (Nat.log (p ^ 2) n)) ∧
    (∀ n : ℕ, 1 ≤ n → PowerSeries.coeff n F.log ≠ 0 →
      -(Nat.log (p ^ 2) n : ℤ) ≤ (PowerSeries.coeff n F.log).valuation) ∧
    (∀ k : ℕ,
      ‖PowerSeries.coeff (p ^ (2 * k)) F.log‖ = (p : ℝ) ^ k ∧
      PowerSeries.coeff (p ^ (2 * k)) F.log ≠ 0 ∧
      (PowerSeries.coeff (p ^ (2 * k)) F.log).valuation = -(k : ℤ)) := by
  intro F
  let eInt := (canonicalHeightTwoFrobenius p).strictIso f
  let eQp := eInt.map PadicInt.Coe.ringHom
  let ψInt := eInt.toHom.toPowerSeries
  let ψ := ψInt.map PadicInt.Coe.ringHom
  have hψ_eq : eQp.toHom.toPowerSeries = ψ := by
    simp [eQp, ψ, ψInt, TauCeti.FormalGroupHom.map_toPowerSeries]
  have hlog_eq : F.log = PowerSeries.subst ψ (canonicalF₀ p).log := by
    simpa [hψ_eq] using strictIso_log_eq eQp
  have hψ0 : PowerSeries.constantCoeff ψ = 0 := hψ_eq ▸ eQp.toHom.zero_constantCoeff
  have hψ1 : PowerSeries.coeff 1 ψ = 1 :=
    hψ_eq ▸ TauCeti.FormalGroupIso.IsStrict.coeff_one (f := eQp)
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hq1 : 1 < p ^ 2 := by have := hp.out.two_le; nlinarith
  have hupper : ∀ n : ℕ, 1 ≤ n → ‖PowerSeries.coeff n F.log‖ ≤ (p : ℝ) ^ (Nat.log (p ^ 2) n) := by
    intro n hn
    rw [hlog_eq, PowerSeries.coeff_subst_eq_sum_range _ hψ0 n]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun m hm ↦ ?_
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp [(canonicalF₀ p).constantCoeff_log]
    · rw [smul_eq_mul, norm_mul]
      have h1 := (norm_canonicalHeightTwo_log_le p m hmpos).trans (pow_le_pow_right₀ hp1.le
        (Nat.log_mono_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))))
      simpa only [mul_one] using
        mul_le_mul h1 (norm_coeff_pow_le_one_of_int ψInt m n) (norm_nonneg _) (by positivity)
  have hsharp : ∀ k : ℕ, ‖PowerSeries.coeff (p ^ (2 * k)) F.log‖ = (p : ℝ) ^ k := by
    intro k
    rw [hlog_eq, PowerSeries.coeff_subst_eq_sum_range _ hψ0 (p ^ (2 * k)), Finset.sum_range_succ]
    have hmain : ‖PowerSeries.coeff (p ^ (2 * k)) (canonicalF₀ p).log •
        PowerSeries.coeff (p ^ (2 * k)) (ψ ^ (p ^ (2 * k)))‖ = (p : ℝ) ^ k := by
      rw [smul_eq_mul, (coeff_pow_lt_zero_and_self hψ0 (p ^ (2 * k))).2, hψ1, one_pow, mul_one]
      exact norm_canonicalHeightTwo_log_pow_two_mul p k
    have hrest : ‖∑ m ∈ Finset.range (p ^ (2 * k)),
        PowerSeries.coeff m (canonicalF₀ p).log • PowerSeries.coeff (p ^ (2 * k)) (ψ ^ m)‖ <
        (p : ℝ) ^ k := by
      refine norm_sum_lt_of_forall_lt (by positivity) fun m hm ↦ ?_
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · rw [PowerSeries.coeff_zero_eq_constantCoeff, (canonicalF₀ p).constantCoeff_log,
          zero_smul, norm_zero]; positivity
      · have hlog_lt : Nat.log (p ^ 2) m < k := (Nat.log_lt_iff_lt_pow hq1 (by omega)).mpr
          (by simpa [← pow_mul] using Finset.mem_range.mp hm)
        rw [smul_eq_mul, norm_mul]
        exact (mul_le_mul (norm_canonicalHeightTwo_log_le p m hmpos)
          (norm_coeff_pow_le_one_of_int ψInt m (p ^ (2 * k))) (norm_nonneg _)
          (by positivity)).trans_lt (by rw [mul_one]; exact pow_lt_pow_right₀ hp1 hlog_lt)
    rw [add_comm,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hmain]; exact ne_of_gt hrest),
      hmain, max_eq_left hrest.le]
  refine ⟨hupper, fun n hn hne ↦ ?_, fun k ↦ ?_⟩
  · have hle := hupper n hn
    rw [Padic.norm_eq_zpow_neg_valuation hne, ← zpow_natCast (p : ℝ)] at hle
    have := (zpow_le_zpow_iff_right₀ hp1).mp hle; omega
  · have hnorm := hsharp k
    have hne : PowerSeries.coeff (p ^ (2 * k)) F.log ≠ 0 := fun hz ↦ by
      rw [hz, norm_zero] at hnorm; exact absurd hnorm.symm (by positivity)
    have hval : (PowerSeries.coeff (p ^ (2 * k)) F.log).valuation = -(k : ℤ) := by
      rw [Padic.norm_eq_zpow_neg_valuation hne, ← zpow_natCast (p : ℝ)] at hnorm
      have := (zpow_right_inj₀ (by positivity) hp1.ne').mp hnorm; omega
    exact ⟨hnorm, hne, hval⟩

private lemma formalGroup_map_padicIntToField (p : ℕ) [Fact p.Prime]
    {K : Type*} [CommRing K] [Algebra ℚ_[p] K]
    (f : PaperLib.FrobeniusSeries p 2 (p : ℤ_[p])) :
    f.formalGroup.map (padicIntToField p K) =
      (f.formalGroup.map PadicInt.Coe.ringHom).map (algebraMap ℚ_[p] K) := by
  apply FormalGroup.ext
  simp [padicIntToField, FormalGroup.map_toPowerSeries, MvPowerSeries.map_map]

/-- Sharp height-`2` Lubin–Tate formal logarithm norm bounds over any normed extension
`K / ℚ_[p]`. -/
theorem norm_heightTwo_formalLog_sharp (p : ℕ) [Fact p.Prime]
    {K : Type*} [NormedField K] [Algebra ℚ K] [NormedAlgebra ℚ_[p] K]
    (f : PaperLib.FrobeniusSeries p 2 (p : ℤ_[p])) :
    let F := f.formalGroup.map (padicIntToField p K)
    (∀ n : ℕ, 1 ≤ n → ‖PowerSeries.coeff n F.log‖ ≤ (p : ℝ) ^ (Nat.log (p ^ 2) n)) ∧
    (∀ k : ℕ, ‖PowerSeries.coeff (p ^ (2 * k)) F.log‖ = (p : ℝ) ^ k) := by
  intro F
  have hlog : F.log = (f.formalGroup.map PadicInt.Coe.ringHom).log.map (algebraMap ℚ_[p] K) := by
    rw [show F = _ from formalGroup_map_padicIntToField p f, FormalGroup.map_log]
  obtain ⟨hupper, _, hsharp⟩ := heightTwo_formalLog_valuation_sharp p f
  refine ⟨fun n hn ↦ ?_, fun k ↦ ?_⟩
  · rw [hlog, PowerSeries.coeff_map, norm_algebraMap' K]; exact hupper n hn
  · rw [hlog, PowerSeries.coeff_map, norm_algebraMap' K]; exact (hsharp k).1

/-! ### Section 3: Bridge to Deformed Gross–Hopkins Logarithm Coefficients -/

/-- Sharp uniform norm bounds for the height-`2` deformed Lubin–Tate logarithm coefficients
`ltLogCoeff p (ltDeformationGen 2 u)` over the closed disc `‖u 0‖ ≤ p⁻¹`. -/
theorem norm_ltLogCoeff_heightTwo_sharp (p : ℕ) [hp : Fact p.Prime]
    {K : Type*} [NormedField K] [IsUltrametricDist K] [Algebra ℚ K] [NormedAlgebra ℚ_[p] K]
    (u : Fin 1 → K) (hu : ‖u 0‖ ≤ (p : ℝ)⁻¹) :
    (∀ n : ℕ, ‖ltLogCoeff p (ltDeformationGen 2 u) n‖ ≤ (p : ℝ) ^ (n / 2)) ∧
    (∀ k : ℕ, ‖ltLogCoeff p (ltDeformationGen 2 u) (2 * k)‖ = (p : ℝ) ^ k) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hnorm_p : ‖(p : K)‖ = (p : ℝ)⁻¹ := by
    rw [show (p : K) = algebraMap ℚ_[p] K (p : ℚ_[p]) by simp, norm_algebraMap' K, Padic.norm_p]
  have hboth : ∀ n : ℕ,
      ‖ltLogCoeff p (ltDeformationGen 2 u) n‖ ≤ (p : ℝ) ^ (n / 2) ∧
      (Even n → ‖ltLogCoeff p (ltDeformationGen 2 u) n‖ = (p : ℝ) ^ (n / 2)) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      match n with
      | 0 => simp [ltLogCoeff_zero]
      | 1 =>
        refine ⟨?_, fun hev ↦ absurd hev (by decide)⟩
        rw [ltLogCoeff_one, ltDeformationGen_of_lt (h := 2) u (by omega) (by omega),
          Algebra.smul_def, map_inv₀, map_natCast, norm_mul, norm_inv, hnorm_p, inv_inv]
        simpa using mul_le_mul_of_nonneg_left hu hp_pos.le
      | n + 2 =>
        have hrec := ltLogCoeff_ltDeformationGen_rec p (h := 2) (by omega) u (n := n + 2) (by omega)
        rw [Fin.sum_univ_one] at hrec
        simp only [Fin.val_zero, zero_add, Nat.add_sub_cancel,
          show n + 2 - 1 = n + 1 by omega] at hrec
        have ih0 := ih n (by omega); have ih1 := ih (n + 1) (by omega)
        have hinv_le : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1.le
        have hpow_ge : 1 ≤ p ^ (n + 1) := Nat.one_le_pow _ _ hp.out.pos
        have hterm2_le : ‖ltLogCoeff p (ltDeformationGen 2 u) (n + 1) * u 0 ^ p ^ (n + 1)‖ ≤
            (p : ℝ) ^ ((n + 1) / 2) * (p : ℝ)⁻¹ ^ (p ^ (n + 1)) := by
          rw [norm_mul, norm_pow]
          exact mul_le_mul ih1.1 (pow_le_pow_left₀ (norm_nonneg _) hu _)
            (by positivity) (by positivity)
        have hdiv_step : (n + 2) / 2 = n / 2 + 1 := by omega
        constructor
        · have h1 : (p : ℝ) ^ ((n + 1) / 2) ≤ (p : ℝ) ^ (n / 2 + 1) :=
            pow_le_pow_right₀ hp1.le (by omega)
          have h2 : (p : ℝ)⁻¹ ^ (p ^ (n + 1)) ≤ (p : ℝ)⁻¹ := by
            simpa only [pow_one] using pow_le_pow_of_le_one (by positivity) hinv_le hpow_ge
          have hterm2_bound : ‖ltLogCoeff p (ltDeformationGen 2 u) (n + 1) *
              u 0 ^ p ^ (n + 1)‖ ≤ (p : ℝ) ^ (n / 2) :=
            hterm2_le.trans <| (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq
              (by rw [pow_succ, mul_inv_cancel_right₀ hp_pos.ne'])
          have hnorm_rec := congrArg norm hrec
          rw [norm_mul, hnorm_p] at hnorm_rec
          have hle : (p : ℝ)⁻¹ * ‖ltLogCoeff p (ltDeformationGen 2 u) (n + 2)‖ ≤
              (p : ℝ) ^ (n / 2) :=
            hnorm_rec ▸ (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih0.1 hterm2_bound)
          have hmul := mul_le_mul_of_nonneg_left hle hp_pos.le
          rw [mul_inv_cancel_left₀ hp_pos.ne', ← pow_succ', ← hdiv_step] at hmul; exact hmul
        · intro hev
          have hev_n : Even n := by rcases hev with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
          have hdiv_eq : (n + 1) / 2 = n / 2 := by rcases hev_n with ⟨m, rfl⟩; omega
          have hterm1 : ‖ltLogCoeff p (ltDeformationGen 2 u) n‖ = (p : ℝ) ^ (n / 2) := ih0.2 hev_n
          have hterm2_lt : ‖ltLogCoeff p (ltDeformationGen 2 u) (n + 1) *
              u 0 ^ p ^ (n + 1)‖ < (p : ℝ) ^ (n / 2) := by
            refine hterm2_le.trans_lt ?_; rw [hdiv_eq]
            simpa only [mul_one] using mul_lt_mul_of_pos_left
              (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp1) (by omega)) (by positivity)
          have hnorm_rec := congrArg norm hrec
          rw [norm_mul, hnorm_p,
            IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
              (by rw [hterm1]; exact ne_of_gt hterm2_lt),
            hterm1, max_eq_left hterm2_lt.le] at hnorm_rec
          have hmul := congrArg ((p : ℝ) * ·) hnorm_rec
          rw [mul_inv_cancel_left₀ hp_pos.ne', ← pow_succ', ← hdiv_step] at hmul; exact hmul
  refine ⟨fun n ↦ (hboth n).1, fun k ↦ ?_⟩
  simpa [Nat.mul_div_cancel_left k (by decide : 0 < 2)] using (hboth (2 * k)).2 ⟨k, by omega⟩

/-! ### Section 4: Sharp `p`-adic Exponential Bounds and Convergence Radius -/

private lemma canonical_exp_recurrence (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ((p : ℚ_[p]) ^ n - (p : ℚ_[p])) * PowerSeries.coeff n (canonicalF₀ p).exp =
      PowerSeries.coeff n ((canonicalF₀ p).exp ^ p ^ 2) := by
  have h := congrArg (PowerSeries.coeff n) (subst_canonicalHeightTwo_exp p)
  change PowerSeries.coeff n (PowerSeries.subst ((p : ℚ_[p]) • PowerSeries.X) (canonicalF₀ p).exp) =
    PowerSeries.coeff n ((p : ℚ_[p]) • (canonicalF₀ p).exp + (canonicalF₀ p).exp ^ p ^ 2) at h
  have hpx : PowerSeries.constantCoeff ((p : ℚ_[p]) • (PowerSeries.X : ℚ_[p]⟦X⟧)) = 0 := by simp
  rw [PowerSeries.coeff_subst_eq_sum_range _ hpx n, map_add, PowerSeries.coeff_smul,
    smul_eq_mul] at h
  have hsum : ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k (canonicalF₀ p).exp •
        PowerSeries.coeff n (((p : ℚ_[p]) • PowerSeries.X) ^ k) =
      (p : ℚ_[p]) ^ n * PowerSeries.coeff n (canonicalF₀ p).exp := by
    rw [Finset.sum_eq_single n]
    · simp [smul_pow, mul_comm]
    · intro k _ hne
      rw [smul_pow, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow]
      simp [Ne.symm hne]
    · intro hnot; exact absurd (Finset.self_mem_range_succ n) hnot
  rw [hsum] at h
  linear_combination h

private lemma coeff_canonicalHeightTwo_exp_pow_eq_zero_of_not_form (p : ℕ) [hp : Fact p.Prime] :
    ∀ n : ℕ, (∀ j : ℕ, n ≠ 1 + (p ^ 2 - 1) * j) → PowerSeries.coeff n (canonicalF₀ p).exp = 0 := by
  intro n
  have hq : 4 ≤ p ^ 2 := by have := hp.out.two_le; nlinarith
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hnot
    match n with
    | 0 => simp [PowerSeries.coeff_zero_eq_constantCoeff]
    | 1 => exact absurd (show 1 = 1 + (p ^ 2 - 1) * 0 by omega) (hnot 0)
    | n + 2 =>
      have hne : (p : ℚ_[p]) ^ (n + 2) - (p : ℚ_[p]) ≠ 0 := fun h0 ↦ by
        have hnorm := norm_padic_p_pow_sub_p p (n := n + 2) (by omega)
        rw [show (p : ℚ_[p]) - (p : ℚ_[p]) ^ (n + 2) = 0 by linear_combination -h0,
          norm_zero] at hnorm
        exact absurd hnorm.symm (inv_ne_zero (by exact_mod_cast hp.out.ne_zero))
      have hrec := canonical_exp_recurrence p (n + 2)
      suffices hpow : PowerSeries.coeff (n + 2) ((canonicalF₀ p).exp ^ p ^ 2) = 0 by
        rw [hpow] at hrec; exact (mul_eq_zero.mp hrec).resolve_left hne
      have haux : ∀ k : ℕ, 1 ≤ k → ∀ m : ℕ, m + 1 < (n + 2) + k →
          (∀ j : ℕ, m ≠ k + (p ^ 2 - 1) * j) →
          PowerSeries.coeff m ((canonicalF₀ p).exp ^ k) = 0 := by
        intro k hk; induction k with
        | zero => omega
        | succ k ihk =>
          intro m hmlt hnotm
          rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · rw [pow_one]; exact ih m (by omega) hnotm
          · rw [pow_succ, PowerSeries.coeff_mul]
            refine Finset.sum_eq_zero fun x hx ↦ ?_
            have hsum := Finset.mem_antidiagonal.mp hx
            by_cases hx2 : x.2 = 0
            · rw [hx2, PowerSeries.coeff_zero_eq_constantCoeff, (canonicalF₀ p).constantCoeff_exp,
                mul_zero]
            · by_cases hx1 : x.1 < k
              · rw [(coeff_pow_lt_zero_and_self (canonicalF₀ p).constantCoeff_exp k).1 x.1 hx1,
                  zero_mul]
              · by_cases h1 : ∃ j₁, x.1 = k + (p ^ 2 - 1) * j₁
                · by_cases h2 : ∃ j₂, x.2 = 1 + (p ^ 2 - 1) * j₂
                  · rcases h1 with ⟨j₁, hj₁⟩; rcases h2 with ⟨j₂, hj₂⟩
                    exact absurd (show m = k + 1 + (p ^ 2 - 1) * (j₁ + j₂) by nlinarith)
                      (hnotm (j₁ + j₂))
                  · push Not at h2; rw [ih x.2 (by omega) h2, mul_zero]
                · push Not at h1; rw [ihk hkpos x.1 (by omega) h1, zero_mul]
      refine haux (p ^ 2) (by omega) (n + 2) (by omega) fun j hj ↦ hnot (j + 1) ?_
      have : (p ^ 2 - 1) * (j + 1) = (p ^ 2 - 1) * j + (p ^ 2 - 1) := by ring
      omega

/-- Every coefficient of the canonical height-`2` Lubin–Tate formal exponential at an index
`n = 0` or `n ≢ 1 (mod p ^ 2 - 1)` vanishes identically. -/
theorem coeff_canonicalHeightTwo_exp_eq_zero_of_not_dvd (p : ℕ) [hp : Fact p.Prime] {n : ℕ}
    (h0 : n = 0 ∨ ¬ (p ^ 2 - 1) ∣ (n - 1)) :
    let F₀ := (canonicalHeightTwoFrobenius p).formalGroup.map PadicInt.Coe.ringHom
    PowerSeries.coeff n F₀.exp = 0 := by
  change PowerSeries.coeff n (canonicalF₀ p).exp = 0
  rcases h0 with rfl | hndvd
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · exact coeff_canonicalHeightTwo_exp_pow_eq_zero_of_not_form p n fun j hj ↦ hndvd ⟨j, by omega⟩

private lemma coeff_canonicalHeightTwo_exp_pow_eq_zero_of_not_form_all (p : ℕ) [hp : Fact p.Prime] :
    ∀ k : ℕ, 1 ≤ k → ∀ m : ℕ, (∀ j : ℕ, m ≠ k + (p ^ 2 - 1) * j) →
      PowerSeries.coeff m ((canonicalF₀ p).exp ^ k) = 0 := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ihk =>
    intro m hnotm
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rw [pow_one]; exact coeff_canonicalHeightTwo_exp_pow_eq_zero_of_not_form p m hnotm
    · rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
      by_cases h1 : ∃ j₁, x.1 = k + (p ^ 2 - 1) * j₁
      · by_cases h2 : ∃ j₂, x.2 = 1 + (p ^ 2 - 1) * j₂
        · rcases h1 with ⟨j₁, hj₁⟩; rcases h2 with ⟨j₂, hj₂⟩
          exact absurd (show m = k + 1 + (p ^ 2 - 1) * (j₁ + j₂) by nlinarith) (hnotm (j₁ + j₂))
        · push Not at h2
          rw [coeff_canonicalHeightTwo_exp_pow_eq_zero_of_not_form p x.2 h2, mul_zero]
      · push Not at h1; rw [ihk hkpos x.1 h1, zero_mul]

private noncomputable def renormExpSeries (p : ℕ) [Fact p.Prime] : ℚ_[p]⟦X⟧ :=
  PowerSeries.mk fun j ↦
    (p : ℚ_[p]) ^ j * PowerSeries.coeff (1 + (p ^ 2 - 1) * j) (canonicalF₀ p).exp

private lemma renormExpSeries_pow_coeff (p : ℕ) [hp : Fact p.Prime] :
    ∀ k : ℕ, 1 ≤ k → ∀ r : ℕ,
      (p : ℚ_[p]) ^ r * PowerSeries.coeff (k + (p ^ 2 - 1) * r) ((canonicalF₀ p).exp ^ k) =
        PowerSeries.coeff r ((renormExpSeries p) ^ k) := by
  intro k hk
  have hq : 4 ≤ p ^ 2 := by have := hp.out.two_le; nlinarith
  induction k with
  | zero => omega
  | succ k ihk =>
    intro r
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp [renormExpSeries, pow_one]
    · rw [pow_succ (canonicalF₀ p).exp, pow_succ (renormExpSeries p), PowerSeries.coeff_mul,
        PowerSeries.coeff_mul, Finset.mul_sum]
      let ι : ℕ × ℕ → ℕ × ℕ := fun y ↦ (k + (p ^ 2 - 1) * y.1, 1 + (p ^ 2 - 1) * y.2)
      have hfilter :
          ∑ x ∈ Finset.antidiagonal (k + 1 + (p ^ 2 - 1) * r), (p : ℚ_[p]) ^ r *
            (PowerSeries.coeff x.1 ((canonicalF₀ p).exp ^ k) *
              PowerSeries.coeff x.2 (canonicalF₀ p).exp) =
          ∑ x ∈ Finset.image ι (Finset.antidiagonal r), (p : ℚ_[p]) ^ r *
            (PowerSeries.coeff x.1 ((canonicalF₀ p).exp ^ k) *
              PowerSeries.coeff x.2 (canonicalF₀ p).exp) := by
        symm
        refine Finset.sum_subset (fun x hx ↦ ?_) (fun x hx hnot ↦ ?_)
        · rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
          have := Finset.mem_antidiagonal.mp hy
          exact Finset.mem_antidiagonal.mpr (by dsimp [ι]; nlinarith)
        · have hxr := Finset.mem_antidiagonal.mp hx
          by_cases h1 : ∃ j₁, x.1 = k + (p ^ 2 - 1) * j₁
          · by_cases h2 : ∃ j₂, x.2 = 1 + (p ^ 2 - 1) * j₂
            · rcases h1 with ⟨j₁, hj₁⟩; rcases h2 with ⟨j₂, hj₂⟩
              have hsumj : j₁ + j₂ = r :=
                Nat.eq_of_mul_eq_mul_left (show 0 < p ^ 2 - 1 by omega) (by linarith)
              exact absurd (Finset.mem_image.mpr ⟨(j₁, j₂), Finset.mem_antidiagonal.mpr hsumj,
                by ext <;> simp [ι, hj₁, hj₂]⟩) hnot
            · push Not at h2
              rw [coeff_canonicalHeightTwo_exp_pow_eq_zero_of_not_form p x.2 h2, mul_zero, mul_zero]
          · push Not at h1
            rw [coeff_canonicalHeightTwo_exp_pow_eq_zero_of_not_form_all p k hkpos x.1 h1,
              zero_mul, mul_zero]
      rw [hfilter, Finset.sum_image]
      · refine Finset.sum_congr rfl fun y hy ↦ ?_
        rw [← Finset.mem_antidiagonal.mp hy, pow_add]
        have heq : ((p : ℚ_[p]) ^ y.1 * (p : ℚ_[p]) ^ y.2) *
              (PowerSeries.coeff (k + (p ^ 2 - 1) * y.1) ((canonicalF₀ p).exp ^ k) *
                PowerSeries.coeff (1 + (p ^ 2 - 1) * y.2) (canonicalF₀ p).exp) =
            ((p : ℚ_[p]) ^ y.1 *
              PowerSeries.coeff (k + (p ^ 2 - 1) * y.1) ((canonicalF₀ p).exp ^ k)) *
            ((p : ℚ_[p]) ^ y.2 *
              PowerSeries.coeff (1 + (p ^ 2 - 1) * y.2) (canonicalF₀ p).exp) := by ring
        rw [heq, ihk hkpos y.1]; simp [renormExpSeries]
      · intro y₁ _ y₂ _ heq; simp only [ι, Prod.mk.injEq] at heq
        exact Prod.ext (Nat.eq_of_mul_eq_mul_left (show 0 < p ^ 2 - 1 by omega) (by omega))
          (Nat.eq_of_mul_eq_mul_left (show 0 < p ^ 2 - 1 by omega) (by omega))

private lemma renormExpSeries_rec (p : ℕ) [hp : Fact p.Prime] {j : ℕ} (hj : 1 ≤ j) :
    ((p : ℚ_[p]) ^ ((p ^ 2 - 1) * j) - 1) * PowerSeries.coeff j (renormExpSeries p) =
      PowerSeries.coeff (j - 1) ((renormExpSeries p) ^ p ^ 2) := by
  have hq : 4 ≤ p ^ 2 := by have := hp.out.two_le; nlinarith
  have hind : p ^ 2 + (p ^ 2 - 1) * (j - 1) = 1 + (p ^ 2 - 1) * j := by
    have : (p ^ 2 - 1) * (j - 1) + (p ^ 2 - 1) = (p ^ 2 - 1) * j := by
      rw [← mul_add_one, Nat.sub_add_cancel hj]
    omega
  have hrec := congrArg ((p : ℚ_[p]) ^ (j - 1) * ·)
    (canonical_exp_recurrence p (1 + (p ^ 2 - 1) * j))
  rw [show (p : ℚ_[p]) ^ (j - 1) * PowerSeries.coeff (1 + (p ^ 2 - 1) * j)
    ((canonicalF₀ p).exp ^ p ^ 2) = PowerSeries.coeff (j - 1) ((renormExpSeries p) ^ p ^ 2) from
    hind ▸ renormExpSeries_pow_coeff p (p ^ 2) (by omega) (j - 1)] at hrec
  rw [← hrec]; simp only [renormExpSeries, PowerSeries.coeff_mk]
  have hp1 : (p : ℚ_[p]) ^ (j - 1) * (p : ℚ_[p]) = (p : ℚ_[p]) ^ j := by
    rw [← pow_succ, Nat.sub_add_cancel hj]
  have hp2 : (p : ℚ_[p]) ^ (j - 1) * (p : ℚ_[p]) ^ (1 + (p ^ 2 - 1) * j) =
      (p : ℚ_[p]) ^ j * (p : ℚ_[p]) ^ ((p ^ 2 - 1) * j) := by
    rw [pow_add, pow_one, ← mul_assoc, hp1]
  linear_combination (PowerSeries.coeff (1 + (p ^ 2 - 1) * j) (canonicalF₀ p).exp) * (hp1 - hp2)

private lemma norm_coeff_pow_le_one_of_le (p : ℕ) [Fact p.Prime] (G : ℚ_[p]⟦X⟧) :
    ∀ k m : ℕ, (∀ i ≤ m, ‖PowerSeries.coeff i G‖ ≤ 1) →
      ‖PowerSeries.coeff m (G ^ k)‖ ≤ 1 := by
  intro k; induction k with
  | zero => intro m _; rw [pow_zero, PowerSeries.coeff_one]; split_ifs <;> simp
  | succ k ihk =>
    intro m hG; rw [pow_succ, PowerSeries.coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x hx ↦ ?_
    have := Finset.mem_antidiagonal.mp hx; rw [norm_mul]
    simpa only [mul_one] using mul_le_mul (ihk x.1 fun i hi ↦ hG i (by omega))
      (hG x.2 (by omega)) (norm_nonneg _) zero_le_one

private lemma norm_renormExpSeries_le_one (p : ℕ) [hp : Fact p.Prime] (j : ℕ) :
    ‖PowerSeries.coeff j (renormExpSeries p)‖ ≤ 1 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hq : 4 ≤ p ^ 2 := by have := hp.out.two_le; nlinarith
  induction j using Nat.strongRecOn with
  | ind j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [renormExpSeries, FormalGroup.coeff_one_exp]
    · have hrec := congrArg norm (renormExpSeries_rec p hj)
      have hlt : ‖(p : ℚ_[p]) ^ ((p ^ 2 - 1) * j)‖ < ‖(1 : ℚ_[p])‖ := by
        rw [norm_pow, Padic.norm_p, norm_one]
        exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp1)
          (Nat.mul_ne_zero (by omega) hj.ne')
      have hsub : ‖(p : ℚ_[p]) ^ ((p ^ 2 - 1) * j) - 1‖ = 1 := by
        rw [norm_sub_eq_max_of_ne (ne_of_lt hlt), max_eq_right hlt.le, norm_one]
      rw [norm_mul, hsub, one_mul] at hrec; rw [hrec]
      exact norm_coeff_pow_le_one_of_le p _ (p ^ 2) (j - 1) (fun i hi ↦ ih i (by omega))

private lemma zmod_powerSeries_pow_sq_coeff (p : ℕ) [hp : Fact p.Prime]
    (G : (ZMod p)⟦X⟧) (m : ℕ) :
    PowerSeries.coeff (p ^ 2 * m) (G ^ p ^ 2) = PowerSeries.coeff m G := by
  have hne : p ≠ 0 := hp.out.ne_zero
  have h1 : G ^ p = G.expand p hne := by
    simpa [ZMod.card] using (FiniteField.PowerSeries.expand_card (K := ZMod p) G).symm
  have h2 : G ^ p ^ 2 = (G.expand p hne).expand p hne := by
    rw [pow_two, pow_mul, h1]
    simpa [ZMod.card] using
      (FiniteField.PowerSeries.expand_card (K := ZMod p) (G.expand p hne)).symm
  rw [h2, pow_two, mul_assoc, PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul]

private noncomputable def renormExpIntCoeff (p : ℕ) [Fact p.Prime] (j : ℕ) : ℤ_[p] :=
  ⟨PowerSeries.coeff j (renormExpSeries p), norm_renormExpSeries_le_one p j⟩

private lemma norm_renormExpSeries_geom_eq_one (p : ℕ) [hp : Fact p.Prime] (r : ℕ) :
    ‖PowerSeries.coeff ((p ^ (2 * r) - 1) / (p ^ 2 - 1)) (renormExpSeries p)‖ = 1 := by
  have hq : 4 ≤ p ^ 2 := by have := hp.out.two_le; nlinarith
  let GInt : ℤ_[p]⟦X⟧ := PowerSeries.mk (renormExpIntCoeff p)
  have hGInt_coeff : ∀ j : ℕ, PowerSeries.coeff j GInt = renormExpIntCoeff p j := fun j ↦
    PowerSeries.coeff_mk j (renormExpIntCoeff p)
  have hGInt_map : GInt.map PadicInt.Coe.ringHom = renormExpSeries p := by
    ext j; rw [PowerSeries.coeff_map, hGInt_coeff]; rfl
  let GBar : (ZMod p)⟦X⟧ := GInt.map PadicInt.toZMod
  have hGBar0 : PowerSeries.coeff 0 GBar = 1 := by
    have h0 : PowerSeries.coeff 0 GInt = 1 := Subtype.ext (by
      rw [hGInt_coeff]; change PowerSeries.coeff 0 (renormExpSeries p) = 1
      simp [renormExpSeries, FormalGroup.coeff_one_exp])
    simp [GBar, PowerSeries.coeff_map, h0]
  have hGBar_rec : ∀ j : ℕ, 1 ≤ j →
      PowerSeries.coeff j GBar = - PowerSeries.coeff (j - 1) (GBar ^ p ^ 2) := by
    intro j hj
    have hint : ((p : ℤ_[p]) ^ ((p ^ 2 - 1) * j) - 1) * PowerSeries.coeff j GInt =
        PowerSeries.coeff (j - 1) (GInt ^ p ^ 2) := by
      apply Subtype.ext
      have hcast := renormExpSeries_rec p hj
      have hpow : PowerSeries.coeff (j - 1) ((renormExpSeries p) ^ p ^ 2) =
          PadicInt.Coe.ringHom (PowerSeries.coeff (j - 1) (GInt ^ p ^ 2)) := by
        rw [← PowerSeries.coeff_map, map_pow (PowerSeries.map PadicInt.Coe.ringHom), hGInt_map]
      have hj_val : ((PowerSeries.coeff j GInt : ℤ_[p]) : ℚ_[p]) =
          PowerSeries.coeff j (renormExpSeries p) := by rw [hGInt_coeff]; rfl
      have hpow' : ((PowerSeries.coeff (j - 1) (GInt ^ p ^ 2) : ℤ_[p]) : ℚ_[p]) =
          PowerSeries.coeff (j - 1) ((renormExpSeries p) ^ p ^ 2) := hpow.symm
      push_cast; rw [hj_val, hpow']; exact hcast
    have hmod := congrArg PadicInt.toZMod hint
    have hpow_z : PadicInt.toZMod ((p : ℤ_[p]) ^ ((p ^ 2 - 1) * j)) = 0 := by
      rw [map_pow, map_natCast, ZMod.natCast_self, zero_pow (Nat.mul_ne_zero (by omega) (by omega))]
    have hpow_bar : PadicInt.toZMod (PowerSeries.coeff (j - 1) (GInt ^ p ^ 2)) =
        PowerSeries.coeff (j - 1) (GBar ^ p ^ 2) := by rw [← PowerSeries.coeff_map, map_pow]
    rw [map_mul, map_sub, hpow_z, map_one, zero_sub, neg_one_mul, hpow_bar] at hmod
    rw [show PowerSeries.coeff j GBar = PadicInt.toZMod (PowerSeries.coeff j GInt) by
      simp [GBar, PowerSeries.coeff_map]]
    exact neg_eq_iff_eq_neg.mp hmod
  have hgeom_val : ∀ k : ℕ,
      PowerSeries.coeff ((p ^ (2 * k) - 1) / (p ^ 2 - 1)) GBar = (-1 : ZMod p) ^ k := by
    intro k
    induction k with
    | zero => simpa using hGBar0
    | succ k ihk =>
      have hdvd : (p ^ 2 - 1) ∣ (p ^ (2 * k) - 1) := by
        rw [pow_mul]; exact sub_one_dvd_pow_sub_one (p ^ 2) k
      have hstep_idx : (p ^ (2 * (k + 1)) - 1) / (p ^ 2 - 1) =
          1 + p ^ 2 * ((p ^ (2 * k) - 1) / (p ^ 2 - 1)) := by
        obtain ⟨c, hc⟩ := hdvd
        have hpos : 0 < p ^ 2 - 1 := by omega
        have h1le : 1 ≤ p ^ (2 * k) := Nat.one_le_pow _ _ hp.out.pos
        have hnext : p ^ (2 * (k + 1)) - 1 = (p ^ 2 - 1) * (1 + p ^ 2 * c) := by
          have hpow : p ^ (2 * (k + 1)) = p ^ 2 * p ^ (2 * k) := by
            rw [mul_add, mul_one, pow_add, mul_comm]
          have hpk : p ^ (2 * k) = (p ^ 2 - 1) * c + 1 := by omega
          rw [hpow]; have hprod : 1 ≤ p ^ 2 * p ^ (2 * k) := by nlinarith
          zify [h1le, show 1 ≤ p ^ 2 by omega, hprod] at hpk ⊢; nlinarith
        rw [hc, Nat.mul_div_cancel_left c hpos, hnext, Nat.mul_div_cancel_left _ hpos]
      rw [hstep_idx, hGBar_rec _ (by omega), Nat.add_sub_cancel_left,
        zmod_powerSeries_pow_sq_coeff, ihk, pow_succ']; ring
  have hne_zmod : PadicInt.toZMod
      (PowerSeries.coeff ((p ^ (2 * r) - 1) / (p ^ 2 - 1)) GInt) ≠ 0 := by
    rw [show PadicInt.toZMod (PowerSeries.coeff ((p ^ (2 * r) - 1) / (p ^ 2 - 1)) GInt) =
      (-1 : ZMod p) ^ r by simpa [GBar, PowerSeries.coeff_map] using hgeom_val r]
    intro h0
    have hsq : ((-1 : ZMod p) ^ r) * ((-1 : ZMod p) ^ r) = 1 := by rw [← mul_pow]; simp
    rw [h0, zero_mul] at hsq; exact zero_ne_one hsq
  refine le_antisymm (norm_renormExpSeries_le_one p _) (le_of_not_gt fun hlt ↦ hne_zmod ?_)
  have hlt_int : ‖PowerSeries.coeff ((p ^ (2 * r) - 1) / (p ^ 2 - 1)) GInt‖ < 1 := by
    rw [hGInt_coeff]; exact hlt
  exact RingHom.mem_ker.mp <| by
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
    exact (PadicInt.norm_lt_one_iff_dvd _).mp hlt_int

private lemma norm_canonicalHeightTwo_exp_pow_le (p : ℕ) [hp : Fact p.Prime] :
    ∀ m : ℕ, 1 ≤ m → ∀ n : ℕ,
      ‖PowerSeries.coeff n ((canonicalF₀ p).exp ^ m)‖ ≤ (p : ℝ) ^ ((n - m) / (p ^ 2 - 1)) := by
  intro m hm n
  have hq : 4 ≤ p ^ 2 := by have := hp.out.two_le; nlinarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  by_cases hform : ∃ r : ℕ, n = m + (p ^ 2 - 1) * r
  · rcases hform with ⟨r, rfl⟩
    rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left r (by omega)]
    have hrel := congrArg norm (renormExpSeries_pow_coeff p m hm r)
    rw [norm_mul, norm_pow, Padic.norm_p] at hrel
    have hG_le : ‖PowerSeries.coeff r ((renormExpSeries p) ^ m)‖ ≤ 1 :=
      norm_coeff_pow_le_one_of_le p (renormExpSeries p) m r
        (fun i _ ↦ norm_renormExpSeries_le_one p i)
    rw [← hrel] at hG_le
    have hmul := mul_le_mul_of_nonneg_left hG_le (show (0 : ℝ) ≤ (p : ℝ) ^ r by positivity)
    have hlhs : (p : ℝ) ^ r * ((p : ℝ)⁻¹ ^ r *
        ‖PowerSeries.coeff (m + (p ^ 2 - 1) * r) ((canonicalF₀ p).exp ^ m)‖) =
        ‖PowerSeries.coeff (m + (p ^ 2 - 1) * r) ((canonicalF₀ p).exp ^ m)‖ := by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hp_pos.ne', one_pow, one_mul]
    rw [hlhs, mul_one] at hmul; exact hmul
  · push Not at hform
    rw [coeff_canonicalHeightTwo_exp_pow_eq_zero_of_not_form_all p m hm n hform, norm_zero]
    positivity

/-- Sharp upper bound on the `p`-adic norm of the `n`-th coefficient of the canonical height-`2`
Lubin–Tate formal exponential: `‖coeff n F₀.exp‖ ≤ p ^ ((n - 1) / (p ^ 2 - 1))`. -/
theorem norm_canonicalHeightTwo_exp_le (p : ℕ) [Fact p.Prime] :
    let F₀ := (canonicalHeightTwoFrobenius p).formalGroup.map PadicInt.Coe.ringHom
    ∀ n : ℕ, ‖PowerSeries.coeff n F₀.exp‖ ≤ (p : ℝ) ^ ((n - 1) / (p ^ 2 - 1)) := by
  change ∀ n : ℕ, ‖PowerSeries.coeff n (canonicalF₀ p).exp‖ ≤ (p : ℝ) ^ ((n - 1) / (p ^ 2 - 1))
  intro n; simpa only [pow_one] using norm_canonicalHeightTwo_exp_pow_le p 1 le_rfl n

/-- Exact `p`-adic norm of the `p ^ (2 * r)`-th coefficient of the canonical height-`2`
Lubin–Tate formal exponential:
`‖coeff (p ^ (2 * r)) F₀.exp‖ = p ^ ((p ^ (2 * r) - 1) / (p ^ 2 - 1))`. -/
theorem norm_canonicalHeightTwo_exp_pow_two_mul (p : ℕ) [hp : Fact p.Prime] :
    let F₀ := (canonicalHeightTwoFrobenius p).formalGroup.map PadicInt.Coe.ringHom
    ∀ r : ℕ, ‖PowerSeries.coeff (p ^ (2 * r)) F₀.exp‖ =
      (p : ℝ) ^ ((p ^ (2 * r) - 1) / (p ^ 2 - 1)) := by
  change ∀ r : ℕ, ‖PowerSeries.coeff (p ^ (2 * r)) (canonicalF₀ p).exp‖ =
    (p : ℝ) ^ ((p ^ (2 * r) - 1) / (p ^ 2 - 1))
  intro r
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hdvd : (p ^ 2 - 1) ∣ (p ^ (2 * r) - 1) := by
    rw [pow_mul]; exact sub_one_dvd_pow_sub_one (p ^ 2) r
  let j := (p ^ (2 * r) - 1) / (p ^ 2 - 1)
  have hj_eq : 1 + (p ^ 2 - 1) * j = p ^ (2 * r) := by
    have hmul : (p ^ 2 - 1) * j = p ^ (2 * r) - 1 := Nat.mul_div_cancel' hdvd
    have h1 : 1 ≤ p ^ (2 * r) := Nat.one_le_pow _ _ hp.out.pos
    omega
  have hnorm1 := norm_renormExpSeries_geom_eq_one p r
  rw [renormExpSeries, PowerSeries.coeff_mk, hj_eq, norm_mul, norm_pow, Padic.norm_p] at hnorm1
  have hmul := congrArg ((p : ℝ) ^ j * ·) hnorm1
  have hlhs : (p : ℝ) ^ j * ((p : ℝ)⁻¹ ^ j * ‖PowerSeries.coeff (p ^ (2 * r)) (canonicalF₀ p).exp‖)
      = ‖PowerSeries.coeff (p ^ (2 * r)) (canonicalF₀ p).exp‖ := by
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hp_pos.ne', one_pow, one_mul]
  rw [hlhs, mul_one] at hmul; exact hmul

/-- Sharp `p`-adic norm bounds for the formal exponential `exp_F(T)` of any height-`2` Lubin–Tate
formal group `F` over any normed extension `K / ℚ_[p]`. -/
theorem norm_heightTwo_formalExp_sharp (p : ℕ) [hp : Fact p.Prime]
    {K : Type*} [NormedField K] [Algebra ℚ K] [NormedAlgebra ℚ_[p] K]
    (f : PaperLib.FrobeniusSeries p 2 (p : ℤ_[p])) :
    let F := f.formalGroup.map (padicIntToField p K)
    (∀ n : ℕ, ‖PowerSeries.coeff n F.exp‖ ≤ (p : ℝ) ^ ((n - 1) / (p ^ 2 - 1))) ∧
    (∀ r : ℕ, ‖PowerSeries.coeff (p ^ (2 * r)) F.exp‖ =
      (p : ℝ) ^ ((p ^ (2 * r) - 1) / (p ^ 2 - 1))) := by
  intro F
  let FQp := f.formalGroup.map PadicInt.Coe.ringHom
  have hexp_map : F.exp = FQp.exp.map (algebraMap ℚ_[p] K) := by
    rw [show F = FQp.map (algebraMap ℚ_[p] K) from formalGroup_map_padicIntToField p f,
      FormalGroup.map_exp]
  suffices hQp :
      (∀ n : ℕ, ‖PowerSeries.coeff n FQp.exp‖ ≤ (p : ℝ) ^ ((n - 1) / (p ^ 2 - 1))) ∧
      (∀ r : ℕ, ‖PowerSeries.coeff (p ^ (2 * r)) FQp.exp‖ =
        (p : ℝ) ^ ((p ^ (2 * r) - 1) / (p ^ 2 - 1))) by
    refine ⟨fun n ↦ ?_, fun r ↦ ?_⟩
    · rw [hexp_map, PowerSeries.coeff_map, norm_algebraMap' K]; exact hQp.1 n
    · rw [hexp_map, PowerSeries.coeff_map, norm_algebraMap' K]; exact hQp.2 r
  let eInt := (canonicalHeightTwoFrobenius p).strictIso f
  let eQp := eInt.map PadicInt.Coe.ringHom
  let φInt := eInt.invHom.toPowerSeries
  let φ := φInt.map PadicInt.Coe.ringHom
  have hφ_eq : eQp.invHom.toPowerSeries = φ := by
    simp [eQp, φ, φInt, TauCeti.FormalGroupHom.map_toPowerSeries]
  have hexp_eq : FQp.exp = PowerSeries.subst (canonicalF₀ p).exp φ := by
    simpa [hφ_eq] using strictIso_exp_eq eQp
  have hφ0 : PowerSeries.constantCoeff φ = 0 := hφ_eq ▸ eQp.invHom.zero_constantCoeff
  have hφ1 : PowerSeries.coeff 1 φ = 1 := by
    have h1 := congrArg (PowerSeries.coeff 1) eQp.subst_invHom_toHom
    rw [PowerSeries.coeff_subst_eq_sum_range _ eQp.invHom.zero_constantCoeff 1,
      Finset.sum_range_succ, Finset.sum_range_one] at h1
    simp only [PowerSeries.coeff_zero_eq_constantCoeff, eQp.toHom.zero_constantCoeff,
      zero_smul, zero_add, pow_one,
      TauCeti.FormalGroupIso.IsStrict.coeff_one (f := eQp), one_smul, PowerSeries.coeff_one_X] at h1
    exact hφ_eq ▸ h1
  have hφ_le : ∀ m, ‖PowerSeries.coeff m φ‖ ≤ 1 := fun m ↦ by
    simpa [φ, PowerSeries.coeff_map] using PadicInt.norm_le_one (PowerSeries.coeff m φInt)
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hq : 4 ≤ p ^ 2 := by have := hp.out.two_le; nlinarith
  constructor
  · intro n
    rw [hexp_eq, PowerSeries.coeff_subst_eq_sum_range _ (canonicalF₀ p).constantCoeff_exp n]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun m _ ↦ ?_
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · rw [PowerSeries.coeff_zero_eq_constantCoeff, hφ0, zero_smul, norm_zero]; positivity
    · rw [smul_eq_mul, norm_mul]
      simpa only [one_mul] using mul_le_mul (hφ_le m) ((norm_canonicalHeightTwo_exp_pow_le p m hmpos
        n).trans (pow_le_pow_right₀ hp1.le (Nat.div_le_div_right (Nat.sub_le_sub_left hmpos n))))
        (norm_nonneg _) zero_le_one
  · intro r
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simp [FQp.coeff_one_exp]
    · let n := p ^ (2 * r)
      let j := (n - 1) / (p ^ 2 - 1)
      have hj_mul : (p ^ 2 - 1) * j = n - 1 :=
        Nat.mul_div_cancel' (by dsimp only [n]; rw [pow_mul]; exact sub_one_dvd_pow_sub_one _ r)
      have hn_ge2 : 2 ≤ n := by
        have : p ^ 2 ≤ p ^ (2 * r) := Nat.pow_le_pow_right hp.out.pos (by omega)
        dsimp only [n]; omega
      rw [hexp_eq, PowerSeries.coeff_subst_eq_sum_range _ (canonicalF₀ p).constantCoeff_exp n,
        ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 1 < n + 1))]
      have hmain : ‖PowerSeries.coeff 1 φ • PowerSeries.coeff n ((canonicalF₀ p).exp ^ 1)‖ =
          (p : ℝ) ^ j := by
        rw [hφ1, one_smul, pow_one]; exact norm_canonicalHeightTwo_exp_pow_two_mul p r
      have hrest : ‖∑ m ∈ (Finset.range (n + 1)).erase 1,
          PowerSeries.coeff m φ • PowerSeries.coeff n ((canonicalF₀ p).exp ^ m)‖ < (p : ℝ) ^ j := by
        refine norm_sum_lt_of_forall_lt (by positivity) fun m hm ↦ ?_
        obtain ⟨hm_ne1, _⟩ := Finset.mem_erase.mp hm
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · rw [PowerSeries.coeff_zero_eq_constantCoeff, hφ0, zero_smul, norm_zero]; positivity
        · have hlt_div : (n - m) / (p ^ 2 - 1) < j :=
            Nat.div_lt_of_lt_mul (by rw [hj_mul]; omega)
          rw [smul_eq_mul, norm_mul]
          exact (mul_le_mul (hφ_le m) (norm_canonicalHeightTwo_exp_pow_le p m hmpos n)
            (norm_nonneg _) zero_le_one).trans_lt
            (by rw [one_mul]; exact pow_lt_pow_right₀ hp1 hlt_div)
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hmain]; exact ne_of_gt hrest),
        hmain, max_eq_left hrest.le]

/-- The real convergence radius `R_p = p ^ (-(1 / (p ^ 2 - 1)))` of a height-`2` Lubin–Tate
formal exponential. -/
@[expose] noncomputable def heightTwoFormalExpRadiusReal (p : ℕ) : ℝ :=
  (p : ℝ) ^ (-(1 / ((p : ℝ) ^ 2 - 1)))

private lemma heightTwoFormalExpRadiusReal_pos (p : ℕ) [hp : Fact p.Prime] :
    0 < heightTwoFormalExpRadiusReal p :=
  Real.rpow_pos_of_pos (by exact_mod_cast hp.out.pos) _

private lemma heightTwo_formalExp_term_le (p : ℕ) [hp : Fact p.Prime]
    {K : Type*} [NormedField K] [Algebra ℚ K] [NormedAlgebra ℚ_[p] K]
    (f : PaperLib.FrobeniusSeries p 2 (p : ℤ_[p])) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    let F := f.formalGroup.map (padicIntToField p K)
    ‖PowerSeries.coeff n F.exp‖ * r ^ n ≤
      heightTwoFormalExpRadiusReal p * (r / heightTwoFormalExpRadiusReal p) ^ n := by
  intro F
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hR_pos := heightTwoFormalExpRadiusReal_pos p
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [F.constantCoeff_exp, hR_pos.le]
  · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.two_le
    have hq_pos : (0 : ℝ) < (p : ℝ) ^ 2 - 1 := by nlinarith
    have h2 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.out.pos
    have hdiv_le : ((n - 1) / (p ^ 2 - 1) : ℕ) ≤ ((n : ℝ) - 1) / ((p : ℝ) ^ 2 - 1) := by
      refine (le_div_iff₀ hq_pos).mpr ?_
      rw [show ((p : ℝ) ^ 2 - 1) = ((p ^ 2 - 1 : ℕ) : ℝ) by rw [Nat.cast_sub h2]; simp,
        show ((n : ℝ) - 1) = ((n - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hn]; simp, ← Nat.cast_mul]
      exact_mod_cast Nat.div_mul_le_self (n - 1) (p ^ 2 - 1)
    have hpow_le : (p : ℝ) ^ ((n - 1) / (p ^ 2 - 1)) ≤
        heightTwoFormalExpRadiusReal p * (heightTwoFormalExpRadiusReal p)⁻¹ ^ n := by
      rw [← Real.rpow_natCast (p : ℝ) ((n - 1) / (p ^ 2 - 1))]
      refine (Real.rpow_le_rpow_of_exponent_le hp1.le hdiv_le).trans_eq ?_
      rw [heightTwoFormalExpRadiusReal, ← Real.rpow_neg hp_pos.le,
        ← Real.rpow_natCast _ n, ← Real.rpow_mul hp_pos.le, ← Real.rpow_add hp_pos]
      congr 1; ring
    exact (mul_le_mul_of_nonneg_right
      ((norm_heightTwo_formalExp_sharp p (K := K) f).1 n |>.trans hpow_le)
      (pow_nonneg hr n)).trans_eq (by rw [mul_assoc, ← mul_pow, inv_mul_eq_div])

private lemma heightTwo_formalExp_not_tendsto_zero (p : ℕ) [hp : Fact p.Prime]
    {K : Type*} [NormedField K] [Algebra ℚ K] [NormedAlgebra ℚ_[p] K]
    (f : PaperLib.FrobeniusSeries p 2 (p : ℤ_[p]))
    {r : ℝ} (hr : heightTwoFormalExpRadiusReal p ≤ r) :
    let F := f.formalGroup.map (padicIntToField p K)
    ¬ Tendsto (fun n : ℕ ↦ ‖PowerSeries.coeff n F.exp‖ * r ^ n) atTop (𝓝 0) := by
  intro F htend
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hR_pos := heightTwoFormalExpRadiusReal_pos p
  have hcomp := htend.comp (tendsto_atTop_mono (fun k : ℕ ↦ le_trans (by omega : k ≤ 2 * k)
    (Nat.lt_pow_self hp.out.one_lt).le) tendsto_id)
  have hge : ∀ k : ℕ, heightTwoFormalExpRadiusReal p ≤
      ‖PowerSeries.coeff (p ^ (2 * k)) F.exp‖ * r ^ (p ^ (2 * k)) := by
    intro k
    rw [(norm_heightTwo_formalExp_sharp p (K := K) f).2 k]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hR_pos.le hr (p ^ (2 * k))) (by positivity))
    have hdvd : (p ^ 2 - 1) ∣ (p ^ (2 * k) - 1) := by
      rw [pow_mul]; exact sub_one_dvd_pow_sub_one (p ^ 2) k
    have hdiv_real : (((p ^ (2 * k) - 1) / (p ^ 2 - 1) : ℕ) : ℝ) =
        (((p ^ (2 * k) : ℕ) : ℝ) - 1) / ((p : ℝ) ^ 2 - 1) := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.two_le
      have hq_pos : (0 : ℝ) < (p : ℝ) ^ 2 - 1 := by nlinarith
      refine (eq_div_iff hq_pos.ne').mpr ?_
      have h1 : 1 ≤ p ^ (2 * k) := Nat.one_le_pow _ _ hp.out.pos
      have h2 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.out.pos
      rw [show ((p : ℝ) ^ 2 - 1) = ((p ^ 2 - 1 : ℕ) : ℝ) by rw [Nat.cast_sub h2]; simp,
        show (((p ^ (2 * k) : ℕ) : ℝ) - 1) = ((p ^ (2 * k) - 1 : ℕ) : ℝ) by
          rw [Nat.cast_sub h1]; simp, ← Nat.cast_mul]
      exact_mod_cast Nat.div_mul_cancel hdvd
    rw [← Real.rpow_natCast (p : ℝ) ((p ^ (2 * k) - 1) / (p ^ 2 - 1)), hdiv_real,
      heightTwoFormalExpRadiusReal, ← Real.rpow_natCast _ (p ^ (2 * k)),
      ← Real.rpow_mul hp_pos.le, ← Real.rpow_add hp_pos]
    exact le_of_eq (congrArg ((p : ℝ) ^ ·) (by ring))
  linarith [le_of_tendsto_of_tendsto tendsto_const_nhds hcomp (Eventually.of_forall hge)]

/-- **Exact `p`-adic convergence radius of height-`2` Lubin–Tate formal exponentials**
(Lubin–Tate 1965; Katz 1973; Gross–Hopkins 1994).

For every height-`2` Lubin–Tate Frobenius series `f` over `ℤ_[p]` and every complete normed
extension `K / ℚ_[p]` (with `F = f.formalGroup.map (padicIntToField p K)` and
`R_p = p ^ (-(1 / (p ^ 2 - 1)))`):
1. `F.exp.radius = ENNReal.ofReal R_p`.
2. For every `t : K` with `‖t‖ < R_p`, `fun n ↦ coeff n F.exp * t ^ n` is summable in `K`.
3. For every `t : K` with `R_p ≤ ‖t‖`, `fun n ↦ coeff n F.exp * t ^ n` is not summable in `K`. -/
theorem heightTwo_formalExp_convergence_radius (p : ℕ) [hp : Fact p.Prime]
    {K : Type*} [NormedField K] [CompleteSpace K] [Algebra ℚ K] [NormedAlgebra ℚ_[p] K]
    (f : PaperLib.FrobeniusSeries p 2 (p : ℤ_[p])) :
    let F := f.formalGroup.map (padicIntToField p K)
    let R := heightTwoFormalExpRadiusReal p
    F.exp.radius = ENNReal.ofReal R ∧
    (∀ t : K, ‖t‖ < R → Summable (fun n : ℕ ↦ PowerSeries.coeff n F.exp * t ^ n)) ∧
    (∀ t : K, R ≤ ‖t‖ → ¬ Summable (fun n : ℕ ↦ PowerSeries.coeff n F.exp * t ^ n)) := by
  intro F R
  have hR_pos : 0 < R := heightTwoFormalExpRadiusReal_pos p
  have hrestr : ∀ r : ℝ, 0 ≤ r → r < R → F.exp.IsRestricted r := by
    intro r hr0 hrR
    rw [PowerSeries.isRestricted_iff']
    have htend : Tendsto (fun n : ℕ ↦ R * (r / R) ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (div_nonneg hr0 hR_pos.le) ((div_lt_one hR_pos).mpr hrR)).const_mul R
    exact squeeze_zero (fun n ↦ by positivity)
      (fun n ↦ heightTwo_formalExp_term_le p (K := K) f n hr0) htend
  have hrad_le : F.exp.radius ≤ ENNReal.ofReal R := by
    rw [PowerSeries.radius_def]
    refine iSup₂_le fun r hr ↦ ?_
    by_cases hlt : (r : ℝ) < R
    · rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hlt.le
    · exact absurd ((PowerSeries.isRestricted_iff' _ _).mp hr)
        (heightTwo_formalExp_not_tendsto_zero p (K := K) f (not_lt.mp hlt))
  have hrad_ge : ENNReal.ofReal R ≤ F.exp.radius := by
    by_contra hlt
    have hlt' : F.exp.radius < ENNReal.ofReal R := not_le.mp hlt
    have hne_top : F.exp.radius ≠ ⊤ := ne_top_of_lt hlt'
    have htoReal_lt : F.exp.radius.toReal < R :=
      (ENNReal.ofReal_lt_ofReal_iff hR_pos).mp (by simpa [ENNReal.ofReal_toReal hne_top] using hlt')
    let s : ℝ := (F.exp.radius.toReal + R) / 2
    have hnn : 0 ≤ F.exp.radius.toReal := ENNReal.toReal_nonneg
    have hle_rad : ‖s‖ₑ ≤ F.exp.radius := PowerSeries.le_radius_of_isRestricted
      (hrestr s (by dsimp [s]; linarith) (by dsimp [s]; linarith))
    rw [Real.eNorm_eq_ofReal (by dsimp [s]; linarith), ← ENNReal.ofReal_toReal hne_top] at hle_rad
    exact absurd ((ENNReal.ofReal_le_ofReal_iff hnn).mp hle_rad) (by dsimp [s]; linarith)
  refine ⟨le_antisymm hrad_le hrad_ge, ?_, ?_⟩
  · intro t ht
    have hgeom : Summable (fun n : ℕ ↦ R * (‖t‖ / R) ^ n) :=
      (summable_geometric_of_lt_one (div_nonneg (norm_nonneg t) hR_pos.le)
        ((div_lt_one hR_pos).mpr ht)).mul_left R
    refine Summable.of_norm_bounded hgeom fun n ↦ ?_
    rw [norm_mul, norm_pow]
    exact heightTwo_formalExp_term_le p (K := K) f n (norm_nonneg t)
  · intro t ht hsum
    have htend : Tendsto (fun n : ℕ ↦ ‖PowerSeries.coeff n F.exp‖ * ‖t‖ ^ n) atTop (𝓝 0) := by
      simpa only [norm_mul, norm_pow, norm_zero] using hsum.tendsto_atTop_zero.norm
    exact heightTwo_formalExp_not_tendsto_zero p (K := K) f ht htend

/-! ### Section 5: Closed `0`-Binder Evaluations and Drop-One Sharpness Counterexamples -/

/-- Closed `0`-binder evaluation for the canonical height-`2` Lubin–Tate formal group over `ℚ_[2]`:
exact norms and valuations of `log` at `n = 1, 4, 16`, exact norms of `exp` at `n = 4, 16`,
exact radius `2 ^ (-(1 / 3))`, and strict comparison `2⁻¹ < 2 ^ (-(1 / 3))`. -/
theorem heightTwo_padic2_formalLog_exp_eval :
    let F := (canonicalHeightTwoFrobenius 2).formalGroup.map PadicInt.Coe.ringHom
    ‖PowerSeries.coeff 1 F.log‖ = 1 ∧ ‖PowerSeries.coeff 4 F.log‖ = 2 ∧
    (PowerSeries.coeff 4 F.log).valuation = -1 ∧ ‖PowerSeries.coeff 16 F.log‖ = 4 ∧
    (PowerSeries.coeff 16 F.log).valuation = -2 ∧ ‖PowerSeries.coeff 4 F.exp‖ = 2 ∧
    ‖PowerSeries.coeff 16 F.exp‖ = 32 ∧
    F.exp.radius = ENNReal.ofReal ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ∧
    (2 : ℝ)⁻¹ < heightTwoFormalExpRadiusReal 2 := by
  intro F
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨_, _, hlog⟩ := heightTwo_formalLog_valuation_sharp 2 (canonicalHeightTwoFrobenius 2)
  obtain ⟨_, hexp⟩ := norm_heightTwo_formalExp_sharp 2 (K := ℚ_[2]) (canonicalHeightTwoFrobenius 2)
  obtain ⟨hrad, _, _⟩ :=
    heightTwo_formalExp_convergence_radius 2 (K := ℚ_[2]) (canonicalHeightTwoFrobenius 2)
  have hlog0 := hlog 0; have hlog1 := hlog 1; have hlog2 := hlog 2
  have hexp1 := hexp 1; have hexp2 := hexp 2
  have hR2 : heightTwoFormalExpRadiusReal 2 = (2 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    norm_num [heightTwoFormalExpRadiusReal]
  rw [show (canonicalHeightTwoFrobenius 2).formalGroup.map (padicIntToField 2 ℚ_[2]) = F by
    simp [F, padicIntToField]] at hexp1 hexp2 hrad
  rw [hR2] at hrad
  refine ⟨by norm_num [hlog0.1],
    by rw [show (4 : ℕ) = 2 ^ (2 * 1) by decide, hlog1.1]; norm_num, by simpa using hlog1.2.2,
    by rw [show (16 : ℕ) = 2 ^ (2 * 2) by decide, hlog2.1]; norm_num, by simpa using hlog2.2.2,
    by rw [show (4 : ℕ) = 2 ^ (2 * 1) by decide, hexp1]; norm_num,
    by rw [show (16 : ℕ) = 2 ^ (2 * 2) by decide, hexp2]; norm_num, hrad, ?_⟩
  rw [hR2, ← Real.rpow_neg_one (2 : ℝ)]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)

/-- Closed `0`-binder evaluation for the canonical height-`2` Lubin–Tate formal group over `ℚ_[3]`:
exact norm and valuation of `log` at `n = 9`, exact norm of `exp` at `n = 9`, and exact radius
`3 ^ (-(1 / 8))`. -/
theorem heightTwo_padic3_formalLog_exp_eval :
    let F := (canonicalHeightTwoFrobenius 3).formalGroup.map PadicInt.Coe.ringHom
    ‖PowerSeries.coeff 9 F.log‖ = 3 ∧ (PowerSeries.coeff 9 F.log).valuation = -1 ∧
    ‖PowerSeries.coeff 9 F.exp‖ = 3 ∧
    F.exp.radius = ENNReal.ofReal ((3 : ℝ) ^ (-(1 / 8 : ℝ))) := by
  intro F
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨_, _, hlog⟩ := heightTwo_formalLog_valuation_sharp 3 (canonicalHeightTwoFrobenius 3)
  obtain ⟨_, hexp⟩ := norm_heightTwo_formalExp_sharp 3 (K := ℚ_[3]) (canonicalHeightTwoFrobenius 3)
  obtain ⟨hrad, _, _⟩ :=
    heightTwo_formalExp_convergence_radius 3 (K := ℚ_[3]) (canonicalHeightTwoFrobenius 3)
  have hlog1 := hlog 1; have hexp1 := hexp 1
  have hR3 : heightTwoFormalExpRadiusReal 3 = (3 : ℝ) ^ (-(1 / 8 : ℝ)) := by
    norm_num [heightTwoFormalExpRadiusReal]
  rw [show (canonicalHeightTwoFrobenius 3).formalGroup.map (padicIntToField 3 ℚ_[3]) = F by
    simp [F, padicIntToField]] at hexp1 hrad
  rw [hR3] at hrad
  exact ⟨by rw [show (9 : ℕ) = 3 ^ (2 * 1) by decide, hlog1.1]; norm_num, by simpa using hlog1.2.2,
    by rw [show (9 : ℕ) = 3 ^ (2 * 1) by decide, hexp1]; norm_num, hrad⟩

private lemma two_pow_dvd_factorial_two_pow (k : ℕ) :
    2 ^ (2 ^ k - 1) ∣ Nat.factorial (2 ^ k) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  suffices h : multiplicity 2 (Nat.factorial (2 ^ k)) = 2 ^ k - 1 by
    rw [← h]; exact pow_multiplicity_dvd 2 _
  induction k with
  | zero => simp [multiplicity_eq_zero_of_not_dvd]
  | succ k ih =>
    rw [pow_succ', multiplicity_factorial_mul, ih]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    omega

/-- Drop-one sharpness counterexample (height-`2` hypothesis is necessary): for the height-`1`
multiplicative formal group `𝔾ₘ` over `ℚ_[2]`, all three height-`2` bounds fail simultaneously. -/
theorem not_heightTwo_log_exp_bounds_for_multiplicative :
    (2 : ℝ) ^ (Nat.log (2 ^ 2) 4) < ‖PowerSeries.coeff 4 (FormalGroup.𝔾ₘ (R := ℚ_[2])).log‖ ∧
    (2 : ℝ) ^ ((2 - 1) / (2 ^ 2 - 1)) <
      ‖PowerSeries.coeff 2 (FormalGroup.𝔾ₘ (R := ℚ_[2])).exp‖ ∧
    (FormalGroup.𝔾ₘ (R := ℚ_[2])).exp.radius ≤ ENNReal.ofReal ((2 : ℝ)⁻¹) ∧
    ENNReal.ofReal ((2 : ℝ)⁻¹) < ENNReal.ofReal (heightTwoFormalExpRadiusReal 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2norm : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by
    rw [show (2 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) by norm_num, Padic.norm_p]; norm_num
  have hlog4 : ‖PowerSeries.coeff 4 (FormalGroup.𝔾ₘ (R := ℚ_[2])).log‖ = 4 := by
    rw [FormalGroup.log_𝔾ₘ, PowerSeries.coeff_log]
    simp only [show (4 : ℕ) ≠ 0 by decide, ↓reduceIte]
    have hcast : algebraMap ℚ ℚ_[2] ((-1 : ℚ) ^ (4 + 1) / ((4 : ℕ) : ℚ)) =
        -((2 : ℚ_[2]) ^ 2)⁻¹ := by norm_num
    rw [hcast, norm_neg, norm_inv, norm_pow, h2norm]; norm_num
  have hexp2 : ‖PowerSeries.coeff 2 (FormalGroup.𝔾ₘ (R := ℚ_[2])).exp‖ = 2 := by
    rw [FormalGroup.exp_𝔾ₘ, map_sub, PowerSeries.coeff_exp, PowerSeries.coeff_one]
    simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, sub_zero]
    have hcast : algebraMap ℚ ℚ_[2] (1 / ((2 : ℕ).factorial : ℚ)) = (2 : ℚ_[2])⁻¹ := by norm_num
    rw [hcast, norm_inv, h2norm]; norm_num
  have hrad_le : (FormalGroup.𝔾ₘ (R := ℚ_[2])).exp.radius ≤ ENNReal.ofReal ((2 : ℝ)⁻¹) := by
    rw [PowerSeries.radius_def]
    refine iSup₂_le fun r hr ↦ ?_
    by_cases hlt : (r : ℝ) < (2 : ℝ)⁻¹
    · rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hlt.le
    · exfalso
      have hrge : (2 : ℝ)⁻¹ ≤ (r : ℝ) := not_lt.mp hlt
      have hcomp := ((PowerSeries.isRestricted_iff' _ _).mp hr).comp
        (tendsto_atTop_mono (fun k : ℕ ↦ le_trans (by omega : k ≤ k + 1)
          (Nat.lt_pow_self (by decide : 1 < 2)).le) tendsto_id)
      have hge_half : ∀ k : ℕ, (2 : ℝ)⁻¹ ≤
          ‖PowerSeries.coeff (2 ^ (k + 1)) (FormalGroup.𝔾ₘ (R := ℚ_[2])).exp‖ *
            (r : ℝ) ^ (2 ^ (k + 1)) := by
        intro k
        have hcoeff_ge : (2 : ℝ) ^ (2 ^ (k + 1) - 1) ≤
            ‖PowerSeries.coeff (2 ^ (k + 1)) (FormalGroup.𝔾ₘ (R := ℚ_[2])).exp‖ := by
          rw [FormalGroup.exp_𝔾ₘ, map_sub, PowerSeries.coeff_exp, PowerSeries.coeff_one]
          simp only [pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0), ↓reduceIte, sub_zero, one_div,
            map_inv₀, map_natCast, norm_inv]
          obtain ⟨m, hm⟩ := two_pow_dvd_factorial_two_pow (k + 1)
          have hfac_pos : 0 < ‖((Nat.factorial (2 ^ (k + 1)) : ℚ_[2]))‖ :=
            norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
          have hfac_le : ‖((Nat.factorial (2 ^ (k + 1)) : ℚ_[2]))‖ ≤
              (2 : ℝ)⁻¹ ^ (2 ^ (k + 1) - 1) := by
            have hq : ((Nat.factorial (2 ^ (k + 1)) : ℚ_[2])) =
                (2 : ℚ_[2]) ^ (2 ^ (k + 1) - 1) * (m : ℚ_[2]) := by exact_mod_cast hm
            rw [hq, norm_mul, norm_pow, h2norm]
            simpa only [mul_one] using
              mul_le_mul_of_nonneg_left (norm_padic_natCast_le_one 2 m) (by positivity)
          exact (by rw [inv_pow, inv_inv] : (2 : ℝ) ^ (2 ^ (k + 1) - 1) =
            ((2 : ℝ)⁻¹ ^ (2 ^ (k + 1) - 1))⁻¹).trans_le (inv_anti₀ hfac_pos hfac_le)
        have h1le : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
        let e := 2 ^ (k + 1) - 1
        have he_eq : 2 ^ (k + 1) = e + 1 := by dsimp [e]; omega
        calc (2 : ℝ)⁻¹ = (2 : ℝ) ^ e * (2 : ℝ)⁻¹ ^ (e + 1) := by
              rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
          _ = (2 : ℝ) ^ (2 ^ (k + 1) - 1) * (2 : ℝ)⁻¹ ^ (2 ^ (k + 1)) := by rw [← he_eq]
          _ ≤ ‖PowerSeries.coeff (2 ^ (k + 1)) (FormalGroup.𝔾ₘ (R := ℚ_[2])).exp‖ *
                (r : ℝ) ^ (2 ^ (k + 1)) :=
              mul_le_mul hcoeff_ge (pow_le_pow_left₀ (by norm_num) hrge _)
                (by positivity) (by positivity)
      have hle0 := le_of_tendsto_of_tendsto tendsto_const_nhds hcomp (Eventually.of_forall hge_half)
      norm_num at hle0
  have hrad_lt : ENNReal.ofReal ((2 : ℝ)⁻¹) <
      ENNReal.ofReal (heightTwoFormalExpRadiusReal 2) :=
    (ENNReal.ofReal_lt_ofReal_iff (heightTwoFormalExpRadiusReal_pos 2)).mpr
      heightTwo_padic2_formalLog_exp_eval.2.2.2.2.2.2.2.2
  refine ⟨?_, ?_, hrad_le, hrad_lt⟩
  · rw [hlog4, show Nat.log (2 ^ 2) 4 = 1 by decide]; norm_num
  · rw [hexp2]; norm_num

/-- Drop-one sharpness counterexample (radius condition `‖t‖ < R_p` is necessary): at
`t = 1 : ℚ_[2]`, the canonical height-`2` Lubin–Tate exponential series fails to be summable. -/
theorem not_summable_heightTwo_padic2_formalExp_at_one :
    let F := (canonicalHeightTwoFrobenius 2).formalGroup.map PadicInt.Coe.ringHom
    ¬ Summable (fun n : ℕ ↦ PowerSeries.coeff n F.exp * (1 : ℚ_[2]) ^ n) := by
  intro F
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨_, _, hdiv⟩ :=
    heightTwo_formalExp_convergence_radius 2 (K := ℚ_[2]) (canonicalHeightTwoFrobenius 2)
  rw [show (canonicalHeightTwoFrobenius 2).formalGroup.map (padicIntToField 2 ℚ_[2]) = F by
    simp [F, padicIntToField]] at hdiv
  refine hdiv 1 ?_
  rw [norm_one, heightTwoFormalExpRadiusReal]
  simpa using Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num)
    (show -(1 / ((2 : ℝ) ^ 2 - 1)) ≤ 0 by norm_num)

/-- Drop-one sharpness counterexample (disc hypothesis `‖u 0‖ ≤ p⁻¹` is necessary): at the unit
point `u = fun _ ↦ (1 : ℚ_[2])`, the height-`2` deformed logarithm bound fails at `n = 1`. -/
theorem not_heightTwo_deformedLog_bound_at_unit :
    let u : Fin 1 → ℚ_[2] := fun _ ↦ 1
    (2 : ℝ) ^ ((1 : ℕ) / 2) < ‖ltLogCoeff 2 (ltDeformationGen 2 u) 1‖ := by
  intro u
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [ltLogCoeff_one, ltDeformationGen_of_lt (h := 2) u (by omega) (by omega),
    Algebra.smul_def, map_inv₀, map_natCast, norm_mul, norm_inv, Padic.norm_p]
  norm_num [u]

end

end PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.SerreTateCompletion
