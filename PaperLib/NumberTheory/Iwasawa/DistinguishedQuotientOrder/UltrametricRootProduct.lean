/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.GrowthFormula
public import Mathlib.Data.Nat.Log
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.Valuation.Basic
public import TauCeti.RingTheory.Polynomial.Eisenstein.DiscreteValuationRing

import PaperLib.NumberTheory.Iwasawa.Nakayama
import Mathlib.NumberTheory.Multiplicity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Iwasawa.CyclotomicGrowth
import TauCeti.RingTheory.Polynomial.Cyclotomic.PrimePow
import TauCeti.RingTheory.PowerSeries.Evaluation
import TauCeti.RingTheory.PowerSeries.Weierstrass.Norm
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.RootsOfUnity.CyclotomicUnits

/-!
# Ultrametric Cyclotomic Root Products, Effective Thresholds, and Exact Single-Layer Valuations

Over a complete discrete valuation ring $\mathcal{O}$ of characteristic $0$ with maximal ideal
$\mathfrak{m} = (\varpi)$, finite residue field of characteristic $p$ and cardinality $q = p^f$,
and absolute ramification index $e = v_{\mathcal{O}}(p) \ge 1$, the coinvariant tower of
$H = \mathcal{O}\llbracket X \rrbracket / (P)$ along $\omega_{p, n}(X) = (1 + X)^{p^n} - 1$ splits
into cyclotomic layer quotients $\mathcal{O}\llbracket X \rrbracket / (P, \Phi_{p^k}(X + 1))$. This
module develops the ultrametric root-product formulas and the sharp logarithmic layer threshold
$n_0(p, e, \lambda)$ under standard Lean axioms.

## Main declarations

* Layer threshold: `ultrametricLayerThreshold`, `ultrametricLayerThreshold_le_iff_lt_pow_mul`,
  `ultrametricLayerThreshold_le_iff_forall_lt_totient`,
  `pow_mul_le_of_pos_ultrametricLayerThreshold`, `ultrametricLayerThreshold_eq_sInf`,
  `ultrametricLayerThreshold_eq_zero_iff`, `ultrametricLayerThreshold_one_pred_prime`,
  `ultrametricLayerThreshold_eq_log_succ_of_le`, `ultrametricLayerThreshold_le_log_div_succ`.
* Ultrametric & resultant root products: `valuation_eval_eq_pow_of_lt`, `addVal_aeval_eq_mul_of_lt`,
  `associated_sub_one_pow_totient_prime_pow`, `valuation_natCast_eq_sub_one_pow_totient`,
  `prod_nthRootsFinset_eval_sub_one_eq_resultant_prime_pow`,
  `prod_rootsOfUnity_eval_sub_one_eq_resultant_prime_pow`,
  `prod_primitiveRoots_eval_sub_one_eq_resultant_cyclotomic`,
  `valuation_resultant_cyclotomic_eq_pow_of_lt`.
* Layer & tower laws: `exists_mk_cyclotomic_prime_pow_comp_X_add_one_eq_mul_unit_of_lt`,
  `exists_mk_distinguished_eq_X_pow_mul_unit_mod_cyclotomic`,
  `associated_norm_mk_cyclotomic_of_lt`, `addVal_resultant_cyclotomic_of_lt`,
  `quotSMulTopEquivQuotSpanPair`, `natCard_quotient_span_pair_cyclotomic_of_lt`,
  `natCard_quotient_span_pair_cyclotomic_padicInt`,
  `natCard_quotSMulTop_nuSeries_of_ultrametricLayerThreshold_le`,
  `natCard_quotSMulTop_omegaSeries_of_ultrametricLayerThreshold_le`.
* Immediate $n = 0$ laws & sharpness witnesses: `natCard_quotSMulTop_omegaSeries_zero_padicInt`,
  `padicValNat_quotSMulTop_omegaSeries_padicInt_of_natDegree_lt`,
  `padicValNat_quotSMulTop_omegaSeries_padicInt_of_isEisensteinAt`,
  `padicInt_linear_eisenstein_zero_threshold`,
  `padicInt_quadratic_eisenstein_zero_threshold`,
  `padicInt_degree_pred_prime_layer_anomaly_counterexample`,
  `padicInt_two_X_sub_two_layer_anomaly`.
-/

public section

open IsLocalRing Iwasawa Polynomial
open scoped Pointwise Polynomial PowerSeries

namespace PaperLib.Iwasawa.UltrametricRootProduct

/-! ### 1. Effective Ultrametric Cyclotomic Dominance Threshold -/

section LayerThreshold

/-- Effective ultrametric cyclotomic layer threshold $n_0(p, e, \lambda) \in \mathbb{N}$: for
$p \ge 2$, the least $n_0$ such that $e \lambda < p^{k - 1}(p - 1)$ holds for all $k > n_0$. -/
@[expose] def ultrametricLayerThreshold (p e lam : ℕ) : ℕ :=
  Nat.clog p ((e * lam) / (p - 1) + 1)

/-- Definitional expansion of `ultrametricLayerThreshold`. -/
theorem ultrametricLayerThreshold_def (p e lam : ℕ) :
    ultrametricLayerThreshold p e lam = Nat.clog p ((e * lam) / (p - 1) + 1) :=
  (rfl)

/-- For $p \ge 2$, `ultrametricLayerThreshold p e lam ≤ n` holds iff $e \lambda < p^n (p - 1)$. -/
theorem ultrametricLayerThreshold_le_iff_lt_pow_mul {p e lam n : ℕ} (hp : 2 ≤ p) :
    ultrametricLayerThreshold p e lam ≤ n ↔ e * lam < p ^ n * (p - 1) := by
  rw [ultrametricLayerThreshold_def, Nat.clog_le_iff_le_pow (by omega), Nat.add_one_le_iff,
    Nat.div_lt_iff_lt_mul (by omega)]

/-- For $p \ge 2$, `ultrametricLayerThreshold p e lam ≤ n` iff $\forall k > n$,
$e \lambda < p^{k - 1}(p - 1)$. -/
theorem ultrametricLayerThreshold_le_iff_forall_gt {p e lam n : ℕ} (hp : 2 ≤ p) :
    ultrametricLayerThreshold p e lam ≤ n ↔ ∀ k > n, e * lam < p ^ (k - 1) * (p - 1) := by
  rw [ultrametricLayerThreshold_le_iff_lt_pow_mul hp]
  refine ⟨fun h k hk ↦ lt_of_lt_of_le h
    (Nat.mul_le_mul_right (p - 1) (Nat.pow_le_pow_right (by omega) (by omega))), fun hk ↦ ?_⟩
  simpa only [Nat.add_sub_cancel] using hk (n + 1) (Nat.lt_succ_self n)

/-- For prime $p$, `ultrametricLayerThreshold p e lam ≤ n` iff $\forall k > n$,
$e \lambda < \varphi(p^k)$. -/
theorem ultrametricLayerThreshold_le_iff_forall_lt_totient (p : ℕ) [Fact p.Prime] (e lam n : ℕ) :
    ultrametricLayerThreshold p e lam ≤ n ↔ ∀ k > n, e * lam < Nat.totient (p ^ k) := by
  rw [ultrametricLayerThreshold_le_iff_forall_gt (Fact.out : p.Prime).two_le]
  refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
  · rw [Nat.totient_prime_pow Fact.out (by omega)]
    exact h k hk
  · have hk' := h k hk
    rwa [Nat.totient_prime_pow Fact.out (by omega)] at hk'

/-- Above `ultrametricLayerThreshold`, $e \lambda < p^{k - 1}(p - 1)$ holds ($p \ge 2$). -/
theorem lt_pow_mul_of_ultrametricLayerThreshold_lt {p e lam k : ℕ} (hp : 2 ≤ p)
    (hk : ultrametricLayerThreshold p e lam < k) : e * lam < p ^ (k - 1) * (p - 1) :=
  (ultrametricLayerThreshold_le_iff_forall_gt hp).mp le_rfl k hk

/-- Above `ultrametricLayerThreshold`, $e \lambda < \varphi(p^k)$ holds ($p$ prime). -/
theorem lt_totient_of_ultrametricLayerThreshold_lt (p : ℕ) [Fact p.Prime] {e lam k : ℕ}
    (hk : ultrametricLayerThreshold p e lam < k) : e * lam < Nat.totient (p ^ k) :=
  (ultrametricLayerThreshold_le_iff_forall_lt_totient p e lam _).mp le_rfl k hk

/-- Sharpness at $k = n_0$: if $p \ge 2$ and $n_0 > 0$, then $p^{n_0 - 1}(p - 1) \le e \lambda$. -/
theorem pow_mul_le_of_pos_ultrametricLayerThreshold {p e lam : ℕ} (hp : 2 ≤ p)
    (hpos : 0 < ultrametricLayerThreshold p e lam) :
    p ^ (ultrametricLayerThreshold p e lam - 1) * (p - 1) ≤ e * lam := by
  by_contra! hlt
  have hle := (ultrametricLayerThreshold_le_iff_lt_pow_mul hp).mpr hlt
  omega

/-- For $p \ge 2$, `ultrametricLayerThreshold p e lam` equals the `sInf` of all admissible $n$. -/
theorem ultrametricLayerThreshold_eq_sInf {p e lam : ℕ} (hp : 2 ≤ p) :
    ultrametricLayerThreshold p e lam =
      sInf {n : ℕ | ∀ k > n, e * lam < p ^ (k - 1) * (p - 1)} := by
  have hmem := (ultrametricLayerThreshold_le_iff_forall_gt (e := e) (lam := lam) hp).mp le_rfl
  exact le_antisymm
    (le_csInf ⟨_, hmem⟩ fun _ hn ↦ (ultrametricLayerThreshold_le_iff_forall_gt hp).mpr hn)
    (Nat.sInf_le hmem)

/-- Monotonicity of `ultrametricLayerThreshold` in the ramification index $e$. -/
theorem ultrametricLayerThreshold_mono_ramification (p : ℕ) {e₁ e₂ : ℕ} (he : e₁ ≤ e₂) (lam : ℕ) :
    ultrametricLayerThreshold p e₁ lam ≤ ultrametricLayerThreshold p e₂ lam :=
  Nat.clog_mono_right p
    (Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul_right lam he)) 1)

/-- Monotonicity of `ultrametricLayerThreshold` in the distinguished degree $\lambda$. -/
theorem ultrametricLayerThreshold_mono_degree (p e : ℕ) {lam₁ lam₂ : ℕ} (hlam : lam₁ ≤ lam₂) :
    ultrametricLayerThreshold p e lam₁ ≤ ultrametricLayerThreshold p e lam₂ :=
  Nat.clog_mono_right p
    (Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul_left e hlam)) 1)

/-- Antitonicity of `ultrametricLayerThreshold` in the base $p$ for $2 \le p_1 \le p_2$. -/
theorem ultrametricLayerThreshold_anti_prime {p₁ p₂ : ℕ} (hp₁ : 2 ≤ p₁) (hpp : p₁ ≤ p₂)
    (e lam : ℕ) : ultrametricLayerThreshold p₂ e lam ≤ ultrametricLayerThreshold p₁ e lam :=
  Nat.clog_mono (by omega) hpp
    (Nat.add_le_add_right (Nat.div_le_div_left (by omega) (by omega)) 1)

/-- At $\lambda = 0$, `ultrametricLayerThreshold` vanishes. -/
@[scoped simp]
theorem ultrametricLayerThreshold_zero_right (p e : ℕ) :
    ultrametricLayerThreshold p e 0 = 0 := by
  simp [ultrametricLayerThreshold_def]

/-- At $e = 0$, `ultrametricLayerThreshold` vanishes. -/
@[scoped simp]
theorem ultrametricLayerThreshold_zero_middle (p lam : ℕ) :
    ultrametricLayerThreshold p 0 lam = 0 := by
  simp [ultrametricLayerThreshold_def]

/-- For $p \ge 2$, `ultrametricLayerThreshold p e lam = 0` iff $e \lambda < p - 1$. -/
theorem ultrametricLayerThreshold_eq_zero_iff {p e lam : ℕ} (hp : 2 ≤ p) :
    ultrametricLayerThreshold p e lam = 0 ↔ e * lam < p - 1 := by
  rw [← Nat.le_zero, ultrametricLayerThreshold_le_iff_lt_pow_mul hp, pow_zero, one_mul]

/-- Unramified small-degree vanishing ($\lambda < p - 1$). -/
theorem ultrametricLayerThreshold_one_eq_zero_of_lt {p lam : ℕ} (hlam : lam < p - 1) :
    ultrametricLayerThreshold p 1 lam = 0 := by
  rw [ultrametricLayerThreshold_eq_zero_iff (by omega), one_mul]
  exact hlam

/-- For $p \ge 2$, `ultrametricLayerThreshold p 1 lam = 0` iff $\lambda < p - 1$. -/
theorem ultrametricLayerThreshold_one_eq_zero_iff {p lam : ℕ} (hp : 2 ≤ p) :
    ultrametricLayerThreshold p 1 lam = 0 ↔ lam < p - 1 := by
  rw [ultrametricLayerThreshold_eq_zero_iff hp, one_mul]

/-- For every $p \ge 3$, `ultrametricLayerThreshold p 1 1 = 0`. -/
theorem ultrametricLayerThreshold_one_one_of_three_le {p : ℕ} (hp : 3 ≤ p) :
    ultrametricLayerThreshold p 1 1 = 0 :=
  ultrametricLayerThreshold_one_eq_zero_of_lt (by omega)

/-- For every $p \ge 5$, `ultrametricLayerThreshold p 1 2 = 0`. -/
theorem ultrametricLayerThreshold_one_two_of_five_le {p : ℕ} (hp : 5 ≤ p) :
    ultrametricLayerThreshold p 1 2 = 0 :=
  ultrametricLayerThreshold_one_eq_zero_of_lt (by omega)

/-- At the critical unramified degree $\lambda = p - 1$ ($p \ge 2$), the threshold equals $1$. -/
theorem ultrametricLayerThreshold_one_pred_prime {p : ℕ} (hp : 2 ≤ p) :
    ultrametricLayerThreshold p 1 (p - 1) = 1 := by
  rw [ultrametricLayerThreshold_def, one_mul, Nat.div_self (by omega)]
  exact Nat.clog_eq_one le_rfl hp

/-- Exact floor-logarithm representation when $p - 1 \le e \lambda$ ($p \ge 2$). -/
theorem ultrametricLayerThreshold_eq_log_succ_of_le {p e lam : ℕ} (hp : 2 ≤ p)
    (hle : p - 1 ≤ e * lam) :
    ultrametricLayerThreshold p e lam = Nat.log p ((e * lam) / (p - 1)) + 1 := by
  have hm_pos : 0 < (e * lam) / (p - 1) := Nat.div_pos hle (by omega)
  refine eq_of_forall_ge_iff fun y ↦ ?_
  rw [ultrametricLayerThreshold_def, Nat.clog_le_iff_le_pow (by omega), Nat.add_one_le_iff,
    ← Nat.log_lt_iff_lt_pow (by omega) hm_pos.ne', Nat.add_one_le_iff]

/-- Logarithmic upper bound `ultrametricLayerThreshold p e lam ≤ log_p((e * lam)/(p - 1)) + 1`. -/
theorem ultrametricLayerThreshold_le_log_div_succ {p : ℕ} (hp : 2 ≤ p) (e lam : ℕ) :
    ultrametricLayerThreshold p e lam ≤ Nat.log p ((e * lam) / (p - 1)) + 1 := by
  rcases lt_or_ge (e * lam) (p - 1) with hlt | hge
  · rw [(ultrametricLayerThreshold_eq_zero_iff hp).mpr hlt]
    exact Nat.zero_le _
  · rw [ultrametricLayerThreshold_eq_log_succ_of_le hp hge]

/-- Coarse logarithmic bound `ultrametricLayerThreshold p e lam ≤ log_p(e * lam) + 1`. -/
theorem ultrametricLayerThreshold_le_log_mul_succ {p : ℕ} (hp : 2 ≤ p) (e lam : ℕ) :
    ultrametricLayerThreshold p e lam ≤ Nat.log p (e * lam) + 1 :=
  (ultrametricLayerThreshold_le_log_div_succ hp e lam).trans
    (Nat.add_le_add_right (Nat.log_mono_right (Nat.div_le_self _ _)) 1)

/-- Comparison with the linear bound $e \lambda$ ($p \ge 2$). -/
theorem ultrametricLayerThreshold_le_mul {p : ℕ} (hp : 2 ≤ p) (e lam : ℕ) :
    ultrametricLayerThreshold p e lam ≤ e * lam := by
  rw [ultrametricLayerThreshold_le_iff_lt_pow_mul hp]
  exact lt_of_lt_of_le (Nat.lt_pow_self (by omega)) (Nat.le_mul_of_pos_right _ (by omega))

end LayerThreshold

/-! ### 2. Ultrametric Valuation of Monic Polynomials and Cyclotomic Uniformizers -/

section UltrametricEvaluation

private lemma eq_one_of_pow_eq_one₀ {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {g : Γ₀}
    {m : ℕ} (hm : m ≠ 0) (hg : g ^ m = 1) : g = 1 := by
  rcases lt_trichotomy g 1 with hlt | rfl | hgt
  · exact absurd hg (pow_lt_one₀ zero_le hlt hm).ne
  · rfl
  · exact absurd hg (one_lt_pow₀ hgt hm).ne'

/-- **Multiplicative ultrametric dominance for monic polynomials.** If $P \in R[X]$ is monic of
degree $\lambda$, $v(\pi) \le 1$, and $v(P_j) < v(\pi)^\lambda$ for $j < \lambda$, then
$v(P(\pi)) = v(\pi)^\lambda$. -/
theorem valuation_eval_eq_pow_of_lt {R Γ₀ : Type*} [CommRing R]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation R Γ₀) {P : R[X]} (hP : P.Monic) {π : R}
    (hπ : v π ≤ 1) (hcoeff : ∀ j < P.natDegree, v (P.coeff j) < v π ^ P.natDegree) :
    v (P.eval π) = v π ^ P.natDegree := by
  have heval : P.eval π = π ^ P.natDegree +
      ∑ j ∈ Finset.range P.natDegree, P.coeff j * π ^ j := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, one_mul, add_comm]
  rcases Nat.eq_zero_or_pos P.natDegree with h0 | hpos
  · rw [heval, h0, Finset.range_zero, Finset.sum_empty, add_zero, pow_zero, pow_zero, map_one]
  · have hpow_pos : 0 < v π ^ P.natDegree := lt_of_le_of_lt zero_le (hcoeff 0 hpos)
    have hsum_lt : v (∑ j ∈ Finset.range P.natDegree, P.coeff j * π ^ j) <
        v (π ^ P.natDegree) := by
      rw [map_pow]
      refine v.map_sum_lt hpow_pos.ne' fun j hj ↦ ?_
      rw [map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one₀ zero_le hπ))
        (hcoeff j (Finset.mem_range.mp hj))
    rw [heval, v.map_add_eq_of_lt_left hsum_lt, map_pow]

/-- Algebra-evaluation variant of `valuation_eval_eq_pow_of_lt` for $P \in O[X]$ at $\pi \in A$. -/
theorem valuation_aeval_eq_pow_of_lt {O A Γ₀ : Type*} [CommRing O] [CommRing A] [Algebra O A]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation A Γ₀) {P : O[X]} (hP : P.Monic) {π : A}
    (hπ : v π ≤ 1)
    (hcoeff : ∀ j < P.natDegree, v (algebraMap O A (P.coeff j)) < v π ^ P.natDegree) :
    v (aeval π P) = v π ^ P.natDegree := by
  rcases subsingleton_or_nontrivial A with _ | _
  · rw [Subsingleton.elim (aeval π P) 1, Subsingleton.elim π 1, map_one, one_pow]
  rw [aeval_def, eval₂_eq_eval_map]
  have hdeg : (P.map (algebraMap O A)).natDegree = P.natDegree := hP.natDegree_map _
  rw [← hdeg]
  refine valuation_eval_eq_pow_of_lt v (hP.map _) hπ fun j hj ↦ ?_
  rw [hdeg] at hj ⊢
  rw [coeff_map]
  exact hcoeff j hj

private lemma addVal_add_eq_of_lt {S : Type*} [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    {x y : S} (hlt : IsDiscreteValuationRing.addVal S x < IsDiscreteValuationRing.addVal S y) :
    IsDiscreteValuationRing.addVal S (x + y) = IsDiscreteValuationRing.addVal S x := by
  have hle : IsDiscreteValuationRing.addVal S x ≤ IsDiscreteValuationRing.addVal S (x + y) :=
    le_trans (le_min le_rfl hlt.le) (IsDiscreteValuationRing.addVal_add (R := S) (a := x) (b := y))
  refine le_antisymm ?_ hle
  by_contra! hgt
  have hx : x = (x + y) + (-y) := by ring
  have hneg : IsDiscreteValuationRing.addVal S (-y) = IsDiscreteValuationRing.addVal S y :=
    (IsDiscreteValuationRing.addVal_eq_iff_associated (-y) y).mpr ⟨-1, by simp⟩
  have hm := IsDiscreteValuationRing.addVal_add (R := S) (a := x + y) (b := -y)
  rw [← hx, hneg] at hm
  exact not_lt_of_ge hm (lt_min hgt hlt)

/-- **Additive DVR ultrametric dominance for monic polynomials.** -/
theorem addVal_aeval_eq_mul_of_lt {O S : Type*} [CommRing O] [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing S] [Algebra O S] {P : O[X]} (hP : P.Monic) {π : S}
    (hcoeff : ∀ j < P.natDegree, (P.natDegree : ℕ∞) * IsDiscreteValuationRing.addVal S π <
      IsDiscreteValuationRing.addVal S (algebraMap O S (P.coeff j))) :
    IsDiscreteValuationRing.addVal S (aeval π P) =
      (P.natDegree : ℕ∞) * IsDiscreteValuationRing.addVal S π := by
  have heval : aeval π P = π ^ P.natDegree +
      ∑ j ∈ Finset.range P.natDegree, algebraMap O S (P.coeff j) * π ^ j := by
    rw [aeval_def, eval₂_eq_eval_map, eval_eq_sum_range, hP.natDegree_map,
      Finset.sum_range_succ, coeff_map, hP.coeff_natDegree, map_one, one_mul, add_comm]
    exact congrArg (π ^ P.natDegree + ·) (Finset.sum_congr rfl fun j _ ↦ by rw [coeff_map])
  rcases Nat.eq_zero_or_pos P.natDegree with h0 | hpos
  · rw [heval, h0, Finset.range_zero, Finset.sum_empty, add_zero, pow_zero, Nat.cast_zero,
      zero_mul, IsDiscreteValuationRing.addVal_one]
  · have hlead : IsDiscreteValuationRing.addVal S (π ^ P.natDegree) =
        (P.natDegree : ℕ∞) * IsDiscreteValuationRing.addVal S π := by
      rw [IsDiscreteValuationRing.addVal_pow, nsmul_eq_mul]
    have hsum_gt : ∀ m ≤ P.natDegree, (P.natDegree : ℕ∞) * IsDiscreteValuationRing.addVal S π <
        IsDiscreteValuationRing.addVal S
          (∑ j ∈ Finset.range m, algebraMap O S (P.coeff j) * π ^ j) := by
      intro m hm
      induction m with
      | zero =>
        rw [Finset.range_zero, Finset.sum_empty, IsDiscreteValuationRing.addVal_zero]
        exact lt_of_lt_of_le (hcoeff 0 hpos) le_top
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have hm_lt : m < P.natDegree := Nat.lt_of_succ_le hm
        have hterm : (P.natDegree : ℕ∞) * IsDiscreteValuationRing.addVal S π <
            IsDiscreteValuationRing.addVal S (algebraMap O S (P.coeff m) * π ^ m) := by
          rw [IsDiscreteValuationRing.addVal_mul]
          exact lt_of_lt_of_le (hcoeff m hm_lt) le_self_add
        exact lt_of_lt_of_le (lt_min (ih hm_lt.le) hterm)
          (IsDiscreteValuationRing.addVal_add (R := S))
    rw [heval, addVal_add_eq_of_lt (hlead ▸ hsum_gt P.natDegree le_rfl), hlead]

/-- **Prime-power cyclotomic uniformizer associate law.** For a primitive $p^k$-th root of unity
$\zeta$ ($k \ge 1$) in an integral domain $A$, $(\zeta - 1)^{\varphi(p^k)}$ is associated to $p$. -/
theorem associated_sub_one_pow_totient_prime_pow {A : Type*} [CommRing A] [IsDomain A]
    {p : ℕ} [hp : Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) {ζ : A} (hζ : IsPrimitiveRoot ζ (p ^ k)) :
    Associated ((ζ - 1) ^ Nat.totient (p ^ k)) (p : A) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show p ^ (1 + m) = p ^ (m + 1) by rw [add_comm]] at hζ ⊢
  have heval1 : (cyclotomic (p ^ (m + 1)) A).eval 1 = (p : A) := by
    have hc0 := coeff_zero_cyclotomic_prime_pow_comp_X_add_one (R := A) p m
    rwa [coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_one, zero_add] at hc0
  rw [← heval1, cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  rw [← hζ.card_primitiveRoots, ← Finset.prod_const]
  refine Associated.prod _ _ _ fun η hη ↦ ?_
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero (m + 1) hp.out.ne_zero⟩
  obtain ⟨i, -, hi, rfl⟩ := hζ.isPrimitiveRoot_iff.mp (isPrimitiveRoot_of_mem_primitiveRoots hη)
  simpa using (hζ.associated_sub_one_pow_sub_one_of_coprime hi).neg_right

/-- Under any valuation $v : A \to \Gamma_0$ on an integral domain $A$, any two primitive $p^k$-th
roots of unity ($k \ge 1$) satisfy $v(\eta - 1) = v(\zeta - 1) \le 1$. -/
theorem valuation_primitiveRoot_sub_one_eq {A Γ₀ : Type*} [CommRing A] [IsDomain A]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation A Γ₀) {p : ℕ} [hp : Fact p.Prime]
    {k : ℕ} (_ : 1 ≤ k) {ζ η : A} (hζ : IsPrimitiveRoot ζ (p ^ k))
    (hη : η ∈ primitiveRoots (p ^ k) A) :
    v (η - 1) = v (ζ - 1) ∧ v (ζ - 1) ≤ 1 := by
  have hpk_ne : p ^ k ≠ 0 := pow_ne_zero k hp.out.ne_zero
  have : NeZero (p ^ k) := ⟨hpk_ne⟩
  have hη_prim : IsPrimitiveRoot η (p ^ k) := isPrimitiveRoot_of_mem_primitiveRoots hη
  have hvζ1 : v ζ = 1 := eq_one_of_pow_eq_one₀ hpk_ne (by rw [← map_pow, hζ.pow_eq_one, map_one])
  have hvη1 : v η = 1 :=
    eq_one_of_pow_eq_one₀ hpk_ne (by rw [← map_pow, hη_prim.pow_eq_one, map_one])
  have hv_pow_sub_le : ∀ {u : A}, v u = 1 → ∀ i : ℕ, v (u ^ i - 1) ≤ v (u - 1) := fun hu i ↦ by
    rw [(geom_sum_mul _ i).symm.trans (mul_comm _ _), map_mul]
    exact mul_le_of_le_one_right' (v.map_sum_le fun m _ ↦ by rw [map_pow, hu, one_pow])
  obtain ⟨i, -, _, rfl⟩ := hζ.isPrimitiveRoot_iff.mp hη_prim
  obtain ⟨j, -, _, hj⟩ := hη_prim.isPrimitiveRoot_iff.mp hζ
  have hle2 : v (ζ - 1) ≤ v (ζ ^ i - 1) := by
    conv_lhs => rw [← hj]
    exact hv_pow_sub_le hvη1 j
  have hsub_le : v (ζ - 1) ≤ 1 := by
    rw [sub_eq_add_neg]
    exact v.map_add_le hvζ1.le (by rw [Valuation.map_neg, map_one])
  exact ⟨le_antisymm (hv_pow_sub_le hvζ1 i) hle2, hsub_le⟩

/-- Under any valuation $v : A \to \Gamma_0$ on an integral domain $A$, a primitive $p^k$-th root
of unity $\zeta$ ($k \ge 1$) satisfies $v(p \cdot 1_A) = v(\zeta - 1)^{p^{k - 1}(p - 1)}$. -/
theorem valuation_natCast_eq_sub_one_pow_totient {A Γ₀ : Type*} [CommRing A] [IsDomain A]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation A Γ₀) {p : ℕ} [hp : Fact p.Prime]
    {k : ℕ} (hk : 1 ≤ k) {ζ : A} (hζ : IsPrimitiveRoot ζ (p ^ k)) :
    v (p : A) = v (ζ - 1) ^ (p ^ (k - 1) * (p - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show p ^ (1 + m) = p ^ (m + 1) by rw [add_comm]] at hζ
  rw [show 1 + m - 1 = m by omega]
  have heval1 : (cyclotomic (p ^ (m + 1)) A).eval 1 = (p : A) := by
    have hc0 := coeff_zero_cyclotomic_prime_pow_comp_X_add_one (R := A) p m
    rwa [coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_one, zero_add] at hc0
  rw [← heval1, cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod, map_prod]
  have hfac : ∀ η ∈ primitiveRoots (p ^ (m + 1)) A, v (eval 1 (X - C η)) = v (ζ - 1) :=
    fun η hη ↦ by
      rw [eval_sub, eval_X, eval_C, ← neg_sub η 1, Valuation.map_neg]
      exact (valuation_primitiveRoot_sub_one_eq v (Nat.succ_pos m) hζ hη).1
  rw [Finset.prod_congr rfl hfac, Finset.prod_const, hζ.card_primitiveRoots,
    Nat.totient_prime_pow hp.out (Nat.succ_pos m), Nat.succ_sub_one]

end UltrametricEvaluation

/-! ### 3. Shifted Cyclotomic Root-of-Unity Product Formulas for Resultants -/

section RootProducts

/-- Over a nontrivial commutative ring $R$, if $g(X) = \prod_{i \in s} (X - r_i)$, then
$\prod_{i \in s} P(r_i) = (-1)^{(\deg P) \lvert s \rvert} \, \mathrm{Res}(P, g)$. -/
theorem prod_eval_eq_sign_mul_resultant_of_eq_prod {R ι : Type*} [CommRing R] [Nontrivial R]
    (s : Finset ι) (r : ι → R) (P : R[X]) {g : R[X]} (hg : g = ∏ i ∈ s, (X - C (r i))) :
    ∏ i ∈ s, P.eval (r i) = (-1) ^ (P.natDegree * s.card) * P.resultant g := by
  subst hg
  have hlc : ∏ i ∈ s, (X - C (r i)).leadingCoeff ≠ 0 := by
    rw [Finset.prod_congr rfl fun i _ ↦ (monic_X_sub_C (r i)).leadingCoeff, Finset.prod_const_one]
    exact one_ne_zero
  have hres : P.resultant (∏ i ∈ s, (X - C (r i))) =
      (-1) ^ (P.natDegree * s.card) * ∏ i ∈ s, P.eval (r i) := by
    rw [resultant_prod_right s P (fun i ↦ X - C (r i)) P.natDegree le_rfl hlc]
    have hterm : ∀ i ∈ s, P.resultant (X - C (r i)) P.natDegree (X - C (r i)).natDegree =
        (-1) ^ P.natDegree * P.eval (r i) := fun i _ ↦ by
      rw [natDegree_X_sub_C, resultant_X_sub_C_right _ _ _ le_rfl]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul]
  rw [hres, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Shifted roots-of-unity resultant product formula when $(1 + X)^m - 1$ splits completely. -/
theorem prod_eval_sub_one_eq_sign_mul_resultant_one_add_X_pow_sub_one {R ι : Type*} [CommRing R]
    [Nontrivial R] (s : Finset ι) (ζ : ι → R) (P : R[X]) {m : ℕ}
    (hsplit : ((1 + X) ^ m - 1 : R[X]) = ∏ i ∈ s, (X - C (ζ i - 1))) :
    s.card = m ∧
      ∏ i ∈ s, P.eval (ζ i - 1) = (-1) ^ (P.natDegree * m) * P.resultant ((1 + X) ^ m - 1) := by
  have hcard : s.card = m := by
    have hdeg := congrArg Polynomial.natDegree hsplit
    rw [TauCeti.Polynomial.natDegree_one_add_X_pow_sub_one,
      natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)] at hdeg
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one] at hdeg
    exact hdeg.symm
  refine ⟨hcard, ?_⟩
  rw [prod_eval_eq_sign_mul_resultant_of_eq_prod s (fun i ↦ ζ i - 1) P hsplit, hcard]

/-- Over an integral domain $R$ with a primitive $m$-th root of unity $\zeta$ ($m > 0$),
$(1 + X)^m - 1 = \prod_{\mu \in \mathrm{nthRootsFinset}\,m\,1} (X - (\mu - 1))$. -/
theorem one_add_X_pow_sub_one_eq_prod_nthRootsFinset {R : Type*} [CommRing R] [IsDomain R]
    {m : ℕ} (hm : 0 < m) {ζ : R} (hζ : IsPrimitiveRoot ζ m) :
    ((1 + X) ^ m - 1 : R[X]) = ∏ μ ∈ nthRootsFinset m (1 : R), (X - C (μ - 1)) := by
  have hbase := congrArg (fun f : R[X] ↦ f.comp (X + 1)) (X_pow_sub_one_eq_prod hm hζ)
  simp only [sub_comp, pow_comp, X_comp, one_comp, Polynomial.prod_comp] at hbase
  rw [add_comm (1 : R[X]) X]
  refine hbase.trans (Finset.prod_congr rfl fun μ _ ↦ ?_)
  rw [C_comp, C_sub, C_1]
  ring

/-- **Roots-of-unity resultant product formula on `nthRootsFinset`.** -/
theorem prod_nthRootsFinset_eval_sub_one_eq_resultant_prime_pow {R : Type*} [CommRing R]
    [IsDomain R] {p : ℕ} (hp : 0 < p) (n : ℕ) {ζ : R} (hζ : IsPrimitiveRoot ζ (p ^ n))
    (P : R[X]) :
    ∏ μ ∈ nthRootsFinset (p ^ n) (1 : R), P.eval (μ - 1) =
      (-1) ^ (P.natDegree * p ^ n) * P.resultant ((1 + X) ^ p ^ n - 1) :=
  (prod_eval_sub_one_eq_sign_mul_resultant_one_add_X_pow_sub_one
    (nthRootsFinset (p ^ n) (1 : R)) id P
    (one_add_X_pow_sub_one_eq_prod_nthRootsFinset (pow_pos hp n) hζ)).2

/-- **Roots-of-unity resultant product formula on `rootsOfUnity (p ^ n) R`.** -/
theorem prod_rootsOfUnity_eval_sub_one_eq_resultant_prime_pow {R : Type*} [CommRing R]
    [IsDomain R] {p : ℕ} (hp : 0 < p) (n : ℕ) [Fintype (rootsOfUnity (p ^ n) R)] {ζ : R}
    (hζ : IsPrimitiveRoot ζ (p ^ n)) (P : R[X]) :
    ∏ μ : rootsOfUnity (p ^ n) R, P.eval (((μ : Rˣ) : R) - 1) =
      (-1) ^ (P.natDegree * p ^ n) * P.resultant ((1 + X) ^ p ^ n - 1) := by
  have hpos : 0 < p ^ n := pow_pos hp n
  have : NeZero (p ^ n) := ⟨hpos.ne'⟩
  rw [← prod_nthRootsFinset_eval_sub_one_eq_resultant_prime_pow hp n hζ P]
  refine Finset.prod_bij (fun (μ : rootsOfUnity (p ^ n) R) _ ↦ ((μ : Rˣ) : R))
    (fun μ _ ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext (Units.ext h))
    (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
  · rw [mem_nthRootsFinset hpos]
    exact (mem_rootsOfUnity' (p ^ n) (μ : Rˣ)).mp μ.2
  · rw [mem_nthRootsFinset hpos] at hx
    exact ⟨rootsOfUnity.mkOfPowEq x hx, Finset.mem_univ _, rootsOfUnity.coe_mkOfPowEq hx⟩

/-- Over an integral domain $R$ with a primitive $m$-th root of unity $\zeta$,
$\Phi_m(X + 1) = \prod_{\mu \in \mathrm{primitiveRoots}\,m\,R} (X - (\mu - 1))$. -/
theorem cyclotomic_comp_X_add_one_eq_prod_primitiveRoots {R : Type*} [CommRing R] [IsDomain R]
    {m : ℕ} {ζ : R} (hζ : IsPrimitiveRoot ζ m) :
    (cyclotomic m R).comp (X + 1) = ∏ μ ∈ primitiveRoots m R, (X - C (μ - 1)) := by
  have hbase := congrArg (fun f : R[X] ↦ f.comp (X + 1))
    (cyclotomic_eq_prod_X_sub_primitiveRoots hζ)
  rw [Polynomial.prod_comp] at hbase
  refine hbase.trans (Finset.prod_congr rfl fun μ _ ↦ ?_)
  rw [sub_comp, X_comp, C_comp, C_sub, C_1]
  ring

/-- **Single-layer primitive-root resultant product formula.** -/
theorem prod_primitiveRoots_eval_sub_one_eq_resultant_cyclotomic {R : Type*} [CommRing R]
    [IsDomain R] {p k : ℕ} {ζ : R} (hζ : IsPrimitiveRoot ζ (p ^ k)) (P : R[X]) :
    ∏ μ ∈ primitiveRoots (p ^ k) R, P.eval (μ - 1) =
      (-1) ^ (P.natDegree * Nat.totient (p ^ k)) *
        P.resultant ((cyclotomic (p ^ k) R).comp (X + 1)) := by
  rw [← hζ.card_primitiveRoots]
  exact prod_eval_eq_sign_mul_resultant_of_eq_prod (primitiveRoots (p ^ k) R) (fun μ ↦ μ - 1) P
    (cyclotomic_comp_X_add_one_eq_prod_primitiveRoots hζ)

/-- **Ultrametric root-product valuation of $\mathrm{Res}(P, \Phi_{p^k}(X + 1))$.** -/
theorem valuation_resultant_cyclotomic_eq_pow_of_lt {O A Γ₀ : Type*} [CommRing O] [CommRing A]
    [IsDomain A] [Algebra O A] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation A Γ₀)
    {p : ℕ} [hp : Fact p.Prime] {e k : ℕ} (_ : 0 < e) (hk : 1 ≤ k) (hvp_pos : 0 < v (p : A))
    (hvp_lt : v (p : A) < 1) {ζ : A} (hζ : IsPrimitiveRoot ζ (p ^ k)) {P : O[X]} (hP : P.Monic)
    (hcoeff : ∀ j < P.natDegree, v (algebraMap O A (P.coeff j)) ^ e ≤ v (p : A))
    (hlt : e * P.natDegree < p ^ (k - 1) * (p - 1)) :
    v (algebraMap O A (P.resultant ((cyclotomic (p ^ k) O).comp (X + 1)))) =
      v (p : A) ^ P.natDegree := by
  set φk := p ^ (k - 1) * (p - 1)
  have hφk_eq : Nat.totient (p ^ k) = φk := Nat.totient_prime_pow hp.out (by omega)
  have hvp_eq : v (p : A) = v (ζ - 1) ^ φk := valuation_natCast_eq_sub_one_pow_totient v hk hζ
  have hφk_ne : φk ≠ 0 :=
    Nat.mul_ne_zero (pow_ne_zero _ hp.out.ne_zero) (Nat.sub_pos_of_lt hp.out.one_lt).ne'
  have hvπ_pos : 0 < v (ζ - 1) := by
    by_contra hnp
    have h0 : v (ζ - 1) = 0 := le_antisymm (not_lt.mp hnp) zero_le
    rw [hvp_eq, h0, zero_pow hφk_ne] at hvp_pos
    exact lt_irrefl 0 hvp_pos
  have hvπ_lt : v (ζ - 1) < 1 :=
    (pow_lt_one_iff_of_nonneg zero_le hφk_ne).mp (hvp_eq ▸ hvp_lt)
  have hcoeff_lt : ∀ j < P.natDegree,
      v (algebraMap O A (P.coeff j)) < v (ζ - 1) ^ P.natDegree := fun j hj ↦ by
    refine lt_of_pow_lt_pow_left₀ e zero_le ?_
    rw [← pow_mul, mul_comm P.natDegree e]
    exact lt_of_le_of_lt (hcoeff j hj) (hvp_eq ▸ pow_lt_pow_right_of_lt_one₀ hvπ_pos hvπ_lt hlt)
  let PA : A[X] := P.map (algebraMap O A)
  have hPA_deg : PA.natDegree = P.natDegree := hP.natDegree_map _
  have hres_map : algebraMap O A (P.resultant ((cyclotomic (p ^ k) O).comp (X + 1))) =
      PA.resultant ((cyclotomic (p ^ k) A).comp (X + 1)) := by
    have hcyc_map : ((cyclotomic (p ^ k) O).comp (X + 1)).map (algebraMap O A) =
        (cyclotomic (p ^ k) A).comp (X + 1) := by
      rw [Polynomial.map_comp, map_cyclotomic, Polynomial.map_add, map_X, Polynomial.map_one]
    have hcyc_deg : (((cyclotomic (p ^ k) O).comp (X + 1)).map (algebraMap O A)).natDegree =
        ((cyclotomic (p ^ k) O).comp (X + 1)).natDegree :=
      (monic_cyclotomic_comp_X_add_one (p ^ k)).natDegree_map _
    rw [← hcyc_map, resultant, ← hPA_deg, ← hcyc_deg, ← resultant, resultant_map_map]
  have hprod := prod_primitiveRoots_eval_sub_one_eq_resultant_cyclotomic hζ PA
  have hres_eq : PA.resultant ((cyclotomic (p ^ k) A).comp (X + 1)) =
      (-1) ^ (PA.natDegree * Nat.totient (p ^ k)) *
        ∏ μ ∈ primitiveRoots (p ^ k) A, PA.eval (μ - 1) := by
    rw [hprod, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hres_map, hres_eq, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul, map_prod]
  have hfac : ∀ μ ∈ primitiveRoots (p ^ k) A, v (PA.eval (μ - 1)) = v (ζ - 1) ^ P.natDegree :=
    fun μ hμ ↦ by
      obtain ⟨hμ_eq, hζ_le⟩ := valuation_primitiveRoot_sub_one_eq v hk hζ hμ
      have hval := valuation_aeval_eq_pow_of_lt v hP (hμ_eq ▸ hζ_le)
        (fun j hj ↦ hμ_eq ▸ hcoeff_lt j hj)
      rwa [aeval_def, eval₂_eq_eval_map, hμ_eq] at hval
  rw [Finset.prod_congr rfl hfac, Finset.prod_const, hζ.card_primitiveRoots, hφk_eq, ← pow_mul,
    mul_comm P.natDegree φk, pow_mul, ← hvp_eq]

end RootProducts

/-! ### 4. Sharp Single-Layer Associate, Norm, and Two-Generator Cardinality Law -/

section SingleLayerLaw

/-- Over any commutative ring $R$, for prime $p$ and $k \ge 1$,
$\Phi_{p^k}(X + 1) = X^{p^{k - 1}(p - 1)} + p Q(X)$ for some $Q \in R[X]$ with $Q(0) = 1$. -/
theorem exists_cyclotomic_comp_X_add_one_eq_X_pow_add_natCast_mul {p : ℕ} [hp : Fact p.Prime]
    (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    ∃ Q : R[X], Q.coeff 0 = 1 ∧
      (cyclotomic (p ^ k) R).comp (X + 1) = X ^ (p ^ (k - 1) * (p - 1)) + C (p : R) * Q := by
  set φk := p ^ (k - 1) * (p - 1)
  have hφk_tot : (p ^ k).totient = φk := Nat.totient_prime_pow hp.out (by omega)
  have hφk_pos : 0 < φk := Nat.mul_pos (pow_pos hp.out.pos _) (Nat.sub_pos_of_lt hp.out.one_lt)
  set D : ℤ[X] := (cyclotomic (p ^ k) ℤ).comp (X + 1) - X ^ φk
  have hmod : D.map (Int.castRingHom (ZMod p)) = 0 := by
    simp only [D, Polynomial.map_sub, Polynomial.map_comp, map_cyclotomic, Polynomial.map_add,
      map_X, Polynomial.map_one, Polynomial.map_pow]
    rw [cyclotomic_prime_pow_comp_X_add_one_eq_X_pow p k, hφk_tot, sub_self]
  have hdvd : C (p : ℤ) ∣ D := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    have hi := congrArg (fun f : (ZMod p)[X] ↦ f.coeff i) hmod
    rwa [coeff_map, coeff_zero, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd] at hi
  obtain ⟨QZ, hQZ⟩ := hdvd
  have hQZ0 : QZ.coeff 0 = 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hp_pow : p ^ (1 + m) = p ^ (m + 1) := by rw [add_comm]
    have hc0 := congrArg (fun f : ℤ[X] ↦ f.coeff 0) hQZ
    simp only [D, hp_pow, coeff_sub, coeff_zero_cyclotomic_prime_pow_comp_X_add_one,
      coeff_X_pow, hφk_pos.ne, ↓reduceIte, sub_zero, coeff_C_mul] at hc0
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
      (hc0.symm.trans (mul_one (p : ℤ)).symm)
  refine ⟨QZ.map (Int.castRingHom R), by rw [coeff_map, hQZ0, map_one], ?_⟩
  have hZ : (cyclotomic (p ^ k) ℤ).comp (X + 1) = X ^ φk + C (p : ℤ) * QZ := by
    rw [← hQZ]
    simp [D]
  simpa [Polynomial.map_comp] using congrArg (Polynomial.map (Int.castRingHom R)) hZ

/-- **Sharp Weierstrass cyclotomic unit-associate theorem.** -/
theorem exists_mk_cyclotomic_prime_pow_comp_X_add_one_eq_mul_unit_of_lt {O : Type*} [CommRing O]
    {I : Ideal O} {P : O[X]} {p e k : ℕ} [Fact p.Prime] (hP : P.IsDistinguishedAt I)
    (hI : I ^ e ≤ Ideal.span {(p : O)}) (hk : 1 ≤ k)
    (hlt : e * P.natDegree < p ^ (k - 1) * (p - 1)) :
    ∃ u : (O⟦X⟧ ⧸ Ideal.span {(P : O⟦X⟧)})ˣ,
      Ideal.Quotient.mk (Ideal.span {(P : O⟦X⟧)})
        (((cyclotomic (p ^ k) O).comp (X + 1) : O[X]) : O⟦X⟧) =
        (p : O⟦X⟧ ⧸ Ideal.span {(P : O⟦X⟧)}) * u := by
  set J := Ideal.span {(P : O⟦X⟧)}
  set t := Ideal.Quotient.mk J PowerSeries.X
  set φk := p ^ (k - 1) * (p - 1)
  have hmk : ∀ g : O[X], Ideal.Quotient.mk J (g : O⟦X⟧) = aeval t g := fun g ↦ by
    simpa only [Ideal.Quotient.mkₐ_eq_mk] using
      PowerSeries.algHom_coe_eq_aeval (Ideal.Quotient.mkₐ O J) g
  have hroot : aeval t P = 0 := by
    rw [← hmk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨z, hz⟩ := hP.natCast_dvd_pow_of_aeval_eq_zero hI hroot
  obtain ⟨Q, hQ0, hcyc⟩ := exists_cyclotomic_comp_X_add_one_eq_X_pow_add_natCast_mul (p := p) O hk
  have hQ_split : Q = 1 + X * Q.divX := by
    conv_lhs => rw [← X_mul_divX_add Q, hQ0, C_1, add_comm]
  have hlt' : P.natDegree * e < φk := by rwa [mul_comm] at hlt
  obtain ⟨r, hr⟩ : ∃ r : ℕ, φk = P.natDegree * e + 1 + r := ⟨φk - (P.natDegree * e + 1), by omega⟩
  have ht_φk : t ^ φk = (p : O⟦X⟧ ⧸ J) * (t * (z * t ^ r)) := by
    rw [hr, pow_add, pow_add, pow_one, hz]
    ring
  obtain ⟨z0, rfl⟩ := Ideal.Quotient.mk_surjective z
  set W : O⟦X⟧ := z0 * PowerSeries.X ^ r + ((Q.divX : O[X]) : O⟦X⟧)
  have hunit : IsUnit (1 + PowerSeries.X * W) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_one, map_mul,
      PowerSeries.constantCoeff_X, zero_mul, add_zero]
    exact isUnit_one
  refine ⟨(hunit.map (Ideal.Quotient.mk J)).unit, ?_⟩
  rw [IsUnit.unit_spec, hmk, hcyc, hQ_split, map_add, map_pow, aeval_X, map_mul, aeval_C,
    map_natCast, map_add, map_one, map_mul, aeval_X, ← hmk Q.divX, ht_φk]
  simp only [W, t, map_add, map_mul, map_pow, map_one]
  ring

/-- **Dual associate law modulo $\Phi_{p^k}(X + 1)$.** -/
theorem exists_mk_distinguished_eq_X_pow_mul_unit_mod_cyclotomic {O : Type*} [CommRing O]
    {P : O[X]} {p k : ℕ} [Fact p.Prime] (hP : P.IsDistinguishedAt (Ideal.span {(p : O)}))
    (hk : 1 ≤ k) (hlt : P.natDegree < p ^ (k - 1) * (p - 1)) :
    ∃ u : (O⟦X⟧ ⧸ Ideal.span {(((cyclotomic (p ^ k) O).comp (X + 1) : O[X]) : O⟦X⟧)})ˣ,
      Ideal.Quotient.mk (Ideal.span {(((cyclotomic (p ^ k) O).comp (X + 1) : O[X]) : O⟦X⟧)})
        (P : O⟦X⟧) =
        Ideal.Quotient.mk (Ideal.span {(((cyclotomic (p ^ k) O).comp (X + 1) : O[X]) : O⟦X⟧)})
          (PowerSeries.X ^ P.natDegree) *
          (u : O⟦X⟧ ⧸ Ideal.span {(((cyclotomic (p ^ k) O).comp (X + 1) : O[X]) : O⟦X⟧)}) := by
  set ξ : O[X] := (cyclotomic (p ^ k) O).comp (X + 1)
  set J := Ideal.span {(ξ : O⟦X⟧)}
  set φk := p ^ (k - 1) * (p - 1)
  obtain ⟨Q, hQ0, hξ⟩ := exists_cyclotomic_comp_X_add_one_eq_X_pow_add_natCast_mul (p := p) O hk
  have hQ_unit : IsUnit (Q : O⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe, hQ0]
    exact isUnit_one
  set uQ := hQ_unit.unit
  have hp_mod : Ideal.Quotient.mk J (PowerSeries.C (p : O)) =
      Ideal.Quotient.mk J (-(↑uQ⁻¹ : O⟦X⟧) * PowerSeries.X ^ φk) := by
    have hzero : Ideal.Quotient.mk J (ξ : O⟦X⟧) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    have hcoe : (ξ : O⟦X⟧) = PowerSeries.X ^ φk + PowerSeries.C (p : O) * (uQ : O⟦X⟧) := by
      change (((cyclotomic (p ^ k) O).comp (X + 1) : O[X]) : O⟦X⟧) =
        PowerSeries.X ^ φk + PowerSeries.C (p : O) * (Q : O⟦X⟧)
      rw [hξ, Polynomial.coe_add, Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_mul,
        Polynomial.coe_C]
    rw [hcoe, map_add, map_mul] at hzero
    have hmul := congrArg (fun y ↦ y * Ideal.Quotient.mk J (↑uQ⁻¹ : O⟦X⟧))
      (eq_neg_of_add_eq_zero_right hzero)
    simp only [mul_assoc, ← map_mul, Units.mul_inv, mul_one] at hmul
    rw [hmul, map_mul, map_neg]
    ring
  have hcoeff_div : ∀ j : ℕ, ∃ b : O, j < P.natDegree → P.coeff j = (p : O) * b := fun j ↦ by
    by_cases hj : j < P.natDegree
    · obtain ⟨bj, hbj⟩ := Ideal.mem_span_singleton.mp (hP.1.mem hj)
      exact ⟨bj, fun _ ↦ hbj⟩
    · exact ⟨0, fun h ↦ absurd h hj⟩
  choose b hb using hcoeff_div
  set S : O⟦X⟧ := ∑ j ∈ Finset.range P.natDegree,
    PowerSeries.C (b j) * (-(↑uQ⁻¹ : O⟦X⟧)) * PowerSeries.X ^ (φk + j - P.natDegree - 1)
  have hunit : IsUnit (1 + PowerSeries.X * S) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_one, map_mul,
      PowerSeries.constantCoeff_X, zero_mul, add_zero]
    exact isUnit_one
  refine ⟨(hunit.map (Ideal.Quotient.mk J)).unit, ?_⟩
  have hP_sum : (P : O⟦X⟧) = PowerSeries.X ^ P.natDegree +
      ∑ j ∈ Finset.range P.natDegree, PowerSeries.C (P.coeff j) * PowerSeries.X ^ j := by
    have hpoly : P = X ^ P.natDegree + ∑ j ∈ Finset.range P.natDegree, C (P.coeff j) * X ^ j := by
      conv_lhs => rw [as_sum_range_C_mul_X_pow P]
      rw [Finset.sum_range_succ, hP.monic.coeff_natDegree, C_1, one_mul, add_comm]
    conv_lhs => rw [hpoly]
    rw [Polynomial.coe_add, Polynomial.coe_pow, Polynomial.coe_X,
      ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    simp
  rw [IsUnit.unit_spec, hP_sum, map_add, map_sum, map_add, map_one, map_mul, mul_add, mul_one]
  congr 1
  rw [← mul_assoc]
  dsimp only [S]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < P.natDegree := Finset.mem_range.mp hj
  have hexp : P.natDegree + 1 + (φk + j - P.natDegree - 1) = φk + j := by omega
  rw [hb j hj_lt, map_mul PowerSeries.C, mul_assoc, map_mul, hp_mod, ← map_mul, ← map_mul,
    ← map_mul]
  congr 1
  have hpow_eq : (PowerSeries.X : O⟦X⟧) ^ P.natDegree * PowerSeries.X *
      PowerSeries.X ^ (φk + j - P.natDegree - 1) = PowerSeries.X ^ φk * PowerSeries.X ^ j := by
    rw [← pow_succ, ← pow_add, hexp, pow_add]
  calc (-(↑uQ⁻¹ : O⟦X⟧) * PowerSeries.X ^ φk) * (PowerSeries.C (b j) * PowerSeries.X ^ j)
      = PowerSeries.C (b j) * -(↑uQ⁻¹ : O⟦X⟧) * (PowerSeries.X ^ φk * PowerSeries.X ^ j) := by
        ring
    _ = PowerSeries.C (b j) * -(↑uQ⁻¹ : O⟦X⟧) * (PowerSeries.X ^ P.natDegree * PowerSeries.X *
          PowerSeries.X ^ (φk + j - P.natDegree - 1)) := by rw [← hpow_eq]
    _ = PowerSeries.X ^ P.natDegree * PowerSeries.X * (PowerSeries.C (b j) * -(↑uQ⁻¹ : O⟦X⟧) *
          PowerSeries.X ^ (φk + j - P.natDegree - 1)) := by ring

/-- Unramified DVR specialization of `exists_mk_distinguished_eq_X_pow_mul_unit_mod_cyclotomic`. -/
theorem exists_mk_distinguished_eq_X_pow_mul_unit_of_ramificationIndex_eq_one
    {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CharZero O] (he1 : ramificationIndex p O = 1) {P : O[X]}
    (hP : P.IsDistinguishedAt (maximalIdeal O)) {k : ℕ} (hk : 1 ≤ k)
    (hlt : P.natDegree < p ^ (k - 1) * (p - 1)) :
    ∃ u : (O⟦X⟧ ⧸ Ideal.span {(((cyclotomic (p ^ k) O).comp (X + 1) : O[X]) : O⟦X⟧)})ˣ,
      Ideal.Quotient.mk (Ideal.span {(((cyclotomic (p ^ k) O).comp (X + 1) : O[X]) : O⟦X⟧)})
        (P : O⟦X⟧) =
        Ideal.Quotient.mk (Ideal.span {(((cyclotomic (p ^ k) O).comp (X + 1) : O[X]) : O⟦X⟧)})
          (PowerSeries.X ^ P.natDegree) *
          (u : O⟦X⟧ ⧸ Ideal.span {(((cyclotomic (p ^ k) O).comp (X + 1) : O[X]) : O⟦X⟧)}) := by
  have hmax : maximalIdeal O = Ideal.span {(p : O)} := by
    have hspan := span_natCast_eq_maximalIdeal_pow_ramificationIndex p O
    rw [he1, pow_one] at hspan
    exact hspan.symm
  rw [hmax] at hP
  exact exists_mk_distinguished_eq_X_pow_mul_unit_mod_cyclotomic hP hk hlt

/-- **Sharp single-layer norm theorem.** Over an $I$-adically complete ring $O$, for $k \ge 1$
with $e \deg P < p^{k - 1}(p - 1)$, $N_{H/O}(\Phi_{p^k}(X + 1))$ is associated to $p^{\deg P}$. -/
theorem associated_norm_mk_cyclotomic_of_lt {O : Type*} [CommRing O] {I : Ideal O}
    [IsAdicComplete I O] {P : O[X]} {p e k : ℕ} [Fact p.Prime] (hP : P.IsDistinguishedAt I)
    (hI : I ^ e ≤ Ideal.span {(p : O)}) (hk : 1 ≤ k)
    (hlt : e * P.natDegree < p ^ (k - 1) * (p - 1)) :
    Associated (Algebra.norm O (Ideal.Quotient.mk (Ideal.span {(P : O⟦X⟧)})
      (((cyclotomic (p ^ k) O).comp (X + 1) : O[X]) : O⟦X⟧))) ((p : O) ^ P.natDegree) := by
  nontriviality O
  obtain ⟨u, hu⟩ := exists_mk_cyclotomic_prime_pow_comp_X_add_one_eq_mul_unit_of_lt hP hI hk hlt
  have H := hP.isWeierstrassFactorizationAt
  have := H.free_quotient
  rw [hu, map_mul, ← map_natCast (algebraMap O _), Algebra.norm_algebraMap, H.finrank_quotient]
  exact associated_mul_unit_left _ _ (u.isUnit.map _)

/-- **Sharp single-layer resultant associate theorem.** -/
theorem associated_resultant_cyclotomic_of_lt {O : Type*} [CommRing O] {I : Ideal O}
    [IsAdicComplete I O] {P : O[X]} {p e k : ℕ} [Fact p.Prime] (hP : P.IsDistinguishedAt I)
    (hI : I ^ e ≤ Ideal.span {(p : O)}) (hk : 1 ≤ k)
    (hlt : e * P.natDegree < p ^ (k - 1) * (p - 1)) :
    Associated (P.resultant ((cyclotomic (p ^ k) O).comp (X + 1))) ((p : O) ^ P.natDegree) := by
  rw [← hP.isWeierstrassFactorizationAt.norm_mk_coe_eq_resultant]
  exact associated_norm_mk_cyclotomic_of_lt hP hI hk hlt

/-- Canonical $R$-linear equivalence identifying `QuotSMulTop b (R ⧸ Ideal.span {a})` with
`R ⧸ Ideal.span {a, b}`. -/
@[expose] noncomputable def quotSMulTopEquivQuotSpanPair {R : Type*} [CommRing R] (a b : R) :
    QuotSMulTop b (R ⧸ Ideal.span {a}) ≃ₗ[R] (R ⧸ Ideal.span {a, b}) := by
  let I : Ideal R := Ideal.span {a}
  let K : Ideal R := Ideal.span {a, b}
  have hle : I ≤ K := Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert a {b}))
  let φ : (R ⧸ I) →ₗ[R] (R ⧸ K) := Submodule.mapQ I K LinearMap.id hle
  have hsurj : Function.Surjective φ := fun q ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨Ideal.Quotient.mk I r, rfl⟩
  have hker : (b • ⊤ : Submodule R (R ⧸ I)) = LinearMap.ker φ := by
    ext x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hK_sup : K = I ⊔ Ideal.span {b} := by
      dsimp only [K, I]
      rw [← Ideal.span_union, Set.singleton_union]
    change Ideal.Quotient.mk I r ∈ (b • ⊤ : Submodule R (R ⧸ I)) ↔ Ideal.Quotient.mk K r = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, hK_sup, Submodule.mem_sup]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, _, hy⟩
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
      change Ideal.Quotient.mk I (b * s) = Ideal.Quotient.mk I r at hy
      exact ⟨r - b * s, Ideal.Quotient.eq.mp hy.symm, b * s,
        Ideal.mem_span_singleton.mpr ⟨s, rfl⟩, by ring⟩
    · rintro ⟨u, hu, v, hv, rfl⟩
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hv
      refine ⟨Ideal.Quotient.mk I s, Submodule.mem_top, ?_⟩
      change Ideal.Quotient.mk I (b * s) = Ideal.Quotient.mk I (u + b * s)
      exact Ideal.Quotient.eq.mpr (by simpa using neg_mem hu)
  exact Submodule.quotEquivOfEq (b • ⊤) (LinearMap.ker φ) hker ≪≫ₗ
    φ.quotKerEquivOfSurjective hsurj

private lemma natCard_quotient_span_eq_pow_addVal {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {δ : O} (hδ : δ ≠ 0) :
    ∃ c : ℕ, IsDiscreteValuationRing.addVal O δ = c ∧
      Nat.card (O ⧸ Ideal.span {δ}) = Nat.card (ResidueField O) ^ c := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨c, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hδ hϖ
  refine ⟨c, IsDiscreteValuationRing.addVal_def' u hϖ c, ?_⟩
  rw [Ideal.span_singleton_mul_left_unit u.isUnit, ← Ideal.span_singleton_pow,
    ← hϖ.maximalIdeal_eq, TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow]

/-- Sharp DVR valuation of $\mathrm{Res}(P, \Phi_{p^k}(X + 1))$ above the layer threshold. -/
theorem addVal_resultant_cyclotomic_of_lt {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [IsAdicComplete (maximalIdeal O) O]
    {P : O[X]} (hP : P.IsDistinguishedAt (maximalIdeal O)) {k : ℕ} (hk : 1 ≤ k)
    (hlt : ramificationIndex p O * P.natDegree < p ^ (k - 1) * (p - 1)) :
    IsDiscreteValuationRing.addVal O (P.resultant ((cyclotomic (p ^ k) O).comp (X + 1))) =
      ((ramificationIndex p O * P.natDegree : ℕ) : ℕ∞) := by
  have hassoc := associated_resultant_cyclotomic_of_lt hP
    (span_natCast_eq_maximalIdeal_pow_ramificationIndex p O).symm.le hk hlt
  rw [(IsDiscreteValuationRing.addVal_eq_iff_associated _ _).mpr hassoc,
    IsDiscreteValuationRing.addVal_pow, ← coe_ramificationIndex p O, nsmul_eq_mul, mul_comm]
  push_cast
  rfl

/-- **Single-layer two-generator quotient finiteness.** -/
theorem finite_quotient_span_pair_cyclotomic_of_lt {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [IsAdicComplete (maximalIdeal O) O]
    [Finite (ResidueField O)] {P : O[X]} (hP : P.IsDistinguishedAt (maximalIdeal O)) {k : ℕ}
    (hk : 1 ≤ k) (hlt : ramificationIndex p O * P.natDegree < p ^ (k - 1) * (p - 1)) :
    Finite (O⟦X⟧ ⧸ Ideal.span {(P : O⟦X⟧),
      (((cyclotomic (p ^ k) O).comp (X + 1) : O[X]) : O⟦X⟧)}) := by
  have H := hP.isWeierstrassFactorizationAt
  have hp0 : (p : O) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hassoc := associated_norm_mk_cyclotomic_of_lt hP
    (span_natCast_eq_maximalIdeal_pow_ramificationIndex p O).symm.le hk hlt
  have hfin : Finite (QuotSMulTop (((cyclotomic (p ^ k) O).comp (X + 1) : O[X]) : O⟦X⟧)
      (O⟦X⟧ ⧸ Ideal.span {(P : O⟦X⟧)})) :=
    (H.finite_quotSMulTop_iff _).mpr (hassoc.ne_zero_iff.mpr (pow_ne_zero _ hp0))
  exact Finite.of_equiv _ (quotSMulTopEquivQuotSpanPair (P : O⟦X⟧) _).toEquiv

/-- **Exact single-layer two-generator quotient cardinality law.** -/
theorem natCard_quotient_span_pair_cyclotomic_of_lt {p : ℕ} [Fact p.Prime] {O : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [IsAdicComplete (maximalIdeal O) O] {P : O[X]} (hP : P.IsDistinguishedAt (maximalIdeal O))
    {k : ℕ} (hk : 1 ≤ k) (hlt : ramificationIndex p O * P.natDegree < p ^ (k - 1) * (p - 1)) :
    Nat.card (O⟦X⟧ ⧸ Ideal.span {(P : O⟦X⟧),
      (((cyclotomic (p ^ k) O).comp (X + 1) : O[X]) : O⟦X⟧)}) =
      Nat.card (ResidueField O) ^ (ramificationIndex p O * P.natDegree) := by
  have H := hP.isWeierstrassFactorizationAt
  have hp0 : (p : O) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  set ξ : O[X] := (cyclotomic (p ^ k) O).comp (X + 1)
  have hassoc := associated_norm_mk_cyclotomic_of_lt hP
    (span_natCast_eq_maximalIdeal_pow_ramificationIndex p O).symm.le hk hlt
  have hδ : Algebra.norm O (Ideal.Quotient.mk (Ideal.span {(P : O⟦X⟧)}) (ξ : O⟦X⟧)) ≠ 0 :=
    hassoc.ne_zero_iff.mpr (pow_ne_zero _ hp0)
  rw [← Nat.card_congr (quotSMulTopEquivQuotSpanPair (P : O⟦X⟧) (ξ : O⟦X⟧)).toEquiv,
    H.natCard_quotSMulTop hδ]
  obtain ⟨c, hc_val, hc_card⟩ := natCard_quotient_span_eq_pow_addVal hδ
  have hval : IsDiscreteValuationRing.addVal O
      (Algebra.norm O (Ideal.Quotient.mk (Ideal.span {(P : O⟦X⟧)}) (ξ : O⟦X⟧))) =
      ((ramificationIndex p O * P.natDegree : ℕ) : ℕ∞) := by
    rw [H.norm_mk_coe_eq_resultant]
    exact addVal_resultant_cyclotomic_of_lt hP hk hlt
  rw [hc_card, ENat.natCast_inj.mp (hc_val.symm.trans hval)]

/-- Unramified DVR specialization ($e = 1$) of `natCard_quotient_span_pair_cyclotomic_of_lt`. -/
theorem natCard_quotient_span_pair_cyclotomic_of_ramificationIndex_eq_one {p : ℕ} [Fact p.Prime]
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [IsAdicComplete (maximalIdeal O) O] (he1 : ramificationIndex p O = 1) {P : O[X]}
    (hP : P.IsDistinguishedAt (maximalIdeal O)) {k : ℕ} (hk : 1 ≤ k)
    (hlt : P.natDegree < p ^ (k - 1) * (p - 1)) :
    Nat.card (O⟦X⟧ ⧸ Ideal.span {(P : O⟦X⟧),
      (((cyclotomic (p ^ k) O).comp (X + 1) : O[X]) : O⟦X⟧)}) =
      Nat.card (ResidueField O) ^ P.natDegree := by
  have hlt' : ramificationIndex p O * P.natDegree < p ^ (k - 1) * (p - 1) := by
    rwa [he1, one_mul]
  simpa only [he1, one_mul] using natCard_quotient_span_pair_cyclotomic_of_lt hP hk hlt'

/-- Classical $\mathbb{Z}_p$ single-layer cardinality and valuation law above $n_0$. -/
theorem natCard_quotient_span_pair_cyclotomic_padicInt (p : ℕ) [Fact p.Prime] {P : ℤ_[p][X]}
    (hP : P.IsDistinguishedAt (maximalIdeal ℤ_[p])) {k : ℕ}
    (hk : ultrametricLayerThreshold p 1 P.natDegree < k) :
    Finite (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(P : ℤ_[p]⟦X⟧),
        (((cyclotomic (p ^ k) ℤ_[p]).comp (X + 1) : ℤ_[p][X]) : ℤ_[p]⟦X⟧)}) ∧
      Nat.card (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(P : ℤ_[p]⟦X⟧),
        (((cyclotomic (p ^ k) ℤ_[p]).comp (X + 1) : ℤ_[p][X]) : ℤ_[p]⟦X⟧)}) =
        p ^ P.natDegree ∧
      padicValNat p (Nat.card (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(P : ℤ_[p]⟦X⟧),
        (((cyclotomic (p ^ k) ℤ_[p]).comp (X + 1) : ℤ_[p][X]) : ℤ_[p]⟦X⟧)})) =
        P.natDegree := by
  have hk1 : 1 ≤ k := by omega
  have hlt : ramificationIndex p ℤ_[p] * P.natDegree < p ^ (k - 1) * (p - 1) := by
    rw [ramificationIndex_padicInt p]
    exact lt_pow_mul_of_ultrametricLayerThreshold_lt (Fact.out : p.Prime).two_le hk
  have hcard : Nat.card (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(P : ℤ_[p]⟦X⟧),
      (((cyclotomic (p ^ k) ℤ_[p]).comp (X + 1) : ℤ_[p][X]) : ℤ_[p]⟦X⟧)}) = p ^ P.natDegree := by
    rw [natCard_quotient_span_pair_cyclotomic_of_lt hP hk1 hlt, PadicInt.card_residueField p,
      ramificationIndex_padicInt p, one_mul]
  refine ⟨finite_quotient_span_pair_cyclotomic_of_lt hP hk1 hlt, hcard, ?_⟩
  rw [hcard, Nat.padicValNat_def, multiplicity_base_pow (Fact.out : p.Prime).one_lt]

end SingleLayerLaw

/-! ### 5. Sharp Multi-Layer Relative-Norm and Coinvariant Growth Above $n_0(p, e, \lambda)$ -/

section SharpTransition

private lemma associated_norm_nuSeries_of_ultrametricLayerThreshold_le {p : ℕ} [Fact p.Prime]
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [IsAdicComplete (maximalIdeal O) O] {P : O[X]} (hP : P.IsDistinguishedAt (maximalIdeal O))
    {n₀ : ℕ} (hn₀ : ultrametricLayerThreshold p (ramificationIndex p O) P.natDegree ≤ n₀)
    (n : ℕ) :
    Associated (Algebra.norm O (Ideal.Quotient.mk (Ideal.span {(P : O⟦X⟧)}) (nuSeries p O n₀ n)))
      ((p : O) ^ (P.natDegree * (n - n₀))) := by
  rw [nuSeries_eq_prod_cyclotomic, map_prod, map_prod, pow_mul, ← Nat.card_Ico n₀ n,
    ← Finset.prod_const]
  refine Associated.prod _ _ _ fun j hj ↦ ?_
  have hlt : ramificationIndex p O * P.natDegree < p ^ ((j + 1) - 1) * (p - 1) :=
    lt_pow_mul_of_ultrametricLayerThreshold_lt (Fact.out : p.Prime).two_le
      (lt_of_le_of_lt hn₀ (Nat.lt_succ_of_le (Finset.mem_Ico.mp hj).1))
  exact associated_norm_mk_cyclotomic_of_lt hP
    (span_natCast_eq_maximalIdeal_pow_ramificationIndex p O).symm.le (Nat.succ_pos j) hlt

/-- **Sharp horizontal relative-norm cardinality law above `ultrametricLayerThreshold`.** -/
theorem natCard_quotSMulTop_nuSeries_of_ultrametricLayerThreshold_le {p : ℕ} [Fact p.Prime]
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [IsAdicComplete (maximalIdeal O) O] {P : O[X]} (hP : P.IsDistinguishedAt (maximalIdeal O))
    {n₀ : ℕ} (hn₀ : ultrametricLayerThreshold p (ramificationIndex p O) P.natDegree ≤ n₀)
    (n : ℕ) :
    Nat.card (QuotSMulTop (nuSeries p O n₀ n) (O⟦X⟧ ⧸ Ideal.span {(P : O⟦X⟧)})) =
      Nat.card (ResidueField O) ^ (ramificationIndex p O * P.natDegree * (n - n₀)) := by
  have H := hP.isWeierstrassFactorizationAt
  have hp0 : (p : O) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hassoc := associated_norm_nuSeries_of_ultrametricLayerThreshold_le hP hn₀ n
  have hδ : Algebra.norm O (Ideal.Quotient.mk (Ideal.span {(P : O⟦X⟧)}) (nuSeries p O n₀ n)) ≠ 0 :=
    hassoc.ne_zero_iff.mpr (pow_ne_zero _ hp0)
  rw [H.natCard_quotSMulTop hδ]
  obtain ⟨c, hc_val, hc_card⟩ := natCard_quotient_span_eq_pow_addVal hδ
  have hval : IsDiscreteValuationRing.addVal O
      (Algebra.norm O (Ideal.Quotient.mk (Ideal.span {(P : O⟦X⟧)}) (nuSeries p O n₀ n))) =
      ((ramificationIndex p O * P.natDegree * (n - n₀) : ℕ) : ℕ∞) := by
    rw [(IsDiscreteValuationRing.addVal_eq_iff_associated _ _).mpr hassoc,
      IsDiscreteValuationRing.addVal_pow, ← coe_ramificationIndex p O, nsmul_eq_mul]
    push_cast
    ring
  rw [hc_card, ENat.natCast_inj.mp (hc_val.symm.trans hval)]

/-- **Sharp horizontal coinvariant growth formula above `ultrametricLayerThreshold`.** -/
theorem natCard_quotSMulTop_omegaSeries_of_ultrametricLayerThreshold_le {p : ℕ} [Fact p.Prime]
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)] {P : O[X]}
    (hP : P.IsDistinguishedAt (maximalIdeal O)) {n₀ n : ℕ}
    (hn₀ : ultrametricLayerThreshold p (ramificationIndex p O) P.natDegree ≤ n₀)
    (hfin₀ : Finite (QuotSMulTop (omegaSeries p O n₀) (O⟦X⟧ ⧸ Ideal.span {(P : O⟦X⟧)})))
    (hn : n₀ ≤ n) :
    Finite (QuotSMulTop (omegaSeries p O n) (O⟦X⟧ ⧸ Ideal.span {(P : O⟦X⟧)})) ∧
      Nat.card (QuotSMulTop (omegaSeries p O n) (O⟦X⟧ ⧸ Ideal.span {(P : O⟦X⟧)})) =
        Nat.card (QuotSMulTop (omegaSeries p O n₀) (O⟦X⟧ ⧸ Ideal.span {(P : O⟦X⟧)})) *
          Nat.card (ResidueField O) ^ (ramificationIndex p O * P.natDegree * (n - n₀)) := by
  have H := hP.isWeierstrassFactorizationAt
  have hp0 : (p : O) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  set δ₀ := Algebra.norm O (Ideal.Quotient.mk (Ideal.span {(P : O⟦X⟧)}) (omegaSeries p O n₀))
  set δν := Algebra.norm O (Ideal.Quotient.mk (Ideal.span {(P : O⟦X⟧)}) (nuSeries p O n₀ n))
  set δn := Algebra.norm O (Ideal.Quotient.mk (Ideal.span {(P : O⟦X⟧)}) (omegaSeries p O n))
  have hδ₀ : δ₀ ≠ 0 := (H.finite_quotSMulTop_iff (omegaSeries p O n₀)).mp hfin₀
  have hassoc := associated_norm_nuSeries_of_ultrametricLayerThreshold_le hP hn₀ n
  have hδν : δν ≠ 0 := hassoc.ne_zero_iff.mpr (pow_ne_zero _ hp0)
  have hmul : δn = δν * δ₀ := by simp only [δn, δν, δ₀, ← nuSeries_mul_omegaSeries p O hn, map_mul]
  have hδn : δn ≠ 0 := hmul ▸ mul_ne_zero hδν hδ₀
  refine ⟨(H.finite_quotSMulTop_iff (omegaSeries p O n)).mpr hδn, ?_⟩
  rw [H.natCard_quotSMulTop hδn, H.natCard_quotSMulTop hδ₀]
  obtain ⟨c₀, hc₀_val, hc₀_card⟩ := natCard_quotient_span_eq_pow_addVal hδ₀
  obtain ⟨cn, hcn_val, hcn_card⟩ := natCard_quotient_span_eq_pow_addVal hδn
  have hval : IsDiscreteValuationRing.addVal O δn =
      ((c₀ + ramificationIndex p O * P.natDegree * (n - n₀) : ℕ) : ℕ∞) := by
    rw [hmul, IsDiscreteValuationRing.addVal_mul, hc₀_val,
      (IsDiscreteValuationRing.addVal_eq_iff_associated _ _).mpr hassoc,
      IsDiscreteValuationRing.addVal_pow, ← coe_ramificationIndex p O, nsmul_eq_mul]
    push_cast
    ring
  rw [hc₀_card, hcn_card, ENat.natCast_inj.mp (hcn_val.symm.trans hval), pow_add]

end SharpTransition

/-! ### 6. Immediate $n = 0$ Exactness for Small-Degree and Eisenstein Polynomials -/

section ImmediateZeroPadicInt

variable {p : ℕ} [Fact p.Prime]

/-- Base-level ($n = 0$) cardinality and $p$-adic valuation over $\mathbb{Z}_p$. -/
theorem natCard_quotSMulTop_omegaSeries_zero_padicInt {P : ℤ_[p][X]}
    (hP : P.IsDistinguishedAt (maximalIdeal ℤ_[p])) (hc0 : P.coeff 0 ≠ 0) :
    Finite (QuotSMulTop (omegaSeries p ℤ_[p] 0) (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(P : ℤ_[p]⟦X⟧)})) ∧
      Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] 0) (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(P : ℤ_[p]⟦X⟧)})) =
        p ^ (P.coeff 0).valuation ∧
      padicValNat p (Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] 0)
        (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(P : ℤ_[p]⟦X⟧)}))) = (P.coeff 0).valuation := by
  have H := hP.isWeierstrassFactorizationAt
  have hnorm : Algebra.norm ℤ_[p]
      (Ideal.Quotient.mk (Ideal.span {(P : ℤ_[p]⟦X⟧)}) (omegaSeries p ℤ_[p] 0)) =
      (-1) ^ P.natDegree * P.coeff 0 := by
    rw [omegaSeries_def, H.norm_mk_coe_eq_resultant, omegaPoly_zero]
    have hX : (X : ℤ_[p][X]) = X - C 0 := by simp
    rw [hX, resultant, natDegree_X_sub_C, ← resultant, resultant_X_sub_C_right _ _ _ le_rfl,
      ← coeff_zero_eq_eval_zero]
  have hsign_unit : IsUnit ((-1 : ℤ_[p]) ^ P.natDegree) := (isUnit_one.neg).pow P.natDegree
  have hδ : Algebra.norm ℤ_[p]
      (Ideal.Quotient.mk (Ideal.span {(P : ℤ_[p]⟦X⟧)}) (omegaSeries p ℤ_[p] 0)) ≠ 0 :=
    hnorm ▸ mul_ne_zero hsign_unit.ne_zero hc0
  have hval_sign : ((-1 : ℤ_[p]) ^ P.natDegree * P.coeff 0).valuation = (P.coeff 0).valuation := by
    rw [PadicInt.valuation_mul hsign_unit.ne_zero hc0,
      PadicInt.valuation_eq_zero_of_isUnit hsign_unit, zero_add]
  have hcard : Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] 0)
      (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(P : ℤ_[p]⟦X⟧)})) = p ^ (P.coeff 0).valuation := by
    rw [H.natCard_quotSMulTop hδ, PadicInt.natCard_quotient_span hδ, hnorm, hval_sign]
  refine ⟨(H.finite_quotSMulTop_iff _).mpr hδ, hcard, ?_⟩
  rw [hcard, Nat.padicValNat_def, multiplicity_base_pow (Fact.out : p.Prime).one_lt]

/-- **Immediate $n = 0$ cardinality law ($\deg P < p - 1$).** For **all** $n \in \mathbb{N}$,
$\lvert H / \omega_{p, n} H \rvert = p^{(\deg P) n + v_p(P(0))}$. -/
theorem natCard_quotSMulTop_omegaSeries_padicInt_of_natDegree_lt {P : ℤ_[p][X]}
    (hP : P.IsDistinguishedAt (maximalIdeal ℤ_[p])) (hdeg : P.natDegree < p - 1)
    (hc0 : P.coeff 0 ≠ 0) (n : ℕ) :
    Finite (QuotSMulTop (omegaSeries p ℤ_[p] n) (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(P : ℤ_[p]⟦X⟧)})) ∧
      Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n) (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(P : ℤ_[p]⟦X⟧)})) =
        p ^ (P.natDegree * n + (P.coeff 0).valuation) := by
  obtain ⟨hfin₀, hcard₀, _⟩ := natCard_quotSMulTop_omegaSeries_zero_padicInt hP hc0
  have hn₀ : ultrametricLayerThreshold p (ramificationIndex p ℤ_[p]) P.natDegree ≤ 0 := by
    rw [ramificationIndex_padicInt p, ultrametricLayerThreshold_one_eq_zero_of_lt hdeg]
  obtain ⟨hfin, hcard⟩ :=
    natCard_quotSMulTop_omegaSeries_of_ultrametricLayerThreshold_le hP hn₀ hfin₀ (Nat.zero_le n)
  refine ⟨hfin, ?_⟩
  rw [hcard, hcard₀, PadicInt.card_residueField p, ramificationIndex_padicInt p, one_mul,
    Nat.sub_zero, ← pow_add, add_comm]

/-- **Immediate $n = 0$ $p$-adic valuation law ($\deg P < p - 1$).** -/
theorem padicValNat_quotSMulTop_omegaSeries_padicInt_of_natDegree_lt {P : ℤ_[p][X]}
    (hP : P.IsDistinguishedAt (maximalIdeal ℤ_[p])) (hdeg : P.natDegree < p - 1)
    (hc0 : P.coeff 0 ≠ 0) (n : ℕ) :
    padicValNat p (Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n)
        (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(P : ℤ_[p]⟦X⟧)}))) =
      P.natDegree * n + padicValNat p (Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] 0)
        (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(P : ℤ_[p]⟦X⟧)}))) ∧
    padicValNat p (Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n)
        (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(P : ℤ_[p]⟦X⟧)}))) =
      P.natDegree * n + (P.coeff 0).valuation := by
  obtain ⟨_, _, hval₀⟩ := natCard_quotSMulTop_omegaSeries_zero_padicInt hP hc0
  obtain ⟨_, hcard⟩ := natCard_quotSMulTop_omegaSeries_padicInt_of_natDegree_lt hP hdeg hc0 n
  have hval : padicValNat p (Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n)
      (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(P : ℤ_[p]⟦X⟧)}))) = P.natDegree * n + (P.coeff 0).valuation := by
    rw [hcard, Nat.padicValNat_def, multiplicity_base_pow (Fact.out : p.Prime).one_lt]
  exact ⟨by rw [hval, hval₀], hval⟩

/-- **Immediate $n = 0$ exactness for Eisenstein polynomials ($0 < \lambda < p - 1$).** -/
theorem padicValNat_quotSMulTop_omegaSeries_padicInt_of_isEisensteinAt {P : ℤ_[p][X]}
    (hmo : P.Monic) (hEis : P.IsEisensteinAt (maximalIdeal ℤ_[p])) (hpos : 0 < P.natDegree)
    (hdeg : P.natDegree < p - 1) (n : ℕ) :
    Finite (QuotSMulTop (omegaSeries p ℤ_[p] n) (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(P : ℤ_[p]⟦X⟧)})) ∧
      Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n) (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(P : ℤ_[p]⟦X⟧)})) =
        p ^ (P.natDegree * n + 1) ∧
      padicValNat p (Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n)
        (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(P : ℤ_[p]⟦X⟧)}))) = P.natDegree * n + 1 := by
  have hP : P.IsDistinguishedAt (maximalIdeal ℤ_[p]) := ⟨hEis.isWeaklyEisensteinAt, hmo⟩
  have hirr : Irreducible (P.coeff 0) := hEis.irreducible_coeff_zero hpos
  have hc0 : P.coeff 0 ≠ 0 := hirr.ne_zero
  have hval1 : (P.coeff 0).valuation = 1 := by
    have hadd : IsDiscreteValuationRing.addVal ℤ_[p] (P.coeff 0) = 1 :=
      TauCeti.IsDiscreteValuationRing.addVal_eq_one_iff_irreducible.mpr hirr
    have hadd' : IsDiscreteValuationRing.addVal ℤ_[p] (P.coeff 0) =
        ((P.coeff 0).valuation : ℕ∞) := by
      conv_lhs => rw [PadicInt.unitCoeff_spec hc0]
      exact IsDiscreteValuationRing.addVal_def' (PadicInt.unitCoeff hc0) PadicInt.irreducible_p _
    exact ENat.natCast_inj.mp (hadd'.symm.trans hadd)
  obtain ⟨hfin, hcard⟩ := natCard_quotSMulTop_omegaSeries_padicInt_of_natDegree_lt hP hdeg hc0 n
  obtain ⟨_, hval⟩ := padicValNat_quotSMulTop_omegaSeries_padicInt_of_natDegree_lt hP hdeg hc0 n
  rw [hval1] at hcard hval
  exact ⟨hfin, hcard, hval⟩

end ImmediateZeroPadicInt

/-! ### 7. Concrete Eisenstein Witnesses and Boundary Layer-Anomaly Counterexamples -/

section WitnessesAndCounterexamples

/-- **Concrete linear Eisenstein witness ($X - p$, $p \ge 3$).** -/
theorem padicInt_linear_eisenstein_zero_threshold (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) :
    let P₁ : ℤ_[p][X] := X - C (p : ℤ_[p])
    let H₁ := ℤ_[p]⟦X⟧ ⧸ Ideal.span {(P₁ : ℤ_[p]⟦X⟧)}
    P₁.IsEisensteinAt (maximalIdeal ℤ_[p]) ∧
      ultrametricLayerThreshold p 1 P₁.natDegree = 0 ∧
      ∀ n : ℕ, Finite (QuotSMulTop (omegaSeries p ℤ_[p] n) H₁) ∧
        Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n) H₁) = p ^ (n + 1) ∧
        padicValNat p (Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n) H₁)) = n + 1 := by
  intro P₁ H₁
  have hEis : P₁.IsEisensteinAt (maximalIdeal ℤ_[p]) := by
    simpa [P₁, pow_one] using
      TauCeti.isEisensteinAt_X_pow_sub_C_of_irreducible PadicInt.irreducible_p Nat.one_pos
  have hmo1 : P₁.Monic := monic_X_sub_C (p : ℤ_[p])
  have hdeg : P₁.natDegree = 1 := natDegree_X_sub_C _
  have hpos1 : 0 < P₁.natDegree := by omega
  have hlt1 : P₁.natDegree < p - 1 := by omega
  refine ⟨hEis, hdeg ▸ ultrametricLayerThreshold_one_one_of_three_le hp, fun n ↦ ?_⟩
  simpa only [hdeg, one_mul] using
    padicValNat_quotSMulTop_omegaSeries_padicInt_of_isEisensteinAt hmo1 hEis hpos1 hlt1 n

/-- **Concrete quadratic Eisenstein witness ($X^2 - p$, $p \ge 5$).** -/
theorem padicInt_quadratic_eisenstein_zero_threshold (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    let P₂ : ℤ_[p][X] := X ^ 2 - C (p : ℤ_[p])
    let H₂ := ℤ_[p]⟦X⟧ ⧸ Ideal.span {(P₂ : ℤ_[p]⟦X⟧)}
    P₂.IsEisensteinAt (maximalIdeal ℤ_[p]) ∧ Irreducible P₂ ∧
      ultrametricLayerThreshold p 1 P₂.natDegree = 0 ∧
      TauCeti.Iwasawa.muInvariant ℤ_[p] H₂ = 0 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[p] H₂ = 2 ∧
      ∀ n : ℕ, Finite (QuotSMulTop (omegaSeries p ℤ_[p] n) H₂) ∧
        Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n) H₂) = p ^ (2 * n + 1) ∧
        padicValNat p (Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n) H₂)) = 2 * n + 1 := by
  intro P₂ H₂
  have hEis : P₂.IsEisensteinAt (maximalIdeal ℤ_[p]) :=
    TauCeti.isEisensteinAt_X_pow_sub_C_of_irreducible PadicInt.irreducible_p (by norm_num)
  have hmo : P₂.Monic := monic_X_pow_sub_C (p : ℤ_[p]) (by norm_num)
  have hdeg : P₂.natDegree = 2 := natDegree_X_pow_sub_C (n := 2) (a := (p : ℤ_[p]))
  have hpos2 : 0 < P₂.natDegree := by omega
  have hlt2 : P₂.natDegree < p - 1 := by omega
  have hirr : Irreducible P₂ :=
    hEis.irreducible (Ideal.IsMaximal.isPrime inferInstance) hmo.isPrimitive hpos2
  have hdist : P₂.IsDistinguishedAt (maximalIdeal ℤ_[p]) := ⟨hEis.isWeaklyEisensteinAt, hmo⟩
  have hfin_Zp : Module.Finite ℤ_[p] H₂ := hdist.isWeierstrassFactorizationAt.finite_quotient
  have hmu : TauCeti.Iwasawa.muInvariant ℤ_[p] H₂ = 0 :=
    ((module_finite_iff_isTorsion_and_muInvariant_eq_zero (M := H₂)).mp hfin_Zp).2
  have hlam : TauCeti.Iwasawa.lambdaInvariant ℤ_[p] H₂ = 2 := by
    have h1 := TauCeti.Iwasawa.lambdaInvariant_quotient_span_pow hdist hirr 1
    rwa [pow_one, one_mul, hdeg] at h1
  refine ⟨hEis, hirr, hdeg ▸ ultrametricLayerThreshold_one_two_of_five_le hp, hmu, hlam,
    fun n ↦ ?_⟩
  simpa only [hdeg] using
    padicValNat_quotSMulTop_omegaSeries_padicInt_of_isEisensteinAt hmo hEis hpos2 hlt2 n

/-- **Sharpness counterexample at the critical boundary $\lambda = p - 1$ for every prime $p$**
($P(X) = \Phi_p(X + 1) + p^2 \in \mathbb{Z}_p[X]$). -/
theorem padicInt_degree_pred_prime_layer_anomaly_counterexample (p : ℕ) [Fact p.Prime] :
    let ξ₁ : ℤ_[p][X] := (cyclotomic p ℤ_[p]).comp (X + 1)
    let P : ℤ_[p][X] := ξ₁ + C ((p : ℤ_[p]) ^ 2)
    let H := ℤ_[p]⟦X⟧ ⧸ Ideal.span {(P : ℤ_[p]⟦X⟧)}
    (P.IsEisensteinAt (maximalIdeal ℤ_[p]) ∧ P.natDegree = p - 1 ∧
      ultrametricLayerThreshold p 1 P.natDegree = 1) ∧
    padicValNat p (Nat.card (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(P : ℤ_[p]⟦X⟧), (ξ₁ : ℤ_[p]⟦X⟧)})) =
      2 * (p - 1) ∧
    2 * (p - 1) ≠ P.natDegree ∧
    padicValNat p (Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] 0) H)) = 1 ∧
    padicValNat p (Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] 1) H)) = 2 * (p - 1) + 1 ∧
    (∀ n ≥ 1,
      padicValNat p (Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n) H)) = (p - 1) * n + p) := by
  intro ξ₁ P H
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hξ_deg : ξ₁.natDegree = p - 1 := by
    have hX1 : (X + 1 : ℤ_[p][X]).natDegree = 1 := by
      rw [← C_1]
      exact natDegree_X_add_C (1 : ℤ_[p])
    rw [show ξ₁ = (cyclotomic (p ^ 1) ℤ_[p]).comp (X + 1) by simp [ξ₁],
      natDegree_comp, natDegree_cyclotomic, hX1, mul_one, pow_one, Nat.totient_prime hp_prime]
  have hC_deg : (C ((p : ℤ_[p]) ^ 2)).natDegree < ξ₁.natDegree := by
    rw [natDegree_C, hξ_deg]
    omega
  have hP_deg : P.natDegree = p - 1 := (natDegree_add_eq_left_of_natDegree_lt hC_deg).trans hξ_deg
  have hP_mo : P.Monic := (monic_cyclotomic_comp_X_add_one p).add_of_left (degree_lt_degree hC_deg)
  have hξ_dist : ξ₁.IsDistinguishedAt (maximalIdeal ℤ_[p]) := by
    simpa [ξ₁, pow_one, PadicInt.maximalIdeal_eq_span_p] using
      cyclotomic_prime_pow_comp_X_add_one_isDistinguishedAt p
        (Ideal.mem_span_singleton_self (p : ℤ_[p])) 1
  have hP_c0 : P.coeff 0 = (p : ℤ_[p]) * (1 + (p : ℤ_[p])) := by
    have hξ0 : ξ₁.coeff 0 = (p : ℤ_[p]) := by
      simp [ξ₁]
    simp only [P, coeff_add, hξ0, coeff_C_zero]
    ring
  have hunit_1p : IsUnit (1 + (p : ℤ_[p])) := by
    rw [← IsLocalRing.notMem_maximalIdeal, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton]
    exact fun hdvd ↦ PadicInt.prime_p.not_dvd_one ((dvd_add_left dvd_rfl).mp hdvd)
  have hP_eis : P.IsEisensteinAt (maximalIdeal ℤ_[p]) := by
    refine ⟨?_, fun {k} hk ↦ ?_, ?_⟩
    · rw [hP_mo.leadingCoeff, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
      exact PadicInt.prime_p.not_dvd_one
    · have hk_nat : k < ξ₁.natDegree := by rwa [hξ_deg, ← hP_deg]
      dsimp only [P]
      rw [coeff_add]
      refine Ideal.add_mem _ (hξ_dist.1.mem hk_nat) ?_
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [coeff_C_zero, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton, sq]
        exact dvd_mul_right _ _
      · rw [coeff_C_of_ne_zero hk0]
        exact Ideal.zero_mem _
    · rw [hP_c0, PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton, sq]
      exact fun hdvd ↦ PadicInt.prime_p.not_isUnit
        (isUnit_of_dvd_unit ((mul_dvd_mul_iff_left PadicInt.prime_p.ne_zero).mp hdvd) hunit_1p)
  have hP_dist : P.IsDistinguishedAt (maximalIdeal ℤ_[p]) := ⟨hP_eis.isWeaklyEisensteinAt, hP_mo⟩
  have HW := hP_dist.isWeierstrassFactorizationAt
  have hmk_ξ : Ideal.Quotient.mk (Ideal.span {(P : ℤ_[p]⟦X⟧)}) (ξ₁ : ℤ_[p]⟦X⟧) =
      algebraMap ℤ_[p] H (-((p : ℤ_[p]) ^ 2)) := by
    have hsum : (P : ℤ_[p]⟦X⟧) = (ξ₁ : ℤ_[p]⟦X⟧) + PowerSeries.C ((p : ℤ_[p]) ^ 2) := by
      dsimp only [P]
      rw [Polynomial.coe_add, Polynomial.coe_C]
    have hzero : Ideal.Quotient.mk (Ideal.span {(P : ℤ_[p]⟦X⟧)}) (ξ₁ : ℤ_[p]⟦X⟧) +
        algebraMap ℤ_[p] H ((p : ℤ_[p]) ^ 2) = 0 := by
      change Ideal.Quotient.mk (Ideal.span {(P : ℤ_[p]⟦X⟧)}) (ξ₁ : ℤ_[p]⟦X⟧) +
        Ideal.Quotient.mk (Ideal.span {(P : ℤ_[p]⟦X⟧)}) (PowerSeries.C ((p : ℤ_[p]) ^ 2)) = 0
      rw [← map_add, ← hsum, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _
    exact (eq_neg_of_add_eq_zero_left hzero).trans (map_neg (algebraMap ℤ_[p] H) _).symm
  have hnorm_ξ : Algebra.norm ℤ_[p]
      (Ideal.Quotient.mk (Ideal.span {(P : ℤ_[p]⟦X⟧)}) (ξ₁ : ℤ_[p]⟦X⟧)) =
      (-1) ^ (p - 1) * (p : ℤ_[p]) ^ (2 * (p - 1)) := by
    have := HW.free_quotient
    rw [hmk_ξ, Algebra.norm_algebraMap, HW.finrank_quotient, hP_deg]
    have hneg : (-((p : ℤ_[p]) ^ 2)) ^ (p - 1) = (-1) ^ (p - 1) * ((p : ℤ_[p]) ^ 2) ^ (p - 1) := by
      rw [← mul_pow]
      exact congrArg (· ^ (p - 1)) (by ring)
    rw [hneg, ← pow_mul]
  have hsign_u : IsUnit ((-1 : ℤ_[p]) ^ (p - 1)) := (isUnit_one.neg).pow (p - 1)
  have hp_ne : (p : ℤ_[p]) ≠ 0 := PadicInt.prime_p.ne_zero
  have hδ_ξ : Algebra.norm ℤ_[p]
      (Ideal.Quotient.mk (Ideal.span {(P : ℤ_[p]⟦X⟧)}) (ξ₁ : ℤ_[p]⟦X⟧)) ≠ 0 :=
    hnorm_ξ ▸ mul_ne_zero hsign_u.ne_zero (pow_ne_zero _ hp_ne)
  have hcard_layer : Nat.card (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(P : ℤ_[p]⟦X⟧), (ξ₁ : ℤ_[p]⟦X⟧)}) =
      p ^ (2 * (p - 1)) := by
    rw [← Nat.card_congr (quotSMulTopEquivQuotSpanPair (P : ℤ_[p]⟦X⟧) (ξ₁ : ℤ_[p]⟦X⟧)).toEquiv,
      HW.natCard_quotSMulTop hδ_ξ, PadicInt.natCard_quotient_span hδ_ξ, hnorm_ξ,
      PadicInt.valuation_mul hsign_u.ne_zero (pow_ne_zero _ hp_ne),
      PadicInt.valuation_eq_zero_of_isUnit hsign_u, zero_add, PadicInt.valuation_pow,
      PadicInt.valuation_p, mul_one]
  have hval_layer : padicValNat p
      (Nat.card (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(P : ℤ_[p]⟦X⟧), (ξ₁ : ℤ_[p]⟦X⟧)})) = 2 * (p - 1) := by
    rw [hcard_layer, Nat.padicValNat_def, multiplicity_base_pow hp_prime.one_lt]
  have hc0_ne : P.coeff 0 ≠ 0 := (hP_eis.irreducible_coeff_zero (by omega)).ne_zero
  have hval_c0 : (P.coeff 0).valuation = 1 := by
    rw [hP_c0, PadicInt.valuation_mul hp_ne hunit_1p.ne_zero, PadicInt.valuation_p,
      PadicInt.valuation_eq_zero_of_isUnit hunit_1p, add_zero]
  obtain ⟨_, hcard0, he0⟩ := natCard_quotSMulTop_omegaSeries_zero_padicInt hP_dist hc0_ne
  rw [hval_c0, pow_one] at hcard0
  rw [hval_c0] at he0
  have hcard1 : Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] 1) H) = p ^ (2 * (p - 1) + 1) := by
    have homega1 : omegaSeries p ℤ_[p] 1 = (ξ₁ : ℤ_[p]⟦X⟧) * omegaSeries p ℤ_[p] 0 := by
      simpa [ξ₁, pow_one] using omegaSeries_succ p ℤ_[p] 0
    set δ₀ := Algebra.norm ℤ_[p]
      (Ideal.Quotient.mk (Ideal.span {(P : ℤ_[p]⟦X⟧)}) (omegaSeries p ℤ_[p] 0))
    set δ₁ := Algebra.norm ℤ_[p]
      (Ideal.Quotient.mk (Ideal.span {(P : ℤ_[p]⟦X⟧)}) (omegaSeries p ℤ_[p] 1))
    have hδ₀ : δ₀ ≠ 0 := (HW.finite_quotSMulTop_iff _).mp
      (natCard_quotSMulTop_omegaSeries_zero_padicInt hP_dist hc0_ne).1
    have hδ₁_eq : δ₁ = Algebra.norm ℤ_[p]
        (Ideal.Quotient.mk (Ideal.span {(P : ℤ_[p]⟦X⟧)}) (ξ₁ : ℤ_[p]⟦X⟧)) * δ₀ := by
      simp only [δ₁, δ₀, homega1, map_mul]
    have hδ₁ : δ₁ ≠ 0 := hδ₁_eq ▸ mul_ne_zero hδ_ξ hδ₀
    have hval0 : δ₀.valuation = 1 := by
      have hc := HW.natCard_quotSMulTop hδ₀
      rw [hcard0, PadicInt.natCard_quotient_span hδ₀] at hc
      exact Nat.pow_right_injective hp2 (by simpa using hc.symm)
    rw [HW.natCard_quotSMulTop hδ₁, PadicInt.natCard_quotient_span hδ₁, hδ₁_eq,
      PadicInt.valuation_mul hδ_ξ hδ₀, hval0, hnorm_ξ,
      PadicInt.valuation_mul hsign_u.ne_zero (pow_ne_zero _ hp_ne),
      PadicInt.valuation_eq_zero_of_isUnit hsign_u, zero_add, PadicInt.valuation_pow,
      PadicInt.valuation_p, mul_one]
  have hfin1 : Finite (QuotSMulTop (omegaSeries p ℤ_[p] 1) H) :=
    Nat.finite_of_card_ne_zero (hcard1 ▸ pow_ne_zero _ hp_prime.ne_zero)
  have he1 : padicValNat p (Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] 1) H)) =
      2 * (p - 1) + 1 := by
    rw [hcard1, Nat.padicValNat_def, multiplicity_base_pow hp_prime.one_lt]
  have hthresh : ultrametricLayerThreshold p 1 P.natDegree = 1 :=
    hP_deg ▸ ultrametricLayerThreshold_one_pred_prime hp2
  refine ⟨⟨hP_eis, hP_deg, hthresh⟩, hval_layer, by omega, he0, he1, fun n hn ↦ ?_⟩
  have hn₀_le : ultrametricLayerThreshold p (ramificationIndex p ℤ_[p]) P.natDegree ≤ 1 := by
    rw [ramificationIndex_padicInt p, hthresh]
  obtain ⟨_, hcard_n⟩ :=
    natCard_quotSMulTop_omegaSeries_of_ultrametricLayerThreshold_le hP_dist hn₀_le hfin1 hn
  have hcard_n' : Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n) H) = p ^ ((p - 1) * n + p) := by
    rw [hcard_n, hcard1, PadicInt.card_residueField p, ramificationIndex_padicInt p, one_mul,
      hP_deg, ← pow_add]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    simp only [Nat.add_sub_cancel_left]
    have hexp : 2 * (p - 1) + 1 + (p - 1) * m = (p - 1) * (1 + m) + (p - 1 + 1) := by ring
    rw [Nat.sub_add_cancel (by omega)] at hexp
    exact congrArg (p ^ ·) hexp
  rw [hcard_n', Nat.padicValNat_def, multiplicity_base_pow hp_prime.one_lt]

local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- **Dyadic sharpness witness ($X - 2$ at $p = 2$).** -/
theorem padicInt_two_X_sub_two_layer_anomaly :
    let P : ℤ_[2][X] := X - C (2 : ℤ_[2])
    let ξ₁ : ℤ_[2][X] := (cyclotomic 2 ℤ_[2]).comp (X + 1)
    let H := ℤ_[2]⟦X⟧ ⧸ Ideal.span {(P : ℤ_[2]⟦X⟧)}
    ultrametricLayerThreshold 2 1 P.natDegree = 1 ∧
      padicValNat 2 (Nat.card (ℤ_[2]⟦X⟧ ⧸ Ideal.span {(P : ℤ_[2]⟦X⟧), (ξ₁ : ℤ_[2]⟦X⟧)})) = 2 ∧
      padicValNat 2 (Nat.card (QuotSMulTop (omegaSeries 2 ℤ_[2] 0) H)) = 1 ∧
      padicValNat 2 (Nat.card (QuotSMulTop (omegaSeries 2 ℤ_[2] 1) H)) = 3 ∧
      ∀ n ≥ 1, padicValNat 2 (Nat.card (QuotSMulTop (omegaSeries 2 ℤ_[2] n) H)) = n + 2 := by
  intro P ξ₁ H
  have hdeg : P.natDegree = 1 := natDegree_X_sub_C _
  have hEis : P.IsEisensteinAt (maximalIdeal ℤ_[2]) := by
    simpa [P, pow_one] using
      TauCeti.isEisensteinAt_X_pow_sub_C_of_irreducible (R := ℤ_[2]) PadicInt.irreducible_p
        Nat.one_pos
  have hdist : P.IsDistinguishedAt (maximalIdeal ℤ_[2]) :=
    ⟨hEis.isWeaklyEisensteinAt, monic_X_sub_C _⟩
  have HW := hdist.isWeierstrassFactorizationAt
  have hξ₁_eq : ξ₁ = X + C (2 : ℤ_[2]) := by
    simp only [ξ₁, cyclotomic_two, add_comp, X_comp, one_comp, map_ofNat]
    ring
  have hnorm_ξ : Algebra.norm ℤ_[2]
      (Ideal.Quotient.mk (Ideal.span {(P : ℤ_[2]⟦X⟧)}) (ξ₁ : ℤ_[2]⟦X⟧)) = ((4 : ℕ) : ℤ_[2]) := by
    rw [HW.norm_mk_coe_eq_resultant, hdeg, resultant_X_sub_C_left _ _ _ le_rfl, hξ₁_eq,
      eval_add, eval_X, eval_C]
    norm_num
  have hv2 : ∀ k : ℕ, padicValNat 2 (2 ^ k) = k := fun k ↦ by
    rw [Nat.padicValNat_def, multiplicity_base_pow Nat.one_lt_two]
  have h4_ne : ((4 : ℕ) : ℤ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  have hcard_layer : Nat.card (ℤ_[2]⟦X⟧ ⧸ Ideal.span {(P : ℤ_[2]⟦X⟧), (ξ₁ : ℤ_[2]⟦X⟧)}) = 4 := by
    rw [← Nat.card_congr (quotSMulTopEquivQuotSpanPair (P : ℤ_[2]⟦X⟧) (ξ₁ : ℤ_[2]⟦X⟧)).toEquiv,
      HW.natCard_quotSMulTop (hnorm_ξ ▸ h4_ne), hnorm_ξ, PadicInt.natCard_quotient_span h4_ne,
      PadicInt.valuation_natCast, show (4 : ℕ) = 2 ^ 2 by rfl, hv2]
  have he_n : ∀ n : ℕ, Nat.card (QuotSMulTop (omegaSeries 2 ℤ_[2] n) H) =
      2 ^ padicValNat 2 (3 ^ 2 ^ n - 1) := fun n ↦ by
    have hpos : 0 < 3 ^ 2 ^ n - 1 :=
      Nat.sub_pos_of_lt (Nat.one_lt_pow (pow_ne_zero n (by decide)) (by decide))
    have hne : (((3 ^ 2 ^ n - 1 : ℕ) : ℤ_[2])) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    have hnorm_n : Algebra.norm ℤ_[2]
        (Ideal.Quotient.mk (Ideal.span {(P : ℤ_[2]⟦X⟧)}) (omegaSeries 2 ℤ_[2] n)) =
        (((3 ^ 2 ^ n - 1 : ℕ) : ℤ_[2])) := by
      rw [omegaSeries_def, HW.norm_mk_coe_eq_resultant, omegaPoly_def, hdeg,
        resultant_X_sub_C_left _ _ _ le_rfl, Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]
      simp
      norm_num
    rw [HW.natCard_quotSMulTop (hnorm_n ▸ hne), hnorm_n, PadicInt.natCard_quotient_span hne,
      PadicInt.valuation_natCast]
  have he0 : padicValNat 2 (Nat.card (QuotSMulTop (omegaSeries 2 ℤ_[2] 0) H)) = 1 := by
    rw [he_n 0, hv2, show 3 ^ 2 ^ 0 - 1 = 2 ^ 1 by rfl, hv2]
  have hc1 : Nat.card (QuotSMulTop (omegaSeries 2 ℤ_[2] 1) H) = 2 ^ 3 := by
    rw [he_n 1, show 3 ^ 2 ^ 1 - 1 = 2 ^ 3 by rfl, hv2]
  have hfin1 : Finite (QuotSMulTop (omegaSeries 2 ℤ_[2] 1) H) :=
    Nat.finite_of_card_ne_zero (hc1 ▸ by decide)
  refine ⟨?_, ?_, he0, ?_, fun n hn ↦ ?_⟩
  · rw [hdeg]
    exact ultrametricLayerThreshold_one_pred_prime le_rfl
  · rw [hcard_layer, show (4 : ℕ) = 2 ^ 2 by rfl, hv2]
  · rw [hc1, hv2]
  · have hn₀ : ultrametricLayerThreshold 2 (ramificationIndex 2 ℤ_[2]) P.natDegree ≤ 1 := by
      rw [ramificationIndex_padicInt 2, hdeg, ultrametricLayerThreshold_one_pred_prime le_rfl]
    obtain ⟨_, hcard_n⟩ :=
      natCard_quotSMulTop_omegaSeries_of_ultrametricLayerThreshold_le hdist hn₀ hfin1 hn
    rw [hcard_n, hc1, PadicInt.card_residueField 2, ramificationIndex_padicInt 2, hdeg,
      one_mul, one_mul, ← pow_add, show 3 + (n - 1) = n + 2 by omega, hv2]

end WitnessesAndCounterexamples

end PaperLib.Iwasawa.UltrametricRootProduct
