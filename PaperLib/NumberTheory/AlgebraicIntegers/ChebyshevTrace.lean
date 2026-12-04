module

public import PaperLib.NumberTheory.AlgebraicIntegers.PowerSum
public import PaperLib.NumberTheory.AlgebraicIntegers.RealWeil

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Chebyshev–Dickson Frobenius Traces and Point-Count Identities

This module develops the formal Frobenius trace calculus and point-count formulas associated to
polynomials $h \in \mathbb{Z}[X]$ of formal genus $g$ via first-kind Dickson polynomials
`Polynomial.dickson 1 (q : ℤ) r` and formal Girard–Newton power sums `Polynomial.newtonPowerSum`:

1. **Formal Frobenius traces (`Polynomial.realWeilFrobTrace`)**: computable evaluation
   $T_r(q, g, h) = \sum_{k=0}^r v_{q, r, k} S_k(g, h) \in \mathbb{Z}$ via
   `Polynomial.dicksonOneCoeff` and `Polynomial.newtonPowerSum`, its identification with the linear
   pairing `Polynomial.powerSumEval g h (dickson 1 (q : ℤ) r)`, and genus-$0$ vanishing.
2. **Joukowsky–Weil trace bridge and multiplicativity**: equality
   $T_r(q, g, h) = S_r(2g, \Lambda_{q, g}(h))$ between `Polynomial.realWeilFrobTrace` and the
   $r$-th Newton power sum of `Polynomial.weilLiftPoly` on monic degree-$g$ polynomials, additivity
   $T_r(q, g_1 + g_2, h_1 h_2) = T_r(q, g_1, h_1) + T_r(q, g_2, h_2)$ on monic products, and linear
   factor evaluation $T_r(q, 1, X - a) = D_r(a, q)$.
3. **Formal rational point counts (`Polynomial.realWeilPointCount`) and low-index formulas**:
   explicit expressions for $T_0$, $T_1$ ($g \ge 1$), $T_2$ ($g \ge 2$), $N_0$, and
   $N_1(q, g, h) = q + 1 + h_{g - 1}$ ($g \ge 1$).

## Main declarations

- `Polynomial.realWeilFrobTrace`, `Polynomial.realWeilFrobTrace_eq_powerSumEval`: computable $r$-th
  formal Frobenius trace $T_r(q, g, h) \in \mathbb{Z}$ and its `Polynomial.powerSumEval`
  characterization against `Polynomial.dickson 1 (q : ℤ) r`.
- `Polynomial.realWeilFrobTrace_eq_newtonPowerSum_weilLiftPoly`: agreement between
  `Polynomial.realWeilFrobTrace` and `Polynomial.newtonPowerSum` on `Polynomial.weilLiftPoly`.
- `Polynomial.realWeilFrobTrace_mul`, `Polynomial.realWeilFrobTrace_X_sub_C`: additivity of
  `Polynomial.realWeilFrobTrace` on monic products and evaluation on linear factors $X - a$.
- `Polynomial.realWeilPointCount`, `Polynomial.realWeilFrobTrace_zero`,
  `Polynomial.realWeilFrobTrace_one_eq_neg_coeff_sub_one`, `Polynomial.realWeilFrobTrace_two_eq`,
  `Polynomial.realWeilPointCount_one_eq_add_coeff_sub_one`: formal extension point counts and
  explicit low-degree coefficient formulas.
-/

@[expose] public section

open scoped BigOperators

namespace Polynomial

section FrobeniusTracesAndPointCounts

/-- Computable $r$-th formal Frobenius trace $T_r(q, g, h) \in \mathbb{Z}$ associated to a formal
degree-$g$ polynomial $h \in \mathbb{Z}[X]$, obtained by pairing the first-kind Dickson
coefficients `Polynomial.dicksonOneCoeff` with `Polynomial.newtonPowerSum`. -/
def realWeilFrobTrace (q g : ℕ) (h : ℤ[X]) (r : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (r + 1), dicksonOneCoeff (q : ℤ) r k * h.newtonPowerSum g k

/-- Definitional unfolding of `Polynomial.realWeilFrobTrace`. -/
lemma realWeilFrobTrace_def (q g : ℕ) (h : ℤ[X]) (r : ℕ) :
    realWeilFrobTrace q g h r =
      ∑ k ∈ Finset.range (r + 1), dicksonOneCoeff (q : ℤ) r k * h.newtonPowerSum g k := rfl

/-- `Polynomial.realWeilFrobTrace` agrees with `Polynomial.powerSumEval` applied to the first-kind
Dickson polynomial `Polynomial.dickson 1 (q : ℤ) r`. -/
theorem realWeilFrobTrace_eq_powerSumEval (q g : ℕ) (h : ℤ[X]) (r : ℕ) :
    realWeilFrobTrace q g h r = powerSumEval g h (dickson 1 (q : ℤ) r) := by
  rw [powerSumEval_eq_sum_range g r h fun k hk ↦ by
    rw [coeff_dickson_one]
    exact dicksonOneCoeff_eq_zero_of_lt (q : ℤ) hk]
  rw [realWeilFrobTrace_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [coeff_dickson_one]

/-- At formal genus $g = 0$, the formal Frobenius trace `Polynomial.realWeilFrobTrace` vanishes. -/
@[simp, grind =]
lemma realWeilFrobTrace_genus_zero (q : ℕ) (h : ℤ[X]) (r : ℕ) :
    realWeilFrobTrace q 0 h r = 0 := by
  simp [realWeilFrobTrace_def]

private lemma map_complex_weilLiftPoly_eq_prod_roots {q g : ℕ} {h : ℤ[X]}
    (hmon : h.Monic) (hdeg : h.natDegree = g) :
    (weilLiftPoly q g h).map (algebraMap ℤ ℂ) =
      (((h.map (algebraMap ℤ ℂ)).roots).map fun α ↦ X ^ 2 - C α * X + C (q : ℂ)).prod := by
  set hc : ℂ[X] := h.map (algebraMap ℤ ℂ)
  have hc_mon : hc.Monic := hmon.map (algebraMap ℤ ℂ)
  have hsp : hc.Splits := IsAlgClosed.splits hc
  have hcard : hc.roots.card = g := by
    rw [splits_iff_card_roots.mp hsp, hmon.natDegree_map, hdeg]
  have hinf : (Set.univ \ ({0} : Set ℂ)).Infinite :=
    Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))
  refine eq_of_infinite_eval_eq _ _ (hinf.mono fun z hz ↦ ?_)
  rw [Set.mem_ofPred_eq]
  have hz0 : z ≠ 0 := hz.2
  rw [eval_map, ← aeval_def, aeval_weilLiftPoly q g hdeg.le hz0, aeval_def, ← eval_map,
    hsp.eval_eq_prod_roots_of_monic hc_mon, ← hcard]
  have hmul_prod : ∀ t : Multiset ℂ,
      z ^ t.card * (t.map fun α ↦ z + (q : ℂ) / z - α).prod =
        (t.map fun α ↦ z ^ 2 - α * z + (q : ℂ)).prod := fun t ↦ by
    refine Multiset.induction_on t (by simp) fun α u ih ↦ ?_
    have hquad : z * (z + (q : ℂ) / z - α) = z ^ 2 - α * z + (q : ℂ) := by
      field_simp; ring
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons,
      Multiset.prod_cons, ← ih, ← hquad]
    ring
  rw [hmul_prod, eval_multiset_prod, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun α _ ↦ by simp

private lemma monic_X_sq_sub_C_mul_X_add_C {S : Type*} [CommRing S] (α c : S) :
    (X ^ 2 - C α * X + C c).Monic := by
  nontriviality S
  have h1 : (X ^ 2 + (-C α * X + C c)).Monic :=
    monic_X_pow_add ((degree_add_le _ _).trans_lt (max_lt_iff.mpr
      ⟨(degree_mul_le _ _).trans_lt (by
        have hC : (-C α).degree ≤ 0 := by rw [← C_neg]; exact degree_C_le
        rw [degree_X]; exact (add_le_add_left hC 1).trans_lt (by norm_num)),
        degree_C_le.trans_lt (by norm_num)⟩))
  convert h1 using 1; ring

private lemma sum_aeval_dickson_one_eq_sum_roots_prod (q r : ℕ) (s : Multiset ℂ) :
    (s.map fun α : ℂ ↦ aeval α (dickson 1 (q : ℤ) r)).sum =
      (((s.map fun α : ℂ ↦ X ^ 2 - C α * X + C (q : ℂ)).prod).roots.map (· ^ r)).sum := by
  refine Multiset.induction_on s (by simp) fun α t ih ↦ ?_
  rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.prod_cons]
  have hQ_mon : (X ^ 2 - C α * X + C (q : ℂ)).Monic := monic_X_sq_sub_C_mul_X_add_C α (q : ℂ)
  have hP_mon : ((t.map fun β : ℂ ↦ X ^ 2 - C β * X + C (q : ℂ)).prod).Monic := by
    refine Multiset.induction_on t monic_one fun β u ihu ↦ ?_
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact (monic_X_sq_sub_C_mul_X_add_C β (q : ℂ)).mul ihu
  rw [roots_mul (hQ_mon.mul hP_mon).ne_zero, Multiset.map_add, Multiset.sum_add, ← ih]
  congr 1
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (α ^ 2 - 4 * (q : ℂ)) (by decide : 0 < 2)
  set u : ℂ := (α + δ) / 2
  set v : ℂ := (α - δ) / 2
  have huv_sum : u + v = α := by dsimp only [u, v]; ring
  have huv_mul : u * v = algebraMap ℤ ℂ (q : ℤ) := by
    rw [eq_intCast, Int.cast_natCast]
    dsimp only [u, v]
    linear_combination -hδ / 4
  have hQ_fac : (X ^ 2 - C α * X + C (q : ℂ)) = (X - C u) * (X - C v) := by
    have hmul_c : ((q : ℂ) : ℂ) = u * v := by
      simpa only [eq_intCast, Int.cast_natCast] using huv_mul.symm
    rw [← huv_sum, hmul_c, map_add, map_mul]
    ring
  rw [hQ_fac, roots_mul ((monic_X_sub_C u).mul (monic_X_sub_C v)).ne_zero, roots_X_sub_C,
    roots_X_sub_C, Multiset.map_add, Multiset.sum_add, Multiset.map_singleton,
    Multiset.sum_singleton, Multiset.map_singleton, Multiset.sum_singleton, ← huv_sum,
    aeval_dickson_one_of_mul_eq (q : ℤ) r huv_mul]

/-- Frobenius trace bridge: for any $q, g \in \mathbb{N}$, any monic degree-$g$ polynomial
$h \in \mathbb{Z}[X]$, and every $r \in \mathbb{N}$, `Polynomial.realWeilFrobTrace` equals the
$r$-th Girard–Newton power sum `Polynomial.newtonPowerSum` of the lifted Weil polynomial
`Polynomial.weilLiftPoly`. -/
theorem realWeilFrobTrace_eq_newtonPowerSum_weilLiftPoly (q : ℕ) {g : ℕ} {h : ℤ[X]}
    (hmon : h.Monic) (hdeg : h.natDegree = g) (r : ℕ) :
    realWeilFrobTrace q g h r = (weilLiftPoly q g h).newtonPowerSum (2 * g) r := by
  have hf_mon : (weilLiftPoly q g h).Monic := monic_weilLiftPoly q hmon hdeg
  have hf_deg : (weilLiftPoly q g h).natDegree = 2 * g := natDegree_weilLiftPoly q hmon hdeg
  have hsp_h : (h.map (algebraMap ℤ ℂ)).Splits := IsAlgClosed.splits _
  have hsp_f : ((weilLiftPoly q g h).map (algebraMap ℤ ℂ)).Splits := IsAlgClosed.splits _
  suffices hcast : (realWeilFrobTrace q g h r : ℂ) =
      ((weilLiftPoly q g h).newtonPowerSum (2 * g) r : ℂ) from by exact_mod_cast hcast
  rw [realWeilFrobTrace_eq_powerSumEval, cast_powerSumEval_eq_sum_roots_aeval hsp_h hmon hdeg,
    cast_newtonPowerSum_eq_sum_roots_map hsp_f hf_mon hf_deg,
    map_complex_weilLiftPoly_eq_prod_roots hmon hdeg]
  exact sum_aeval_dickson_one_eq_sum_roots_prod q r _

/-- Additivity of `Polynomial.realWeilFrobTrace` across products of monic integer polynomials: if
$h_1, h_2 \in \mathbb{Z}[X]$ are monic of degrees $g_1$ and $g_2$, then
$T_r(q, g_1 + g_2, h_1 h_2) = T_r(q, g_1, h_1) + T_r(q, g_2, h_2)$. -/
theorem realWeilFrobTrace_mul (q : ℕ) {g₁ g₂ : ℕ} {h₁ h₂ : ℤ[X]}
    (hmon₁ : h₁.Monic) (hmon₂ : h₂.Monic) (hdeg₁ : h₁.natDegree = g₁) (hdeg₂ : h₂.natDegree = g₂)
    (r : ℕ) :
    realWeilFrobTrace q (g₁ + g₂) (h₁ * h₂) r =
      realWeilFrobTrace q g₁ h₁ r + realWeilFrobTrace q g₂ h₂ r := by
  have hmon : (h₁ * h₂).Monic := hmon₁.mul hmon₂
  have hdeg : (h₁ * h₂).natDegree = g₁ + g₂ := by
    rw [hmon₁.natDegree_mul hmon₂, hdeg₁, hdeg₂]
  have hsp₁ : (h₁.map (algebraMap ℤ ℂ)).Splits := IsAlgClosed.splits _
  have hsp₂ : (h₂.map (algebraMap ℤ ℂ)).Splits := IsAlgClosed.splits _
  have hsp : ((h₁ * h₂).map (algebraMap ℤ ℂ)).Splits := IsAlgClosed.splits _
  suffices hcast : (realWeilFrobTrace q (g₁ + g₂) (h₁ * h₂) r : ℂ) =
      (realWeilFrobTrace q g₁ h₁ r : ℂ) + (realWeilFrobTrace q g₂ h₂ r : ℂ) from by
    exact_mod_cast hcast
  rw [realWeilFrobTrace_eq_powerSumEval, realWeilFrobTrace_eq_powerSumEval,
    realWeilFrobTrace_eq_powerSumEval, cast_powerSumEval_eq_sum_roots_aeval hsp hmon hdeg,
    cast_powerSumEval_eq_sum_roots_aeval hsp₁ hmon₁ hdeg₁,
    cast_powerSumEval_eq_sum_roots_aeval hsp₂ hmon₂ hdeg₂, Polynomial.map_mul,
    roots_mul ((hmon₁.map (algebraMap ℤ ℂ)).mul (hmon₂.map (algebraMap ℤ ℂ))).ne_zero,
    Multiset.map_add, Multiset.sum_add]

/-- On a linear factor $X - a \in \mathbb{Z}[X]$ of genus $1$, `Polynomial.realWeilFrobTrace`
evaluates the first-kind Dickson polynomial `Polynomial.dickson 1 (q : ℤ) r` at $a$. -/
theorem realWeilFrobTrace_X_sub_C (q : ℕ) (a : ℤ) (r : ℕ) :
    realWeilFrobTrace q 1 (X - C a) r = (dickson 1 (q : ℤ) r).eval a := by
  have hpow : ∀ k : ℕ, (X - C a).newtonPowerSum 1 k = a ^ k := fun k ↦ by
    have hcard : (X - C a).roots.card = 1 := by rw [roots_X_sub_C, Multiset.card_singleton]
    have hsp : (X - C a).Splits :=
      splits_iff_card_roots.mpr (hcard.trans (natDegree_X_sub_C a).symm)
    rw [newtonPowerSum_eq_sum_roots hsp (monic_X_sub_C a) (natDegree_X_sub_C a) k,
      roots_X_sub_C, Multiset.map_singleton, Multiset.sum_singleton]
  rw [realWeilFrobTrace_def, eval_eq_sum_range' (Nat.lt_succ_iff.mpr <|
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      rw [coeff_dickson_one]; exact dicksonOneCoeff_eq_zero_of_lt (q : ℤ) hk)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [coeff_dickson_one, hpow k]

/-- Computable formal rational point count $N_r(q, g, h) = q^r + 1 - T_r(q, g, h) \in \mathbb{Z}$
associated to $h \in \mathbb{Z}[X]$. -/
def realWeilPointCount (q g : ℕ) (h : ℤ[X]) (r : ℕ) : ℤ :=
  ((q ^ r : ℕ) : ℤ) + 1 - realWeilFrobTrace q g h r

/-- Definitional unfolding of `Polynomial.realWeilPointCount`. -/
lemma realWeilPointCount_def (q g : ℕ) (h : ℤ[X]) (r : ℕ) :
    realWeilPointCount q g h r = ((q ^ r : ℕ) : ℤ) + 1 - realWeilFrobTrace q g h r := rfl

/-- Point-count defect identity $N_r(q, g, h) - (q^r + 1) = -T_r(q, g, h)$. -/
lemma realWeilPointCount_sub_pow_add_one (q g : ℕ) (h : ℤ[X]) (r : ℕ) :
    realWeilPointCount q g h r - ((q : ℤ) ^ r + 1) = -realWeilFrobTrace q g h r := by
  rw [realWeilPointCount_def, Nat.cast_pow]; ring

/-- Zeroth formal point count: $N_0(q, g, h) = 2 - 2g$. -/
@[simp, grind =]
lemma realWeilPointCount_zero (q g : ℕ) (h : ℤ[X]) :
    realWeilPointCount q g h 0 = 2 - 2 * (g : ℤ) := by
  rw [realWeilPointCount_def, pow_zero, realWeilFrobTrace_def, Finset.sum_range_one,
    dicksonOneCoeff_zero_zero, newtonPowerSum_zero]
  ring

/-- Zeroth Frobenius trace formula: $T_0(q, g, h) = 2g$. -/
@[simp, grind =]
theorem realWeilFrobTrace_zero (q g : ℕ) (h : ℤ[X]) :
    realWeilFrobTrace q g h 0 = 2 * (g : ℤ) := by
  simp [realWeilFrobTrace_def]

/-- First Frobenius trace formula: for $g \ge 1$, $T_1(q, g, h) = -h_{g - 1}$. -/
theorem realWeilFrobTrace_one_eq_neg_coeff_sub_one (q : ℕ) {g : ℕ} (hg : 1 ≤ g) (h : ℤ[X]) :
    realWeilFrobTrace q g h 1 = -h.coeff (g - 1) := by
  rw [realWeilFrobTrace_def, Finset.sum_range_succ, Finset.sum_range_one,
    dicksonOneCoeff_one_zero, dicksonOneCoeff_one_one, newtonPowerSum_one h hg]
  simp

/-- Second Frobenius trace formula: for $g \ge 2$,
$T_2(q, g, h) = h_{g - 1}^2 - 2 h_{g - 2} - 2 g q$. -/
theorem realWeilFrobTrace_two_eq (q : ℕ) {g : ℕ} (hg : 2 ≤ g) (h : ℤ[X]) :
    realWeilFrobTrace q g h 2 =
      h.coeff (g - 1) ^ 2 - 2 * h.coeff (g - 2) - 2 * (g : ℤ) * (q : ℤ) := by
  have h20 : dicksonOneCoeff (q : ℤ) 2 0 = -2 * (q : ℤ) := by
    rw [dicksonOneCoeff_add_two_zero, dicksonOneCoeff_zero_zero]; ring
  have h21 : dicksonOneCoeff (q : ℤ) 2 1 = 0 := by
    rw [dicksonOneCoeff_add_two_succ, dicksonOneCoeff_one_zero, dicksonOneCoeff_zero_succ]; ring
  have h22 : dicksonOneCoeff (q : ℤ) 2 2 = 1 :=
    dicksonOneCoeff_self (q : ℤ) (by decide : 1 ≤ 2)
  rw [realWeilFrobTrace_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    h20, h21, h22, newtonPowerSum_zero, newtonPowerSum_two h hg]
  ring

/-- Rational point-count formula at $r = 1$: for $g \ge 1$, $N_1(q, g, h) = q + 1 + h_{g - 1}$. -/
theorem realWeilPointCount_one_eq_add_coeff_sub_one (q : ℕ) {g : ℕ} (hg : 1 ≤ g) (h : ℤ[X]) :
    realWeilPointCount q g h 1 = (q : ℤ) + 1 + h.coeff (g - 1) := by
  rw [realWeilPointCount_def, pow_one, realWeilFrobTrace_one_eq_neg_coeff_sub_one q hg h]
  ring

end FrobeniusTracesAndPointCounts

end Polynomial
