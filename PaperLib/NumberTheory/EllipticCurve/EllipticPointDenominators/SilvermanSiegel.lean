module

public import PaperLib.NumberTheory.EllipticCurve.EllipticPointDenominators.Basic
public import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.GlobalMinimalModel

import PaperLib.AlgebraicGeometry.EllipticCurve.CanonicalHeightCount
import PaperLib.NumberTheory.EllipticCurve.EllipticPointDenominators.PadicPointDenom
import PaperLib.NumberTheory.EllipticCurve.EllipticPointDenominators.SiegelHeightBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Reduced

/-!
# Silverman's Primitive Prime Divisor Theorem and Denominator Finiteness Consequences

Combining Siegel's quantitative height bound (`SiegelHeightBound`) with the `p`-adic valuation
filtration and non-primitive divisibility bound (`PadicPointDenom`), this module proves Silverman's
Primitive Prime Divisor Theorem on integral Weierstrass models of rational elliptic curves, together
with its core arithmetic consequences and hypothesis-sharpness witnesses:

1. **Linear-logarithmic height bounds, Northcott finiteness, and Siegel's finiteness of integral
   points**: `P.naiveHeight ≤ 3 * log (pointDenom E P) + C`,
   `P.canonicalHeight ≤ 3 * log (pointDenom E P) + C'`, finiteness and coset-counting bounds for
   `{P | pointDenom E P ≤ Z}`, and finiteness of `integralPointSet E ℚ` and `E.integralPoints`.
2. **Silverman's Primitive Prime Divisor Theorem and variable-change invariance**: for any integral
   Weierstrass model `E : WeierstrassCurve ℤ` with `(E.baseChange ℚ).IsElliptic` and any non-torsion
   rational point `P`, `pointDenom E (n • P)` admits a primitive prime divisor for all sufficiently
   large `n`, together with explicit transfer of primitive prime divisors across rational variable
   changes to globally minimal models.
3. **Small-discriminant global minimality and torsion sharpness counterexample**: every integral
   model with `|Δ| < 4096` is globally minimal over `ℤ`; on `nonIntegralTwoTorsionCurve`
   (`Δ = 3025`), the `2`-torsion point `(-1/4, -3/8)` has `pointDenom = 2` on odd multiples and `1`
   on even multiples, demonstrating the necessity of the non-torsion hypothesis.

## Main declarations

- **Height bounds, Northcott finiteness, and integral-point finiteness**:
  `PaperLib.WeierstrassCurve.naiveHeight_le_three_mul_log_pointDenom`,
  `PaperLib.WeierstrassCurve.canonicalHeight_le_three_mul_log_pointDenom`,
  `PaperLib.WeierstrassCurve.finite_pointDenom_le`,
  `PaperLib.WeierstrassCurve.finite_integralPointSet`,
  `PaperLib.WeierstrassCurve.finite_integralPoints`,
  `PaperLib.WeierstrassCurve.exists_ncard_pointDenom_le_bound`.
- **Silverman's Primitive Prime Divisor Theorem and variable-change transfer**:
  `PaperLib.WeierstrassCurve.silverman_primitive_prime_divisor`,
  `PaperLib.WeierstrassCurve.exists_reducedMinimalModel_variableChange`,
  `PaperLib.WeierstrassCurve.eventually_primitive_prime_divisor_of_variableChange`.
- **Global minimality and torsion sharpness witnesses**:
  `PaperLib.WeierstrassCurve.isGlobalMinimal_baseChange_of_natAbs_Δ_lt`,
  `PaperLib.WeierstrassCurve.isGlobalMinimal_nonIntegralTwoTorsionCurve`,
  `PaperLib.WeierstrassCurve.two_nsmul_nonIntegralTwoTorsionPoint`,
  `PaperLib.WeierstrassCurve.pointDenom_nsmul_nonIntegralTwoTorsionPoint`,
  `PaperLib.WeierstrassCurve.not_silverman_primitive_prime_divisor_of_torsion`.
-/

public section

open _root_.WeierstrassCurve

namespace PaperLib.WeierstrassCurve

/-! ### 1. Height Bounds, Northcott Finiteness, and Integral Points -/

section HeightAndFiniteness

private lemma log_pointDenom_lower_of_siegel (E : WeierstrassCurve ℤ)
    [(E.baseChange ℚ).IsElliptic] {ε : ℝ} (hε0 : 0 < ε) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ P : (E.baseChange ℚ).toAffine.Point,
      (1 - ε) * P.naiveHeight ≤ 2 * Real.log (pointDenom E P : ℝ) + C₀ := by
  obtain ⟨C₀, hC₀_nonneg, hSiegel⟩ := siegel_log_abs_x_le_mul_naiveHeight (E.baseChange ℚ) hε0
  refine ⟨C₀, hC₀_nonneg, fun P ↦ ?_⟩
  rcases P with _ | ⟨x, y, hns⟩
  · simp only [← Affine.Point.zero_def, Affine.Point.naiveHeight_zero, pointDenom_zero,
      Nat.cast_one, Real.log_one, mul_zero, zero_add]
    exact hC₀_nonneg
  · set d : ℝ := (pointDenom E (.some x y hns) : ℝ)
    have hd_pos : 0 < d := Nat.cast_pos.mpr (pointDenom_pos E _)
    have hsq : d ^ 2 = (x.den : ℝ) := by
      dsimp only [d]
      exact_mod_cast pointDenom_sq_eq_den E hns
    have hx_eq : (x : ℝ) = (x.num : ℝ) / d ^ 2 := by
      rw [hsq]
      exact_mod_cast (Rat.num_div_den x).symm
    have habs_num : (x.num.natAbs : ℝ) = d ^ 2 * |(x : ℝ)| := by
      rw [hx_eq, abs_div, abs_of_pos (sq_pos_of_pos hd_pos),
        mul_div_cancel₀ _ (pow_ne_zero 2 hd_pos.ne'), ← Int.cast_abs, Int.abs_eq_natAbs,
        Int.cast_natCast]
    have hmax_eq : max (x.num.natAbs : ℝ) (x.den : ℝ) = d ^ 2 * max |(x : ℝ)| 1 :=
      calc max (x.num.natAbs : ℝ) (x.den : ℝ)
          = max (d ^ 2 * |(x : ℝ)|) (d ^ 2 * 1) := by rw [habs_num, ← hsq, mul_one]
        _ = d ^ 2 * max |(x : ℝ)| 1 := (mul_max_of_nonneg _ _ (sq_nonneg d)).symm
    have hnaive_eq : (Affine.Point.some x y hns).naiveHeight =
        2 * Real.log d + Real.log (max |(x : ℝ)| 1) := by
      rw [Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_some, Matrix.cons_val_zero,
        Rat.logHeight₁_eq_log_max]
      push_cast
      rw [hmax_eq, Real.log_mul (pow_ne_zero 2 hd_pos.ne') (by positivity),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.log_pow d 2]
    have hlog_max : Real.log (max |(x : ℝ)| 1) ≤
        ε * (Affine.Point.some x y hns).naiveHeight + C₀ := by
      by_cases hx1 : |(x : ℝ)| ≤ 1
      · rw [max_eq_right hx1, Real.log_one]
        have hnn : 0 ≤ (Affine.Point.some x y hns).naiveHeight := Affine.Point.naiveHeight_nonneg _
        positivity
      · push Not at hx1
        have hx0 : x ≠ 0 := by
          rintro rfl
          simp at hx1
          linarith
        rw [max_eq_left hx1.le]
        exact hSiegel hx0 hns
    linarith

/-- **Linear-logarithmic naïve height upper bound via Siegel's theorem**: on any elliptic curve
`E : WeierstrassCurve ℤ`, there exists `C ≥ 0` such that
`P.naiveHeight ≤ 3 * Real.log (pointDenom E P : ℝ) + C` for every rational point `P`. -/
theorem naiveHeight_le_three_mul_log_pointDenom (E : WeierstrassCurve ℤ)
    [(E.baseChange ℚ).IsElliptic] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : (E.baseChange ℚ).toAffine.Point,
      P.naiveHeight ≤ 3 * Real.log (pointDenom E P : ℝ) + C := by
  obtain ⟨C₀, hC₀_nn, hbound⟩ := log_pointDenom_lower_of_siegel E (ε := 1 / 3) (by norm_num)
  refine ⟨(3 / 2 : ℝ) * C₀, by positivity, fun P ↦ ?_⟩
  linarith [hbound P]

/-- **Linear-logarithmic canonical height upper bound via Siegel's theorem**: on any elliptic curve
`E : WeierstrassCurve ℤ`, there exists `C' ≥ 0` such that
`P.canonicalHeight ≤ 3 * Real.log (pointDenom E P : ℝ) + C'` for every rational point `P`. -/
theorem canonicalHeight_le_three_mul_log_pointDenom (E : WeierstrassCurve ℤ)
    [(E.baseChange ℚ).IsElliptic] :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ P : (E.baseChange ℚ).toAffine.Point,
      P.canonicalHeight ≤ 3 * Real.log (pointDenom E P : ℝ) + C' := by
  obtain ⟨C, hC_nonneg, hnaive⟩ := naiveHeight_le_three_mul_log_pointDenom E
  obtain ⟨D, hD⟩ := Affine.Point.abs_canonicalHeight_sub_naiveHeight_le
    (W := (E.baseChange ℚ).toAffine)
  have hD_nonneg : 0 ≤ D := le_trans (abs_nonneg _) (hD 0)
  refine ⟨C + D, add_nonneg hC_nonneg hD_nonneg, fun P ↦ ?_⟩
  have hdiff : P.canonicalHeight - P.naiveHeight ≤ D := (abs_le.mp (hD P)).2
  linarith [hnaive P]

/-- **Northcott finiteness for point denominators**: for every real threshold `Z : ℝ`, the set
`{P : (E.baseChange ℚ).toAffine.Point | (pointDenom E P : ℝ) ≤ Z}` is finite. -/
theorem finite_pointDenom_le (E : WeierstrassCurve ℤ) [(E.baseChange ℚ).IsElliptic] (Z : ℝ) :
    {P : (E.baseChange ℚ).toAffine.Point | (pointDenom E P : ℝ) ≤ Z}.Finite := by
  by_cases hZ : 1 ≤ Z
  · obtain ⟨C, _, hbound⟩ := naiveHeight_le_three_mul_log_pointDenom E
    have hsub : {P : (E.baseChange ℚ).toAffine.Point | (pointDenom E P : ℝ) ≤ Z} ⊆
        {P : (E.baseChange ℚ).toAffine.Point | P.naiveHeight ≤ 3 * Real.log Z + C} := by
      intro P hP
      have h1P : (1 : ℝ) ≤ (pointDenom E P : ℝ) := one_le_pointDenom_real E P
      have hlog : Real.log (pointDenom E P : ℝ) ≤ Real.log Z :=
        Real.log_le_log (by positivity) hP
      change P.naiveHeight ≤ 3 * Real.log Z + C
      linarith [hbound P]
    exact (Northcott.finite_le
      (h := Affine.Point.naiveHeight (W := (E.baseChange ℚ).toAffine))
      (3 * Real.log Z + C)).subset hsub
  · have hempty : {P : (E.baseChange ℚ).toAffine.Point | (pointDenom E P : ℝ) ≤ Z} = ∅ := by
      ext P
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hP
      linarith [one_le_pointDenom_real E P]
    rw [hempty]
    exact Set.finite_empty

/-- **Siegel's finiteness of integral points (`integralPointSet`)**: on any elliptic curve
`E : WeierstrassCurve ℤ`, `integralPointSet E ℚ` is finite. -/
theorem finite_integralPointSet (E : WeierstrassCurve ℤ) [(E.baseChange ℚ).IsElliptic] :
    (integralPointSet E ℚ).Finite := by
  have hsub : integralPointSet E ℚ ⊆
      {P : (E.baseChange ℚ).toAffine.Point | (pointDenom E P : ℝ) ≤ 1} := by
    intro P hP
    have hne : P ≠ 0 := ne_zero_of_mem_integralPointSet E hP
    have h1 : pointDenom E P = 1 :=
      (pointDenom_eq_one_iff_mem_integralPointSet E hne).mpr hP
    change (pointDenom E P : ℝ) ≤ 1
    rw [h1, Nat.cast_one]
  exact (finite_pointDenom_le E 1).subset hsub

/-- **Siegel's finiteness of integral points (`integralPoints`)**: on any elliptic curve
`E : WeierstrassCurve ℤ`, `E.integralPoints` is finite. -/
theorem finite_integralPoints (E : WeierstrassCurve ℤ) [(E.baseChange ℚ).IsElliptic] :
    E.integralPoints.Finite := by
  rw [← integralPointSet_rat_eq_integralPoints E]
  exact finite_integralPointSet E

/-- **Coset-counting upper bound in terms of point denominators**: for an elliptic curve
`E : WeierstrassCurve ℤ` with a positive canonical-height lower bound `δ > 0` on non-torsion
rational points, there exists `C' ≥ 0` such that for all `Z ≥ 1`,
`#{P ∈ E(ℚ) | pointDenom E P ≤ Z} ≤ #E(ℚ)_tors * (1 + 2 * √((3 * log Z + C') / δ)) ^ rank(E(ℚ))`.
-/
theorem exists_ncard_pointDenom_le_bound (E : WeierstrassCurve ℤ)
    [(E.baseChange ℚ).IsElliptic] {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ P : (E.baseChange ℚ).toAffine.Point, ¬ IsOfFinAddOrder P → δ ≤ P.canonicalHeight) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ Z : ℝ, 1 ≤ Z →
      ({P : (E.baseChange ℚ).toAffine.Point | (pointDenom E P : ℝ) ≤ Z}.ncard : ℝ) ≤
        (Nat.card (AddCommGroup.torsion (E.baseChange ℚ).toAffine.Point) : ℝ) *
          (1 + 2 * Real.sqrt ((3 * Real.log Z + C') / δ)) ^
            Module.finrank ℤ (E.baseChange ℚ).toAffine.Point := by
  obtain ⟨C', hC'_nonneg, hbound⟩ := canonicalHeight_le_three_mul_log_pointDenom E
  refine ⟨C', hC'_nonneg, fun Z hZ ↦ ?_⟩
  set T : ℝ := 3 * Real.log Z + C'
  have hT_nonneg : 0 ≤ T := by
    have hlogZ : 0 ≤ Real.log Z := Real.log_nonneg hZ
    positivity
  have hsub : {P : (E.baseChange ℚ).toAffine.Point | (pointDenom E P : ℝ) ≤ Z} ⊆
      {P : (E.baseChange ℚ).toAffine.Point | P.canonicalHeight ≤ T} := by
    intro P hP
    have h1P : (1 : ℝ) ≤ (pointDenom E P : ℝ) := one_le_pointDenom_real E P
    have hlog : Real.log (pointDenom E P : ℝ) ≤ Real.log Z :=
      Real.log_le_log (by positivity) hP
    change P.canonicalHeight ≤ T
    linarith [hbound P]
  obtain ⟨hfin, hcard⟩ :=
    finite_and_ncard_canonicalHeight_le (E.baseChange ℚ) hδ hT_nonneg hgap
  have hle_nat : ({P : (E.baseChange ℚ).toAffine.Point | (pointDenom E P : ℝ) ≤ Z}.ncard : ℝ) ≤
      ({P : (E.baseChange ℚ).toAffine.Point | P.canonicalHeight ≤ T}.ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hsub hfin
  exact hle_nat.trans hcard

end HeightAndFiniteness

/-! ### 2. Silverman's Primitive Prime Divisor Theorem and Variable-Change Invariance -/

section SilvermanPrimitivePrimeDivisor

private lemma coprime_prod_of_forall_not_dvd {p : ℕ} (hp : Nat.Prime p) {s : Finset ℕ}
    (hnot : ∀ q ∈ s, ¬ p ∣ q) : p.Coprime (∏ q ∈ s, q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert r t hr ih =>
    rw [Finset.prod_insert hr]
    exact (hp.coprime_iff_not_dvd.mpr (hnot r (Finset.mem_insert_self r t))).mul_right
      (ih fun q hq ↦ hnot q (Finset.mem_insert_of_mem hq))

private lemma prod_dvd_of_forall_prime_dvd {n : ℕ} {S : Finset ℕ}
    (hS : ∀ q ∈ S, Nat.Prime q ∧ q ∣ n) : (∏ q ∈ S, q) ∣ n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hp_not_mem ih =>
    rw [Finset.prod_insert hp_not_mem]
    have hp : Nat.Prime p := (hS p (Finset.mem_insert_self p s)).1
    have hpn : p ∣ n := (hS p (Finset.mem_insert_self p s)).2
    have hs : (∏ q ∈ s, q) ∣ n := ih fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ s, q) := coprime_prod_of_forall_not_dvd hp fun q hq hpq ↦
      hp_not_mem <| by
        have hq_prime : Nat.Prime q := (hS q (Finset.mem_insert_of_mem hq)).1
        have hqp : p = q := ((Nat.dvd_prime hq_prime).mp hpq).resolve_left hp.ne_one
        rwa [hqp]
    exact hcop.mul_dvd_of_dvd_of_dvd hpn hs

private lemma sum_inv_sq_Ico_five_le (m : ℕ) :
    (∑ k ∈ Finset.Ico 5 (m + 5), (1 / (k : ℝ) ^ 2)) ≤ 1 / 4 - 1 / ((m : ℝ) + 4) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + 5 = (m + 5) + 1 by omega, Finset.sum_Ico_succ_top (by omega : 5 ≤ m + 5)]
    push_cast
    rw [show (m : ℝ) + 1 + 4 = (m : ℝ) + 5 by ring]
    have hstep : 1 / ((m : ℝ) + 5) ^ 2 ≤ 1 / ((m : ℝ) + 4) - 1 / ((m : ℝ) + 5) := by
      have hdiff : (1 / ((m : ℝ) + 4) - 1 / ((m : ℝ) + 5)) - 1 / ((m : ℝ) + 5) ^ 2 =
          1 / (((m : ℝ) + 4) * ((m : ℝ) + 5) ^ 2) := by
        field_simp
        ring
      have hpos : (0 : ℝ) ≤ 1 / (((m : ℝ) + 4) * ((m : ℝ) + 5) ^ 2) := by positivity
      linarith
    linarith

private lemma sum_inv_sq_primes_le {S : Finset ℕ} (hS : ∀ q ∈ S, Nat.Prime q) :
    (∑ q ∈ S, (1 / (q : ℝ) ^ 2)) ≤ 11 / 18 := by
  classical
  let S' : Finset ℕ := (S.erase 2).erase 3
  let M : ℕ := S'.sup id
  have hS'_sub : S' ⊆ Finset.Ico 5 (M + 5) := by
    intro q hq
    have hq3 : q ≠ 3 := (Finset.mem_erase.mp hq).1
    have hq2_mem := (Finset.mem_erase.mp hq).2
    have hq2 : q ≠ 2 := (Finset.mem_erase.mp hq2_mem).1
    have hq_prime : Nat.Prime q := hS q (Finset.mem_erase.mp hq2_mem).2
    have hq4 : q ≠ 4 := by
      rintro rfl
      exact absurd hq_prime (by decide)
    have hq5 : 5 ≤ q := by
      have := hq_prime.two_le
      omega
    have hqM : q ≤ M := Finset.le_sup (f := id) hq
    exact Finset.mem_Ico.mpr ⟨hq5, by omega⟩
  have hS'_sum : (∑ q ∈ S', (1 / (q : ℝ) ^ 2)) ≤ 1 / 4 := by
    have h1 : (∑ q ∈ S', (1 / (q : ℝ) ^ 2)) ≤
        ∑ k ∈ Finset.Ico 5 (M + 5), (1 / (k : ℝ) ^ 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hS'_sub (fun _ _ _ ↦ by positivity)
    have h2 := sum_inv_sq_Ico_five_le M
    have h3 : (0 : ℝ) ≤ 1 / ((M : ℝ) + 4) := by positivity
    linarith
  have hS_sub : S ⊆ insert 2 (insert 3 S') := by
    intro q hq
    by_cases h2 : q = 2
    · subst h2
      exact Finset.mem_insert_self 2 _
    by_cases h3 : q = 3
    · subst h3
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self 3 S')
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨h2, hq⟩⟩))
  have h2_not_mem : 2 ∉ insert 3 S' := by
    intro h
    rcases Finset.mem_insert.mp h with h23 | h2S'
    · omega
    · exact (Finset.mem_erase.mp (Finset.mem_erase.mp h2S').2).1 rfl
  have h3_not_mem : 3 ∉ S' := Finset.notMem_erase 3 _
  calc (∑ q ∈ S, (1 / (q : ℝ) ^ 2))
      ≤ ∑ q ∈ insert 2 (insert 3 S'), (1 / (q : ℝ) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ ↦ by positivity)
    _ = 1 / (2 : ℝ) ^ 2 + (1 / (3 : ℝ) ^ 2 + ∑ q ∈ S', (1 / (q : ℝ) ^ 2)) := by
        rw [Finset.sum_insert h2_not_mem, Finset.sum_insert h3_not_mem]
        norm_num
    _ ≤ 11 / 18 := by linarith

private lemma nine_twentieths_canonicalHeight_le_log_pointDenom_add (E : WeierstrassCurve ℤ)
    [(E.baseChange ℚ).IsElliptic] :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ Q : (E.baseChange ℚ).toAffine.Point,
      (9 / 20 : ℝ) * Q.canonicalHeight ≤ Real.log (pointDenom E Q : ℝ) + C₁ := by
  obtain ⟨C₀, hC₀_nn, hnaive⟩ := log_pointDenom_lower_of_siegel E (ε := 1 / 10) (by norm_num)
  obtain ⟨D, hD⟩ := Affine.Point.abs_canonicalHeight_sub_naiveHeight_le
    (W := (E.baseChange ℚ).toAffine)
  have hD_nn : 0 ≤ D := le_trans (abs_nonneg _) (hD 0)
  refine ⟨C₀ / 2 + (9 / 20 : ℝ) * D, by positivity, fun Q ↦ ?_⟩
  have hdiff : Q.canonicalHeight - Q.naiveHeight ≤ D := (abs_le.mp (hD Q)).2
  linarith [hnaive Q]

/-- **Silverman's Primitive Prime Divisor Theorem** (Silverman 1988, *Wieferich's criterion and
the abc-conjecture*, J. Number Theory 30, 226--237): for an elliptic curve over `ℚ` given by an
integral Weierstrass model `E : WeierstrassCurve ℤ` and a rational point `P` of infinite additive
order, there exists `N₀ ≥ 1` such that for all `n ≥ N₀`, the point denominator
`pointDenom E (n • P)` admits a prime divisor `p` dividing no earlier denominator
`pointDenom E (k • P)` (`1 ≤ k < n`). -/
theorem silverman_primitive_prime_divisor (E : WeierstrassCurve ℤ)
    [(E.baseChange ℚ).IsElliptic] (P : (E.baseChange ℚ).toAffine.Point)
    (hP : ¬ IsOfFinAddOrder P) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      ∃ p : ℕ, Nat.Prime p ∧ p ∣ pointDenom E (n • P) ∧
        ∀ k : ℕ, 1 ≤ k → k < n → ¬ p ∣ pointDenom E (k • P) := by
  have hP_pos : 0 < P.canonicalHeight :=
    lt_of_le_of_ne P.canonicalHeight_nonneg
      (Ne.symm (mt (Affine.Point.canonicalHeight_eq_zero_iff_isOfFinAddOrder (P := P)).mp hP))
  obtain ⟨C₁, hC₁_nn, hLB⟩ := nine_twentieths_canonicalHeight_le_log_pointDenom_add E
  obtain ⟨D₂, hD₂_nn, hUB_pt⟩ := exists_two_mul_log_pointDenom_le_canonicalHeight_add E
  obtain ⟨D₀, hD₀_pos, hdiv_no_ppd⟩ := pointDenom_nsmul_dvd_of_no_primitive_prime_divisor E P hP
  have hD₀_ge1 : (1 : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast hD₀_pos
  have hlogD₀_nn : 0 ≤ Real.log (D₀ : ℝ) := Real.log_nonneg hD₀_ge1
  let K₀ : ℝ := C₁ + Real.log (D₀ : ℝ) + 1 + D₂ / 2
  let c₀ : ℝ := (13 / 90 : ℝ) * P.canonicalHeight
  have hc₀_pos : 0 < c₀ := by positivity
  let N₀ : ℕ := max 2 (Nat.ceil (K₀ / c₀) + 1)
  refine ⟨N₀, le_trans (by decide : 1 ≤ 2) (le_max_left _ _), fun n hn ↦ ?_⟩
  by_contra hno_ppd
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : 0 < n := by omega
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have hdvd := hdiv_no_ppd n hn2 hno_ppd
  let P_prod : ℕ := ∏ q ∈ n.primeFactors, (q * pointDenom E ((n / q) • P))
  have hprod_pos : 0 < P_prod := Finset.prod_pos fun q hq ↦
    mul_pos (Nat.prime_of_mem_primeFactors hq).pos (pointDenom_pos E _)
  have hle_nat : pointDenom E (n • P) ≤ D₀ * P_prod :=
    Nat.le_of_dvd (mul_pos hD₀_pos hprod_pos) hdvd
  have hlog_le : Real.log (pointDenom E (n • P) : ℝ) ≤
      Real.log (D₀ : ℝ) + (∑ q ∈ n.primeFactors, Real.log (q : ℝ)) +
        ∑ q ∈ n.primeFactors, Real.log (pointDenom E ((n / q) • P) : ℝ) := by
    have h1 : Real.log (pointDenom E (n • P) : ℝ) ≤ Real.log ((D₀ * P_prod : ℕ) : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (pointDenom_pos E _)) (by exact_mod_cast hle_nat)
    have h2 : Real.log ((D₀ * P_prod : ℕ) : ℝ) =
        Real.log (D₀ : ℝ) + (∑ q ∈ n.primeFactors, Real.log (q : ℝ)) +
          ∑ q ∈ n.primeFactors, Real.log (pointDenom E ((n / q) • P) : ℝ) := by
      rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hD₀_pos.ne')
        (Nat.cast_ne_zero.mpr hprod_pos.ne')]
      dsimp only [P_prod]
      rw [Nat.cast_prod, Real.log_prod fun q hq ↦ Nat.cast_ne_zero.mpr
        (mul_ne_zero (Nat.prime_of_mem_primeFactors hq).ne_zero (pointDenom_pos E _).ne')]
      have hterm : ∑ q ∈ n.primeFactors, Real.log ((q * pointDenom E ((n / q) • P) : ℕ) : ℝ) =
          (∑ q ∈ n.primeFactors, Real.log (q : ℝ)) +
            ∑ q ∈ n.primeFactors, Real.log (pointDenom E ((n / q) • P) : ℝ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        rw [Nat.cast_mul, Real.log_mul
          (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hq).ne_zero)
          (Nat.cast_ne_zero.mpr (pointDenom_pos E _).ne')]
      rw [hterm, add_assoc]
    exact h1.trans_eq h2
  have hsum_log_q : (∑ q ∈ n.primeFactors, Real.log (q : ℝ)) ≤ (n : ℝ) := by
    have hprod_q_pos : 0 < ∏ q ∈ n.primeFactors, q :=
      Finset.prod_pos fun q hq ↦ (Nat.prime_of_mem_primeFactors hq).pos
    have hprod_dvd : (∏ q ∈ n.primeFactors, q) ∣ n :=
      prod_dvd_of_forall_prime_dvd fun q hq ↦
        ⟨Nat.prime_of_mem_primeFactors hq, Nat.dvd_of_mem_primeFactors hq⟩
    have hprod_le : ((∏ q ∈ n.primeFactors, q : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.le_of_dvd hn_pos hprod_dvd
    have hsum_eq : (∑ q ∈ n.primeFactors, Real.log (q : ℝ)) =
        Real.log (∏ q ∈ n.primeFactors, (q : ℝ)) :=
      (Real.log_prod fun q hq ↦
        Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hq).ne_zero).symm
    rw [hsum_eq, ← Nat.cast_prod]
    have hn_r_pos : (0 : ℝ) < (n : ℝ) := by positivity
    exact (Real.log_le_log (Nat.cast_pos.mpr hprod_q_pos) hprod_le).trans
      ((Real.log_le_sub_one_of_pos hn_r_pos).trans (by linarith))
  have hcard_pf : (n.primeFactors.card : ℝ) ≤ (n : ℝ) := by
    have hsub : n.primeFactors ⊆ Finset.Icc 1 n := fun q hq ↦ Finset.mem_Icc.mpr
      ⟨(Nat.prime_of_mem_primeFactors hq).pos,
        Nat.le_of_dvd hn_pos (Nat.dvd_of_mem_primeFactors hq)⟩
    have hc : n.primeFactors.card ≤ n :=
      (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    exact_mod_cast hc
  have hsum_denom : (∑ q ∈ n.primeFactors, Real.log (pointDenom E ((n / q) • P) : ℝ)) ≤
      (11 / 36 : ℝ) * P.canonicalHeight * (n : ℝ) ^ 2 + (D₂ / 2) * (n : ℝ) := by
    have hpt : ∀ q ∈ n.primeFactors, Real.log (pointDenom E ((n / q) • P) : ℝ) ≤
        ((1 / 2 : ℝ) * P.canonicalHeight * (n : ℝ) ^ 2) * (1 / (q : ℝ) ^ 2) + D₂ / 2 := by
      intro q hq
      have hq_prime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
      obtain ⟨m, hm⟩ := Nat.dvd_of_mem_primeFactors hq
      have hnq : n / q = m := by rw [hm, Nat.mul_div_cancel_left m hq_prime.pos]
      have hmr : (m : ℝ) = (n : ℝ) / (q : ℝ) := by
        refine (eq_div_iff (Nat.cast_ne_zero.mpr hq_prime.ne_zero)).mpr ?_
        rw [mul_comm]
        exact_mod_cast hm.symm
      have hcan : ((n / q) • P).canonicalHeight =
          P.canonicalHeight * (n : ℝ) ^ 2 * (1 / (q : ℝ) ^ 2) := by
        rw [hnq, Affine.Point.canonicalHeight_nsmul, hmr, div_pow]
        ring
      have h1 := hUB_pt ((n / q) • P)
      rw [hcan] at h1
      linarith
    have hsum1 := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum1
    have hprimes : (∑ q ∈ n.primeFactors, (1 / (q : ℝ) ^ 2)) ≤ 11 / 18 :=
      sum_inv_sq_primes_le fun q hq ↦ Nat.prime_of_mem_primeFactors hq
    have hmul_p := mul_le_mul_of_nonneg_left hprimes
      (by positivity : 0 ≤ (1 / 2 : ℝ) * P.canonicalHeight * (n : ℝ) ^ 2)
    have hmul_d : (n.primeFactors.card : ℝ) * (D₂ / 2) ≤ (D₂ / 2) * (n : ℝ) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hcard_pf (by positivity)
    linarith
  have hLB_n : (9 / 20 : ℝ) * P.canonicalHeight * (n : ℝ) ^ 2 - C₁ ≤
      Real.log (pointDenom E (n • P) : ℝ) := by
    have h := hLB (n • P)
    rw [Affine.Point.canonicalHeight_nsmul] at h
    linarith
  have hquad_le : c₀ * (n : ℝ) ^ 2 ≤ K₀ * (n : ℝ) := by
    have hconst_n : C₁ + Real.log (D₀ : ℝ) ≤ (C₁ + Real.log (D₀ : ℝ)) * (n : ℝ) :=
      le_mul_of_one_le_right (add_nonneg hC₁_nn hlogD₀_nn) hn_ge1
    dsimp only [c₀, K₀]
    linarith
  have hn_gt : K₀ / c₀ < (n : ℝ) := by
    have hceil_lt : Nat.ceil (K₀ / c₀) < n := by
      have := le_trans (le_max_right 2 (Nat.ceil (K₀ / c₀) + 1)) hn
      omega
    exact (Nat.le_ceil (K₀ / c₀)).trans_lt (by exact_mod_cast hceil_lt)
  have hquad_gt : K₀ * (n : ℝ) < c₀ * (n : ℝ) ^ 2 := by
    have h1 : K₀ < c₀ * (n : ℝ) := by rwa [div_lt_iff₀' hc₀_pos] at hn_gt
    have hn_r_pos : (0 : ℝ) < (n : ℝ) := by positivity
    nlinarith [h1, hn_r_pos]
  linarith

private lemma isInteger_u_of_smul_eq_reducedMinimalModel (E : WeierstrassCurve ℤ)
    [(E.baseChange ℚ).IsElliptic] (D : VariableChange ℚ)
    (hD : D • (E.baseChange ℚ) = reducedMinimalModel (E.baseChange ℚ)) :
    IsLocalization.IsInteger ℤ (D.u : ℚ) := by
  refine IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one ℚ (D.u : ℚ) fun v ↦ ?_
  have hmin : IsMinimal (Localization.AtPrime v.asIdeal) (reducedMinimalModel (E.baseChange ℚ)) :=
    (isReducedMinimal_reducedMinimalModel (E.baseChange ℚ)).isGlobalMinimal.isMinimal v
  have hint : IsIntegral (Localization.AtPrime v.asIdeal) (E.baseChange ℚ) :=
    IsIntegral.of_isScalarTower (R := ℤ) (E.baseChange ℚ)
  have hDinv : D⁻¹ • reducedMinimalModel (E.baseChange ℚ) = E.baseChange ℚ := by
    rw [← hD, inv_smul_smul]
  have hle := valuation_Δ_le_of_isMinimal_smul (Localization.AtPrime v.asIdeal) D⁻¹ hDinv
  rw [v.valuation_maximalIdeal_localizationAtPrime, v.valuation_maximalIdeal_localizationAtPrime,
    ← hD, variableChange_Δ, map_mul, map_pow, Units.val_inv_eq_inv_val, map_inv₀] at hle
  have hΔ_pos : 0 < v.valuation ℚ (E.baseChange ℚ).Δ :=
    zero_lt_iff.mpr ((v.valuation ℚ).ne_zero_iff.mpr (E.baseChange ℚ).isUnit_Δ.ne_zero)
  have hmul := mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hΔ_pos.le)
  rw [mul_inv_cancel₀ hΔ_pos.ne', mul_assoc, mul_inv_cancel₀ hΔ_pos.ne', mul_one, inv_pow] at hmul
  have hu_pos : 0 < v.valuation ℚ (D.u : ℚ) :=
    zero_lt_iff.mpr ((v.valuation ℚ).ne_zero_iff.mpr D.u.ne_zero)
  exact (pow_le_one_iff (by decide : 12 ≠ 0)).mp ((one_le_inv₀ (pow_pos hu_pos 12)).mp hmul)

/-- **Existence of an integer-scaled variable change to a globally minimal integral model**: every
integral Weierstrass curve `E : WeierstrassCurve ℤ` with `(E.baseChange ℚ).IsElliptic` admits a
globally minimal integral model `E' : WeierstrassCurve ℤ` and a rational variable change `D` with
`D • (E.baseChange ℚ) = E'.baseChange ℚ` whose scaling `D.u = u₀ ≠ 0` and horizontal shift
`D.r = r₀` are integers. -/
theorem exists_reducedMinimalModel_variableChange (E : WeierstrassCurve ℤ)
    [(E.baseChange ℚ).IsElliptic] :
    ∃ (E' : WeierstrassCurve ℤ) (_ : (E'.baseChange ℚ).IsElliptic)
      (D : VariableChange ℚ) (u₀ r₀ : ℤ),
      IsGlobalMinimal ℤ (E'.baseChange ℚ) ∧
      D • (E.baseChange ℚ) = E'.baseChange ℚ ∧
      u₀ ≠ 0 ∧ (D.u : ℚ) = u₀ ∧ D.r = r₀ := by
  set W_min : WeierstrassCurve ℚ := reducedMinimalModel (E.baseChange ℚ)
  have hmin_glob : IsGlobalMinimal ℤ W_min :=
    (isReducedMinimal_reducedMinimalModel (E.baseChange ℚ)).isGlobalMinimal
  have hint_min : IsIntegral ℤ W_min := hmin_glob.isIntegral
  set E' : WeierstrassCurve ℤ := integralModel ℤ W_min
  have hE' : E'.baseChange ℚ = W_min := baseChange_integralModel_eq ℤ W_min
  have hEll' : (E'.baseChange ℚ).IsElliptic := by rw [hE']; infer_instance
  have hmin' : IsGlobalMinimal ℤ (E'.baseChange ℚ) := by
    rw [isGlobalMinimal_iff] at hmin_glob ⊢
    intro v; rw [hE']; exact hmin_glob v
  obtain ⟨D, hD⟩ := exists_smul_eq_reducedMinimalModel (E.baseChange ℚ)
  obtain ⟨u₀, hu₀⟩ := isInteger_u_of_smul_eq_reducedMinimalModel E D hD
  have hu₀_eq : (D.u : ℚ) = u₀ := by simpa using hu₀.symm
  have hu₀_ne : u₀ ≠ 0 := by
    rintro rfl; apply D.u.ne_zero; simp at hu₀_eq
  have hDE' : D • (E.baseChange ℚ) = E'.baseChange ℚ := hD.trans hE'.symm
  obtain ⟨⟨r₀, hr₀⟩, -, -⟩ := VariableChange.isInteger_r_s_t_of_smul_eq ℤ D hDE' u₀ hu₀
  exact ⟨E', hEll', D, u₀, r₀, hmin', hDE', hu₀_ne, hu₀_eq, by simpa using hr₀.symm⟩

/-- **Variable-change invariance of primitive prime divisors**: if two integral Weierstrass models
`E, E' : WeierstrassCurve ℤ` are linked by `D • (E.baseChange ℚ) = E'.baseChange ℚ` with integer
`(u₀, r₀)` (`u₀ ≠ 0`) and `E'` has primitive prime divisors along `(pointEquivOfVariableChange D
hDE').symm P` for `n ≥ N₀`, then `E` has primitive prime divisors along `P` for `n ≥ N₁`. -/
theorem eventually_primitive_prime_divisor_of_variableChange
    {E E' : WeierstrassCurve ℤ} (D : VariableChange ℚ)
    (hDE' : D • (E.baseChange ℚ) = E'.baseChange ℚ)
    {u₀ r₀ : ℤ} (hu₀_ne : u₀ ≠ 0) (hu₀_eq : (D.u : ℚ) = u₀) (hr₀_eq : D.r = r₀)
    (P : (E.baseChange ℚ).toAffine.Point)
    {N₀ : ℕ} (hN₀_pos : 1 ≤ N₀)
    (hN₀ : ∀ n : ℕ, N₀ ≤ n →
      ∃ p : ℕ, Nat.Prime p ∧
        p ∣ pointDenom E' (n • (pointEquivOfVariableChange D hDE').symm P) ∧
        ∀ k : ℕ, 1 ≤ k → k < n →
          ¬ p ∣ pointDenom E' (k • (pointEquivOfVariableChange D hDE').symm P)) :
    ∃ N₁ : ℕ, 1 ≤ N₁ ∧ ∀ n : ℕ, N₁ ≤ n →
      ∃ p : ℕ, Nat.Prime p ∧ p ∣ pointDenom E (n • P) ∧
        ∀ k : ℕ, 1 ≤ k → k < n → ¬ p ∣ pointDenom E (k • P) := by
  classical
  let φ := pointEquivOfVariableChange D hDE'
  let Q : (E'.baseChange ℚ).toAffine.Point := φ.symm P
  let pfn : ℕ → ℕ := fun n ↦ if hn : N₀ ≤ n then (hN₀ n hn).choose else 2
  have hpfn_spec : ∀ {n : ℕ}, N₀ ≤ n →
      Nat.Prime (pfn n) ∧ pfn n ∣ pointDenom E' (n • Q) ∧
        ∀ k : ℕ, 1 ≤ k → k < n → ¬ pfn n ∣ pointDenom E' (k • Q) := fun {n} hn ↦ by
    simp only [pfn, hn, ↓reduceDIte]
    exact (hN₀ n hn).choose_spec
  let f : {n : ℕ // N₀ ≤ n} → ℕ := fun n ↦ pfn n.1
  have hf_inj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    by_contra hne
    have hval : a.1 ≠ b.1 := fun h ↦ hne (Subtype.ext h)
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · have ha := (hpfn_spec a.2).2.1
      have hb := (hpfn_spec b.2).2.2 a.1 (le_trans hN₀_pos a.2) hlt
      rw [hab] at ha
      exact hb ha
    · have hb := (hpfn_spec b.2).2.1
      have ha := (hpfn_spec a.2).2.2 b.1 (le_trans hN₀_pos b.2) hgt
      rw [← hab] at hb
      exact ha hb
  let badSet : Set {n : ℕ // N₀ ≤ n} := {n | pfn n.1 ∣ u₀.natAbs}
  have hbad_sub : f '' badSet ⊆ (u₀.natAbs.primeFactors : Set ℕ) := by
    rintro q ⟨n, hn, rfl⟩
    rw [Finset.mem_coe, Nat.mem_primeFactors]
    exact ⟨(hpfn_spec n.2).1, hn, Int.natAbs_ne_zero.mpr hu₀_ne⟩
  have hbad_fin : badSet.Finite :=
    Set.Finite.of_finite_image ((u₀.natAbs.primeFactors.finite_toSet).subset hbad_sub)
      hf_inj.injOn
  let N₁ : ℕ := max N₀ ((hbad_fin.image Subtype.val).toFinset.sup id + 1)
  refine ⟨N₁, le_trans hN₀_pos (le_max_left _ _), fun n hn ↦ ?_⟩
  have hn_N₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
  obtain ⟨hp_prime, hp_dvd, hp_prim⟩ := hpfn_spec hn_N₀
  have hp_not_dvd_u : ¬ pfn n ∣ u₀.natAbs := by
    intro hdvd
    have hmem : (⟨n, hn_N₀⟩ : {m : ℕ // N₀ ≤ m}) ∈ badSet := hdvd
    have hmem_img : n ∈ (hbad_fin.image Subtype.val).toFinset :=
      (Set.Finite.mem_toFinset _).mpr ⟨⟨n, hn_N₀⟩, hmem, rfl⟩
    have hle_sup : id n ≤ (hbad_fin.image Subtype.val).toFinset.sup id :=
      Finset.le_sup (f := id) hmem_img
    dsimp only [id] at hle_sup
    have hlt_N₁ : (hbad_fin.image Subtype.val).toFinset.sup id + 1 ≤ N₁ := le_max_right _ _
    omega
  refine ⟨pfn n, hp_prime, ?_, fun k hk1 hkn hdvd_k ↦ ?_⟩
  · have hdvd_mul := pointDenom_dvd_mul_variableChange D hDE' hu₀_eq hr₀_eq (n • Q)
    have hφn : φ (n • Q) = n • P := by rw [map_nsmul]; simp [φ, Q]
    rw [hφn] at hdvd_mul
    exact (hp_prime.dvd_mul.mp (dvd_trans hp_dvd hdvd_mul)).resolve_left hp_not_dvd_u
  · have hdvd_var := pointDenom_variableChange_dvd D hDE' hu₀_eq hr₀_eq (k • Q)
    have hφk : φ (k • Q) = k • P := by rw [map_nsmul]; simp [φ, Q]
    rw [hφk] at hdvd_var
    exact hp_prim k hk1 hkn (hdvd_k.trans hdvd_var)

end SilvermanPrimitivePrimeDivisor

/-! ### 3. Small-Discriminant Global Minimality and Torsion Sharpness Counterexample -/

section GlobalMinimalityAndSharpness

/-- **Small-discriminant global minimality criterion**: any integral Weierstrass curve
`W : WeierstrassCurve ℤ` whose rational base change is elliptic and whose discriminant satisfies
`W.Δ.natAbs < 4096 = 2 ^ 12` is globally minimal over `ℤ`. -/
theorem isGlobalMinimal_baseChange_of_natAbs_Δ_lt (W : WeierstrassCurve ℤ)
    [(W.baseChange ℚ).IsElliptic] (hΔ : W.Δ.natAbs < 4096) :
    IsGlobalMinimal ℤ (W.baseChange ℚ) := by
  refine IsGlobalMinimal.of_forall_isMinimal fun v ↦
    isMinimal_baseChange_of_not_pow_twelve_dvd_span_Δ W fun hdvd ↦ ?_
  set g : ℤ := Submodule.IsPrincipal.generator v.asIdeal
  have hg : v.asIdeal = Ideal.span {g} := (Submodule.IsPrincipal.span_singleton_generator _).symm
  have hg_ne : g ≠ 0 := by
    intro hg0
    rw [hg0, Ideal.span_singleton_zero] at hg
    exact v.ne_bot hg
  have hg_not_unit : ¬ IsUnit g := fun hu ↦ by
    apply v.isPrime.ne_top
    rw [hg, Ideal.span_singleton_eq_top]
    exact hu
  have hg_abs : 2 ≤ g.natAbs := by
    have h0 : g.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hg_ne
    have h1 : g.natAbs ≠ 1 := mt Int.isUnit_iff_natAbs_eq.mpr hg_not_unit
    omega
  rw [hg, Ideal.span_singleton_pow, Ideal.span_singleton_dvd_span_singleton_iff_dvd] at hdvd
  have hdvd_nat : g.natAbs ^ 12 ∣ W.Δ.natAbs := by
    simpa only [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hdvd
  have hWΔ_ne : W.Δ ≠ 0 := by
    intro h0
    apply (W.baseChange ℚ).isUnit_Δ.ne_zero
    simp [WeierstrassCurve.baseChange, map_Δ, h0]
  have hle_abs : g.natAbs ^ 12 ≤ W.Δ.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hWΔ_ne) hdvd_nat
  have h4096 : 4096 ≤ g.natAbs ^ 12 := by
    simpa using Nat.pow_le_pow_left hg_abs 12
  omega

/-- The curve `nonIntegralTwoTorsionCurve` (`y² + x y + y = x³ + 2 x² - 3 x - 1`, `Δ = 3025`) is
globally minimal over `ℤ`. -/
theorem isGlobalMinimal_nonIntegralTwoTorsionCurve :
    IsGlobalMinimal ℤ (nonIntegralTwoTorsionCurve.baseChange ℚ) :=
  isGlobalMinimal_baseChange_of_natAbs_Δ_lt nonIntegralTwoTorsionCurve
    (by rw [Δ_nonIntegralTwoTorsionCurve]; decide)

/-- On `nonIntegralTwoTorsionCurve`, the non-integral `2`-torsion point `(-1/4, -3/8)` is
annihilated by `2`. -/
theorem two_nsmul_nonIntegralTwoTorsionPoint :
    (2 : ℕ) • nonIntegralTwoTorsionPoint = 0 :=
  addOrderOf_nonIntegralTwoTorsionPoint ▸ addOrderOf_nsmul_eq_zero nonIntegralTwoTorsionPoint

/-- On `nonIntegralTwoTorsionCurve`, the point denominator of `n • nonIntegralTwoTorsionPoint`
alternates as `2` for odd `n` and `1` for even `n`. -/
theorem pointDenom_nsmul_nonIntegralTwoTorsionPoint (n : ℕ) :
    pointDenom nonIntegralTwoTorsionCurve (n • nonIntegralTwoTorsionPoint) =
      if Odd n then 2 else 1 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hev : ¬ Odd (2 * k) := Nat.not_odd_iff_even.mpr ⟨k, two_mul k⟩
    simp only [hev, ↓reduceIte]
    rw [mul_nsmul, two_nsmul_nonIntegralTwoTorsionPoint, nsmul_zero, pointDenom_zero]
  · have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    simp only [hodd, ↓reduceIte]
    rw [add_nsmul, one_nsmul, mul_nsmul, two_nsmul_nonIntegralTwoTorsionPoint, nsmul_zero,
      zero_add, pointDenom_nonIntegralTwoTorsionPoint]

/-- **Sharpness counterexample (necessity of infinite order in Silverman's theorem)**: on the
globally minimal curve `nonIntegralTwoTorsionCurve`, the `2`-torsion point `(-1/4, -3/8)` satisfies
`1 < pointDenom E P`, yet `pointDenom E (n • P)` has no primitive prime divisor for any `n ≥ 2`. -/
theorem not_silverman_primitive_prime_divisor_of_torsion :
    ∃ (E : WeierstrassCurve ℤ) (_ : (E.baseChange ℚ).IsElliptic)
      (P : (E.baseChange ℚ).toAffine.Point),
      IsGlobalMinimal ℤ (E.baseChange ℚ) ∧ 1 < pointDenom E P ∧
        ¬ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
          ∃ p : ℕ, Nat.Prime p ∧ p ∣ pointDenom E (n • P) ∧
            ∀ k : ℕ, 1 ≤ k → k < n → ¬ p ∣ pointDenom E (k • P) := by
  refine ⟨nonIntegralTwoTorsionCurve, inferInstance, nonIntegralTwoTorsionPoint,
    isGlobalMinimal_nonIntegralTwoTorsionCurve,
    by rw [pointDenom_nonIntegralTwoTorsionPoint]; decide, ?_⟩
  rintro ⟨N₀, hN₀⟩
  set n : ℕ := 2 * N₀ + 3
  obtain ⟨p, hp_prime, hp_dvd, hp_prim⟩ := hN₀ n (by omega)
  have hodd : Odd n := ⟨N₀ + 1, by omega⟩
  rw [pointDenom_nsmul_nonIntegralTwoTorsionPoint n, ite_eq_left_iff.mpr (fun h ↦ absurd hodd h)]
    at hp_dvd
  have hp2 : p = 2 := (Nat.dvd_prime Nat.prime_two).mp hp_dvd |>.resolve_left hp_prime.ne_one
  subst hp2
  have hnot := hp_prim 1 (by omega) (by omega)
  rw [one_nsmul, pointDenom_nonIntegralTwoTorsionPoint] at hnot
  exact hnot dvd_rfl

end GlobalMinimalityAndSharpness

end PaperLib.WeierstrassCurve

end
