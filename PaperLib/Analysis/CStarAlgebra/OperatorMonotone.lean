module

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Operator Monotone Functions, Löwner–Heinz Inequality, and Hansen's Inequality

Spectral operator monotonicity in unital $C^*$-algebras and on complex Hilbert spaces, establishing
the monotonicity of the square root (`CStarAlgebra.sqrt_le_sqrt`), the Löwner–Heinz inequality
$0 \le a \le b \implies a^p \le b^p$ for $0 \le p \le 1$
(`CStarAlgebra.rpow_le_rpow_of_exponent_mem_Icc`), and Hansen's contraction inequality
$T^* f(A) T \le f(T^* A T)$ (`ContinuousLinearMap.hansen_inequality`).

## Main declarations

- `CStarAlgebra.sqrt_le_sqrt`: operator monotonicity of `CFC.sqrt` in unital $C^*$-algebras.
- `CStarAlgebra.rpow_le_rpow_of_exponent_mem_Icc`: Löwner–Heinz inequality for exponents in
  `[0, 1]`.
- `CStarAlgebra.IsOperatorMonotoneOn`: operator monotonicity predicate on an interval `J : Set ℝ`.
- `CStarAlgebra.IsOperatorMonotoneOn.rpow_Icc`: `fun t : ℝ ↦ t ^ p` is operator monotone on
  `Set.Ici 0` for `0 ≤ p ≤ 1`.
- `ContinuousLinearMap.hansen_inequality`: Hansen's inequality `T.adjoint * cfc f A * T ≤
  cfc f (T.adjoint * A * T)` for `0 ≤ A`, `‖T‖ ≤ 1`, and continuous operator monotone `f` on
  `[0, ∞)` with `0 ≤ f 0`.
- `ContinuousLinearMap.rpow_le_rpow_of_le`, `ContinuousLinearMap.adjoint_mul_rpow_mul_le`:
  Löwner–Heinz and Hansen power inequalities for bounded Hilbert-space operators.

Classical operator inequalities (Löwner 1934; Heinz 1951; Hansen, *Math. Ann.* 246 (1980),
249–250; Simon, *Loewner's Theorem on Monotone Matrix Functions*, 2019), formalized:
- `thm:lowner-heinz`: `CStarAlgebra.sqrt_le_sqrt`,
  `CStarAlgebra.rpow_le_rpow_of_exponent_mem_Icc`, `ContinuousLinearMap.rpow_le_rpow_of_le`.
- `def:operator-monotone`: `CStarAlgebra.IsOperatorMonotoneOn`,
  `CStarAlgebra.IsOperatorMonotoneOn.rpow_Icc`.
- `thm:hansen-inequality`: `ContinuousLinearMap.hansen_inequality`,
  `ContinuousLinearMap.adjoint_mul_rpow_mul_le`.
-/

public section

noncomputable section

open Filter Topology
open scoped CStarAlgebra ENNReal InnerProductSpace NNReal

namespace CStarAlgebra

section LowenerHeinz

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma isStrictlyPositive_algebraMap_of_pos {c : ℝ} (hc : 0 < c) :
    IsStrictlyPositive (algebraMap ℝ A c) := by
  nontriviality A
  rw [IsStrictlyPositive.iff_of_unital]
  refine ⟨algebraMap_nonneg _ hc.le, ?_⟩
  refine ⟨⟨algebraMap ℝ A c, algebraMap ℝ A c⁻¹, ?_, ?_⟩, rfl⟩
  · rw [← map_mul, mul_inv_cancel₀ hc.ne', map_one]
  · rw [← map_mul, inv_mul_cancel₀ hc.ne', map_one]

omit [PartialOrder A] [StarOrderedRing A] in
private lemma norm_algebraMap_le_of_nonneg {c : ℝ} (hc : 0 ≤ c) :
    ‖algebraMap ℝ A c‖ ≤ c := by
  by_cases hA : Nontrivial A
  · rw [Algebra.algebraMap_eq_smul_one, norm_smul, Real.norm_of_nonneg hc, norm_one, mul_one]
  · rw [not_nontrivial_iff_subsingleton] at hA
    simp [Subsingleton.elim (algebraMap ℝ A c) 0, hc]

private lemma norm_le_one_of_nonneg_of_spectrum_le_one {x : A} (hx0 : 0 ≤ x)
    (hr : ∀ r ∈ spectrum ℝ x, |r| ≤ 1) : ‖x‖ ≤ 1 := by
  have hsa : IsSelfAdjoint x := .of_nonneg hx0
  have hx_le : x ≤ 1 :=
    (CFC.le_one_iff (R := ℝ) x hsa).mpr fun r hmem ↦ (le_abs_self r).trans (hr r hmem)
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg x hx0).mpr hx_le

private lemma sqrt_le_sqrt_of_isStrictlyPositive {a b : A} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : IsStrictlyPositive b) : CFC.sqrt a ≤ CFC.sqrt b := by
  nontriviality A
  have hnorm : ‖CFC.sqrt a * b ^ (-(1 / 2 : ℝ))‖ ≤ 1 :=
    (le_iff_norm_sqrt_mul_rpow a b ha hb).mp hab
  set bq : A := b ^ (-(1 / 4 : ℝ))
  have hbq_mul : bq * bq = b ^ (-(1 / 2 : ℝ)) := by
    rw [← CFC.rpow_add hb.isUnit]; congr 1; norm_num
  set x : A := bq * CFC.sqrt a * bq
  have hx0 : 0 ≤ x := conjugate_nonneg_of_nonneg (CFC.sqrt_nonneg a) CFC.rpow_nonneg
  have hxsa : IsSelfAdjoint x := .of_nonneg hx0
  set u : A := bq * CFC.sqrt a * b ^ (-(1 / 2 : ℝ))
  set v : A := CFC.sqrt a * bq
  have hxu : x ^ 2 = u * v := by
    rw [sq]
    calc (bq * CFC.sqrt a * bq) * (bq * CFC.sqrt a * bq)
        = bq * CFC.sqrt a * (bq * bq) * CFC.sqrt a * bq := by simp only [mul_assoc]
      _ = u * v := by rw [hbq_mul]; simp only [u, v, mul_assoc]
  have hvu : v * u = (CFC.sqrt a * b ^ (-(1 / 2 : ℝ))) ^ 2 := by
    rw [sq]
    calc (CFC.sqrt a * bq) * (bq * CFC.sqrt a * b ^ (-(1 / 2 : ℝ)))
        = CFC.sqrt a * (bq * bq) * CFC.sqrt a * b ^ (-(1 / 2 : ℝ)) := by simp only [mul_assoc]
      _ = (CFC.sqrt a * b ^ (-(1 / 2 : ℝ))) * (CFC.sqrt a * b ^ (-(1 / 2 : ℝ))) := by
        rw [hbq_mul]; simp only [mul_assoc]
  have hxsq_nonneg : 0 ≤ x ^ 2 := by
    simpa [sq, hxsa.star_eq] using star_mul_self_nonneg x
  have hxsq_norm : ‖x ^ 2‖ ≤ 1 := by
    refine norm_le_one_of_nonneg_of_spectrum_le_one hxsq_nonneg fun r hr ↦ ?_
    by_cases hr0 : r = 0
    · simp [hr0]
    · have hmem : r ∈ spectrum ℝ (u * v) \ {0} := ⟨hxu ▸ hr, hr0⟩
      rw [spectrum.nonzero_mul_comm] at hmem
      calc |r| = ‖r‖ := (Real.norm_eq_abs r).symm
        _ ≤ ‖v * u‖ := spectrum.norm_le_norm_of_mem hmem.1
        _ = ‖(CFC.sqrt a * b ^ (-(1 / 2 : ℝ))) ^ 2‖ := by rw [hvu]
        _ ≤ ‖CFC.sqrt a * b ^ (-(1 / 2 : ℝ))‖ ^ 2 := norm_pow_le _ 2
        _ ≤ 1 := pow_le_one₀ (norm_nonneg _) hnorm
  have hx_norm : ‖x‖ ≤ 1 := by
    have hsq : ‖x‖ ^ 2 ≤ 1 := by
      rw [sq, ← CStarRing.norm_star_mul_self, hxsa.star_eq, ← sq]
      exact hxsq_norm
    nlinarith [norm_nonneg x]
  have hx_le : x ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg x hx0).mp hx_norm
  have hconj := IsSelfAdjoint.of_nonneg (CFC.rpow_nonneg (a := b) (y := (1 / 4 : ℝ)))
    |>.conjugate_le_conjugate hx_le
  have hcancel : b ^ (1 / 4 : ℝ) * bq = 1 := by
    rw [← CFC.rpow_add hb.isUnit, add_neg_cancel, CFC.rpow_zero b hb.nonneg]
  have hcancel' : bq * b ^ (1 / 4 : ℝ) = 1 := by
    rw [← CFC.rpow_add hb.isUnit, neg_add_cancel, CFC.rpow_zero b hb.nonneg]
  calc CFC.sqrt a = (b ^ (1 / 4 : ℝ) * bq) * CFC.sqrt a * (bq * b ^ (1 / 4 : ℝ)) := by
        rw [hcancel, hcancel', one_mul, mul_one]
    _ = b ^ (1 / 4 : ℝ) * x * b ^ (1 / 4 : ℝ) := by simp only [x, mul_assoc]
    _ ≤ b ^ (1 / 4 : ℝ) * 1 * b ^ (1 / 4 : ℝ) := hconj
    _ = b ^ (1 / 2 : ℝ) := by
      rw [mul_one, ← CFC.rpow_add hb.isUnit]; congr 1; norm_num
    _ = CFC.sqrt b := CFC.sqrt_eq_rpow.symm

/-- Operator monotonicity of the square root in a unital $C^*$-algebra: if $0 \le a \le b$, then
$\sqrt{a} \le \sqrt{b}$. -/
theorem sqrt_le_sqrt {a b : A} (hab : a ≤ b) (ha : 0 ≤ a := by cfc_tac) :
    CFC.sqrt a ≤ CFC.sqrt b := by
  nontriviality A
  have hb : 0 ≤ b := ha.trans hab
  let seq : ℕ → A := fun n ↦ b + algebraMap ℝ A ((n + 1 : ℝ)⁻¹)
  have hseq_tendsto : Tendsto seq atTop (𝓝 b) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have halg : Continuous (algebraMap ℝ A) := by
      have h : (algebraMap ℝ A : ℝ → A) = fun r : ℝ ↦ r • (1 : A) := by
        ext r; exact Algebra.algebraMap_eq_smul_one r
      rw [h]; fun_prop
    simpa [seq] using tendsto_const_nhds.add ((halg.tendsto 0).comp hinv)
  have hseq_pos (n : ℕ) : IsStrictlyPositive (seq n) := by
    have hpos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
    exact (isStrictlyPositive_algebraMap_of_pos (A := A) hpos).nonneg_add hb
  have hseq_le (n : ℕ) : a ≤ seq n :=
    hab.trans ((le_add_iff_nonneg_right b).mpr (algebraMap_nonneg _ (by positivity)))
  have hstep (n : ℕ) : CFC.sqrt a ≤ CFC.sqrt (seq n) :=
    sqrt_le_sqrt_of_isStrictlyPositive ha (hseq_le n) (hseq_pos n)
  have hspec_bdd : ∀ n : ℕ, spectrum ℝ (seq n) ⊆ Set.Icc 0 (‖b‖ + 1) := by
    intro n r hr
    refine ⟨spectrum_nonneg_of_nonneg (hseq_pos n).nonneg hr, ?_⟩
    have hr_le : r ≤ ‖seq n‖ := by
      calc r ≤ |r| := le_abs_self r
        _ = ‖r‖ := (Real.norm_eq_abs r).symm
        _ ≤ ‖seq n‖ := spectrum.norm_le_norm_of_mem hr
    have h1 : (n + 1 : ℝ)⁻¹ ≤ 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact inv_le_one_of_one_le₀ this
    have hnorm_seq : ‖seq n‖ ≤ ‖b‖ + 1 := by
      calc ‖seq n‖ ≤ ‖b‖ + ‖algebraMap ℝ A ((n + 1 : ℝ)⁻¹)‖ := norm_add_le _ _
        _ ≤ ‖b‖ + (n + 1 : ℝ)⁻¹ := by
          gcongr; exact norm_algebraMap_le_of_nonneg (by positivity)
        _ ≤ ‖b‖ + 1 := by linarith
    exact hr_le.trans hnorm_seq
  have hb_spec : spectrum ℝ b ⊆ Set.Icc 0 (‖b‖ + 1) := by
    intro r hr
    refine ⟨spectrum_nonneg_of_nonneg hb hr, ?_⟩
    have hr_le : r ≤ ‖b‖ := by
      calc r ≤ |r| := le_abs_self r
        _ = ‖r‖ := (Real.norm_eq_abs r).symm
        _ ≤ ‖b‖ := spectrum.norm_le_norm_of_mem hr
    exact hr_le.trans (by linarith)
  have htend_sqrt : Tendsto (fun n ↦ CFC.sqrt (seq n)) atTop (𝓝 (CFC.sqrt b)) := by
    simp_rw [CFC.sqrt_eq_rpow, CFC.rpow_eq_cfc_real (hseq_pos _).nonneg, CFC.rpow_eq_cfc_real hb]
    have hcont := continuousOn_cfc A (isCompact_Icc (a := 0) (b := ‖b‖ + 1))
      (fun r : ℝ ↦ r ^ (1 / 2 : ℝ)) (Real.continuous_rpow_const (by norm_num)).continuousOn
    have hlim := (hcont.continuousWithinAt ⟨hb.isSelfAdjoint, hb_spec⟩).tendsto
    refine hlim.comp (tendsto_nhdsWithin_iff.mpr ⟨hseq_tendsto, ?_⟩)
    exact Eventually.of_forall fun n ↦ ⟨(hseq_pos n).isSelfAdjoint, hspec_bdd n⟩
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htend_sqrt (Eventually.of_forall hstep)

private lemma rpow_midpoint_of_isStrictlyPositive {a b : A} (ha : IsStrictlyPositive a)
    (hb : IsStrictlyPositive b) {p q : ℝ} (hap : a ^ p ≤ b ^ p) (haq : a ^ q ≤ b ^ q) :
    a ^ ((p + q) / 2) ≤ b ^ ((p + q) / 2) := by
  nontriviality A
  have hap_pos : IsStrictlyPositive (a ^ p) := by
    rw [IsStrictlyPositive.iff_of_unital]
    refine ⟨CFC.rpow_nonneg, ⟨⟨a ^ p, a ^ (-p), ?_, ?_⟩, rfl⟩⟩
    · rw [← CFC.rpow_add ha.isUnit, add_neg_cancel, CFC.rpow_zero a ha.nonneg]
    · rw [← CFC.rpow_add ha.isUnit, neg_add_cancel, CFC.rpow_zero a ha.nonneg]
  have hbp_inv : b ^ (-p) ≤ a ^ (-p) := by
    have h := CStarAlgebra.rpow_neg_one_le_rpow_neg_one hap hap_pos
    rw [CFC.rpow_rpow a p (-1) ha, CFC.rpow_rpow b p (-1) hb] at h
    simpa only [mul_neg_one] using h
  set mid : ℝ := (p + q) / 2
  set c : A := b ^ (-(p / 2)) * a ^ mid * b ^ (-(q / 2))
  have hc_star : star c = b ^ (-(q / 2)) * a ^ mid * b ^ (-(p / 2)) := by
    simp only [c, star_mul, (IsSelfAdjoint.of_nonneg (CFC.rpow_nonneg (a := a))).star_eq,
      (IsSelfAdjoint.of_nonneg (CFC.rpow_nonneg (a := b))).star_eq, mul_assoc]
  have hmid_sub_p : a ^ mid * a ^ (-p) * a ^ mid = a ^ q := by
    rw [← CFC.rpow_add ha.isUnit, ← CFC.rpow_add ha.isUnit]
    congr 1; simp only [mid]; ring
  have hmid_conj : a ^ mid * b ^ (-p) * a ^ mid ≤ b ^ q := by
    calc a ^ mid * b ^ (-p) * a ^ mid ≤ a ^ mid * a ^ (-p) * a ^ mid :=
          IsSelfAdjoint.of_nonneg (CFC.rpow_nonneg (a := a) (y := mid))
            |>.conjugate_le_conjugate hbp_inv
      _ = a ^ q := hmid_sub_p
      _ ≤ b ^ q := haq
  have hc_sq : star c * c ≤ 1 := by
    have hbp_split : b ^ (-(p / 2)) * b ^ (-(p / 2)) = b ^ (-p) := by
      rw [← CFC.rpow_add hb.isUnit]; congr 1; ring
    calc star c * c
        = b ^ (-(q / 2)) * (a ^ mid * (b ^ (-(p / 2)) * b ^ (-(p / 2))) * a ^ mid) *
            b ^ (-(q / 2)) := by
          rw [hc_star]; simp only [c, mul_assoc]
      _ = b ^ (-(q / 2)) * (a ^ mid * b ^ (-p) * a ^ mid) * b ^ (-(q / 2)) := by
          rw [hbp_split]
      _ ≤ b ^ (-(q / 2)) * b ^ q * b ^ (-(q / 2)) :=
          IsSelfAdjoint.of_nonneg (CFC.rpow_nonneg (a := b) (y := -(q / 2)))
            |>.conjugate_le_conjugate hmid_conj
      _ = 1 := by
          rw [← CFC.rpow_add hb.isUnit, ← CFC.rpow_add hb.isUnit]
          have hexp : -(q / 2) + q + -(q / 2) = 0 := by ring
          rw [hexp, CFC.rpow_zero b hb.nonneg]
  have hc_norm : ‖c‖ ≤ 1 := by
    have h1 : ‖star c * c‖ ≤ 1 :=
      (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg c)).mpr hc_sq
    rw [CStarRing.norm_star_mul_self] at h1
    nlinarith [norm_nonneg c]
  set m : A := b ^ (-(mid / 2)) * a ^ mid * b ^ (-(mid / 2))
  have hm0 : 0 ≤ m := conjugate_nonneg_of_nonneg CFC.rpow_nonneg CFC.rpow_nonneg
  let u : Aˣ :=
    { val := b ^ ((q - p) / 4)
      inv := b ^ (-((q - p) / 4))
      val_inv := by rw [← CFC.rpow_add hb.isUnit, add_neg_cancel, CFC.rpow_zero b hb.nonneg]
      inv_val := by rw [← CFC.rpow_add hb.isUnit, neg_add_cancel, CFC.rpow_zero b hb.nonneg] }
  have hum : (u : A) * m * (↑u⁻¹ : A) = c := by
    have hu1 : (u : A) * b ^ (-(mid / 2)) = b ^ (-(p / 2)) := by
      change b ^ ((q - p) / 4) * b ^ (-(mid / 2)) = b ^ (-(p / 2))
      rw [← CFC.rpow_add hb.isUnit]
      congr 1; simp only [mid]; ring
    have hu2 : b ^ (-(mid / 2)) * (↑u⁻¹ : A) = b ^ (-(q / 2)) := by
      change b ^ (-(mid / 2)) * b ^ (-((q - p) / 4)) = b ^ (-(q / 2))
      rw [← CFC.rpow_add hb.isUnit]
      congr 1; simp only [mid]; ring
    calc (u : A) * m * (↑u⁻¹ : A)
        = ((u : A) * b ^ (-(mid / 2))) * a ^ mid * (b ^ (-(mid / 2)) * (↑u⁻¹ : A)) := by
          simp only [m, mul_assoc]
      _ = c := by rw [hu1, hu2]
  have hm_norm : ‖m‖ ≤ 1 := by
    refine norm_le_one_of_nonneg_of_spectrum_le_one hm0 fun r hr ↦ ?_
    have hr_c : r ∈ spectrum ℝ c := by
      rw [← hum, spectrum.units_conjugate]
      exact hr
    rw [← Real.norm_eq_abs]
    exact (spectrum.norm_le_norm_of_mem hr_c).trans hc_norm
  have hm_le : m ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg m hm0).mp hm_norm
  have hconj := IsSelfAdjoint.of_nonneg (CFC.rpow_nonneg (a := b) (y := mid / 2))
    |>.conjugate_le_conjugate hm_le
  have hcancel1 : b ^ (mid / 2) * b ^ (-(mid / 2)) = 1 := by
    rw [← CFC.rpow_add hb.isUnit, add_neg_cancel, CFC.rpow_zero b hb.nonneg]
  have hcancel2 : b ^ (-(mid / 2)) * b ^ (mid / 2) = 1 := by
    rw [← CFC.rpow_add hb.isUnit, neg_add_cancel, CFC.rpow_zero b hb.nonneg]
  calc a ^ mid = (b ^ (mid / 2) * b ^ (-(mid / 2))) * a ^ mid *
        (b ^ (-(mid / 2)) * b ^ (mid / 2)) := by rw [hcancel1, hcancel2, one_mul, mul_one]
    _ = b ^ (mid / 2) * m * b ^ (mid / 2) := by simp only [m, mul_assoc]
    _ ≤ b ^ (mid / 2) * 1 * b ^ (mid / 2) := hconj
    _ = b ^ mid := by
      rw [mul_one, ← CFC.rpow_add hb.isUnit]
      congr 1; ring

private lemma rpow_dyadic_of_isStrictlyPositive {a b : A} (ha : IsStrictlyPositive a)
    (hb : IsStrictlyPositive b) (hab : a ≤ b) :
    ∀ (n k : ℕ), k ≤ 2 ^ n → a ^ ((k : ℝ) / (2 : ℝ) ^ n) ≤ b ^ ((k : ℝ) / (2 : ℝ) ^ n)
  | 0, 0, _ => by simp [CFC.rpow_zero a ha.nonneg, CFC.rpow_zero b hb.nonneg]
  | 0, 1, _ => by simpa [CFC.rpow_one a ha.nonneg, CFC.rpow_one b hb.nonneg] using hab
  | 0, k + 2, hk => by omega
  | n + 1, k, hk => by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm : m ≤ 2 ^ n := by omega
      have hcast : ((m + m : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) = (m : ℝ) / (2 : ℝ) ^ n := by
        push_cast; rw [pow_succ]; ring
      rw [hcast]
      exact rpow_dyadic_of_isStrictlyPositive ha hb hab n m hm
    · have hm1 : m ≤ 2 ^ n := by omega
      have hm2 : m + 1 ≤ 2 ^ n := by omega
      have ih1 := rpow_dyadic_of_isStrictlyPositive ha hb hab n m hm1
      have ih2 := rpow_dyadic_of_isStrictlyPositive ha hb hab n (m + 1) hm2
      have hmid : (((2 * m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)) =
          ((m : ℝ) / (2 : ℝ) ^ n + ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) / 2 := by
        push_cast; rw [pow_succ]; ring
      rw [hmid]
      exact rpow_midpoint_of_isStrictlyPositive ha hb ih1 ih2

private lemma rpow_le_rpow_of_isStrictlyPositive {a b : A} (ha : IsStrictlyPositive a)
    (hb : IsStrictlyPositive b) (hab : a ≤ b) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    a ^ p ≤ b ^ p := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simp [CFC.rpow_zero a ha.nonneg, CFC.rpow_zero b hb.nonneg]
  rcases eq_or_lt_of_le hp1 with rfl | hp_lt1
  · simpa [CFC.rpow_one a ha.nonneg, CFC.rpow_one b hb.nonneg] using hab
  let d : ℕ → ℝ := fun n ↦ (⌈p * (2 : ℝ) ^ n⌉₊ : ℝ) / (2 : ℝ) ^ n
  have hd_mem (n : ℕ) : ⌈p * (2 : ℝ) ^ n⌉₊ ≤ 2 ^ n := by
    rw [Nat.ceil_le]
    push_cast
    exact mul_le_of_le_one_left (by positivity) hp1
  have hd_tendsto : Tendsto d atTop (𝓝 p) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
    have hlo : p ≤ d n := by
      rw [le_div_iff₀ (by positivity)]
      exact Nat.le_ceil _
    have hhi : d n - p ≤ ((2 : ℝ) ^ n)⁻¹ := by
      have hceil : (⌈p * (2 : ℝ) ^ n⌉₊ : ℝ) < p * (2 : ℝ) ^ n + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
      calc (⌈p * (2 : ℝ) ^ n⌉₊ : ℝ) ≤ p * (2 : ℝ) ^ n + 1 := hceil.le
        _ = (((2 : ℝ) ^ n)⁻¹ + p) * (2 : ℝ) ^ n := by
          rw [add_mul, inv_mul_cancel₀ (by positivity), add_comm]
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hlo)]
    exact hhi
  have hd_pos (n : ℕ) : 0 < d n := hp_pos.trans_le (by
    rw [le_div_iff₀ (by positivity)]; exact Nat.le_ceil _)
  have hstep (n : ℕ) : a ^ (d n) ≤ b ^ (d n) :=
    rpow_dyadic_of_isStrictlyPositive ha hb hab n _ (hd_mem n)
  have hcont_rpow (x : A) (hx : 0 ≤ x) : Tendsto (fun n ↦ x ^ (d n)) atTop (𝓝 (x ^ p)) := by
    have heq : ∀ n, x ^ (d n) = cfc (fun r : ℝ ↦ r ^ (d n)) x :=
      fun n ↦ CFC.rpow_eq_cfc_real hx
    simp_rw [heq, CFC.rpow_eq_cfc_real hx]
    refine tendsto_cfc_fun ?_ (Eventually.of_forall fun n ↦
      (Real.continuous_rpow_const (hd_pos n).le).continuousOn)
    have hspec : IsCompact (spectrum ℝ x) := isCompact_iff_compactSpace.mpr inferInstance
    obtain ⟨M, hM⟩ := hspec.bddAbove
    set B : ℝ := max M 1
    have hsub : spectrum ℝ x ⊆ Set.Icc 0 B := fun r hr ↦
      ⟨spectrum_nonneg_of_nonneg hx hr, (hM hr).trans (le_max_left _ _)⟩
    have hunif : TendstoUniformlyOn (fun n (r : ℝ) ↦ r ^ (d n)) (fun r : ℝ ↦ r ^ p)
        atTop (Set.Icc 0 B) := by
      have hjoint : ContinuousOn (fun q : ℝ × ℝ ↦ q.1 ^ q.2)
          (Set.Icc (0 : ℝ) B ×ˢ Set.Icc (p / 2) 1) :=
        ContinuousOn.rpow continuousOn_fst continuousOn_snd
          (fun q hq ↦ Or.inr (by linarith [hq.2.1]))
      have hcpct : IsCompact (Set.Icc (0 : ℝ) B ×ˢ Set.Icc (p / 2) 1) :=
        isCompact_Icc.prod isCompact_Icc
      have hev : ∀ᶠ n in atTop, d n ∈ Set.Icc (p / 2) 1 := by
        have h1 : ∀ᶠ n in atTop, p / 2 < d n :=
          hd_tendsto.eventually (lt_mem_nhds (by linarith))
        filter_upwards [h1] with n hn
        refine ⟨hn.le, ?_⟩
        rw [div_le_one (by positivity)]
        exact_mod_cast hd_mem n
      have hp_mem : p ∈ Set.Icc (p / 2) 1 := ⟨by linarith, hp1⟩
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        Metric.uniformContinuousOn_iff.mp (hcpct.uniformContinuousOn_of_continuous hjoint) ε hε
      filter_upwards [hev, Metric.tendsto_nhds.mp hd_tendsto δ hδ_pos] with n hn hd_dist r hr
      rw [dist_comm]
      refine hδ (r, d n) ⟨hr, hn⟩ (r, p) ⟨hr, hp_mem⟩ ?_
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa using hδ_pos, hd_dist⟩
    exact hunif.mono hsub
  exact le_of_tendsto_of_tendsto (hcont_rpow a ha.nonneg) (hcont_rpow b hb.nonneg)
    (Eventually.of_forall hstep)

/-- **Löwner–Heinz Inequality.** In a unital $C^*$-algebra, if $0 \le a \le b$ and $0 \le p \le 1$,
then $a^p \le b^p$. -/
theorem rpow_le_rpow_of_exponent_mem_Icc {a b : A} (hab : a ≤ b) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha : 0 ≤ a := by cfc_tac) : a ^ p ≤ b ^ p := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simp [CFC.rpow_zero a ha, CFC.rpow_zero b (ha.trans hab)]
  nontriviality A
  have hb : 0 ≤ b := ha.trans hab
  let aseq : ℕ → A := fun n ↦ a + algebraMap ℝ A ((n + 1 : ℝ)⁻¹)
  let bseq : ℕ → A := fun n ↦ b + algebraMap ℝ A (2 * (n + 1 : ℝ)⁻¹)
  have ha_pos (n : ℕ) : IsStrictlyPositive (aseq n) := by
    have hpos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
    exact (isStrictlyPositive_algebraMap_of_pos (A := A) hpos).nonneg_add ha
  have hb_pos (n : ℕ) : IsStrictlyPositive (bseq n) := by
    have hpos : (0 : ℝ) < 2 * (n + 1 : ℝ)⁻¹ := by positivity
    exact (isStrictlyPositive_algebraMap_of_pos (A := A) hpos).nonneg_add hb
  have hab_seq (n : ℕ) : aseq n ≤ bseq n := by
    refine add_le_add hab ?_
    have hpos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
    rw [← sub_nonneg, ← map_sub]
    exact algebraMap_nonneg _ (by linarith)
  have hstep (n : ℕ) : (aseq n) ^ p ≤ (bseq n) ^ p :=
    rpow_le_rpow_of_isStrictlyPositive (ha_pos n) (hb_pos n) (hab_seq n) hp0 hp1
  have halg_cont : Continuous (algebraMap ℝ A) := by
    have h : (algebraMap ℝ A : ℝ → A) = fun r : ℝ ↦ r • (1 : A) := by
      ext r; exact Algebra.algebraMap_eq_smul_one r
    rw [h]; fun_prop
  have htend (x : A) (hx : 0 ≤ x) (c : ℝ) (hc : 0 ≤ c) :
      Tendsto (fun n : ℕ ↦ (x + algebraMap ℝ A (c * (n + 1 : ℝ)⁻¹)) ^ p) atTop (𝓝 (x ^ p)) := by
    have hinv : Tendsto (fun n : ℕ ↦ c * (n + 1 : ℝ)⁻¹) atTop (𝓝 0) := by
      have h0 := tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      simpa using tendsto_const_nhds.mul h0
    have ht : Tendsto (fun n : ℕ ↦ x + algebraMap ℝ A (c * (n + 1 : ℝ)⁻¹)) atTop (𝓝 x) := by
      simpa using tendsto_const_nhds.add ((halg_cont.tendsto 0).comp hinv)
    have hnn (n : ℕ) : 0 ≤ x + algebraMap ℝ A (c * (n + 1 : ℝ)⁻¹) :=
      add_nonneg hx (algebraMap_nonneg _ (mul_nonneg hc (by positivity)))
    have heq1 : ∀ n : ℕ, (x + algebraMap ℝ A (c * (n + 1 : ℝ)⁻¹)) ^ p =
        cfc (fun r : ℝ ↦ r ^ p) (x + algebraMap ℝ A (c * (n + 1 : ℝ)⁻¹)) :=
      fun n ↦ CFC.rpow_eq_cfc_real (hnn n)
    simp_rw [heq1, CFC.rpow_eq_cfc_real hx]
    have hspec : ∀ n : ℕ,
        spectrum ℝ (x + algebraMap ℝ A (c * (n + 1 : ℝ)⁻¹)) ⊆ Set.Icc 0 (‖x‖ + c + 1) := by
      intro n r hr
      refine ⟨spectrum_nonneg_of_nonneg (hnn n) hr, ?_⟩
      have hr_le : r ≤ ‖x + algebraMap ℝ A (c * (n + 1 : ℝ)⁻¹)‖ := by
        calc r ≤ |r| := le_abs_self r
          _ = ‖r‖ := (Real.norm_eq_abs r).symm
          _ ≤ ‖x + algebraMap ℝ A (c * (n + 1 : ℝ)⁻¹)‖ := spectrum.norm_le_norm_of_mem hr
      have h1 : (n + 1 : ℝ)⁻¹ ≤ 1 := by
        have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        exact inv_le_one_of_one_le₀ this
      have hnorm : ‖x + algebraMap ℝ A (c * (n + 1 : ℝ)⁻¹)‖ ≤ ‖x‖ + c + 1 := by
        calc ‖x + algebraMap ℝ A (c * (n + 1 : ℝ)⁻¹)‖
            ≤ ‖x‖ + ‖algebraMap ℝ A (c * (n + 1 : ℝ)⁻¹)‖ := norm_add_le _ _
          _ ≤ ‖x‖ + c * (n + 1 : ℝ)⁻¹ := by
            gcongr; exact norm_algebraMap_le_of_nonneg (mul_nonneg hc (by positivity))
          _ ≤ ‖x‖ + c + 1 := by nlinarith
      exact hr_le.trans hnorm
    have hx_spec : spectrum ℝ x ⊆ Set.Icc 0 (‖x‖ + c + 1) := by
      intro r hr
      refine ⟨spectrum_nonneg_of_nonneg hx hr, ?_⟩
      have hr_le : r ≤ ‖x‖ := by
        calc r ≤ |r| := le_abs_self r
          _ = ‖r‖ := (Real.norm_eq_abs r).symm
          _ ≤ ‖x‖ := spectrum.norm_le_norm_of_mem hr
      linarith
    have hcont := continuousOn_cfc A (isCompact_Icc (a := 0) (b := ‖x‖ + c + 1))
      (fun r : ℝ ↦ r ^ p) (Real.continuous_rpow_const hp0).continuousOn
    have hlim := (hcont.continuousWithinAt ⟨hx.isSelfAdjoint, hx_spec⟩).tendsto
    refine hlim.comp (tendsto_nhdsWithin_iff.mpr ⟨ht, ?_⟩)
    exact Eventually.of_forall fun n ↦ ⟨(hnn n).isSelfAdjoint, hspec n⟩
  have ha_tend : Tendsto (fun n ↦ (aseq n) ^ p) atTop (𝓝 (a ^ p)) := by
    simpa [aseq] using htend a ha 1 zero_le_one
  have hb_tend : Tendsto (fun n ↦ (bseq n) ^ p) atTop (𝓝 (b ^ p)) := by
    simpa [bseq] using htend b hb 2 zero_le_two
  exact le_of_tendsto_of_tendsto ha_tend hb_tend (Eventually.of_forall hstep)

end LowenerHeinz

section OperatorMonotoneDef

universe u

/-- A real function `f : ℝ → ℝ` is *operator monotone* on `J : Set ℝ` (in universe `u`) if
`cfc f R ≤ cfc f S` whenever `R ≤ S` are self-adjoint bounded operators on a complex Hilbert
space `H : Type u` whose spectra lie in `J`. -/
@[expose] def IsOperatorMonotoneOn (f : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R S : H →L[ℂ] H), IsSelfAdjoint R → IsSelfAdjoint S → R ≤ S →
      spectrum ℝ R ⊆ J → spectrum ℝ S ⊆ J → cfc f R ≤ cfc f S

/-- Definitional unfolding of `CStarAlgebra.IsOperatorMonotoneOn`. -/
theorem isOperatorMonotoneOn_def (f : ℝ → ℝ) (J : Set ℝ) :
    IsOperatorMonotoneOn.{u} f J =
      ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (R S : H →L[ℂ] H), IsSelfAdjoint R → IsSelfAdjoint S → R ≤ S →
          spectrum ℝ R ⊆ J → spectrum ℝ S ⊆ J → cfc f R ≤ cfc f S := rfl

/-- Characterization of `CStarAlgebra.IsOperatorMonotoneOn`. -/
theorem isOperatorMonotoneOn_iff (f : ℝ → ℝ) (J : Set ℝ) :
    IsOperatorMonotoneOn.{u} f J ↔
      ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (R S : H →L[ℂ] H), IsSelfAdjoint R → IsSelfAdjoint S → R ≤ S →
          spectrum ℝ R ⊆ J → spectrum ℝ S ⊆ J → cfc f R ≤ cfc f S := Iff.rfl

/-- For `0 ≤ p ≤ 1`, the power function `t ↦ t ^ p` is operator monotone on `[0, ∞)`. -/
theorem IsOperatorMonotoneOn.rpow_Icc {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsOperatorMonotoneOn.{u} (fun t : ℝ ↦ t ^ p) (Set.Ici 0) := by
  intro H _ _ _ R S hRsa _ hRS hRspec _
  have hR0 : 0 ≤ R := by
    rw [← cfc_id' ℝ R]
    exact cfc_nonneg fun x hx ↦ hRspec hx
  rw [← CFC.rpow_eq_cfc_real hR0, ← CFC.rpow_eq_cfc_real (hR0.trans hRS)]
  exact rpow_le_rpow_of_exponent_mem_Icc hRS hp0 hp1 hR0

end OperatorMonotoneDef

end CStarAlgebra

namespace ContinuousLinearMap

section Hansen

universe u

private lemma exists_poly_tendstoUniformlyOn_Icc {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    ∃ p : ℕ → Polynomial ℝ, TendstoUniformlyOn (fun n (r : ℝ) ↦ (p n).eval r) f atTop
      (Set.Icc a b) := by
  have hex : ∀ n : ℕ, ∃ q : Polynomial ℝ,
      ∀ x ∈ Set.Icc a b, |q.eval x - f x| < ((n + 1 : ℝ)⁻¹) :=
    fun n ↦ exists_polynomial_near_of_continuousOn a b f hf ((n + 1 : ℝ)⁻¹) (by positivity)
  choose p hp using hex
  refine ⟨p, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
  filter_upwards [Filter.eventually_ge_atTop N] with n hn x hx
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlt : ((n + 1 : ℝ)⁻¹) < ε := by
    rw [inv_lt_comm₀ hpos hε]
    have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  rw [Real.dist_eq, abs_sub_comm]
  exact (hp n x hx).trans hlt

private lemma cfc_eval_poly_eq_aeval {A : Type*} [CStarAlgebra A]
    (q : Polynomial ℝ) (a : A) (ha : IsSelfAdjoint a := by cfc_tac) :
    cfc (fun r : ℝ ↦ q.eval r) a = Polynomial.aeval a q := by
  induction q using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have hev : (fun r : ℝ ↦ (p + q).eval r) = fun r : ℝ ↦ p.eval r + q.eval r := by
      ext r; exact Polynomial.eval_add
    rw [hev, cfc_add (a := a) (fun r : ℝ ↦ p.eval r) (fun r : ℝ ↦ q.eval r), map_add, ihp, ihq]
  | monomial n c =>
    have hev : (fun r : ℝ ↦ (Polynomial.monomial n c).eval r) = fun r : ℝ ↦ c * r ^ n := by
      ext r; exact Polynomial.eval_monomial
    rw [hev, cfc_const_mul c (fun r : ℝ ↦ r ^ n) a, cfc_pow_id (R := ℝ) (A := A) a n ha,
      Polynomial.aeval_monomial, Algebra.smul_def]

private lemma cfc_of_pow_map {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (φ : A →L[ℝ] B) (a : A) (b : B) (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    (ha0 : spectrum ℝ a ⊆ Set.Ici 0) (hb0 : spectrum ℝ b ⊆ Set.Ici 0)
    (hpow : ∀ n : ℕ, 1 ≤ n → b ^ n = φ (a ^ n))
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Ici 0)) (hg0 : g 0 = 0) :
    cfc g b = φ (cfc g a) := by
  have hspec_a : IsCompact (spectrum ℝ a) := isCompact_iff_compactSpace.mpr inferInstance
  have hspec_b : IsCompact (spectrum ℝ b) := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨Ma, hMa⟩ := hspec_a.bddAbove
  obtain ⟨Mb, hMb⟩ := hspec_b.bddAbove
  set M : ℝ := max (max Ma Mb) 1
  have hM0 : 0 ≤ M := le_trans zero_le_one (le_max_right _ _)
  have ha_sub : spectrum ℝ a ⊆ Set.Icc 0 M :=
    fun r hr ↦ ⟨ha0 hr, (hMa hr).trans ((le_max_left _ _).trans (le_max_left _ _))⟩
  have hb_sub : spectrum ℝ b ⊆ Set.Icc 0 M :=
    fun r hr ↦ ⟨hb0 hr, (hMb hr).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  obtain ⟨p, hp_unif⟩ := exists_poly_tendstoUniformlyOn_Icc (hg_cont.mono Set.Icc_subset_Ici_self)
  let q : ℕ → Polynomial ℝ := fun n ↦ p n - Polynomial.C ((p n).eval 0)
  have hq0 (n : ℕ) : (q n).eval 0 = 0 := by simp [q]
  have hq_unif : TendstoUniformlyOn (fun n (r : ℝ) ↦ (q n).eval r) g atTop (Set.Icc 0 M) := by
    have h0_tend : Tendsto (fun n ↦ (p n).eval 0) atTop (𝓝 0) := by
      conv_rhs => rw [← hg0]
      exact hp_unif.tendsto_at ⟨le_rfl, hM0⟩
    have hconst : TendstoUniformlyOn (fun n (_ : ℝ) ↦ (p n).eval 0) (fun _ ↦ 0)
        atTop (Set.Icc 0 M) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp h0_tend ε hε] with n hn r _
      simpa [dist_comm] using hn
    have hq_eq : (fun n (r : ℝ) ↦ (q n).eval r) =
        (fun n r ↦ (p n).eval r) - (fun n _ ↦ (p n).eval 0) := by
      ext n r; simp [q, Polynomial.eval_sub]
    have hg_sub : g - (fun _ : ℝ ↦ (0 : ℝ)) = g := by ext r; simp
    rw [hq_eq, ← hg_sub]
    exact hp_unif.sub hconst
  have hpoly_map (n : ℕ) : Polynomial.aeval b (q n) = φ (Polynomial.aeval a (q n)) := by
    rw [(q n).as_sum_support, map_sum (Polynomial.aeval b), map_sum (Polynomial.aeval a), map_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_ne : k ≠ 0 := by
      rintro rfl
      have hcoeff0 : (q n).coeff 0 = 0 := by simpa [Polynomial.coeff_zero_eq_eval_zero] using hq0 n
      exact Polynomial.mem_support_iff.mp hk hcoeff0
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      map_smul, hpow k (Nat.one_le_iff_ne_zero.mpr hk_ne)]
  have htend_b : Tendsto (fun n ↦ cfc (fun r : ℝ ↦ (q n).eval r) b) atTop (𝓝 (cfc g b)) :=
    tendsto_cfc_fun (hq_unif.mono hb_sub) (Eventually.of_forall fun _ ↦ by fun_prop)
  have htend_a : Tendsto (fun n ↦ φ (cfc (fun r : ℝ ↦ (q n).eval r) a)) atTop
      (𝓝 (φ (cfc g a))) :=
    (φ.continuous.tendsto _).comp
      (tendsto_cfc_fun (hq_unif.mono ha_sub) (Eventually.of_forall fun _ ↦ by fun_prop))
  have heq_n (n : ℕ) : cfc (fun r : ℝ ↦ (q n).eval r) b =
      φ (cfc (fun r : ℝ ↦ (q n).eval r) a) := by
    rw [cfc_eval_poly_eq_aeval (q n) b hb, cfc_eval_poly_eq_aeval (q n) a ha, hpoly_map n]
  simp_rw [heq_n] at htend_b
  exact tendsto_nhds_unique htend_b htend_a

private lemma spectrum_subset_Icc_of_nonneg_of_norm_le {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : 0 ≤ T) {B : ℝ}
    (hnorm : ‖T‖ ≤ B) : spectrum ℝ T ⊆ Set.Icc 0 B := by
  nontriviality H
  exact fun r hr ↦
    ⟨spectrum_nonneg_of_nonneg hT hr,
      ((Real.le_norm_self r).trans (spectrum.norm_le_norm_of_mem hr)).trans hnorm⟩

private lemma pow_add_of_mul_eq_zero {R : Type*} [Semiring R] {a b : R}
    (hab : a * b = 0) (hba : b * a = 0) {k : ℕ} (hk : 1 ≤ k) :
    (a + b) ^ k = a ^ k + b ^ k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hb_mul : b ^ k * a = 0 := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
      rw [pow_succ, mul_assoc, hba, mul_zero]
    have ha_mul : a ^ k * b = 0 := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
      rw [pow_succ, mul_assoc, hab, mul_zero]
    rw [pow_succ, ih, add_mul, mul_add, mul_add, ha_mul, hb_mul, add_zero, zero_add,
      ← pow_succ, ← pow_succ]

private lemma cfc_add_of_mul_eq_zero {A : Type*} [CStarAlgebra A]
    {a b : A} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    (ha0 : spectrum ℝ a ⊆ Set.Ici 0) (hb0 : spectrum ℝ b ⊆ Set.Ici 0)
    (hab0 : spectrum ℝ (a + b) ⊆ Set.Ici 0) (hab : a * b = 0) (hba : b * a = 0)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Ici 0)) (hg0 : g 0 = 0) :
    cfc g (a + b) = cfc g a + cfc g b := by
  have hspec_a : IsCompact (spectrum ℝ a) := isCompact_iff_compactSpace.mpr inferInstance
  have hspec_b : IsCompact (spectrum ℝ b) := isCompact_iff_compactSpace.mpr inferInstance
  have hspec_ab : IsCompact (spectrum ℝ (a + b)) := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨Ma, hMa⟩ := hspec_a.bddAbove
  obtain ⟨Mb, hMb⟩ := hspec_b.bddAbove
  obtain ⟨Mab, hMab⟩ := hspec_ab.bddAbove
  set M : ℝ := max (max Ma Mb) (max Mab 1)
  have hM0 : 0 ≤ M := le_trans zero_le_one ((le_max_right _ _).trans (le_max_right _ _))
  have ha_sub : spectrum ℝ a ⊆ Set.Icc 0 M :=
    fun r hr ↦ ⟨ha0 hr, (hMa hr).trans ((le_max_left _ _).trans (le_max_left _ _))⟩
  have hb_sub : spectrum ℝ b ⊆ Set.Icc 0 M :=
    fun r hr ↦ ⟨hb0 hr, (hMb hr).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  have hab_sub : spectrum ℝ (a + b) ⊆ Set.Icc 0 M :=
    fun r hr ↦ ⟨hab0 hr, (hMab hr).trans ((le_max_left _ _).trans (le_max_right _ _))⟩
  obtain ⟨p, hp_unif⟩ := exists_poly_tendstoUniformlyOn_Icc (hg_cont.mono Set.Icc_subset_Ici_self)
  let q : ℕ → Polynomial ℝ := fun n ↦ p n - Polynomial.C ((p n).eval 0)
  have hq0 (n : ℕ) : (q n).eval 0 = 0 := by simp [q]
  have hq_unif : TendstoUniformlyOn (fun n (r : ℝ) ↦ (q n).eval r) g atTop (Set.Icc 0 M) := by
    have h0_tend : Tendsto (fun n ↦ (p n).eval 0) atTop (𝓝 0) := by
      conv_rhs => rw [← hg0]
      exact hp_unif.tendsto_at ⟨le_rfl, hM0⟩
    have hconst : TendstoUniformlyOn (fun n (_ : ℝ) ↦ (p n).eval 0) (fun _ ↦ 0)
        atTop (Set.Icc 0 M) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp h0_tend ε hε] with n hn r _
      simpa [dist_comm] using hn
    have hq_eq : (fun n (r : ℝ) ↦ (q n).eval r) =
        (fun n r ↦ (p n).eval r) - (fun n _ ↦ (p n).eval 0) := by
      ext n r; simp [q, Polynomial.eval_sub]
    have hg_sub : g - (fun _ : ℝ ↦ (0 : ℝ)) = g := by ext r; simp
    rw [hq_eq, ← hg_sub]
    exact hp_unif.sub hconst
  have hpoly_add (n : ℕ) :
      Polynomial.aeval (a + b) (q n) = Polynomial.aeval a (q n) + Polynomial.aeval b (q n) := by
    rw [(q n).as_sum_support, map_sum (Polynomial.aeval (a + b)), map_sum (Polynomial.aeval a),
      map_sum (Polynomial.aeval b), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_ne : k ≠ 0 := by
      rintro rfl
      have hcoeff0 : (q n).coeff 0 = 0 := by simpa [Polynomial.coeff_zero_eq_eval_zero] using hq0 n
      exact Polynomial.mem_support_iff.mp hk hcoeff0
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      pow_add_of_mul_eq_zero hab hba (Nat.one_le_iff_ne_zero.mpr hk_ne), smul_add]
  have htend_ab : Tendsto (fun n ↦ cfc (fun r : ℝ ↦ (q n).eval r) (a + b)) atTop
      (𝓝 (cfc g (a + b))) :=
    tendsto_cfc_fun (hq_unif.mono hab_sub) (Eventually.of_forall fun _ ↦ by fun_prop)
  have htend_sum : Tendsto (fun n ↦ cfc (fun r : ℝ ↦ (q n).eval r) a +
      cfc (fun r : ℝ ↦ (q n).eval r) b) atTop (𝓝 (cfc g a + cfc g b)) :=
    (tendsto_cfc_fun (hq_unif.mono ha_sub) (Eventually.of_forall fun _ ↦ by fun_prop)).add
      (tendsto_cfc_fun (hq_unif.mono hb_sub) (Eventually.of_forall fun _ ↦ by fun_prop))
  have heq_n (n : ℕ) : cfc (fun r : ℝ ↦ (q n).eval r) (a + b) =
      cfc (fun r : ℝ ↦ (q n).eval r) a + cfc (fun r : ℝ ↦ (q n).eval r) b := by
    rw [cfc_eval_poly_eq_aeval (q n) (a + b) (ha.add hb),
      cfc_eval_poly_eq_aeval (q n) a ha, cfc_eval_poly_eq_aeval (q n) b hb, hpoly_add n]
  simp_rw [heq_n] at htend_ab
  exact tendsto_nhds_unique htend_ab htend_sum

private lemma norm_blockOp_topLeft_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : H →L[ℂ] H) :
    ‖blockOp M (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H)‖ ≤ ‖M‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦ ?_
  have hfst : ‖x.fst‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖x.snd‖]
  have hnorm_sq : ‖blockOp M (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) x‖ ^ 2 ≤
      (‖M‖ * ‖x‖) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    have hval :
        ‖(blockOp M (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) x).fst‖ ^ 2 +
        ‖(blockOp M (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) x).snd‖ ^ 2 =
        ‖M x.fst‖ ^ 2 := by
      simp [blockOp_apply]
    rw [hval]
    calc ‖M x.fst‖ ^ 2 ≤ (‖M‖ * ‖x.fst‖) ^ 2 := by gcongr; exact M.le_opNorm x.fst
      _ = ‖M‖ ^ 2 * ‖x.fst‖ ^ 2 := by ring
      _ ≤ ‖M‖ ^ 2 * ‖x‖ ^ 2 := by gcongr
      _ = (‖M‖ * ‖x‖) ^ 2 := by ring
  nlinarith [norm_nonneg (blockOp M (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) x),
    mul_nonneg (norm_nonneg M) (norm_nonneg x)]

private lemma norm_blockOp_botRight_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (N : H →L[ℂ] H) :
    ‖blockOp (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) N‖ ≤ ‖N‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg N) fun x ↦ ?_
  have hsnd : ‖x.snd‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖x.fst‖]
  have hnorm_sq : ‖blockOp (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) N x‖ ^ 2 ≤
      (‖N‖ * ‖x‖) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    have hval :
        ‖(blockOp (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) N x).fst‖ ^ 2 +
        ‖(blockOp (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) N x).snd‖ ^ 2 =
        ‖N x.snd‖ ^ 2 := by
      simp [blockOp_apply]
    rw [hval]
    calc ‖N x.snd‖ ^ 2 ≤ (‖N‖ * ‖x.snd‖) ^ 2 := by gcongr; exact N.le_opNorm x.snd
      _ = ‖N‖ ^ 2 * ‖x.snd‖ ^ 2 := by ring
      _ ≤ ‖N‖ ^ 2 * ‖x‖ ^ 2 := by gcongr
      _ = (‖N‖ * ‖x‖) ^ 2 := by ring
  nlinarith [norm_nonneg (blockOp (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) N x),
    mul_nonneg (norm_nonneg N) (norm_nonneg x)]

private lemma blockOp_topLeft_conj_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M₁ N₁ X₁₁ X₁₂ X₂₁ X₂₂ : H →L[ℂ] H) :
    blockOp (1 : H →L[ℂ] H) 0 0 0 * (blockOp M₁ 0 0 N₁ - blockOp X₁₁ X₁₂ X₂₁ X₂₂) *
      blockOp (1 : H →L[ℂ] H) 0 0 0 = blockOp (M₁ - X₁₁) 0 0 0 := by
  ext x : 1
  apply WithLp.ofLp_injective
  simp [blockOp_apply]

private lemma cfc_blockOp_diag {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M N : H →L[ℂ] H) (hM : 0 ≤ M) (hN : 0 ≤ N)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Ici 0)) (hg0 : g 0 = 0) :
    cfc g (blockOp M 0 0 N) = blockOp (cfc g M) 0 0 (cfc g N) := by
  let f₁ : (H →L[ℂ] H) →ₗ[ℝ] (WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :=
    { toFun := fun P ↦ blockOp P 0 0 0
      map_add' := fun P Q ↦ by ext x : 1; apply WithLp.ofLp_injective; simp
      map_smul' := fun r P ↦ by ext x : 1; apply WithLp.ofLp_injective; simp }
  let φ₁ : (H →L[ℂ] H) →L[ℝ] (WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :=
    LinearMap.mkContinuous f₁ 1 fun P ↦ by
      rw [one_mul]; exact norm_blockOp_topLeft_le P
  let f₂ : (H →L[ℂ] H) →ₗ[ℝ] (WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :=
    { toFun := fun Q ↦ blockOp 0 0 0 Q
      map_add' := fun P Q ↦ by ext x : 1; apply WithLp.ofLp_injective; simp
      map_smul' := fun r Q ↦ by ext x : 1; apply WithLp.ofLp_injective; simp }
  let φ₂ : (H →L[ℂ] H) →L[ℝ] (WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :=
    LinearMap.mkContinuous f₂ 1 fun Q ↦ by
      rw [one_mul]; exact norm_blockOp_botRight_le Q
  have h0_adj : (0 : H →L[ℂ] H) = (0 : H →L[ℂ] H).adjoint :=
    (map_zero ContinuousLinearMap.adjoint).symm
  have hM_blk0 : 0 ≤ blockOp M (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) := by
    rw [nonneg_iff_isPositive, isPositive_def']
    refine ⟨isSelfAdjoint_blockOp_iff.mpr ⟨hM.isSelfAdjoint, IsSelfAdjoint.zero _, h0_adj⟩,
      fun x ↦ ?_⟩
    rw [reApplyInnerSelf, inner_re_symm, inner_blockOp_apply]
    simp only [zero_apply, add_zero, inner_zero_right]
    exact (nonneg_iff_isPositive.mp hM).re_inner_nonneg_right x.fst
  have hN_blk0 : 0 ≤ blockOp (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) N := by
    rw [nonneg_iff_isPositive, isPositive_def']
    refine ⟨isSelfAdjoint_blockOp_iff.mpr ⟨IsSelfAdjoint.zero _, hN.isSelfAdjoint, h0_adj⟩,
      fun x ↦ ?_⟩
    rw [reApplyInnerSelf, inner_re_symm, inner_blockOp_apply]
    simp only [zero_apply, zero_add, inner_zero_right]
    exact (nonneg_iff_isPositive.mp hN).re_inner_nonneg_right x.snd
  have hpow₁ : ∀ k : ℕ, 1 ≤ k → (blockOp M 0 0 0) ^ k = φ₁ (M ^ k) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp [φ₁, f₁]
    | succ k hk ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [φ₁, f₁, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, mul_def,
        blockOp_comp_blockOp, comp_zero, zero_comp, add_zero]
  have hpow₂ : ∀ k : ℕ, 1 ≤ k → (blockOp 0 0 0 N) ^ k = φ₂ (N ^ k) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp [φ₂, f₂]
    | succ k hk ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [φ₂, f₂, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, mul_def,
        blockOp_comp_blockOp, comp_zero, zero_comp, add_zero, zero_add]
  have h1 : cfc g (blockOp M (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H)) =
      blockOp (cfc g M) 0 0 0 := by
    simpa [φ₁, f₁] using cfc_of_pow_map φ₁ M
      (blockOp M (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H)) hM.isSelfAdjoint
      hM_blk0.isSelfAdjoint (fun r hr ↦ spectrum_nonneg_of_nonneg hM hr)
      (fun r hr ↦ spectrum_nonneg_of_nonneg hM_blk0 hr) hpow₁ hg_cont hg0
  have h2 : cfc g (blockOp (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) N) =
      blockOp 0 0 0 (cfc g N) := by
    simpa [φ₂, f₂] using cfc_of_pow_map φ₂ N
      (blockOp (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) N) hN.isSelfAdjoint
      hN_blk0.isSelfAdjoint (fun r hr ↦ spectrum_nonneg_of_nonneg hN hr)
      (fun r hr ↦ spectrum_nonneg_of_nonneg hN_blk0 hr) hpow₂ hg_cont hg0
  have hsplit : blockOp M 0 0 N =
      blockOp M (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) +
      blockOp (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) N := by
    ext x : 1; apply WithLp.ofLp_injective; simp
  have horth1 : blockOp M (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) *
      blockOp (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) N = 0 := by
    simp only [mul_def, blockOp_comp_blockOp, comp_zero, zero_comp, add_zero, blockOp_zero]
  have horth2 : blockOp (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) N *
      blockOp M (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) = 0 := by
    simp only [mul_def, blockOp_comp_blockOp, comp_zero, zero_comp, add_zero, blockOp_zero]
  rw [hsplit, cfc_add_of_mul_eq_zero hM_blk0.isSelfAdjoint hN_blk0.isSelfAdjoint
    (fun r hr ↦ spectrum_nonneg_of_nonneg hM_blk0 hr)
    (fun r hr ↦ spectrum_nonneg_of_nonneg hN_blk0 hr)
    (fun r hr ↦ spectrum_nonneg_of_nonneg (add_nonneg hM_blk0 hN_blk0) hr)
    horth1 horth2 hg_cont hg0, h1, h2]
  ext x : 1; apply WithLp.ofLp_injective; simp

private def conjTopLeftCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (W V : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) (C : ℝ)
    (hC : ∀ M : H →L[ℂ] H, ‖W * blockOp M 0 0 0 * V‖ ≤ C * ‖M‖) :
    (H →L[ℂ] H) →L[ℝ] (WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ W * blockOp M 0 0 0 * V
      map_add' := fun M N ↦ by
        have h : blockOp (M + N) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) =
            blockOp M 0 0 0 + blockOp N 0 0 0 := by
          ext x : 1; apply WithLp.ofLp_injective; simp
        rw [h, mul_add, add_mul]
      map_smul' := fun r M ↦ by
        simp only [RingHom.id_apply]
        have h : blockOp (r • M) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) =
            r • blockOp M 0 0 0 := by
          ext x : 1; apply WithLp.ofLp_injective; simp
        rw [h, mul_smul_comm, smul_mul_assoc] }
    C hC

private lemma conjTopLeftCLM_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (W V : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) (C : ℝ)
    (hC : ∀ M : H →L[ℂ] H, ‖W * blockOp M 0 0 0 * V‖ ≤ C * ‖M‖) (M : H →L[ℂ] H) :
    conjTopLeftCLM W V C hC M = W * blockOp M 0 0 0 * V := rfl

private lemma cfc_partialIsometry_block {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (W : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))
    (hW : W.adjoint * W = blockOp 1 0 0 0) (A : H →L[ℂ] H) (hA : 0 ≤ A)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Ici 0)) (hg0 : g 0 = 0) :
    cfc g (W * blockOp A 0 0 0 * W.adjoint) = W * blockOp (cfc g A) 0 0 0 * W.adjoint := by
  have h0_adj : (0 : H →L[ℂ] H) = (0 : H →L[ℂ] H).adjoint :=
    (map_zero ContinuousLinearMap.adjoint).symm
  have hX0 : 0 ≤ blockOp A (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) := by
    rw [nonneg_iff_isPositive, isPositive_def']
    refine ⟨isSelfAdjoint_blockOp_iff.mpr ⟨hA.isSelfAdjoint, IsSelfAdjoint.zero _, h0_adj⟩,
      fun x ↦ ?_⟩
    rw [reApplyInnerSelf, inner_re_symm, inner_blockOp_apply]
    simp only [zero_apply, add_zero, inner_zero_right]
    exact (nonneg_iff_isPositive.mp hA).re_inner_nonneg_right x.fst
  have hZ0 : 0 ≤ W * blockOp A 0 0 0 * W.adjoint := by
    have h := star_right_conjugate_nonneg hX0 W
    rwa [star_eq_adjoint] at h
  obtain ⟨V, hV⟩ : ∃ V : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H), W.adjoint = V := ⟨W.adjoint, rfl⟩
  rw [hV] at hW hZ0 ⊢
  have hbound : ∀ M : H →L[ℂ] H, ‖W * blockOp M 0 0 0 * V‖ ≤ (‖W‖ * ‖V‖) * ‖M‖ := by
    intro M
    have hblock := norm_blockOp_topLeft_le M
    calc ‖W * blockOp M (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) * V‖
        ≤ ‖W * blockOp M (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H)‖ * ‖V‖ :=
          opNorm_comp_le _ _
      _ ≤ (‖W‖ * ‖blockOp M (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H)‖) * ‖V‖ := by
          gcongr; exact opNorm_comp_le _ _
      _ ≤ (‖W‖ * ‖M‖) * ‖V‖ := by gcongr
      _ = (‖W‖ * ‖V‖) * ‖M‖ := by ring
  have hmul_block : ∀ M N : H →L[ℂ] H,
      blockOp M (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) *
        blockOp N (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) =
      blockOp (M * N) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) := by
    intro M N
    ext x : 1; apply WithLp.ofLp_injective; simp [blockOp_apply]
  have hpow_Z : ∀ k : ℕ, 1 ≤ k →
      (W * blockOp A 0 0 0 * V) ^ k =
        conjTopLeftCLM W V (‖W‖ * ‖V‖) hbound (A ^ k) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp [conjTopLeftCLM_apply]
    | succ k hk ih =>
      rw [pow_succ, ih, pow_succ, conjTopLeftCLM_apply, conjTopLeftCLM_apply]
      calc (W * blockOp (A ^ k) 0 0 0 * V) * (W * blockOp A 0 0 0 * V)
          = W * (blockOp (A ^ k) 0 0 0 * ((V * W) * blockOp A 0 0 0)) * V := by
            simp only [mul_assoc]
        _ = W * blockOp (A ^ k * A) 0 0 0 * V := by
            rw [hW, hmul_block 1 A, one_mul, hmul_block (A ^ k) A]
  simpa only [conjTopLeftCLM_apply] using
    cfc_of_pow_map (conjTopLeftCLM W V (‖W‖ * ‖V‖) hbound) A
      (W * blockOp A 0 0 0 * V) hA.isSelfAdjoint hZ0.isSelfAdjoint
      (fun r hr ↦ spectrum_nonneg_of_nonneg hA hr) (fun r hr ↦ spectrum_nonneg_of_nonneg hZ0 hr)
      hpow_Z hg_cont hg0

private lemma hansen_step_aux {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A T S : H →L[ℂ] H} (hA : 0 ≤ A) (hS_sa : IsSelfAdjoint S)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Ici 0))
    (hg_mono : CStarAlgebra.IsOperatorMonotoneOn.{u} g (Set.Ici 0)) (hg0 : g 0 = 0)
    (hZ0_pre : 0 ≤ blockOp (T.adjoint * A * T) (T.adjoint * A * S) (S * A * T) (S * A * S))
    (hcfc_Z_pre :
      cfc g (blockOp (T.adjoint * A * T) (T.adjoint * A * S) (S * A * T) (S * A * S)) =
      blockOp (T.adjoint * cfc g A * T) (T.adjoint * cfc g A * S)
        (S * cfc g A * T) (S * cfc g A * S))
    {δ : ℝ} (hδ_pos : 0 < δ) :
    T.adjoint * cfc g A * T ≤ cfc g ((1 + δ) • (T.adjoint * A * T)) := by
  have h0_adj : (0 : H →L[ℂ] H) = (0 : H →L[ℂ] H).adjoint :=
    (map_zero ContinuousLinearMap.adjoint).symm
  have hTAT0 : 0 ≤ T.adjoint * A * T := by
    have h := star_left_conjugate_nonneg hA T
    rwa [star_eq_adjoint] at h
  set r : ℝ := Real.sqrt δ
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hδ_pos
  have hr_sq : r * r = δ := Real.mul_self_sqrt hδ_pos.le
  have hrinv_sq : r⁻¹ * r⁻¹ = δ⁻¹ := by rw [← mul_inv, hr_sq]
  let Z : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
    blockOp (T.adjoint * A * T) (T.adjoint * A * S) (S * A * T) (S * A * S)
  let D : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
    blockOp ((r : ℂ) • (1 : H →L[ℂ] H)) 0 0 (((-r⁻¹ : ℝ) : ℂ) • (1 : H →L[ℂ] H))
  have hD_sa : IsSelfAdjoint D := by
    refine isSelfAdjoint_blockOp_iff.mpr ⟨?_, ?_, h0_adj⟩ <;> ext x <;> simp
  have hDZD0 : 0 ≤ D * Z * D := hD_sa.conjugate_nonneg hZ0_pre
  have hZ_sum : Z + D * Z * D =
      blockOp ((1 + δ) • (T.adjoint * A * T)) 0 0 ((1 + δ⁻¹) • (S * A * S)) := by
    have hDZD : D * Z * D =
        blockOp (δ • (T.adjoint * A * T)) (-(T.adjoint * A * S))
          (-(S * A * T)) (δ⁻¹ • (S * A * S)) := by
      simp only [D, Z, mul_def, blockOp_comp_blockOp, comp_zero, zero_comp, add_zero, zero_add,
        one_def, id_comp, comp_id, smul_comp, comp_smul, smul_smul, ← Complex.ofReal_mul,
        hr_sq, hrinv_sq, mul_inv_cancel₀ hr_pos.ne', inv_mul_cancel₀ hr_pos.ne', neg_mul,
        mul_neg, neg_neg, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul]
      simp only [Complex.coe_smul]
    rw [hDZD]
    dsimp only [Z]
    rw [← blockOp_add]
    congr 1 <;> simp [add_smul, one_smul]
  have hZ_le : Z ≤ blockOp ((1 + δ) • (T.adjoint * A * T)) 0 0 ((1 + δ⁻¹) • (S * A * S)) := by
    rw [← hZ_sum]; exact le_add_of_nonneg_right hDZD0
  have hM0 : 0 ≤ (1 + δ) • (T.adjoint * A * T) := smul_nonneg (by positivity) hTAT0
  have hN0 : 0 ≤ (1 + δ⁻¹) • (S * A * S) :=
    smul_nonneg (by positivity) (hS_sa.conjugate_nonneg hA)
  have hMN0 : 0 ≤ blockOp ((1 + δ) • (T.adjoint * A * T)) 0 0 ((1 + δ⁻¹) • (S * A * S)) :=
    hZ0_pre.trans hZ_le
  have hcfc_le : cfc g Z ≤
      cfc g (blockOp ((1 + δ) • (T.adjoint * A * T)) 0 0 ((1 + δ⁻¹) • (S * A * S))) :=
    hg_mono Z (blockOp ((1 + δ) • (T.adjoint * A * T)) 0 0 ((1 + δ⁻¹) • (S * A * S)))
      hZ0_pre.isSelfAdjoint hMN0.isSelfAdjoint hZ_le
      (fun x hx ↦ spectrum_nonneg_of_nonneg hZ0_pre hx)
      (fun x hx ↦ spectrum_nonneg_of_nonneg hMN0 hx)
  rw [hcfc_Z_pre,
      cfc_blockOp_diag ((1 + δ) • (T.adjoint * A * T)) ((1 + δ⁻¹) • (S * A * S))
        hM0 hN0 hg_cont hg0] at hcfc_le
  have hg0_op : cfc g (0 : H →L[ℂ] H) = 0 := by
    rw [cfc_apply_zero (R := ℝ) (f := g), hg0, map_zero]
  have hcfc_M0 : 0 ≤ cfc g ((1 + δ) • (T.adjoint * A * T)) :=
    hg0_op ▸ hg_mono 0 _ (IsSelfAdjoint.zero _) hM0.isSelfAdjoint hM0
      (fun r hr ↦ spectrum_nonneg_of_nonneg le_rfl hr)
      (fun r hr ↦ spectrum_nonneg_of_nonneg hM0 hr)
  have hcfc_A0 : 0 ≤ cfc g A :=
    hg0_op ▸ hg_mono 0 A (IsSelfAdjoint.zero _) hA.isSelfAdjoint hA
      (fun r hr ↦ spectrum_nonneg_of_nonneg le_rfl hr)
      (fun r hr ↦ spectrum_nonneg_of_nonneg hA hr)
  have hconj_eq := blockOp_topLeft_conj_sub
    (cfc g ((1 + δ) • (T.adjoint * A * T))) (cfc g ((1 + δ⁻¹) • (S * A * S)))
    (T.adjoint * cfc g A * T) (T.adjoint * cfc g A * S)
    (S * cfc g A * T) (S * cfc g A * S)
  let P : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) := blockOp (1 : H →L[ℂ] H) 0 0 0
  have hP_star : star P = P := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact isSelfAdjoint_blockOp_iff.mpr ⟨IsSelfAdjoint.one _, IsSelfAdjoint.zero _, h0_adj⟩
  generalize hP_def : P = P' at hP_star
  generalize blockOp (T.adjoint * cfc g A * T) (T.adjoint * cfc g A * S)
      (S * cfc g A * T) (S * cfc g A * S) = B₁ at hcfc_le hconj_eq
  generalize blockOp (cfc g ((1 + δ) • (T.adjoint * A * T))) 0 0
      (cfc g ((1 + δ⁻¹) • (S * A * S))) = B₂ at hcfc_le hconj_eq
  have hconj0 : (0 : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) ≤
      blockOp (cfc g ((1 + δ) • (T.adjoint * A * T)) - T.adjoint * cfc g A * T) 0 0 0 := by
    have hP_nonneg : 0 ≤ P' * (B₂ - B₁) * P' := by
      simpa only [hP_star] using star_left_conjugate_nonneg (sub_nonneg.mpr hcfc_le) P'
    rw [← hP_def] at hP_nonneg
    dsimp only [P] at hP_nonneg
    rwa [hconj_eq] at hP_nonneg
  have hconj_pos := nonneg_iff_isPositive.mp hconj0
  rw [← sub_nonneg, nonneg_iff_isPositive, isPositive_def']
  refine ⟨?_, fun x ↦ ?_⟩
  · refine IsSelfAdjoint.sub hcfc_M0.isSelfAdjoint ?_
    rw [isSelfAdjoint_iff, star_mul, star_mul]
    simp only [ContinuousLinearMap.star_eq_adjoint, adjoint_adjoint,
      hcfc_A0.isSelfAdjoint.adjoint_eq, mul_assoc]
  · have hy := hconj_pos.re_inner_nonneg_right (WithLp.toLp 2 (x, 0))
    rw [inner_blockOp_apply] at hy
    simp only [zero_apply, add_zero, inner_zero_right] at hy
    rw [reApplyInnerSelf, inner_re_symm]
    exact hy

/-- **Hansen's Inequality** (Hansen, *Math. Ann.* 246 (1980), 249–250). Let
$A \in \boldsymbol{B}(\mathcal{H})$ be positive, $T \in \boldsymbol{B}(\mathcal{H})$ be a
contraction ($\|T\| \le 1$), and $f \colon [0, \infty) \to \mathbb{R}$ be continuous and operator
monotone on $[0, \infty)$ with $f(0) \ge 0$. Then $T^* f(A) T \le f(T^* A T)$. -/
theorem hansen_inequality {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A T : H →L[ℂ] H} (hA : 0 ≤ A) (hT : ‖T‖ ≤ 1) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_mono : CStarAlgebra.IsOperatorMonotoneOn.{u} f (Set.Ici 0)) (hf0 : 0 ≤ f 0) :
    T.adjoint * cfc f A * T ≤ cfc f (T.adjoint * A * T) := by
  have hTT_le : T.adjoint * T ≤ 1 := by
    have h := CStarAlgebra.star_mul_le_algebraMap_norm_sq T
    rw [star_eq_adjoint, Algebra.algebraMap_eq_smul_one] at h
    exact h.trans ((smul_le_smul_of_nonneg_right (pow_le_one₀ (norm_nonneg T) hT)
      zero_le_one).trans_eq (one_smul ℝ 1))
  have hTT'_le : T * T.adjoint ≤ 1 := by
    have h := CStarAlgebra.mul_star_le_algebraMap_norm_sq T
    rw [star_eq_adjoint, Algebra.algebraMap_eq_smul_one] at h
    exact h.trans ((smul_le_smul_of_nonneg_right (pow_le_one₀ (norm_nonneg T) hT)
      zero_le_one).trans_eq (one_smul ℝ 1))
  let g : ℝ → ℝ := fun t ↦ f t - f 0
  have hg_cont : ContinuousOn g (Set.Ici 0) := hf_cont.sub continuousOn_const
  have hg0 : g 0 = 0 := sub_self (f 0)
  have hg_mono : CStarAlgebra.IsOperatorMonotoneOn.{u} g (Set.Ici 0) := by
    intro H' _ _ _ R S hRsa hSsa hRS hRspec hSspec
    have hsubR : cfc g R = cfc f R - algebraMap ℝ (H' →L[ℂ] H') (f 0) := by
      simpa [g, cfc_const (f 0) R] using
        cfc_sub f (fun _ ↦ f 0) R (hf_cont.mono hRspec) continuousOn_const
    have hsubS : cfc g S = cfc f S - algebraMap ℝ (H' →L[ℂ] H') (f 0) := by
      simpa [g, cfc_const (f 0) S] using
        cfc_sub f (fun _ ↦ f 0) S (hf_cont.mono hSspec) continuousOn_const
    rw [hsubR, hsubS]
    exact sub_le_sub_right (hf_mono R S hRsa hSsa hRS hRspec hSspec) _
  have hTAT0 : 0 ≤ T.adjoint * A * T := by
    have h := star_left_conjugate_nonneg hA T
    rwa [star_eq_adjoint] at h
  suffices hmain : T.adjoint * cfc g A * T ≤ cfc g (T.adjoint * A * T) by
    have hsubA : cfc g A = cfc f A - algebraMap ℝ (H →L[ℂ] H) (f 0) := by
      simpa [g, cfc_const (f 0) A] using cfc_sub f (fun _ ↦ f 0) A
        (hf_cont.mono fun r hr ↦ spectrum_nonneg_of_nonneg hA hr) continuousOn_const
    have hsubTAT : cfc g (T.adjoint * A * T) =
        cfc f (T.adjoint * A * T) - algebraMap ℝ (H →L[ℂ] H) (f 0) := by
      simpa [g, cfc_const (f 0) (T.adjoint * A * T)] using
        cfc_sub f (fun _ ↦ f 0) (T.adjoint * A * T)
          (hf_cont.mono fun r hr ↦ spectrum_nonneg_of_nonneg hTAT0 hr) continuousOn_const
    rw [hsubA, hsubTAT, mul_sub, sub_mul, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
      smul_mul_assoc] at hmain
    have hf0_bound : (f 0) • (T.adjoint * T) ≤ (f 0) • (1 : H →L[ℂ] H) :=
      smul_le_smul_of_nonneg_left hTT_le hf0
    simpa only [sub_add_cancel] using add_le_add hmain hf0_bound
  have h0_adj : (0 : H →L[ℂ] H) = (0 : H →L[ℂ] H).adjoint :=
    (map_zero ContinuousLinearMap.adjoint).symm
  let S : H →L[ℂ] H := CFC.sqrt (1 - T * T.adjoint)
  have hS_nn : 0 ≤ S := CFC.sqrt_nonneg (1 - T * T.adjoint)
  have hS_sa : IsSelfAdjoint S := hS_nn.isSelfAdjoint
  have hS_sq : S * S = 1 - T * T.adjoint := CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr hTT'_le)
  let W : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) := blockOp T.adjoint 0 S 0
  have hW_adj : W.adjoint = blockOp T S 0 0 := by
    rw [adjoint_blockOp, adjoint_adjoint, map_zero, hS_sa.adjoint_eq]
  have hW_isom : W.adjoint * W = blockOp 1 0 0 0 := by
    rw [hW_adj, mul_def, blockOp_comp_blockOp]
    simp only [comp_zero, zero_comp, add_zero]
    have h1 : T ∘L T.adjoint + S ∘L S = 1 := by
      rw [← mul_def, ← mul_def, hS_sq, add_sub_cancel]
    rw [h1]
  have hZ_block_pre :
      W * blockOp A (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) * W.adjoint =
      blockOp (T.adjoint * A * T) (T.adjoint * A * S) (S * A * T) (S * A * S) := by
    rw [hW_adj]
    simp only [W, mul_def, blockOp_comp_blockOp, comp_zero, add_zero, comp_assoc]
  have hZ0_pre : 0 ≤ blockOp (T.adjoint * A * T) (T.adjoint * A * S) (S * A * T) (S * A * S) := by
    rw [← hZ_block_pre]
    have hX0 : 0 ≤ blockOp A (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) := by
      rw [nonneg_iff_isPositive, isPositive_def']
      refine ⟨isSelfAdjoint_blockOp_iff.mpr ⟨hA.isSelfAdjoint, IsSelfAdjoint.zero _, h0_adj⟩,
        fun x ↦ ?_⟩
      rw [reApplyInnerSelf, inner_re_symm, inner_blockOp_apply]
      simp only [zero_apply, add_zero, inner_zero_right]
      exact (nonneg_iff_isPositive.mp hA).re_inner_nonneg_right x.fst
    have h := star_right_conjugate_nonneg hX0 W
    rwa [star_eq_adjoint] at h
  have hcfc_Z_pre :
      cfc g (blockOp (T.adjoint * A * T) (T.adjoint * A * S) (S * A * T) (S * A * S)) =
      blockOp (T.adjoint * cfc g A * T) (T.adjoint * cfc g A * S)
        (S * cfc g A * T) (S * cfc g A * S) := by
    rw [← hZ_block_pre, cfc_partialIsometry_block (H := H) W hW_isom A hA hg_cont hg0, hW_adj]
    simp only [W, mul_def, blockOp_comp_blockOp, comp_zero, add_zero, comp_assoc]
  have hdelta (n : ℕ) :
      T.adjoint * cfc g A * T ≤ cfc g ((1 + (n + 1 : ℝ)⁻¹) • (T.adjoint * A * T)) :=
    hansen_step_aux hA hS_sa hg_cont hg_mono hg0 hZ0_pre hcfc_Z_pre (by positivity)
  have htend_arg : Tendsto (fun n : ℕ ↦ (1 + (n + 1 : ℝ)⁻¹) • (T.adjoint * A * T))
      atTop (𝓝 (T.adjoint * A * T)) := by
    have hinv : Tendsto (fun n : ℕ ↦ 1 + (n + 1 : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    simpa using hinv.smul (tendsto_const_nhds (x := T.adjoint * A * T))
  have hspec_seq : ∀ n : ℕ,
      spectrum ℝ ((1 + (n + 1 : ℝ)⁻¹) • (T.adjoint * A * T)) ⊆
        Set.Icc 0 (2 * ‖T.adjoint * A * T‖ + 1) := by
    intro n
    refine spectrum_subset_Icc_of_nonneg_of_norm_le (smul_nonneg (by positivity) hTAT0) ?_
    have h1 : (n + 1 : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith [norm_nonneg (T.adjoint * A * T)]
  have hTAT_spec : spectrum ℝ (T.adjoint * A * T) ⊆ Set.Icc 0 (2 * ‖T.adjoint * A * T‖ + 1) :=
    spectrum_subset_Icc_of_nonneg_of_norm_le hTAT0 (by linarith [norm_nonneg (T.adjoint * A * T)])
  have htend_cfc : Tendsto (fun n : ℕ ↦ cfc g ((1 + (n + 1 : ℝ)⁻¹) • (T.adjoint * A * T)))
      atTop (𝓝 (cfc g (T.adjoint * A * T))) := by
    have hcont := continuousOn_cfc (H →L[ℂ] H)
      (isCompact_Icc (a := (0 : ℝ)) (b := 2 * ‖T.adjoint * A * T‖ + 1)) g
      (hg_cont.mono Set.Icc_subset_Ici_self)
    have hlim := (hcont.continuousWithinAt ⟨hTAT0.isSelfAdjoint, hTAT_spec⟩).tendsto
    refine hlim.comp (tendsto_nhdsWithin_iff.mpr ⟨htend_arg, ?_⟩)
    exact Eventually.of_forall fun n ↦
      ⟨(smul_nonneg (by positivity) hTAT0).isSelfAdjoint, hspec_seq n⟩
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htend_cfc (Eventually.of_forall hdelta)

/-- Löwner–Heinz inequality for bounded Hilbert-space operators: if $0 \le A \le B$ and
$0 \le p \le 1$, then $A^p \le B^p$. -/
theorem rpow_le_rpow_of_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A B : H →L[ℂ] H} (hab : A ≤ B) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ha : 0 ≤ A := by cfc_tac) : A ^ p ≤ B ^ p :=
  CStarAlgebra.rpow_le_rpow_of_exponent_mem_Icc hab hp0 hp1 ha

/-- Hansen's power inequality for bounded Hilbert-space operators: if $0 \le A$, $\|T\| \le 1$,
and $0 \le p \le 1$, then $T^* A^p T \le (T^* A T)^p$. -/
theorem adjoint_mul_rpow_mul_le {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A T : H →L[ℂ] H} (hA : 0 ≤ A) (hT : ‖T‖ ≤ 1) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    T.adjoint * (A ^ p) * T ≤ (T.adjoint * A * T) ^ p := by
  have hTAT : 0 ≤ T.adjoint * A * T := by
    have h := star_left_conjugate_nonneg hA T
    rwa [star_eq_adjoint] at h
  rw [CFC.rpow_eq_cfc_real hA, CFC.rpow_eq_cfc_real hTAT]
  refine hansen_inequality hA hT (Real.continuous_rpow_const hp0).continuousOn
    (CStarAlgebra.IsOperatorMonotoneOn.rpow_Icc hp0 hp1) ?_
  simp [Real.zero_rpow_nonneg p]

end Hansen

end ContinuousLinearMap
