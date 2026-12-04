module

public import PaperLib.NumberTheory.ArithmeticInterpretability.PadeIdentity
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Archimedean and Non-Archimedean Padé Approximation Bounds for `(1 - z)^{1/5}`

Derives unified archimedean (`ℂ`) and non-archimedean (ultrametric `AbsoluteValue`) approximation
bounds for the explicit integer Padé polynomials constructed in `PadeIdentity`, using only the
finite truncation polynomial `truncFifth (2 * r) ∈ ℚ[z]`.
-/

@[expose] public section

namespace PadeApprox

open Finset Polynomial

/-! ### Coefficient and tail bounds for `padePolyP`, `padePolyQ`, and `truncFifth` -/

lemma abs_ratChoose_add_fifth_le (r k : ℕ) :
    |ratChoose ((r : ℚ) + 1 / 5) k| ≤ (2 : ℚ) ^ r := by
  rw [← ratChoose_add (r : ℚ) (1 / 5 : ℚ) k]
  calc |∑ j ∈ range (k + 1), ratChoose (r : ℚ) j * ratChoose (1 / 5 : ℚ) (k - j)|
      ≤ ∑ j ∈ range (k + 1), |ratChoose (r : ℚ) j * ratChoose (1 / 5 : ℚ) (k - j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range (k + 1), (Nat.choose r j : ℚ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, ratChoose_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
        calc (Nat.choose r j : ℚ) * |ratChoose (1 / 5 : ℚ) (k - j)|
            ≤ (Nat.choose r j : ℚ) * 1 :=
              mul_le_mul_of_nonneg_left (abs_ratChoose_fifth_le_one _) (Nat.cast_nonneg _)
          _ = (Nat.choose r j : ℚ) := mul_one _
    _ ≤ ∑ j ∈ range (r + 1), (Nat.choose r j : ℚ) := by
        by_cases hkr : k ≤ r
        · exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun x hx ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega))
            (fun _ _ _ ↦ Nat.cast_nonneg _)
        · have heq : ∑ j ∈ range (k + 1), (Nat.choose r j : ℚ) =
              ∑ j ∈ range (r + 1), (Nat.choose r j : ℚ) := by
            refine (Finset.sum_subset_zero_on_sdiff
              (fun x hx ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega))
              (fun j hj ↦ ?_) (fun _ _ ↦ rfl)).symm
            have hnot : ¬ (j < r + 1) := by
              intro hc; exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_range.mpr hc)
            simp [Nat.choose_eq_zero_of_lt (by omega : r < j)]
          exact le_of_eq heq
    _ = (2 : ℚ) ^ r := by exact_mod_cast Nat.sum_range_choose r

lemma abs_ratChoose_sub_fifth_le (r k : ℕ) :
    |ratChoose ((r : ℚ) - 1 / 5) k| ≤ (2 : ℚ) ^ r := by
  have hsub : (r : ℚ) - 1 / 5 = (r : ℚ) + (-1 / 5 : ℚ) := by ring
  rw [hsub, ← ratChoose_add (r : ℚ) (-1 / 5 : ℚ) k]
  calc |∑ j ∈ range (k + 1), ratChoose (r : ℚ) j * ratChoose (-1 / 5 : ℚ) (k - j)|
      ≤ ∑ j ∈ range (k + 1), |ratChoose (r : ℚ) j * ratChoose (-1 / 5 : ℚ) (k - j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range (k + 1), (Nat.choose r j : ℚ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, ratChoose_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
        calc (Nat.choose r j : ℚ) * |ratChoose (-1 / 5 : ℚ) (k - j)|
            ≤ (Nat.choose r j : ℚ) * 1 :=
              mul_le_mul_of_nonneg_left (abs_ratChoose_neg_fifth_le_one _) (Nat.cast_nonneg _)
          _ = (Nat.choose r j : ℚ) := mul_one _
    _ ≤ ∑ j ∈ range (r + 1), (Nat.choose r j : ℚ) := by
        by_cases hkr : k ≤ r
        · exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun x hx ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega))
            (fun _ _ _ ↦ Nat.cast_nonneg _)
        · have heq : ∑ j ∈ range (k + 1), (Nat.choose r j : ℚ) =
              ∑ j ∈ range (r + 1), (Nat.choose r j : ℚ) := by
            refine (Finset.sum_subset_zero_on_sdiff
              (fun x hx ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega))
              (fun j hj ↦ ?_) (fun _ _ ↦ rfl)).symm
            have hnot : ¬ (j < r + 1) := by
              intro hc; exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_range.mpr hc)
            simp [Nat.choose_eq_zero_of_lt (by omega : r < j)]
          exact le_of_eq heq
    _ = (2 : ℚ) ^ r := by exact_mod_cast Nat.sum_range_choose r

lemma abs_padePCoeff_le (r k : ℕ) : |(padePCoeff r k : ℝ)| ≤ (200 : ℝ) ^ r := by
  by_cases hk : k ≤ r
  · have hq : |(padePCoeff r k : ℚ)| ≤ (200 : ℚ) ^ r := by
      rw [padePCoeff_cast r k hk, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ (25 : ℚ) ^ r), Nat.abs_cast]
      have hch : (Nat.choose (2 * r - k) r : ℚ) ≤ (4 : ℚ) ^ r := by
        have h1 : Nat.choose (2 * r - k) r ≤ 2 ^ (2 * r - k) := by
          rw [← Nat.sum_range_choose (2 * r - k)]
          by_cases hr : r < 2 * r - k + 1
          · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hr)
          · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
        have h2 : 2 ^ (2 * r - k) ≤ 2 ^ (2 * r) := Nat.pow_le_pow_right (by omega) (by omega)
        have h3 : (2 : ℕ) ^ (2 * r) = 4 ^ r := by rw [pow_mul]; norm_num
        exact_mod_cast h1.trans (h2.trans_eq h3)
      calc (25 : ℚ) ^ r * |ratChoose ((r : ℚ) + 1 / 5) k| * (Nat.choose (2 * r - k) r : ℚ)
          ≤ (25 : ℚ) ^ r * (2 : ℚ) ^ r * (4 : ℚ) ^ r := by
            gcongr
            exact abs_ratChoose_add_fifth_le r k
        _ = (200 : ℚ) ^ r := by rw [← mul_pow, ← mul_pow]; norm_num
    have hr : ((|(padePCoeff r k : ℚ)| : ℚ) : ℝ) ≤ ((200 : ℚ) ^ r : ℚ) := by exact_mod_cast hq
    simpa using hr
  · simp [padePCoeff, hk]

lemma abs_padeQCoeff_le (r k : ℕ) : |(padeQCoeff r k : ℝ)| ≤ (200 : ℝ) ^ r := by
  by_cases hk : k ≤ r
  · have hq : |(padeQCoeff r k : ℚ)| ≤ (200 : ℚ) ^ r := by
      rw [padeQCoeff_cast r k hk, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ (25 : ℚ) ^ r), Nat.abs_cast]
      have hch : (Nat.choose (2 * r - k) r : ℚ) ≤ (4 : ℚ) ^ r := by
        have h1 : Nat.choose (2 * r - k) r ≤ 2 ^ (2 * r - k) := by
          rw [← Nat.sum_range_choose (2 * r - k)]
          by_cases hr : r < 2 * r - k + 1
          · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hr)
          · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
        have h2 : 2 ^ (2 * r - k) ≤ 2 ^ (2 * r) := Nat.pow_le_pow_right (by omega) (by omega)
        have h3 : (2 : ℕ) ^ (2 * r) = 4 ^ r := by rw [pow_mul]; norm_num
        exact_mod_cast h1.trans (h2.trans_eq h3)
      calc (25 : ℚ) ^ r * |ratChoose ((r : ℚ) - 1 / 5) k| * (Nat.choose (2 * r - k) r : ℚ)
          ≤ (25 : ℚ) ^ r * (2 : ℚ) ^ r * (4 : ℚ) ^ r := by
            gcongr
            exact abs_ratChoose_sub_fifth_le r k
        _ = (200 : ℚ) ^ r := by rw [← mul_pow, ← mul_pow]; norm_num
    have hr : ((|(padeQCoeff r k : ℚ)| : ℚ) : ℝ) ≤ ((200 : ℚ) ^ r : ℚ) := by exact_mod_cast hq
    simpa using hr
  · simp [padeQCoeff, hk]

private noncomputable def scaleSeries (c : ℚ) (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ c ^ n * PowerSeries.coeff n f

private lemma coeff_scaleSeries (c : ℚ) (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (scaleSeries c f) = c ^ n * PowerSeries.coeff n f :=
  PowerSeries.coeff_mk n _

private lemma scaleSeries_mul (c : ℚ) (f g : PowerSeries ℚ) :
    scaleSeries c (f * g) = scaleSeries c f * scaleSeries c g := by
  ext n
  rw [coeff_scaleSeries, PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hadd : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
  rw [coeff_scaleSeries, coeff_scaleSeries, ← hadd, pow_add]
  ring

private lemma scaleSeries_pow (c : ℚ) (f : PowerSeries ℚ) : ∀ k : ℕ,
    scaleSeries c (f ^ k) = (scaleSeries c f) ^ k
  | 0 => by
      ext n
      rw [pow_zero, pow_zero, coeff_scaleSeries, PowerSeries.coeff_one]
      split_ifs with h <;> simp [h]
  | k + 1 => by
      rw [pow_succ, pow_succ, scaleSeries_mul, scaleSeries_pow c f k]

/-- `(S_N(z))^5 - (1 - z)` vanishes in degrees `0, ..., N`. -/
lemma coeff_truncFifth_pow_five_sub_eq_zero (N m : ℕ) (hm : m ≤ N) :
    ((truncFifth N) ^ 5 - (1 - Polynomial.X)).coeff m = 0 := by
  let F : PowerSeries ℚ := scaleSeries (-1) (binomSeries (1 / 5 : ℚ))
  have hF5 : F ^ 5 = 1 - PowerSeries.X := by
    have hsc := (scaleSeries_pow (-1) (binomSeries (1 / 5 : ℚ)) 5).symm
    rw [binomSeries_fifth_pow_five] at hsc
    rw [show F ^ 5 = scaleSeries (-1) (1 + PowerSeries.X) from hsc]
    ext k
    rw [coeff_scaleSeries, map_add, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X]
    match k with
    | 0 => simp
    | 1 => simp
    | k + 2 => simp
  have hagree : ∀ k ≤ N, ((truncFifth N : Polynomial ℚ) : PowerSeries ℚ).coeff k = F.coeff k := by
    intro k hk
    rw [Polynomial.coeff_coe, coeff_truncFifth, coeff_scaleSeries, coeff_binomSeries]
    simp only [hk, ↓reduceIte]
  have hpow_agree : ∀ d : ℕ, ∀ k ≤ N,
      (((truncFifth N : Polynomial ℚ) : PowerSeries ℚ) ^ d).coeff k = (F ^ d).coeff k := by
    intro d
    induction d with
    | zero => intro k _; simp
    | succ d ih =>
        intro k hk
        rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp1 : p.1 ≤ N := by have := Finset.mem_antidiagonal.mp hp; omega
        have hp2 : p.2 ≤ N := by have := Finset.mem_antidiagonal.mp hp; omega
        rw [ih p.1 hp1, hagree p.2 hp2]
  have h1 := hpow_agree 5 m hm
  rw [← Polynomial.coe_pow, Polynomial.coeff_coe, hF5] at h1
  rw [Polynomial.coeff_sub, h1]
  have h2 : (1 - PowerSeries.X : PowerSeries ℚ).coeff m =
      (1 - Polynomial.X : Polynomial ℚ).coeff m := by
    rw [← Polynomial.coe_one, ← Polynomial.coe_X, ← Polynomial.coe_sub, Polynomial.coeff_coe]
  rw [h2, sub_self]

/-- Every coefficient `c_m` of `(S_N(z))^5` satisfies `25^m * c_m ∈ ℤ`. -/
lemma exists_int_coeff_truncFifth_pow (N : ℕ) :
    ∀ d m : ℕ, ∃ z : ℤ, (25 : ℚ) ^ m * ((truncFifth N) ^ d).coeff m = (z : ℚ) := by
  intro d
  induction d with
  | zero =>
      intro m
      rw [pow_zero, Polynomial.coeff_one]
      split_ifs with h
      · exact ⟨1, by simp [h]⟩
      · exact ⟨0, by simp⟩
  | succ d ih =>
      intro m
      rw [pow_succ, Polynomial.coeff_mul, Finset.mul_sum]
      have hterm : ∀ p ∈ Finset.antidiagonal m, ∃ z : ℤ,
          (25 : ℚ) ^ m * (((truncFifth N) ^ d).coeff p.1 * (truncFifth N).coeff p.2) = (z : ℚ) := by
        intro p hp
        have hadd : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
        obtain ⟨z1, hz1⟩ := ih p.1
        rw [coeff_truncFifth]
        split_ifs with hp2
        · obtain ⟨z2, hz2⟩ := exists_int_ratChoose_fifth p.2
          refine ⟨z1 * ((-1 : ℤ) ^ p.2 * z2), ?_⟩
          rw [← hadd, pow_add]
          push_cast
          calc (25 : ℚ) ^ p.1 * (25 : ℚ) ^ p.2 *
                (((truncFifth N) ^ d).coeff p.1 * ((-1 : ℚ) ^ p.2 * ratChoose (1 / 5 : ℚ) p.2))
              = ((25 : ℚ) ^ p.1 * ((truncFifth N) ^ d).coeff p.1) *
                ((-1 : ℚ) ^ p.2 * ((25 : ℚ) ^ p.2 * ratChoose (1 / 5 : ℚ) p.2)) := by ring
            _ = (z1 : ℚ) * ((-1 : ℚ) ^ p.2 * (z2 : ℚ)) := by rw [hz1, hz2]
        · exact ⟨0, by simp⟩
      choose f hf using hterm
      refine ⟨∑ p ∈ (Finset.antidiagonal m).attach, f p.1 p.2, ?_⟩
      rw [← Finset.sum_attach (Finset.antidiagonal m)]
      push_cast
      exact Finset.sum_congr rfl fun p _ ↦ hf p.1 p.2

/-- Every coefficient `c_m` of `(S_N(z))^d` satisfies `|c_m| ≤ (N + 1)^d`. -/
lemma abs_coeff_truncFifth_pow_le (N : ℕ) :
    ∀ d m : ℕ, |(((truncFifth N) ^ d).coeff m : ℝ)| ≤ ((N + 1 : ℝ) ^ d) := by
  intro d
  induction d with
  | zero =>
      intro m
      rw [pow_zero, pow_zero, Polynomial.coeff_one]
      split_ifs <;> norm_num
  | succ d ih =>
      intro m
      rw [pow_succ, Polynomial.coeff_mul]
      have hsub : ((Finset.antidiagonal m).filter (fun p ↦ p.2 ≤ N)).card ≤ N + 1 := by
        have hinj : ∀ p ∈ (Finset.antidiagonal m).filter (fun p ↦ p.2 ≤ N),
            ∀ q ∈ (Finset.antidiagonal m).filter (fun p ↦ p.2 ≤ N), p.2 = q.2 → p = q := by
          intro p hp q hq heq
          have hp1 : p.1 + p.2 = m := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hp).1
          have hq1 : q.1 + q.2 = m := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hq).1
          exact Prod.ext (by omega) heq
        have himg : ((Finset.antidiagonal m).filter (fun p ↦ p.2 ≤ N)).image Prod.snd ⊆
            range (N + 1) := by
          intro y hy
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2)
        calc ((Finset.antidiagonal m).filter (fun p ↦ p.2 ≤ N)).card
            = (((Finset.antidiagonal m).filter (fun p ↦ p.2 ≤ N)).image Prod.snd).card :=
              (Finset.card_image_of_injOn (fun p hp q hq h ↦ hinj p hp q hq h)).symm
          _ ≤ (range (N + 1)).card := Finset.card_le_card himg
          _ = N + 1 := Finset.card_range _
      have hfilt :
          ∑ p ∈ Finset.antidiagonal m,
            ((truncFifth N) ^ d).coeff p.1 * (truncFifth N).coeff p.2 =
          ∑ p ∈ (Finset.antidiagonal m).filter (fun p ↦ p.2 ≤ N),
            ((truncFifth N) ^ d).coeff p.1 * (truncFifth N).coeff p.2 := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_).symm
        have hgt : ¬ (p.2 ≤ N) := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hp, h⟩)
        rw [coeff_truncFifth]
        simp only [hgt, ↓reduceIte, mul_zero]
      rw [hfilt, Rat.cast_sum]
      calc |∑ p ∈ (Finset.antidiagonal m).filter (fun p ↦ p.2 ≤ N),
              ((((truncFifth N) ^ d).coeff p.1 * (truncFifth N).coeff p.2 : ℚ) : ℝ)|
          ≤ ∑ p ∈ (Finset.antidiagonal m).filter (fun p ↦ p.2 ≤ N),
              |((((truncFifth N) ^ d).coeff p.1 * (truncFifth N).coeff p.2 : ℚ) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ (Finset.antidiagonal m).filter (fun p ↦ p.2 ≤ N), (N + 1 : ℝ) ^ d := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            rw [Rat.cast_mul, abs_mul]
            have h1 := ih p.1
            have h2 : |(((truncFifth N).coeff p.2 : ℚ) : ℝ)| ≤ 1 := by
              have hp2 : p.2 ≤ N := (Finset.mem_filter.mp hp).2
              simp only [coeff_truncFifth, hp2, ↓reduceIte]
              have hq : |(-1 : ℚ) ^ p.2 * ratChoose (1 / 5 : ℚ) p.2| ≤ 1 := by
                rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
                exact abs_ratChoose_fifth_le_one p.2
              have hr : ((|(-1 : ℚ) ^ p.2 * ratChoose (1 / 5 : ℚ) p.2| : ℚ) : ℝ) ≤ (1 : ℚ) := by
                exact_mod_cast hq
              simpa using hr
            calc |(((truncFifth N) ^ d).coeff p.1 : ℝ)| * |(((truncFifth N).coeff p.2 : ℚ) : ℝ)|
                ≤ (N + 1 : ℝ) ^ d * 1 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
              _ = (N + 1 : ℝ) ^ d := mul_one _
        _ = (((Finset.antidiagonal m).filter (fun p ↦ p.2 ≤ N)).card : ℝ) * (N + 1 : ℝ) ^ d := by
            simp
        _ ≤ (N + 1 : ℝ) * (N + 1 : ℝ) ^ d := by
            gcongr
            exact_mod_cast hsub
        _ = (N + 1 : ℝ) ^ (d + 1) := by rw [pow_succ']

/-! ### Unified Archimedean and Non-Archimedean Approximation Bounds -/

/-- Helper: bound `‖aeval z f‖` in `ℂ` by summing `‖coeff m f‖ * ‖z‖^m`. -/
private lemma norm_aeval_rat_le {f : Polynomial ℚ} {z : ℂ} {D : ℕ} (hD : f.natDegree ≤ D) :
    ‖Polynomial.aeval z f‖ ≤ ∑ m ∈ range (D + 1), |(f.coeff m : ℝ)| * ‖z‖ ^ m := by
  have heq : Polynomial.aeval z f =
      ∑ m ∈ range (D + 1), ((f.coeff m : ℚ) : ℂ) * z ^ m := by
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hD)]
    simp [Algebra.smul_def]
  rw [heq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [norm_mul, norm_pow]
  have hcast : ‖((f.coeff m : ℚ) : ℂ)‖ = |(f.coeff m : ℝ)| := by
    rw [show ((f.coeff m : ℚ) : ℂ) = (((f.coeff m : ℚ) : ℝ) : ℂ) by norm_cast,
      Complex.norm_real, Real.norm_eq_abs]
  rw [hcast]

private lemma aeval_map_intCast {R : Type*} [CommRing R] [Algebra ℚ R]
    (f : Polynomial ℤ) (z : R) :
    Polynomial.aeval z (f.map (Int.castRingHom ℚ)) = Polynomial.aeval z f := by
  simp only [Polynomial.aeval_def, Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext_int _ _

/-- Archimedean Padé bound in `ℂ`: if `θ^5 * (1 - z₀) = 1 - z`, `‖z₀‖ ≤ 1/100`, `‖z‖ ≤ 1/100`,
and `‖θ - 1‖ ≤ 1/10`, then
`‖θ * p_r(z₀) - q_r(z₀)‖ ≤ 5000 ^ (r + 1) * max (‖z₀‖ ^ (2r + 1)) ‖z‖`. -/
theorem pade_approx_archimedean (r : ℕ) {z₀ z θ : ℂ}
    (hrel : θ ^ 5 * (1 - z₀) = 1 - z)
    (hz₀ : ‖z₀‖ ≤ 1 / 100) (hz : ‖z‖ ≤ 1 / 100) (hθ : ‖θ - 1‖ ≤ 1 / 10) :
    ‖θ * Polynomial.aeval z₀ (padePolyP r) - Polynomial.aeval z₀ (padePolyQ r)‖ ≤
      (5000 : ℝ) ^ (r + 1) * max (‖z₀‖ ^ (2 * r + 1)) ‖z‖ := by
  set N : ℕ := 2 * r
  let S : Polynomial ℚ := truncFifth N
  let Pq : Polynomial ℚ := (padePolyP r).map (Int.castRingHom ℚ)
  let Qq : Polynomial ℚ := (padePolyQ r).map (Int.castRingHom ℚ)
  have hPeq : Polynomial.aeval z₀ (padePolyP r) = Polynomial.aeval z₀ Pq :=
    (aeval_map_intCast (padePolyP r) z₀).symm
  have hQeq : Polynomial.aeval z₀ (padePolyQ r) = Polynomial.aeval z₀ Qq :=
    (aeval_map_intCast (padePolyQ r) z₀).symm
  rw [hPeq, hQeq]
  -- Bound 1: `‖aeval w S - 1‖ ≤ 2 * ‖w‖` for `‖w‖ ≤ 1 / 100`.
  have hS_sub_one (w : ℂ) (hw : ‖w‖ ≤ 1 / 100) : ‖Polynomial.aeval w S - 1‖ ≤ 2 * ‖w‖ := by
    have hdeg : (S - 1).natDegree ≤ N :=
      (natDegree_sub_le _ _).trans (max_le (natDegree_truncFifth_le N) (by simp))
    have h1 := norm_aeval_rat_le (f := S - 1) (z := w) hdeg
    rw [map_sub, map_one] at h1
    refine h1.trans ?_
    have h0 : (S - 1).coeff 0 = 0 := by simp [S, coeff_truncFifth]
    cases hN : N with
    | zero =>
        simp only [zero_add, range_one, sum_singleton, h0, Rat.cast_zero, abs_zero, zero_mul]
        positivity
    | succ M =>
        rw [Finset.sum_range_succ', h0, Rat.cast_zero, abs_zero, zero_mul, add_zero]
        have hsum_le :
            ∑ m ∈ range (M + 1), |((S - 1).coeff (m + 1) : ℝ)| * ‖w‖ ^ (m + 1) ≤
            ∑ m ∈ range (M + 1), (1 / 2 : ℝ) ^ m * ‖w‖ := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hcoeff : |((S - 1).coeff (m + 1) : ℝ)| ≤ 1 := by
            have hmN : m + 1 ≤ N := by have := Finset.mem_range.mp hm; omega
            simp only [S, Polynomial.coeff_sub, Polynomial.coeff_one, Nat.succ_ne_zero, ↓reduceIte,
              sub_zero, coeff_truncFifth, hmN]
            have hq : |(-1 : ℚ) ^ (m + 1) * ratChoose (1 / 5 : ℚ) (m + 1)| ≤ 1 := by
              rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
              exact abs_ratChoose_fifth_le_one _
            exact_mod_cast hq
          have hpow : ‖w‖ ^ (m + 1) ≤ (1 / 2 : ℝ) ^ m * ‖w‖ := by
            rw [pow_succ']
            have hle : ‖w‖ ^ m ≤ (1 / 2 : ℝ) ^ m :=
              pow_le_pow_left₀ (norm_nonneg w) (by linarith) m
            calc ‖w‖ * ‖w‖ ^ m = ‖w‖ ^ m * ‖w‖ := mul_comm _ _
              _ ≤ (1 / 2 : ℝ) ^ m * ‖w‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg w)
          calc |((S - 1).coeff (m + 1) : ℝ)| * ‖w‖ ^ (m + 1)
              ≤ 1 * ((1 / 2 : ℝ) ^ m * ‖w‖) := mul_le_mul hcoeff hpow (by positivity) zero_le_one
            _ = (1 / 2 : ℝ) ^ m * ‖w‖ := one_mul _
        refine hsum_le.trans ?_
        rw [← Finset.sum_mul]
        have hgeom : ∑ m ∈ range (M + 1), (1 / 2 : ℝ) ^ m ≤ 2 := by
          have hsum : ∀ n : ℕ, ∑ m ∈ range n, (1 / 2 : ℝ) ^ m = 2 - 2 * (1 / 2 : ℝ) ^ n := by
            intro n
            induction n with
            | zero => simp
            | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
          rw [hsum (M + 1)]
          have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (M + 1) := by positivity
          linarith
        exact mul_le_mul_of_nonneg_right hgeom (norm_nonneg w)
  -- Bound 2: `‖(aeval w S)^5 - (1 - w)‖ ≤ 5 * (N + 1)^6 * ‖w‖^(N + 1)` for `‖w‖ ≤ 1/100`.
  have hS_pow_tail (w : ℂ) (hw : ‖w‖ ≤ 1 / 100) :
      ‖Polynomial.aeval w S ^ 5 - (1 - w)‖ ≤
        5 * (N + 1 : ℝ) ^ 6 * ‖w‖ ^ (N + 1) := by
    let G : Polynomial ℚ := S ^ 5 - (1 - Polynomial.X)
    have hdegG : G.natDegree ≤ 5 * N + 1 := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine natDegree_pow_le.trans ?_
        have hSdeg : S.natDegree ≤ N := natDegree_truncFifth_le N
        omega
      · refine (natDegree_sub_le _ _).trans ?_
        simp
    have h1 := norm_aeval_rat_le (f := G) (z := w) hdegG
    have hev : Polynomial.aeval w G = Polynomial.aeval w S ^ 5 - (1 - w) := by
      simp [G]
    rw [hev] at h1
    refine h1.trans ?_
    have hzero : ∀ m ≤ N, G.coeff m = 0 := fun m hm ↦ coeff_truncFifth_pow_five_sub_eq_zero N m hm
    have hbound : ∀ m ∈ range (5 * N + 2),
        |(G.coeff m : ℝ)| * ‖w‖ ^ m ≤ (N + 1 : ℝ) ^ 5 * ‖w‖ ^ (N + 1) := by
      intro m _
      by_cases hm : m ≤ N
      · rw [hzero m hm, Rat.cast_zero, abs_zero, zero_mul]
        positivity
      · have hm1 : N + 1 ≤ m := by omega
        have hc : |(G.coeff m : ℝ)| ≤ (N + 1 : ℝ) ^ 5 := by
          by_cases hm_eq1 : m = 1
          · have hN0 : N = 0 := by omega
            have hS1 : S = 1 := by
              ext k
              rw [coeff_truncFifth, Polynomial.coeff_one, hN0]
              cases k <;> simp
            have hG1 : G.coeff 1 = 1 := by simp [G, hS1]
            rw [hm_eq1, hG1]
            norm_num
            exact one_le_pow₀ (by linarith)
          · have hm0 : m ≠ 0 := by omega
            have h1m : 1 ≠ m := Ne.symm hm_eq1
            have hsub : G.coeff m = (S ^ 5).coeff m := by
              simp only [G, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X,
                hm0, h1m, ↓reduceIte, sub_zero]
            rw [hsub]
            exact abs_coeff_truncFifth_pow_le N 5 m
        have hpow : ‖w‖ ^ m ≤ ‖w‖ ^ (N + 1) :=
          pow_le_pow_of_le_one (norm_nonneg w) (by linarith) hm1
        exact mul_le_mul hc hpow (by positivity) (by positivity)
    have hsum_split :
        ∑ m ∈ range (5 * N + 2), |(G.coeff m : ℝ)| * ‖w‖ ^ m =
        ∑ m ∈ (range (5 * N + 2)).filter (fun m ↦ N + 1 ≤ m), |(G.coeff m : ℝ)| * ‖w‖ ^ m := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot ↦ ?_).symm
      have hle : m ≤ N := by
        have : ¬ (N + 1 ≤ m) := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hm, h⟩)
        omega
      rw [hzero m hle, Rat.cast_zero, abs_zero, zero_mul]
    rw [hsum_split]
    have hcard : ((range (5 * N + 2)).filter (fun m ↦ N + 1 ≤ m)).card ≤ 5 * (N + 1) := by
      have hsub : (range (5 * N + 2)).filter (fun m ↦ N + 1 ≤ m) ⊆
          Finset.Ico (N + 1) (5 * N + 2) := by
        intro m hm
        exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hm).2,
          Finset.mem_range.mp (Finset.mem_filter.mp hm).1⟩
      calc ((range (5 * N + 2)).filter (fun m ↦ N + 1 ≤ m)).card
          ≤ (Finset.Ico (N + 1) (5 * N + 2)).card := Finset.card_le_card hsub
        _ = 5 * N + 2 - (N + 1) := Nat.card_Ico _ _
        _ ≤ 5 * (N + 1) := by omega
    calc ∑ m ∈ (range (5 * N + 2)).filter (fun m ↦ N + 1 ≤ m), |(G.coeff m : ℝ)| * ‖w‖ ^ m
        ≤ ∑ _m ∈ (range (5 * N + 2)).filter (fun m ↦ N + 1 ≤ m),
            (N + 1 : ℝ) ^ 5 * ‖w‖ ^ (N + 1) :=
          Finset.sum_le_sum fun m hm ↦ hbound m (Finset.mem_filter.mp hm).1
      _ = (((range (5 * N + 2)).filter (fun m ↦ N + 1 ≤ m)).card : ℝ) *
            ((N + 1 : ℝ) ^ 5 * ‖w‖ ^ (N + 1)) := by simp
      _ ≤ (5 * (N + 1 : ℝ)) * ((N + 1 : ℝ) ^ 5 * ‖w‖ ^ (N + 1)) := by
          gcongr
          exact_mod_cast hcard
      _ = 5 * (N + 1 : ℝ) ^ 6 * ‖w‖ ^ (N + 1) := by ring
  -- Bound 3: `‖θ * S(z₀) - 1‖` via `(θ S(z₀))^5 - S(z)^5 = (θ S(z₀) - S(z)) * U` with `‖U‖ ≥ 1`.
  let a : ℂ := θ * Polynomial.aeval z₀ S
  let b : ℂ := Polynomial.aeval z S
  have hθ_norm : ‖θ‖ ≤ 11 / 10 := by
    have := norm_sub_norm_le θ 1
    rw [norm_one] at this
    linarith
  have ha1 : ‖a - 1‖ ≤ 1 / 8 := by
    have hsplit : a - 1 = (θ - 1) + θ * (Polynomial.aeval z₀ S - 1) := by ring
    rw [hsplit]
    have hSz0 := hS_sub_one z₀ hz₀
    calc ‖(θ - 1) + θ * (Polynomial.aeval z₀ S - 1)‖
        ≤ ‖θ - 1‖ + ‖θ‖ * ‖Polynomial.aeval z₀ S - 1‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ 1 / 10 + (11 / 10) * (2 * (1 / 100)) := by gcongr; linarith
      _ ≤ 1 / 8 := by norm_num
  have hb1 : ‖b - 1‖ ≤ 1 / 8 := by
    have := hS_sub_one z hz
    linarith
  have ha_norm : ‖a‖ ≤ 9 / 8 := by
    have := norm_sub_norm_le a 1
    rw [norm_one] at this
    linarith
  have hb_norm : ‖b‖ ≤ 9 / 8 := by
    have := norm_sub_norm_le b 1
    rw [norm_one] at this
    linarith
  let U : ℂ := a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4
  have hfac : a ^ 5 - b ^ 5 = (a - b) * U := by
    simp only [U]
    ring
  have hU_ge : (1 : ℝ) ≤ ‖U‖ := by
    have hpow_sub (x : ℂ) (hx : ‖x - 1‖ ≤ 1 / 8) (hxn : ‖x‖ ≤ 9 / 8) : ∀ k : ℕ,
        ‖x ^ k - 1‖ ≤ (9 / 8 : ℝ) ^ k - 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [pow_succ, show x ^ k * x - 1 = (x ^ k - 1) * x + (x - 1) by ring]
          calc ‖(x ^ k - 1) * x + (x - 1)‖
              ≤ ‖x ^ k - 1‖ * ‖x‖ + ‖x - 1‖ := (norm_add_le _ _).trans (by rw [norm_mul])
            _ ≤ ((9 / 8 : ℝ) ^ k - 1) * (9 / 8) + 1 / 8 := by
                have hnonneg : 0 ≤ (9 / 8 : ℝ) ^ k - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
                have hstep := mul_le_mul ih hxn (norm_nonneg x) hnonneg
                linarith
            _ = (9 / 8 : ℝ) ^ (k + 1) - 1 := by rw [pow_succ]; ring
    have hterm_le (i j : ℕ) (hij : i + j = 4) : ‖a ^ i * b ^ j - 1‖ ≤ 4 / 5 := by
      rw [show a ^ i * b ^ j - 1 = (a ^ i - 1) * b ^ j + (b ^ j - 1) by ring]
      have hai := hpow_sub a ha1 ha_norm i
      have hbj := hpow_sub b hb1 hb_norm j
      have hbn : ‖b ^ j‖ ≤ (9 / 8 : ℝ) ^ j := by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg b) hb_norm j
      have hnonneg : 0 ≤ (9 / 8 : ℝ) ^ i - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
      calc ‖(a ^ i - 1) * b ^ j + (b ^ j - 1)‖
          ≤ ‖a ^ i - 1‖ * ‖b ^ j‖ + ‖b ^ j - 1‖ := (norm_add_le _ _).trans (by rw [norm_mul])
        _ ≤ ((9 / 8 : ℝ) ^ i - 1) * (9 / 8 : ℝ) ^ j + ((9 / 8 : ℝ) ^ j - 1) := by
            have := mul_le_mul hai hbn (norm_nonneg _) hnonneg
            linarith
        _ = (9 / 8 : ℝ) ^ (i + j) - 1 := by rw [pow_add]; ring
        _ = (9 / 8 : ℝ) ^ 4 - 1 := by rw [hij]
        _ ≤ 4 / 5 := by norm_num
    have hU5 : ‖U - 5‖ ≤ 4 := by
      have hdiff : U - 5 =
          (a ^ 4 - 1) + (a ^ 3 * b - 1) + (a ^ 2 * b ^ 2 - 1) + (a * b ^ 3 - 1) + (b ^ 4 - 1) := by
        simp only [U]; ring
      rw [hdiff]
      have t4 := hterm_le 4 0 rfl
      have t3 := hterm_le 3 1 rfl
      have t2 := hterm_le 2 2 rfl
      have t1 := hterm_le 1 3 rfl
      have t0 := hterm_le 0 4 rfl
      simp only [pow_zero, pow_one, mul_one, one_mul] at t4 t3 t2 t1 t0
      linarith [norm_add_le ((a ^ 4 - 1) + (a ^ 3 * b - 1) + (a ^ 2 * b ^ 2 - 1) + (a * b ^ 3 - 1))
          (b ^ 4 - 1),
        norm_add_le ((a ^ 4 - 1) + (a ^ 3 * b - 1) + (a ^ 2 * b ^ 2 - 1)) (a * b ^ 3 - 1),
        norm_add_le ((a ^ 4 - 1) + (a ^ 3 * b - 1)) (a ^ 2 * b ^ 2 - 1),
        norm_add_le (a ^ 4 - 1) (a ^ 3 * b - 1)]
    have h5 : (5 : ℝ) = ‖(5 : ℂ)‖ := by norm_num
    have := norm_sub_norm_le (5 : ℂ) U
    rw [norm_sub_rev] at this
    linarith
  have hab_pow : a ^ 5 - b ^ 5 =
      θ ^ 5 * (Polynomial.aeval z₀ S ^ 5 - (1 - z₀)) - (Polynomial.aeval z S ^ 5 - (1 - z)) := by
    simp only [a, b, mul_pow]
    linear_combination hrel
  have hab_le : ‖a - b‖ ≤ 20 * (N + 1 : ℝ) ^ 6 * max (‖z₀‖ ^ (N + 1)) ‖z‖ := by
    have hmul_le : ‖a - b‖ ≤ ‖a ^ 5 - b ^ 5‖ := by
      have h1 : ‖a - b‖ * 1 ≤ ‖a - b‖ * ‖U‖ :=
        mul_le_mul_of_nonneg_left hU_ge (norm_nonneg _)
      rw [mul_one, ← norm_mul, ← hfac] at h1
      exact h1
    refine hmul_le.trans ?_
    rw [hab_pow]
    have hθ5 : ‖θ ^ 5‖ ≤ 2 := by
      rw [norm_pow]
      calc ‖θ‖ ^ 5 ≤ (11 / 10 : ℝ) ^ 5 := pow_le_pow_left₀ (norm_nonneg θ) hθ_norm 5
        _ ≤ 2 := by norm_num
    have hz_pow : ‖z‖ ^ (N + 1) ≤ ‖z‖ := by
      have h1 : ‖z‖ ^ (N + 1) ≤ ‖z‖ ^ 1 :=
        pow_le_pow_of_le_one (norm_nonneg z) (by linarith) (Nat.succ_pos N)
      simpa using h1
    have ht0 := hS_pow_tail z₀ hz₀
    have ht1 := hS_pow_tail z hz
    calc ‖θ ^ 5 * (Polynomial.aeval z₀ S ^ 5 - (1 - z₀)) - (Polynomial.aeval z S ^ 5 - (1 - z))‖
        ≤ ‖θ ^ 5‖ * ‖Polynomial.aeval z₀ S ^ 5 - (1 - z₀)‖ +
            ‖Polynomial.aeval z S ^ 5 - (1 - z)‖ := by
          exact (norm_sub_le _ _).trans (by rw [norm_mul])
      _ ≤ 2 * (5 * (N + 1 : ℝ) ^ 6 * ‖z₀‖ ^ (N + 1)) +
            5 * (N + 1 : ℝ) ^ 6 * ‖z‖ ^ (N + 1) := by gcongr
      _ ≤ 10 * (N + 1 : ℝ) ^ 6 * max (‖z₀‖ ^ (N + 1)) ‖z‖ +
            5 * (N + 1 : ℝ) ^ 6 * max (‖z₀‖ ^ (N + 1)) ‖z‖ := by
          have h1 : ‖z₀‖ ^ (N + 1) ≤ max (‖z₀‖ ^ (N + 1)) ‖z‖ := le_max_left _ _
          have h2 : ‖z‖ ^ (N + 1) ≤ max (‖z₀‖ ^ (N + 1)) ‖z‖ := hz_pow.trans (le_max_right _ _)
          have hpos : 0 ≤ (N + 1 : ℝ) ^ 6 := by positivity
          nlinarith
      _ ≤ 20 * (N + 1 : ℝ) ^ 6 * max (‖z₀‖ ^ (N + 1)) ‖z‖ := by
          have : 0 ≤ (N + 1 : ℝ) ^ 6 * max (‖z₀‖ ^ (N + 1)) ‖z‖ :=
            mul_nonneg (by positivity) (le_trans (norm_nonneg z) (le_max_right _ _))
          linarith
  have ha_sub_one_le : ‖a - 1‖ ≤ 22 * (N + 1 : ℝ) ^ 6 * max (‖z₀‖ ^ (N + 1)) ‖z‖ := by
    rw [show a - 1 = (a - b) + (b - 1) by ring]
    have hb_le : ‖b - 1‖ ≤ 2 * max (‖z₀‖ ^ (N + 1)) ‖z‖ :=
      (hS_sub_one z hz).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two)
    have h1le : (1 : ℝ) ≤ (N + 1 : ℝ) ^ 6 := one_le_pow₀ (by linarith)
    have hmax0 : 0 ≤ max (‖z₀‖ ^ (N + 1)) ‖z‖ := le_trans (norm_nonneg z) (le_max_right _ _)
    calc ‖(a - b) + (b - 1)‖ ≤ ‖a - b‖ + ‖b - 1‖ := norm_add_le _ _
      _ ≤ 20 * (N + 1 : ℝ) ^ 6 * max (‖z₀‖ ^ (N + 1)) ‖z‖ + 2 * max (‖z₀‖ ^ (N + 1)) ‖z‖ := by
          linarith
      _ ≤ 22 * (N + 1 : ℝ) ^ 6 * max (‖z₀‖ ^ (N + 1)) ‖z‖ := by nlinarith
  -- Bound 4: `‖aeval z₀ Qq‖ ≤ (r + 1) * 200^r` and `‖aeval z₀ (Pq - S * Qq)‖` tail bound.
  have hQ_le : ‖Polynomial.aeval z₀ Qq‖ ≤ (r + 1 : ℝ) * (200 : ℝ) ^ r := by
    have hdegQ : Qq.natDegree ≤ r := natDegree_map_le.trans (natDegree_padePolyQ_le r)
    refine (norm_aeval_rat_le hdegQ).trans ?_
    calc ∑ m ∈ range (r + 1), |(Qq.coeff m : ℝ)| * ‖z₀‖ ^ m
        ≤ ∑ _m ∈ range (r + 1), (200 : ℝ) ^ r := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          have hc : |(Qq.coeff m : ℝ)| ≤ (200 : ℝ) ^ r := by
            simp only [Qq, Polynomial.coeff_map, coeff_padePolyQ, eq_intCast, Rat.cast_intCast]
            exact abs_padeQCoeff_le r m
          have hp : ‖z₀‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg z₀) (by linarith)
          calc |(Qq.coeff m : ℝ)| * ‖z₀‖ ^ m ≤ (200 : ℝ) ^ r * 1 :=
                mul_le_mul hc hp (by positivity) (by positivity)
            _ = (200 : ℝ) ^ r := mul_one _
      _ = (r + 1 : ℝ) * (200 : ℝ) ^ r := by simp
  have hrem_le : ‖Polynomial.aeval z₀ Pq - Polynomial.aeval z₀ S * Polynomial.aeval z₀ Qq‖ ≤
      (r + 1 : ℝ) ^ 2 * (200 : ℝ) ^ r * ‖z₀‖ ^ (N + 1) := by
    let R : Polynomial ℚ := Pq - S * Qq
    have hdegR : R.natDegree ≤ 3 * r := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_map_le.trans (natDegree_padePolyP_le r)).trans (by omega)
      · refine natDegree_mul_le.trans ?_
        have h1 : S.natDegree ≤ N := natDegree_truncFifth_le N
        have h2 : Qq.natDegree ≤ r := natDegree_map_le.trans (natDegree_padePolyQ_le r)
        omega
    have h1 := norm_aeval_rat_le (f := R) (z := z₀) hdegR
    have hev : Polynomial.aeval z₀ R =
        Polynomial.aeval z₀ Pq - Polynomial.aeval z₀ S * Polynomial.aeval z₀ Qq := by
      simp [R]
    rw [hev] at h1
    refine h1.trans ?_
    have hzero : ∀ m ≤ N, R.coeff m = 0 := fun m hm ↦ coeff_pade_sub_truncFifth_mul_eq_zero r m hm
    have hsum_split :
        ∑ m ∈ range (3 * r + 1), |(R.coeff m : ℝ)| * ‖z₀‖ ^ m =
        ∑ m ∈ (range (3 * r + 1)).filter (fun m ↦ N + 1 ≤ m), |(R.coeff m : ℝ)| * ‖z₀‖ ^ m := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot ↦ ?_).symm
      have hle : m ≤ N := by
        have : ¬ (N + 1 ≤ m) := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hm, h⟩)
        omega
      rw [hzero m hle, Rat.cast_zero, abs_zero, zero_mul]
    rw [hsum_split]
    have hcoeffR : ∀ m, N + 1 ≤ m → |(R.coeff m : ℝ)| ≤ (r + 1 : ℝ) * (200 : ℝ) ^ r := by
      intro m hm
      have hmr : ¬ m ≤ r := by dsimp only [N] at hm; omega
      have hP0 : Pq.coeff m = 0 := by
        simp only [Pq, Polynomial.coeff_map, coeff_padePolyP, padePCoeff_of_not_le hmr, map_zero]
      rw [show R.coeff m = -(S * Qq).coeff m by simp [R, hP0], Rat.cast_neg, abs_neg,
        Polynomial.coeff_mul, Rat.cast_sum]
      have hfilt :
          ∑ p ∈ Finset.antidiagonal m, ((S.coeff p.1 * Qq.coeff p.2 : ℚ) : ℝ) =
          ∑ p ∈ (Finset.antidiagonal m).filter (fun p ↦ p.2 ≤ r),
            ((S.coeff p.1 * Qq.coeff p.2 : ℚ) : ℝ) := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_).symm
        have hgt : ¬ (p.2 ≤ r) := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hp, h⟩)
        simp [Qq, Polynomial.coeff_map, coeff_padePolyQ, padeQCoeff_of_not_le hgt]
      rw [hfilt]
      have hcard : ((Finset.antidiagonal m).filter (fun p ↦ p.2 ≤ r)).card ≤ r + 1 := by
        have himg : ((Finset.antidiagonal m).filter (fun p ↦ p.2 ≤ r)).image Prod.snd ⊆
            range (r + 1) := by
          intro y hy
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2)
        have hinj : Set.InjOn Prod.snd
            ((Finset.antidiagonal m).filter (fun p ↦ p.2 ≤ r) : Set (ℕ × ℕ)) := by
          intro p hp q hq heq
          have hp1 : p.1 + p.2 = m := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hp).1
          have hq1 : q.1 + q.2 = m := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hq).1
          exact Prod.ext (by omega) heq
        calc ((Finset.antidiagonal m).filter (fun p ↦ p.2 ≤ r)).card
            = (((Finset.antidiagonal m).filter (fun p ↦ p.2 ≤ r)).image Prod.snd).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (range (r + 1)).card := Finset.card_le_card himg
          _ = r + 1 := Finset.card_range _
      calc |∑ p ∈ (Finset.antidiagonal m).filter (fun p ↦ p.2 ≤ r),
              ((S.coeff p.1 * Qq.coeff p.2 : ℚ) : ℝ)|
          ≤ ∑ p ∈ (Finset.antidiagonal m).filter (fun p ↦ p.2 ≤ r),
              |((S.coeff p.1 * Qq.coeff p.2 : ℚ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ (Finset.antidiagonal m).filter (fun p ↦ p.2 ≤ r), (200 : ℝ) ^ r := by
            refine Finset.sum_le_sum fun p _ ↦ ?_
            rw [Rat.cast_mul, abs_mul]
            have hS1 : |(S.coeff p.1 : ℝ)| ≤ 1 := by
              rw [coeff_truncFifth]
              split_ifs
              · have hq : |(-1 : ℚ) ^ p.1 * ratChoose (1 / 5 : ℚ) p.1| ≤ 1 := by
                  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
                  exact abs_ratChoose_fifth_le_one _
                exact_mod_cast hq
              · simp
            have hQ1 : |(Qq.coeff p.2 : ℝ)| ≤ (200 : ℝ) ^ r := by
              simp only [Qq, Polynomial.coeff_map, coeff_padePolyQ, eq_intCast, Rat.cast_intCast]
              exact abs_padeQCoeff_le r p.2
            calc |(S.coeff p.1 : ℝ)| * |(Qq.coeff p.2 : ℝ)| ≤ 1 * (200 : ℝ) ^ r :=
                  mul_le_mul hS1 hQ1 (abs_nonneg _) zero_le_one
              _ = (200 : ℝ) ^ r := one_mul _
        _ = (((Finset.antidiagonal m).filter (fun p ↦ p.2 ≤ r)).card : ℝ) * (200 : ℝ) ^ r := by
            simp
        _ ≤ (r + 1 : ℝ) * (200 : ℝ) ^ r := by
            gcongr
            exact_mod_cast hcard
    have hcardR : ((range (3 * r + 1)).filter (fun m ↦ N + 1 ≤ m)).card ≤ r + 1 := by
      have hsub : (range (3 * r + 1)).filter (fun m ↦ N + 1 ≤ m) ⊆
          Finset.Ico (N + 1) (3 * r + 1) := by
        intro m hm
        exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hm).2,
          Finset.mem_range.mp (Finset.mem_filter.mp hm).1⟩
      calc ((range (3 * r + 1)).filter (fun m ↦ N + 1 ≤ m)).card
          ≤ (Finset.Ico (N + 1) (3 * r + 1)).card := Finset.card_le_card hsub
        _ = 3 * r + 1 - (N + 1) := Nat.card_Ico _ _
        _ ≤ r + 1 := by omega
    calc ∑ m ∈ (range (3 * r + 1)).filter (fun m ↦ N + 1 ≤ m), |(R.coeff m : ℝ)| * ‖z₀‖ ^ m
        ≤ ∑ _m ∈ (range (3 * r + 1)).filter (fun m ↦ N + 1 ≤ m),
            (r + 1 : ℝ) * (200 : ℝ) ^ r * ‖z₀‖ ^ (N + 1) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hm1 : N + 1 ≤ m := (Finset.mem_filter.mp hm).2
          have hp : ‖z₀‖ ^ m ≤ ‖z₀‖ ^ (N + 1) :=
            pow_le_pow_of_le_one (norm_nonneg z₀) (by linarith) hm1
          exact mul_le_mul (hcoeffR m hm1) hp (by positivity) (by positivity)
      _ = (((range (3 * r + 1)).filter (fun m ↦ N + 1 ≤ m)).card : ℝ) *
            ((r + 1 : ℝ) * (200 : ℝ) ^ r * ‖z₀‖ ^ (N + 1)) := by simp
      _ ≤ (r + 1 : ℝ) * ((r + 1 : ℝ) * (200 : ℝ) ^ r * ‖z₀‖ ^ (N + 1)) := by
          gcongr
          exact_mod_cast hcardR
      _ = (r + 1 : ℝ) ^ 2 * (200 : ℝ) ^ r * ‖z₀‖ ^ (N + 1) := by ring
  -- Combine via `θ P - Q = θ (P - S Q) + (a - 1) Q`.
  have hcomb : θ * Polynomial.aeval z₀ Pq - Polynomial.aeval z₀ Qq =
      θ * (Polynomial.aeval z₀ Pq - Polynomial.aeval z₀ S * Polynomial.aeval z₀ Qq) +
      (a - 1) * Polynomial.aeval z₀ Qq := by
    simp only [a]; ring
  rw [hcomb]
  have hmax0 : 0 ≤ max (‖z₀‖ ^ (2 * r + 1)) ‖z‖ := le_trans (norm_nonneg z) (le_max_right _ _)
  have hconst_le : (11 / 10 : ℝ) * (r + 1 : ℝ) ^ 2 * (200 : ℝ) ^ r +
      22 * (2 * r + 1 : ℝ) ^ 6 * (r + 1 : ℝ) * (200 : ℝ) ^ r ≤ (5000 : ℝ) ^ (r + 1) := by
    have hpoly : (11 / 10 : ℝ) * (r + 1 : ℝ) ^ 2 + 22 * ((2 * r + 1 : ℝ) ^ 6 * (r + 1 : ℝ)) ≤
        5000 * (25 : ℝ) ^ r := by
      have hbound : ∀ k : ℕ, ((2 * k + 1 : ℝ) ^ 6 * (k + 1 : ℝ)) ≤ 200 * (25 : ℝ) ^ k := by
        intro k
        match k with
        | 0 => norm_num
        | 1 => norm_num
        | n + 2 =>
            induction n with
            | zero => norm_num
            | succ n ih =>
                have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
                have h1 : (2 * ((n + 1 + 2 : ℕ) : ℝ) + 1) ≤
                    (7 / 5 : ℝ) * (2 * ((n + 2 : ℕ) : ℝ) + 1) := by push_cast; linarith
                have h2 : (((n + 1 + 2 : ℕ) : ℝ) + 1) ≤
                    (4 / 3 : ℝ) * (((n + 2 : ℕ) : ℝ) + 1) := by push_cast; linarith
                have h1p : (2 * ((n + 1 + 2 : ℕ) : ℝ) + 1) ^ 6 ≤
                    ((7 / 5 : ℝ) * (2 * ((n + 2 : ℕ) : ℝ) + 1)) ^ 6 :=
                  pow_le_pow_left₀ (by positivity) h1 6
                have hstep : (2 * ((n + 1 + 2 : ℕ) : ℝ) + 1) ^ 6 * (((n + 1 + 2 : ℕ) : ℝ) + 1) ≤
                    25 * ((2 * ((n + 2 : ℕ) : ℝ) + 1) ^ 6 * (((n + 2 : ℕ) : ℝ) + 1)) := by
                  calc (2 * ((n + 1 + 2 : ℕ) : ℝ) + 1) ^ 6 * (((n + 1 + 2 : ℕ) : ℝ) + 1)
                      ≤ ((7 / 5 : ℝ) * (2 * ((n + 2 : ℕ) : ℝ) + 1)) ^ 6 *
                          ((4 / 3 : ℝ) * (((n + 2 : ℕ) : ℝ) + 1)) :=
                        mul_le_mul h1p h2 (by positivity) (by positivity)
                    _ = ((7 / 5 : ℝ) ^ 6 * (4 / 3 : ℝ)) *
                          ((2 * ((n + 2 : ℕ) : ℝ) + 1) ^ 6 * (((n + 2 : ℕ) : ℝ) + 1)) := by
                        rw [mul_pow]; ring
                    _ ≤ 25 * ((2 * ((n + 2 : ℕ) : ℝ) + 1) ^ 6 * (((n + 2 : ℕ) : ℝ) + 1)) := by
                        gcongr; norm_num
                calc (2 * ((n + 1 + 2 : ℕ) : ℝ) + 1) ^ 6 * (((n + 1 + 2 : ℕ) : ℝ) + 1)
                    ≤ 25 * ((2 * ((n + 2 : ℕ) : ℝ) + 1) ^ 6 * (((n + 2 : ℕ) : ℝ) + 1)) := hstep
                  _ ≤ 25 * (200 * (25 : ℝ) ^ (n + 2)) := by gcongr
                  _ = 200 * (25 : ℝ) ^ (n + 1 + 2) := by
                      rw [show n + 1 + 2 = (n + 2) + 1 by omega, pow_succ']; ring
      have hb := hbound r
      have hsq : (r + 1 : ℝ) ^ 2 ≤ (2 * r + 1 : ℝ) ^ 6 * (r + 1 : ℝ) := by
        have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        have hle1 : (r + 1 : ℝ) ≤ (2 * r + 1 : ℝ) := by linarith
        have h1le : (1 : ℝ) ≤ (2 * r + 1 : ℝ) := by linarith
        have hle6 : (2 * r + 1 : ℝ) ≤ (2 * r + 1 : ℝ) ^ 6 := by
          calc (2 * r + 1 : ℝ) = (2 * r + 1 : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (2 * r + 1 : ℝ) ^ 6 := pow_le_pow_right₀ h1le (by omega)
        nlinarith
      have h25 : (0 : ℝ) ≤ (25 : ℝ) ^ r := by positivity
      linarith
    calc (11 / 10 : ℝ) * (r + 1 : ℝ) ^ 2 * (200 : ℝ) ^ r +
          22 * (2 * r + 1 : ℝ) ^ 6 * (r + 1 : ℝ) * (200 : ℝ) ^ r
        = ((11 / 10 : ℝ) * (r + 1 : ℝ) ^ 2 + 22 * ((2 * r + 1 : ℝ) ^ 6 * (r + 1 : ℝ))) *
            (200 : ℝ) ^ r := by ring
      _ ≤ (5000 * (25 : ℝ) ^ r) * (200 : ℝ) ^ r := by gcongr
      _ = 5000 * (25 * 200 : ℝ) ^ r := by rw [mul_pow]; ring
      _ = (5000 : ℝ) ^ (r + 1) := by rw [pow_succ']; norm_num
  dsimp only [N] at hrem_le ha_sub_one_le
  push_cast at ha_sub_one_le
  calc ‖θ * (Polynomial.aeval z₀ Pq - Polynomial.aeval z₀ S * Polynomial.aeval z₀ Qq) +
          (a - 1) * Polynomial.aeval z₀ Qq‖
      ≤ ‖θ‖ * ‖Polynomial.aeval z₀ Pq - Polynomial.aeval z₀ S * Polynomial.aeval z₀ Qq‖ +
          ‖a - 1‖ * ‖Polynomial.aeval z₀ Qq‖ :=
        (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
    _ ≤ (11 / 10) * ((r + 1 : ℝ) ^ 2 * (200 : ℝ) ^ r * ‖z₀‖ ^ (2 * r + 1)) +
          (22 * (2 * r + 1 : ℝ) ^ 6 * max (‖z₀‖ ^ (2 * r + 1)) ‖z‖) *
            ((r + 1 : ℝ) * (200 : ℝ) ^ r) := by gcongr
    _ ≤ ((11 / 10 : ℝ) * (r + 1 : ℝ) ^ 2 * (200 : ℝ) ^ r +
          22 * (2 * r + 1 : ℝ) ^ 6 * (r + 1 : ℝ) * (200 : ℝ) ^ r) *
          max (‖z₀‖ ^ (2 * r + 1)) ‖z‖ := by
        have h1 : ‖z₀‖ ^ (2 * r + 1) ≤ max (‖z₀‖ ^ (2 * r + 1)) ‖z‖ := le_max_left _ _
        have hpos : 0 ≤ (11 / 10 : ℝ) * (r + 1 : ℝ) ^ 2 * (200 : ℝ) ^ r := by positivity
        nlinarith
    _ ≤ (5000 : ℝ) ^ (r + 1) * max (‖z₀‖ ^ (2 * r + 1)) ‖z‖ := by gcongr

/-- Ultrametric helper: a finite sum in a non-archimedean absolute value is bounded by `B` if every
summand is bounded by `B` (for `B ≥ 0`). -/
private lemma abv_sum_le_of_nonarch {K : Type*} [Field K] {v : AbsoluteValue K ℝ}
    (hna : ∀ x y : K, v (x + y) ≤ max (v x) (v y))
    {ι : Type*} (s : Finset ι) (f : ι → K) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i ∈ s, v (f i) ≤ B) : v (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hna _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- Ultrametric helper: every integer cast has absolute value `≤ 1`. -/
private lemma abv_intCast_le_one {K : Type*} [Field K] {v : AbsoluteValue K ℝ}
    (hna : ∀ x y : K, v (x + y) ≤ max (v x) (v y)) (z : ℤ) : v (z : K) ≤ 1 := by
  have hnat : ∀ n : ℕ, v (n : K) ≤ 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Nat.cast_succ]
        exact (hna _ _).trans (max_le ih (by simp))
  cases z with
  | ofNat n => simpa using hnat n
  | negSucc n =>
      rw [Int.cast_negSucc, v.map_neg]
      simpa using hnat (n + 1)

/-- Non-archimedean Padé bound for any ultrametric absolute value `v` on a characteristic-`0` field
`K`: if `θ^5 * (1 - z₀) = 1 - z`, `v z₀ ≤ (1 / 2) * (v 5)^4`, `v z ≤ (1 / 2) * (v 5)^4`, and
`v (θ - 1) ≤ (1 / 2) * (v 5)^2`, then
`v (θ * p_r(z₀) - q_r(z₀)) ≤ ((v 5)⁻¹) ^ (4 * r + 3) * max ((v z₀) ^ (2r + 1)) (v z)`. -/
theorem pade_approx_nonarchimedean {K : Type*} [Field K] [CharZero K]
    (v : AbsoluteValue K ℝ) (hna : ∀ x y : K, v (x + y) ≤ max (v x) (v y))
    (r : ℕ) {z₀ z θ : K}
    (hrel : θ ^ 5 * (1 - z₀) = 1 - z)
    (hz₀ : v z₀ ≤ (1 / 2) * (v 5) ^ 4)
    (hz : v z ≤ (1 / 2) * (v 5) ^ 4)
    (hθ : v (θ - 1) ≤ (1 / 2) * (v 5) ^ 2) :
    v (θ * Polynomial.aeval z₀ (padePolyP r) - Polynomial.aeval z₀ (padePolyQ r)) ≤
      ((v 5)⁻¹) ^ (4 * r + 3) * max (v z₀ ^ (2 * r + 1)) (v z) := by
  set N : ℕ := 2 * r
  let S : Polynomial ℚ := truncFifth N
  let Pq : Polynomial ℚ := (padePolyP r).map (Int.castRingHom ℚ)
  let Qq : Polynomial ℚ := (padePolyQ r).map (Int.castRingHom ℚ)
  have hPeq : Polynomial.aeval z₀ (padePolyP r) = Polynomial.aeval z₀ Pq :=
    (aeval_map_intCast (padePolyP r) z₀).symm
  have hQeq : Polynomial.aeval z₀ (padePolyQ r) = Polynomial.aeval z₀ Qq :=
    (aeval_map_intCast (padePolyQ r) z₀).symm
  rw [hPeq, hQeq]
  have hv5_pos : 0 < v 5 := v.pos (by norm_num)
  have hv5_le : v 5 ≤ 1 := by simpa using abv_intCast_le_one hna 5
  have hv5_inv_ge : (1 : ℝ) ≤ (v 5)⁻¹ := one_le_inv₀ hv5_pos |>.mpr hv5_le
  have hv25 : v 25 = (v 5) ^ 2 := by
    rw [show (25 : K) = 5 ^ 2 by norm_num, map_pow]
  have hsub_na (x y : K) : v (x - y) ≤ max (v x) (v y) := by
    rw [sub_eq_add_neg]
    exact (hna x (-y)).trans (by rw [v.map_neg])
  -- Helper: if `(25:ℚ)^m * q = (c:ℤ)`, then `v (q : K) ≤ (v 5)^(-2m)`.
  have hrat_bound (q : ℚ) (m : ℕ) (hint : ∃ c : ℤ, (25 : ℚ) ^ m * q = (c : ℚ)) :
      v (q : K) ≤ ((v 5)⁻¹) ^ (2 * m) := by
    obtain ⟨c, hc⟩ := hint
    have hK : (25 : K) ^ m * (q : K) = (c : K) := by
      have := congrArg (algebraMap ℚ K) hc
      simpa using this
    have hv := congrArg v hK
    rw [map_mul, map_pow, hv25, ← pow_mul] at hv
    have hle : v 5 ^ (2 * m) * v (q : K) ≤ 1 := hv.le.trans (abv_intCast_le_one hna c)
    rw [inv_pow]
    have hdiv := (le_inv_mul_iff₀ (pow_pos hv5_pos (2 * m))).mpr hle
    simpa using hdiv
  -- Helper: `v (aeval w f)` when `f` has degree `≤ D`.
  have haeval_le {f : Polynomial ℚ} {w : K} {D : ℕ} {B : ℝ} (hB : 0 ≤ B)
      (hD : f.natDegree ≤ D) (hm : ∀ m ∈ range (D + 1), v ((f.coeff m : ℚ) : K) * v w ^ m ≤ B) :
      v (Polynomial.aeval w f) ≤ B := by
    have heq : Polynomial.aeval w f = ∑ m ∈ range (D + 1), ((f.coeff m : ℚ) : K) * w ^ m := by
      rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hD)]
      simp [Algebra.smul_def]
    rw [heq]
    refine abv_sum_le_of_nonarch hna _ _ hB fun m hmem ↦ ?_
    rw [map_mul, map_pow]
    exact hm m hmem
  have hz₀_le4 : v z₀ ≤ (v 5) ^ 4 := by linarith [pow_nonneg (v.nonneg 5) 4]
  have hz_le4 : v z ≤ (v 5) ^ 4 := by linarith [pow_nonneg (v.nonneg 5) 4]
  have hz₀_le1 : v z₀ ≤ 1 := hz₀_le4.trans (pow_le_one₀ (v.nonneg 5) hv5_le)
  -- Bound 1: `v (aeval w S - 1) ≤ (v 5)⁻¹ ^ 2 * v w` for `v w ≤ (v 5)^4`.
  have hS_sub_one (w : K) (hw : v w ≤ (v 5) ^ 4) :
      v (Polynomial.aeval w S - 1) ≤ ((v 5)⁻¹) ^ 2 * v w := by
    have hdeg : (S - 1).natDegree ≤ N :=
      (natDegree_sub_le _ _).trans (max_le (natDegree_truncFifth_le N) (by simp))
    have h1 := haeval_le (f := S - 1) (w := w) (D := N) (B := ((v 5)⁻¹) ^ 2 * v w)
      (by positivity) hdeg fun m _ ↦ ?_
    · simpa using h1
    · cases m with
      | zero =>
          have h0 : (S - 1).coeff 0 = 0 := by simp [S, coeff_truncFifth]
          rw [h0, Rat.cast_zero, map_zero, zero_mul]
          positivity
      | succ m =>
          simp only [S, Polynomial.coeff_sub, Polynomial.coeff_one, Nat.succ_ne_zero, ↓reduceIte,
            sub_zero, coeff_truncFifth]
          split_ifs with hm
          · have hc : v (((-1 : ℚ) ^ (m + 1) * ratChoose (1 / 5 : ℚ) (m + 1) : ℚ) : K) ≤
                ((v 5)⁻¹) ^ (2 * (m + 1)) := by
              refine hrat_bound _ (m + 1) ?_
              obtain ⟨c, hc'⟩ := exists_int_ratChoose_fifth (m + 1)
              refine ⟨(-1 : ℤ) ^ (m + 1) * c, ?_⟩
              push_cast
              rw [← hc']
              ring
            have hle1 : ((v 5)⁻¹) ^ 2 * v w ≤ 1 := by
              rw [inv_pow]
              have : v w ≤ (v 5) ^ 2 :=
                hw.trans (pow_le_pow_of_le_one (v.nonneg 5) hv5_le (by omega))
              exact (inv_mul_le_iff₀ (pow_pos hv5_pos 2)).mpr (by simpa using this)
            have hpow : (((v 5)⁻¹) ^ 2 * v w) ^ (m + 1) ≤ ((v 5)⁻¹) ^ 2 * v w := by
              have h := pow_le_pow_of_le_one (by positivity) hle1 (Nat.succ_pos m)
              simpa using h
            calc v (((-1 : ℚ) ^ (m + 1) * ratChoose (1 / 5 : ℚ) (m + 1) : ℚ) : K) * v w ^ (m + 1)
                ≤ ((v 5)⁻¹) ^ (2 * (m + 1)) * v w ^ (m + 1) := by gcongr
              _ = (((v 5)⁻¹) ^ 2 * v w) ^ (m + 1) := by rw [mul_pow, pow_mul]
              _ ≤ ((v 5)⁻¹) ^ 2 * v w := hpow
          · simp
  -- Bound 2: `v ((aeval w S)^5 - (1 - w)) ≤ (((v 5)⁻¹)^2 * v w)^(N + 1)` for `v w ≤ (v 5)^4`.
  have hS_pow_tail (w : K) (hw : v w ≤ (v 5) ^ 4) :
      v (Polynomial.aeval w S ^ 5 - (1 - w)) ≤ (((v 5)⁻¹) ^ 2 * v w) ^ (N + 1) := by
    let G : Polynomial ℚ := S ^ 5 - (1 - Polynomial.X)
    have hdegG : G.natDegree ≤ 5 * N + 1 := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine natDegree_pow_le.trans ?_
        have hSdeg : S.natDegree ≤ N := natDegree_truncFifth_le N
        omega
      · refine (natDegree_sub_le _ _).trans ?_
        simp
    have h1 := haeval_le (f := G) (w := w) (D := 5 * N + 1)
      (B := (((v 5)⁻¹) ^ 2 * v w) ^ (N + 1)) (by positivity) hdegG fun m _ ↦ ?_
    · simpa [G] using h1
    · by_cases hm : m ≤ N
      · rw [coeff_truncFifth_pow_five_sub_eq_zero N m hm, Rat.cast_zero, map_zero, zero_mul]
        positivity
      · have hm1 : N + 1 ≤ m := by omega
        have hc : v ((G.coeff m : ℚ) : K) ≤ ((v 5)⁻¹) ^ (2 * m) := by
          by_cases hm_eq1 : m = 1
          · have hN0 : N = 0 := by omega
            have hS1 : S = 1 := by
              ext k
              rw [coeff_truncFifth, Polynomial.coeff_one, hN0]
              cases k <;> simp
            have hG1 : G.coeff 1 = 1 := by simp [G, hS1]
            rw [hm_eq1, hG1]
            simp only [Rat.cast_one, map_one]
            exact one_le_pow₀ hv5_inv_ge
          · have hm0 : m ≠ 0 := by omega
            have h1m : 1 ≠ m := Ne.symm hm_eq1
            have hsub : G.coeff m = (S ^ 5).coeff m := by
              simp only [G, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X,
                hm0, h1m, ↓reduceIte, sub_zero]
            rw [hsub]
            exact hrat_bound _ m (exists_int_coeff_truncFifth_pow N 5 m)
        have hle1 : ((v 5)⁻¹) ^ 2 * v w ≤ 1 := by
          rw [inv_pow]
          have : v w ≤ (v 5) ^ 2 :=
            hw.trans (pow_le_pow_of_le_one (v.nonneg 5) hv5_le (by omega))
          exact (inv_mul_le_iff₀ (pow_pos hv5_pos 2)).mpr (by simpa using this)
        calc v ((G.coeff m : ℚ) : K) * v w ^ m
            ≤ ((v 5)⁻¹) ^ (2 * m) * v w ^ m := by gcongr
          _ = (((v 5)⁻¹) ^ 2 * v w) ^ m := by rw [mul_pow, pow_mul]
          _ ≤ (((v 5)⁻¹) ^ 2 * v w) ^ (N + 1) := pow_le_pow_of_le_one (by positivity) hle1 hm1
  -- Bound 3: `v (θ S(z₀) - 1)` using `v U ≥ v 5` (since `v (U - 5) ≤ (1/2) (v 5)^2 < v 5`).
  set δ : ℝ := (1 / 2) * (v 5) ^ 2
  have hδ_le1 : δ ≤ 1 := by
    have : (v 5) ^ 2 ≤ 1 := pow_le_one₀ (v.nonneg 5) hv5_le
    dsimp only [δ]
    linarith
  let a : K := θ * Polynomial.aeval z₀ S
  let b : K := Polynomial.aeval z S
  have hθ_le : v θ ≤ 1 := by
    rw [show θ = (θ - 1) + 1 by ring]
    exact (hna _ _).trans (max_le (hθ.trans hδ_le1) (by simp))
  have hSz0_δ : v (Polynomial.aeval z₀ S - 1) ≤ δ := by
    refine (hS_sub_one z₀ hz₀_le4).trans ?_
    rw [inv_pow]
    calc ((v 5) ^ 2)⁻¹ * v z₀ ≤ ((v 5) ^ 2)⁻¹ * ((1 / 2) * (v 5) ^ 4) := by gcongr
      _ = (1 / 2) * (v 5) ^ 2 := by field_simp [hv5_pos.ne']
  have hSz_δ : v (Polynomial.aeval z S - 1) ≤ δ := by
    refine (hS_sub_one z hz_le4).trans ?_
    rw [inv_pow]
    calc ((v 5) ^ 2)⁻¹ * v z ≤ ((v 5) ^ 2)⁻¹ * ((1 / 2) * (v 5) ^ 4) := by gcongr
      _ = (1 / 2) * (v 5) ^ 2 := by field_simp [hv5_pos.ne']
  have ha1 : v (a - 1) ≤ δ := by
    rw [show a - 1 = (θ - 1) + θ * (Polynomial.aeval z₀ S - 1) by ring]
    refine (hna _ _).trans (max_le hθ ?_)
    rw [map_mul]
    calc v θ * v (Polynomial.aeval z₀ S - 1) ≤ 1 * δ :=
          mul_le_mul hθ_le hSz0_δ (v.nonneg _) zero_le_one
      _ = δ := one_mul _
  have hb1 : v (b - 1) ≤ δ := hSz_δ
  have ha_le : v a ≤ 1 := by
    rw [show a = (a - 1) + 1 by ring]
    exact (hna _ _).trans (max_le (ha1.trans hδ_le1) (by simp))
  have hb_le : v b ≤ 1 := by
    rw [show b = (b - 1) + 1 by ring]
    exact (hna _ _).trans (max_le (hb1.trans hδ_le1) (by simp))
  let U : K := a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4
  have hfac : a ^ 5 - b ^ 5 = (a - b) * U := by
    simp only [U]; ring
  have hU_ge : v 5 ≤ v U := by
    have hpow_sub (x : K) (hx : v (x - 1) ≤ δ) (hxn : v x ≤ 1) : ∀ k : ℕ, v (x ^ k - 1) ≤ δ := by
      intro k
      induction k with
      | zero => simp only [pow_zero, sub_self, AbsoluteValue.map_zero]; positivity
      | succ k ih =>
          rw [pow_succ, show x ^ k * x - 1 = (x ^ k - 1) * x + (x - 1) by ring]
          refine (hna _ _).trans (max_le ?_ hx)
          rw [map_mul]
          calc v (x ^ k - 1) * v x ≤ δ * 1 :=
                mul_le_mul ih hxn (v.nonneg _) (by positivity)
            _ = δ := mul_one _
    have hterm_le (i j : ℕ) : v (a ^ i * b ^ j - 1) ≤ δ := by
      rw [show a ^ i * b ^ j - 1 = (a ^ i - 1) * b ^ j + (b ^ j - 1) by ring]
      refine (hna _ _).trans (max_le ?_ (hpow_sub b hb1 hb_le j))
      rw [map_mul, map_pow]
      calc v (a ^ i - 1) * v b ^ j ≤ δ * 1 :=
            mul_le_mul (hpow_sub a ha1 ha_le i) (pow_le_one₀ (v.nonneg b) hb_le)
              (by positivity) (by positivity)
        _ = δ := mul_one _
    have hU5 : v (U - 5) ≤ δ := by
      have hdiff : U - 5 =
          (a ^ 4 - 1) + (a ^ 3 * b - 1) + (a ^ 2 * b ^ 2 - 1) + (a * b ^ 3 - 1) + (b ^ 4 - 1) := by
        simp only [U]; ring
      rw [hdiff]
      have t4 := hterm_le 4 0
      have t3 := hterm_le 3 1
      have t2 := hterm_le 2 2
      have t1 := hterm_le 1 3
      have t0 := hterm_le 0 4
      simp only [pow_zero, pow_one, mul_one, one_mul] at t4 t3 t2 t1 t0
      exact (hna _ _).trans (max_le ((hna _ _).trans (max_le ((hna _ _).trans (max_le
        ((hna _ _).trans (max_le t4 t3)) t2)) t1)) t0)
    have hU5_lt : v (U - 5) < v 5 := by
      have hsq : (v 5) ^ 2 ≤ v 5 := by
        calc (v 5) ^ 2 = v 5 * v 5 := sq _
          _ ≤ v 5 * 1 := mul_le_mul_of_nonneg_left hv5_le (v.nonneg 5)
          _ = v 5 := mul_one _
      dsimp only [δ] at hU5
      linarith
    have htri : v 5 ≤ max (v U) (v (U - 5)) := by
      calc v 5 = v (U - (U - 5)) := by congr 1; ring
        _ ≤ max (v U) (v (U - 5)) := hsub_na U (U - 5)
    rcases le_max_iff.mp htri with h | h
    · exact h
    · linarith
  have hab_pow : a ^ 5 - b ^ 5 =
      θ ^ 5 * (Polynomial.aeval z₀ S ^ 5 - (1 - z₀)) - (Polynomial.aeval z S ^ 5 - (1 - z)) := by
    simp only [a, b, mul_pow]
    linear_combination hrel
  have hab_pow_le : v (a ^ 5 - b ^ 5) ≤
      ((v 5)⁻¹) ^ (2 * (N + 1)) * max (v z₀ ^ (N + 1)) (v z) := by
    rw [hab_pow]
    refine (hsub_na _ _).trans (max_le ?_ ?_)
    · rw [map_mul, map_pow]
      have hθ5 : v θ ^ 5 ≤ 1 := pow_le_one₀ (v.nonneg θ) hθ_le
      calc v θ ^ 5 * v (Polynomial.aeval z₀ S ^ 5 - (1 - z₀))
          ≤ 1 * (((v 5)⁻¹) ^ 2 * v z₀) ^ (N + 1) :=
            mul_le_mul hθ5 (hS_pow_tail z₀ hz₀_le4) (v.nonneg _) zero_le_one
        _ = ((v 5)⁻¹) ^ (2 * (N + 1)) * v z₀ ^ (N + 1) := by rw [one_mul, mul_pow, ← pow_mul]
        _ ≤ ((v 5)⁻¹) ^ (2 * (N + 1)) * max (v z₀ ^ (N + 1)) (v z) := by
            gcongr; exact le_max_left _ _
    · have hle1 : ((v 5)⁻¹) ^ 2 * v z ≤ 1 := by
        rw [inv_pow]
        have : v z ≤ (v 5) ^ 2 :=
          hz_le4.trans (pow_le_pow_of_le_one (v.nonneg 5) hv5_le (by omega))
        exact (inv_mul_le_iff₀ (pow_pos hv5_pos 2)).mpr (by simpa using this)
      have hpow_le : (((v 5)⁻¹) ^ 2 * v z) ^ (N + 1) ≤ ((v 5)⁻¹) ^ 2 * v z := by
        have h := pow_le_pow_of_le_one (by positivity) hle1 (Nat.succ_pos N)
        simpa using h
      have hexp : ((v 5)⁻¹) ^ 2 ≤ ((v 5)⁻¹) ^ (2 * (N + 1)) :=
        pow_le_pow_right₀ hv5_inv_ge (by omega)
      calc v (Polynomial.aeval z S ^ 5 - (1 - z))
          ≤ (((v 5)⁻¹) ^ 2 * v z) ^ (N + 1) := hS_pow_tail z hz_le4
        _ ≤ ((v 5)⁻¹) ^ 2 * v z := hpow_le
        _ ≤ ((v 5)⁻¹) ^ (2 * (N + 1)) * v z := by gcongr
        _ ≤ ((v 5)⁻¹) ^ (2 * (N + 1)) * max (v z₀ ^ (N + 1)) (v z) := by
            gcongr; exact le_max_right _ _
  have hab_le : v (a - b) ≤ ((v 5)⁻¹) ^ (4 * r + 3) * max (v z₀ ^ (2 * r + 1)) (v z) := by
    have hmul : v 5 * v (a - b) ≤ v (a ^ 5 - b ^ 5) := by
      rw [hfac, map_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left hU_ge (v.nonneg _)
    have hdiv : v (a - b) ≤ (v 5)⁻¹ * v (a ^ 5 - b ^ 5) :=
      (le_inv_mul_iff₀ hv5_pos).mpr hmul
    calc v (a - b) ≤ (v 5)⁻¹ * v (a ^ 5 - b ^ 5) := hdiv
      _ ≤ (v 5)⁻¹ * (((v 5)⁻¹) ^ (2 * (N + 1)) * max (v z₀ ^ (N + 1)) (v z)) := by gcongr
      _ = ((v 5)⁻¹) ^ (4 * r + 3) * max (v z₀ ^ (2 * r + 1)) (v z) := by
          rw [← mul_assoc, ← pow_succ', show 2 * (N + 1) + 1 = 4 * r + 3 by omega]
  have ha_sub_one_le : v (a - 1) ≤ ((v 5)⁻¹) ^ (4 * r + 3) * max (v z₀ ^ (2 * r + 1)) (v z) := by
    rw [show a - 1 = (a - b) + (b - 1) by ring]
    refine (hna _ _).trans (max_le hab_le ?_)
    have hexp : ((v 5)⁻¹) ^ 2 ≤ ((v 5)⁻¹) ^ (4 * r + 3) :=
      pow_le_pow_right₀ hv5_inv_ge (by omega)
    calc v (b - 1) ≤ ((v 5)⁻¹) ^ 2 * v z := hS_sub_one z hz_le4
      _ ≤ ((v 5)⁻¹) ^ (4 * r + 3) * v z := by gcongr
      _ ≤ ((v 5)⁻¹) ^ (4 * r + 3) * max (v z₀ ^ (2 * r + 1)) (v z) := by
          gcongr; exact le_max_right _ _
  -- Bound 4: `v (aeval z₀ Qq) ≤ 1` and `v (aeval z₀ (Pq - S * Qq))` tail bound.
  have hQ_le : v (Polynomial.aeval z₀ Qq) ≤ 1 := by
    have hdegQ : Qq.natDegree ≤ r := natDegree_map_le.trans (natDegree_padePolyQ_le r)
    refine haeval_le zero_le_one hdegQ fun m _ ↦ ?_
    have hc : v ((Qq.coeff m : ℚ) : K) ≤ 1 := by
      simp only [Qq, Polynomial.coeff_map, coeff_padePolyQ, eq_intCast, Rat.cast_intCast]
      exact abv_intCast_le_one hna _
    have hp : v z₀ ^ m ≤ 1 := pow_le_one₀ (v.nonneg z₀) hz₀_le1
    calc v ((Qq.coeff m : ℚ) : K) * v z₀ ^ m ≤ 1 * 1 := mul_le_mul hc hp (by positivity) zero_le_one
      _ = 1 := mul_one _
  have hrem_le : v (Polynomial.aeval z₀ Pq - Polynomial.aeval z₀ S * Polynomial.aeval z₀ Qq) ≤
      ((v 5)⁻¹) ^ (4 * r + 3) * max (v z₀ ^ (2 * r + 1)) (v z) := by
    let R : Polynomial ℚ := Pq - S * Qq
    have hdegR : R.natDegree ≤ 3 * r := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_map_le.trans (natDegree_padePolyP_le r)).trans (by omega)
      · refine natDegree_mul_le.trans ?_
        have h1 : S.natDegree ≤ N := natDegree_truncFifth_le N
        have h2 : Qq.natDegree ≤ r := natDegree_map_le.trans (natDegree_padePolyQ_le r)
        omega
    have h1 := haeval_le (f := R) (w := z₀) (D := 3 * r)
      (B := ((v 5)⁻¹) ^ (4 * r + 3) * max (v z₀ ^ (2 * r + 1)) (v z))
      (mul_nonneg (by positivity) (le_trans (v.nonneg z) (le_max_right _ _))) hdegR fun m _ ↦ ?_
    · simpa [R] using h1
    · by_cases hm : m ≤ N
      · rw [coeff_pade_sub_truncFifth_mul_eq_zero r m hm, Rat.cast_zero, map_zero, zero_mul]
        exact mul_nonneg (by positivity) (le_trans (v.nonneg z) (le_max_right _ _))
      · have hm1 : N + 1 ≤ m := by omega
        have hmr : ¬ m ≤ r := by dsimp only [N] at hm1; omega
        have hP0 : Pq.coeff m = 0 := by
          simp only [Pq, Polynomial.coeff_map, coeff_padePolyP, padePCoeff_of_not_le hmr,
            map_zero]
        have hRm : ((R.coeff m : ℚ) : K) =
            -(∑ p ∈ Finset.antidiagonal m, ((S.coeff p.1 : ℚ) : K) * ((Qq.coeff p.2 : ℚ) : K)) := by
          rw [show R.coeff m = -(S * Qq).coeff m by simp [R, hP0], Polynomial.coeff_mul]
          simp [Rat.cast_sum, Rat.cast_mul]
        have hcR : v ((R.coeff m : ℚ) : K) ≤ ((v 5)⁻¹) ^ (4 * r + 3) := by
          rw [hRm, v.map_neg]
          refine abv_sum_le_of_nonarch hna _ _ (by positivity) fun p _ ↦ ?_
          rw [map_mul]
          have hS1 : v ((S.coeff p.1 : ℚ) : K) ≤ ((v 5)⁻¹) ^ (4 * r + 3) := by
            rw [coeff_truncFifth]
            split_ifs with hp1
            · have hq : v (((-1 : ℚ) ^ p.1 * ratChoose (1 / 5 : ℚ) p.1 : ℚ) : K) ≤
                  ((v 5)⁻¹) ^ (2 * p.1) := by
                refine hrat_bound _ p.1 ?_
                obtain ⟨c, hc'⟩ := exists_int_ratChoose_fifth p.1
                refine ⟨(-1 : ℤ) ^ p.1 * c, ?_⟩
                push_cast
                rw [← hc']
                ring
              exact hq.trans (pow_le_pow_right₀ hv5_inv_ge (by omega))
            · simp
          have hQ1 : v ((Qq.coeff p.2 : ℚ) : K) ≤ 1 := by
            simp only [Qq, Polynomial.coeff_map, coeff_padePolyQ, eq_intCast, Rat.cast_intCast]
            exact abv_intCast_le_one hna _
          calc v ((S.coeff p.1 : ℚ) : K) * v ((Qq.coeff p.2 : ℚ) : K)
              ≤ ((v 5)⁻¹) ^ (4 * r + 3) * 1 := mul_le_mul hS1 hQ1 (v.nonneg _) (by positivity)
            _ = ((v 5)⁻¹) ^ (4 * r + 3) := mul_one _
        have hp : v z₀ ^ m ≤ max (v z₀ ^ (2 * r + 1)) (v z) :=
          (pow_le_pow_of_le_one (v.nonneg z₀) hz₀_le1 hm1).trans (le_max_left _ _)
        exact mul_le_mul hcR hp (by positivity) (by positivity)
  -- Combine via `θ P - Q = θ (P - S Q) + (a - 1) Q`.
  have hcomb : θ * Polynomial.aeval z₀ Pq - Polynomial.aeval z₀ Qq =
      θ * (Polynomial.aeval z₀ Pq - Polynomial.aeval z₀ S * Polynomial.aeval z₀ Qq) +
      (a - 1) * Polynomial.aeval z₀ Qq := by
    simp only [a]; ring
  rw [hcomb]
  refine (hna _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    calc v θ * v (Polynomial.aeval z₀ Pq - Polynomial.aeval z₀ S * Polynomial.aeval z₀ Qq)
        ≤ 1 * (((v 5)⁻¹) ^ (4 * r + 3) * max (v z₀ ^ (2 * r + 1)) (v z)) :=
          mul_le_mul hθ_le hrem_le (v.nonneg _) zero_le_one
      _ = ((v 5)⁻¹) ^ (4 * r + 3) * max (v z₀ ^ (2 * r + 1)) (v z) := one_mul _
  · rw [map_mul]
    calc v (a - 1) * v (Polynomial.aeval z₀ Qq)
        ≤ (((v 5)⁻¹) ^ (4 * r + 3) * max (v z₀ ^ (2 * r + 1)) (v z)) * 1 :=
          mul_le_mul ha_sub_one_le hQ_le (v.nonneg _)
            (mul_nonneg (by positivity) (le_trans (v.nonneg z) (le_max_right _ _)))
      _ = ((v 5)⁻¹) ^ (4 * r + 3) * max (v z₀ ^ (2 * r + 1)) (v z) := mul_one _

end PadeApprox

