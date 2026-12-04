module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.NumberTheory.Height.NumberField
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.NaiveHeight

import PaperLib.AlgebraicGeometry.EllipticCurve.DenominatorIdeal
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.AlgebraicGeometry.EllipticCurve.CanonicalHeight.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Coprimality
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Integral
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.DivisionPolynomialSeparable
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Wronskian
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated
import TauCeti.NumberTheory.DiophantineApproximation.Roth.Theorem
import TauCeti.NumberTheory.Height.Rat

/-!
# Siegel's Quantitative Height Bound on Rational Elliptic Curves

This module proves Siegel's quantitative height bound `Real.log |x(P)| ≤ ε * P.naiveHeight + C`
for affine points `P = (x, y) ∈ E(ℚ)` with `x ≠ 0` on any elliptic curve `E : WeierstrassCurve ℚ`,
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), via:

1. **Multiplicity bound**: using the division-polynomial Wronskian
   `Φ_m' ΨSq_m - Φ_m ΨSq_m' = m preΨ_{2m}` and separability of `preΨ_{2m}`, every complex root of
   `E.Φ m - C c * E.ΨSq m` and `E.ΨSq m` (`m ≥ 2`) has multiplicity at most `2`.
2. **Roth product lower bound**: applying Roth's theorem (`κ = 5 / 2`) to complex roots of
   multiplicity at most `2` gives `c * H(x) ^ (-5) ≤ |G(x)|` whenever `G(x) ≠ 0`.
3. **Mordell–Weil `m`-coset decomposition and symmetric `x`-addition**: writing `P = m • Q + R`
   with `R` in a finite coset system and `m` chosen so `20 / m² ≤ ε`, combining the leading-term
   estimate for large `|x(Q)|` with the Roth bound for bounded `|x(Q)|` yields
   `Real.log |x(P)| ≤ 10 * Q.naiveHeight + C_R ≤ ε * P.naiveHeight + C`.
4. **Sharpness and finite-group base case**: refutation of Siegel's bound on the singular cuspidal
   cubic `y² = x³` at `ε = 1 / 2`, and the elementary base case when `E(ℚ)` is finite.

## Main declarations

- `PaperLib.WeierstrassCurve.siegel_log_abs_x_le_mul_naiveHeight`: Siegel's quantitative height
  bound for every `E : WeierstrassCurve ℚ` with `[E.IsElliptic]` and every `ε > 0`.
- `PaperLib.WeierstrassCurve.not_siegel_log_abs_x_le_mul_naiveHeight_cuspidal`: sharpness witness
  showing the necessity of `[E.IsElliptic]`.
- `PaperLib.WeierstrassCurve.siegel_log_abs_x_le_mul_naiveHeight_of_finite`: direct finite-group
  base case.
-/

public section

open Height Polynomial

open _root_.WeierstrassCurve

namespace PaperLib.WeierstrassCurve

/-! ### 1. Multiplicity and Polynomial Growth Bounds -/

section PolynomialBounds

private lemma cast_eval_eq_eval_map {F : Type*} [DivisionRing F] [Algebra ℚ F]
    (p : ℚ[X]) (x : ℚ) :
    ((p.eval x : ℚ) : F) = (p.map (algebraMap ℚ F)).eval (x : F) := by
  rw [← eq_ratCast (algebraMap ℚ F) (p.eval x), ← eq_ratCast (algebraMap ℚ F) x]
  change algebraMap ℚ F (p.eval₂ (RingHom.id ℚ) x) =
    (p.map (algebraMap ℚ F)).eval (algebraMap ℚ F x)
  rw [Polynomial.eval_map, Polynomial.hom_eval₂, RingHom.comp_id]

private lemma dvd_sq_and_derivative_of_dvd_cube {F : Type*} [Field F] {P : F[X]} {α : F}
    (h : (X - C α) ^ 3 ∣ P) :
    (X - C α) ^ 2 ∣ P ∧ (X - C α) ^ 2 ∣ derivative P := by
  obtain ⟨H, rfl⟩ := h
  refine ⟨dvd_mul_of_dvd_left (pow_dvd_pow (X - C α) (by decide : 2 ≤ 3)) H, ?_⟩
  rw [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero,
    mul_one]
  refine dvd_add ?_ ?_
  · rw [show (3 : ℕ) - 1 = 2 from rfl, mul_assoc]
    exact (dvd_mul_right ((X - C α) ^ 2) H).mul_left _
  · exact dvd_mul_of_dvd_left (pow_dvd_pow (X - C α) (by decide : 2 ≤ 3)) _

private lemma rootMultiplicity_Φ_sub_and_ΨSq_le_two (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {m : ℕ} (hm : 1 ≤ m) (c : ℚ) (α : ℂ) :
    ((E.Φ (m : ℤ) - C c * E.ΨSq (m : ℤ)).map (algebraMap ℚ ℂ)).rootMultiplicity α ≤ 2 ∧
      ((E.ΨSq (m : ℤ)).map (algebraMap ℚ ℂ)).rootMultiplicity α ≤ 2 := by
  let Eℂ : WeierstrassCurve ℂ := E.baseChange ℂ
  have hEℂ : Eℂ.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
    change (E.map (algebraMap ℚ ℂ)).Δ ≠ 0
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero_iff _ (algebraMap ℚ ℂ).injective).mpr E.isUnit_Δ.ne_zero
  let Fℂ : ℂ[X] := Eℂ.Φ (m : ℤ) - C (c : ℂ) * Eℂ.ΨSq (m : ℤ)
  let Qℂ : ℂ[X] := Eℂ.ΨSq (m : ℤ)
  have hF_eq : (E.Φ (m : ℤ) - C c * E.ΨSq (m : ℤ)).map (algebraMap ℚ ℂ) = Fℂ := by
    simp only [Fℂ, Eℂ, WeierstrassCurve.baseChange, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_C, WeierstrassCurve.map_Φ, WeierstrassCurve.map_ΨSq, eq_ratCast]
  have hQ_eq : (E.ΨSq (m : ℤ)).map (algebraMap ℚ ℂ) = Qℂ := by
    simp only [Qℂ, Eℂ, WeierstrassCurve.baseChange, WeierstrassCurve.map_ΨSq]
  have hm_ne : ((m : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have h2m_ne : ((2 * (m : ℤ) : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * m ≠ 0)
  have hF_ne : Fℂ ≠ 0 :=
    (WeierstrassCurve.monic_Φ_sub_C_mul_ΨSq Eℂ (m : ℤ) (c : ℂ)).ne_zero
  have hQ_ne : Qℂ ≠ 0 :=
    WeierstrassCurve.ΨSq_ne_zero_of_Δ_ne_zero Eℂ Eℂ.isUnit_Δ.ne_zero
      (by exact_mod_cast (by omega : m ≠ 0))
  have hwronsk : derivative Fℂ * Qℂ - Fℂ * derivative Qℂ =
      C ((m : ℤ) : ℂ) * Eℂ.preΨ (2 * (m : ℤ)) := by
    have hw := TauCeti.Isogeny.wronskian_Φ_ΨSq Eℂ (m : ℤ)
    have hd : derivative Fℂ =
        derivative (Eℂ.Φ (m : ℤ)) - C (c : ℂ) * derivative (Eℂ.ΨSq (m : ℤ)) := by
      simp only [Fℂ, derivative_sub, derivative_C_mul]
    rw [hd]
    linear_combination hw
  have hsep : (Eℂ.preΨ (2 * (m : ℤ))).Separable :=
    WeierstrassCurve.separable_preΨ Eℂ h2m_ne
  have hsqfree : Squarefree (Eℂ.preΨ (2 * (m : ℤ))) := hsep.squarefree
  have hno_cube : ∀ {P : ℂ[X]}, P = Fℂ ∨ P = Qℂ → ¬ (X - C α) ^ 3 ∣ P := by
    intro P hPQ hcube
    have hdiv_wr : (X - C α) ^ 2 ∣ C ((m : ℤ) : ℂ) * Eℂ.preΨ (2 * (m : ℤ)) := by
      rw [← hwronsk]
      rcases hPQ with rfl | rfl
      · obtain ⟨h1, h2⟩ := dvd_sq_and_derivative_of_dvd_cube hcube
        exact dvd_sub (h2.mul_right _) (h1.mul_right _)
      · obtain ⟨h1, h2⟩ := dvd_sq_and_derivative_of_dvd_cube hcube
        exact dvd_sub (h1.mul_left _) (h2.mul_left _)
    have hdiv_pre : (X - C α) ^ 2 ∣ Eℂ.preΨ (2 * (m : ℤ)) := by
      obtain ⟨k, hk⟩ := hdiv_wr
      refine ⟨C (((m : ℤ) : ℂ)⁻¹) * k, ?_⟩
      have hc : C (((m : ℤ) : ℂ)⁻¹) * C ((m : ℤ) : ℂ) = 1 := by
        rw [← C_mul, inv_mul_cancel₀ hm_ne, C_1]
      calc Eℂ.preΨ (2 * (m : ℤ))
          = C (((m : ℤ) : ℂ)⁻¹) * (C ((m : ℤ) : ℂ) * Eℂ.preΨ (2 * (m : ℤ))) := by
            rw [← mul_assoc, hc, one_mul]
        _ = C (((m : ℤ) : ℂ)⁻¹) * ((X - C α) ^ 2 * k) := by rw [hk]
        _ = (X - C α) ^ 2 * (C (((m : ℤ) : ℂ)⁻¹) * k) := by ring
    have hunit : IsUnit (X - C α) := hsqfree _ (by simpa [sq] using hdiv_pre)
    exact (Polynomial.irreducible_X_sub_C α).not_isUnit hunit
  rw [hF_eq, hQ_eq]
  exact ⟨(Polynomial.rootMultiplicity_le_iff hF_ne α 2).mpr (hno_cube (Or.inl rfl)),
    (Polynomial.rootMultiplicity_le_iff hQ_ne α 2).mpr (hno_cube (Or.inr rfl))⟩

private lemma abs_eval_le_coeffSum_mul_max_pow (f : ℝ[X]) {d : ℕ} (hd : f.natDegree ≤ d)
    (x : ℝ) :
    |f.eval x| ≤ (∑ i ∈ Finset.range (d + 1), |f.coeff i|) * max 1 |x| ^ d := by
  have hdeg : f.natDegree < d + 1 := Nat.lt_succ_of_le hd
  rw [eval_eq_sum_range' hdeg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : (1 : ℝ) ≤ max 1 |x| := le_max_left 1 |x|
  have hpow : |x| ^ i ≤ max 1 |x| ^ d :=
    (pow_le_pow_left₀ (abs_nonneg x) (le_max_right 1 |x|) i).trans
      (pow_le_pow_right₀ h1 hid)
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)

private lemma exists_pos_half_leadingCoeff_mul_pow_le_abs_eval (f : ℝ[X]) (hf : f ≠ 0)
    (hd : 1 ≤ f.natDegree) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x : ℝ, M ≤ |x| →
      (|f.leadingCoeff| / 2) * |x| ^ f.natDegree ≤ |f.eval x| := by
  let d : ℕ := f.natDegree
  let a : ℝ := |f.leadingCoeff|
  have ha : 0 < a := abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf)
  let B : ℝ := ∑ i ∈ Finset.range d, |f.coeff i|
  let M : ℝ := max 1 (2 * B / a)
  refine ⟨M, le_max_left _ _, fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ |x| := le_trans (le_max_left _ _) hx
  have hxB : 2 * B / a ≤ |x| := le_trans (le_max_right _ _) hx
  have hx_pos : 0 < |x| := lt_of_lt_of_le one_pos hx1
  let tail : ℝ := ∑ i ∈ Finset.range d, f.coeff i * x ^ i
  have heval : f.eval x = f.leadingCoeff * x ^ d + tail := by
    rw [eval_eq_sum_range' (Nat.lt_succ_self d), Finset.sum_range_succ, coeff_natDegree,
      add_comm]
  have htail_le : |tail| ≤ B * |x| ^ (d - 1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hid : i ≤ d - 1 := by
      have := Finset.mem_range.mp hi
      omega
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 hid) (abs_nonneg _)
  have hB_le : B ≤ (a / 2) * |x| := by
    have := mul_le_mul_of_nonneg_left hxB ha.le
    rw [mul_div_cancel₀ _ ha.ne'] at this
    linarith
  have htail_half : |tail| ≤ (a / 2) * |x| ^ d := by
    have hd_eq : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
    calc |tail| ≤ B * |x| ^ (d - 1) := htail_le
      _ ≤ ((a / 2) * |x|) * |x| ^ (d - 1) :=
        mul_le_mul_of_nonneg_right hB_le (pow_nonneg hx_pos.le _)
      _ = (a / 2) * |x| ^ d := by
        conv_rhs => rw [hd_eq, pow_succ]
        ring
  have htri : |f.leadingCoeff * x ^ d| ≤ |f.eval x| + |tail| := by
    have hsub : f.leadingCoeff * x ^ d = f.eval x - tail := by linarith [heval]
    rw [hsub]
    exact abs_sub _ _
  rw [abs_mul, abs_pow] at htri
  change a * |x| ^ d ≤ |f.eval x| + |tail| at htri
  linarith

end PolynomialBounds

/-! ### 2. Roth Product Lower Bound for Square-Free-Plus Roots -/

section RothLowerBound

private lemma exists_pos_roth_lower_bound (G : ℚ[X]) (hG_ne : G ≠ 0)
    (hmult : ∀ α : ℂ, (G.map (algebraMap ℚ ℂ)).rootMultiplicity α ≤ 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℚ, G.eval x ≠ 0 →
      c * mulHeight₁ x ^ (-5 : ℝ) ≤ |((G.eval x : ℚ) : ℝ)| := by
  classical
  let Gℂ : ℂ[X] := G.map (algebraMap ℚ ℂ)
  have hGℂ_ne : Gℂ ≠ 0 := Polynomial.map_ne_zero hG_ne
  have hlead_pos : 0 < ‖Gℂ.leadingCoeff‖ :=
    norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hGℂ_ne)
  have hsplits : Gℂ.Splits := IsAlgClosed.splits Gℂ
  let S : Finset ℂ := Gℂ.roots.toFinset
  have hroth : ∀ α : ℂ, ∃ c : ℝ, 0 < c ∧
      (α ∈ S → ∀ x : ℚ, (x : ℂ) ≠ α →
        c * mulHeight₁ x ^ (-(5 / 2 : ℝ)) ≤ ‖(x : ℂ) - α‖) := by
    intro α
    by_cases hα : α ∈ S
    · have hroot : Gℂ.IsRoot α := (Polynomial.mem_roots hGℂ_ne).mp (Multiset.mem_toFinset.mp hα)
      have halg : IsAlgebraic ℚ α := by
        refine ⟨G, hG_ne, ?_⟩
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        exact hroot
      obtain ⟨c, hc, hbound⟩ := halg.exists_pos_mul_mulHeight₁_rpow_neg_le_norm_sub
        (κ := 5 / 2) (by norm_num)
      exact ⟨c, hc, fun _ ↦ hbound⟩
    · exact ⟨1, one_pos, fun h ↦ absurd h hα⟩
  choose c_fn hc_pos hc_bound using hroth
  let diffs : Finset ℝ :=
    ((S ×ˢ S).filter (fun p ↦ p.1 ≠ p.2)).image (fun p ↦ ‖p.1 - p.2‖)
  let δ₀ : ℝ := if h : diffs.Nonempty then min 1 ((1 / 2 : ℝ) * diffs.min' h) else 1
  have hδ₀_pos : 0 < δ₀ := by
    by_cases h : diffs.Nonempty
    · simp only [δ₀, h, ↓reduceDIte, lt_min_iff, one_pos, true_and]
      have hmin_pos : 0 < diffs.min' h := by
        rw [Finset.lt_min'_iff]
        intro d hd
        obtain ⟨⟨α, β⟩, hmem, rfl⟩ := Finset.mem_image.mp hd
        have hne : α ≠ β := (Finset.mem_filter.mp hmem).2
        exact norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      positivity
    · simp only [δ₀, h, ↓reduceDIte, one_pos]
  have hsep : ∀ {α β : ℂ}, α ∈ S → β ∈ S → α ≠ β → 2 * δ₀ ≤ ‖α - β‖ := by
    intro α β hα hβ hne
    have hmem : ‖α - β‖ ∈ diffs := Finset.mem_image.mpr
      ⟨(α, β), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hα, hβ⟩, hne⟩, rfl⟩
    have hne_diffs : diffs.Nonempty := ⟨‖α - β‖, hmem⟩
    have hmin_le : diffs.min' hne_diffs ≤ ‖α - β‖ := Finset.min'_le _ _ hmem
    have hδ_le : δ₀ ≤ (1 / 2 : ℝ) * diffs.min' hne_diffs := by
      simp only [δ₀, hne_diffs, ↓reduceDIte]
      exact min_le_right _ _
    linarith
  let c_min : ℝ := if hS : S.Nonempty then min (min 1 δ₀) ((S.image c_fn).min' (hS.image c_fn))
    else min 1 δ₀
  have hc_min_pos : 0 < c_min := by
    by_cases hS : S.Nonempty
    · simp only [c_min, hS, ↓reduceDIte, lt_min_iff, one_pos, hδ₀_pos, and_self, true_and]
      rw [Finset.lt_min'_iff]
      intro y hy
      obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp hy
      exact hc_pos α
    · simp only [c_min, hS, ↓reduceDIte, lt_min_iff]
      exact ⟨one_pos, hδ₀_pos⟩
  have hc_min_le_one : c_min ≤ 1 := by
    by_cases hS : S.Nonempty
    · simp only [c_min, hS, ↓reduceDIte]
      exact (min_le_left _ _).trans (min_le_left _ _)
    · simp only [c_min, hS, ↓reduceDIte]
      exact min_le_left _ _
  have hc_min_le_δ₀ : c_min ≤ δ₀ := by
    by_cases hS : S.Nonempty
    · simp only [c_min, hS, ↓reduceDIte]
      exact (min_le_left _ _).trans (min_le_right _ _)
    · simp only [c_min, hS, ↓reduceDIte]
      exact min_le_right _ _
  have hc_min_le_cfn : ∀ α ∈ S, c_min ≤ c_fn α := fun α hα ↦ by
    have hS : S.Nonempty := ⟨α, hα⟩
    simp only [c_min, hS, ↓reduceDIte]
    exact (min_le_right _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hα))
  refine ⟨‖Gℂ.leadingCoeff‖ * c_min ^ Gℂ.natDegree,
      mul_pos hlead_pos (pow_pos hc_min_pos _), fun x hx ↦ ?_⟩
  have hH_ge1 : 1 ≤ mulHeight₁ x := Height.one_le_mulHeight₁ x
  have hH_pos : 0 < mulHeight₁ x := Height.mulHeight₁_pos x
  have hHr_le1 : mulHeight₁ x ^ (-(5 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hH_ge1 (by norm_num)
  have hce : ((G.eval x : ℚ) : ℂ) = Gℂ.eval (x : ℂ) := cast_eval_eq_eval_map G x
  have hx_ne_root : ∀ α ∈ Gℂ.roots, (x : ℂ) ≠ α := by
    intro α hα hxa
    have hroot : Gℂ.IsRoot α := (Polynomial.mem_roots hGℂ_ne).mp hα
    rw [← hxa] at hroot
    have hev : ((G.eval x : ℚ) : ℂ) = 0 := hce.trans hroot
    exact hx (by exact_mod_cast hev)
  have hnorm_prod : ∀ t : Multiset ℂ, ‖t.prod‖ = (t.map fun z : ℂ ↦ ‖z‖).prod := fun t ↦ by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons a t ih => simp [ih]
  have heval_norm : |((G.eval x : ℚ) : ℝ)| = ‖Gℂ.leadingCoeff‖ *
      (Gℂ.roots.map (fun α ↦ ‖(x : ℂ) - α‖)).prod := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_ratCast, hce,
      hsplits.eval_eq_prod_roots, norm_mul, hnorm_prod, Multiset.map_map, Function.comp_def]
  rw [heval_norm, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hlead_pos.le
  let f_lb : ℂ → ℝ := fun α ↦
    if ‖(x : ℂ) - α‖ < δ₀ then c_min * mulHeight₁ x ^ (-(5 / 2 : ℝ)) else c_min
  have hf_lb_nn : ∀ α : ℂ, 0 ≤ f_lb α := fun α ↦ by
    dsimp only [f_lb]
    split_ifs <;> positivity
  have hterm_le : ∀ α ∈ Gℂ.roots, f_lb α ≤ ‖(x : ℂ) - α‖ := fun α hα ↦ by
    have hαS : α ∈ S := Multiset.mem_toFinset.mpr hα
    dsimp only [f_lb]
    split_ifs with hlt
    · have h1 := hc_bound α hαS x (hx_ne_root α hα)
      have h2 : c_min * mulHeight₁ x ^ (-(5 / 2 : ℝ)) ≤
          c_fn α * mulHeight₁ x ^ (-(5 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (hc_min_le_cfn α hαS) (by positivity)
      exact h2.trans h1
    · exact hc_min_le_δ₀.trans (le_of_not_gt hlt)
  have hprod_ge_aux : ∀ m : Multiset ℂ, (∀ α ∈ m, f_lb α ≤ ‖(x : ℂ) - α‖) →
      (m.map f_lb).prod ≤ (m.map (fun α ↦ ‖(x : ℂ) - α‖)).prod := by
    intro m hm
    induction m using Multiset.induction with
    | empty => simp
    | @cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
      have hnonneg : 0 ≤ (s.map f_lb).prod := Multiset.prod_nonneg fun y hy ↦ by
        obtain ⟨β, _, rfl⟩ := Multiset.mem_map.mp hy
        exact hf_lb_nn β
      exact mul_le_mul (hm a (Multiset.mem_cons_self a s))
        (ih fun α hα ↦ hm α (Multiset.mem_cons_of_mem hα)) hnonneg (norm_nonneg _)
  have hprod_ge := hprod_ge_aux Gℂ.roots hterm_le
  refine le_trans ?_ hprod_ge
  let near : Multiset ℂ := Gℂ.roots.filter (fun α ↦ ‖(x : ℂ) - α‖ < δ₀)
  let far : Multiset ℂ := Gℂ.roots.filter (fun α ↦ ¬ ‖(x : ℂ) - α‖ < δ₀)
  have hsplit : Gℂ.roots = near + far := (Multiset.filter_add_not _ Gℂ.roots).symm
  have hnear_prod : (near.map f_lb).prod =
      (c_min * mulHeight₁ x ^ (-(5 / 2 : ℝ))) ^ near.card := by
    have hconst : near.map f_lb = Multiset.replicate near.card
        (c_min * mulHeight₁ x ^ (-(5 / 2 : ℝ))) := by
      refine Multiset.eq_replicate.mpr ⟨by simp, fun y hy ↦ ?_⟩
      obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hy
      have hlt := (Multiset.mem_filter.mp hα).2
      simp [f_lb, hlt]
    rw [hconst, Multiset.prod_replicate]
  have hfar_prod : (far.map f_lb).prod = c_min ^ far.card := by
    have hconst : far.map f_lb = Multiset.replicate far.card c_min := by
      refine Multiset.eq_replicate.mpr ⟨by simp, fun y hy ↦ ?_⟩
      obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hy
      have hnlt := (Multiset.mem_filter.mp hα).2
      simp [f_lb, hnlt]
    rw [hconst, Multiset.prod_replicate]
  have hnear_card : near.card ≤ 2 := by
    by_cases hne : near = 0
    · simp [hne]
    · obtain ⟨α₀, hα₀⟩ := Multiset.exists_mem_of_ne_zero hne
      have hα₀_mem := Multiset.mem_filter.mp hα₀
      have huniq : ∀ β ∈ near, β = α₀ := fun β hβ ↦ by
        have hβ_mem := Multiset.mem_filter.mp hβ
        by_contra hne_ba
        have h2δ := hsep (Multiset.mem_toFinset.mpr hβ_mem.1)
          (Multiset.mem_toFinset.mpr hα₀_mem.1) hne_ba
        have htri : ‖β - α₀‖ ≤ ‖(x : ℂ) - β‖ + ‖(x : ℂ) - α₀‖ := by
          have hsub : β - α₀ = ((x : ℂ) - α₀) - ((x : ℂ) - β) := by ring
          rw [hsub]
          exact (norm_sub_le _ _).trans (by rw [add_comm])
        linarith [hβ_mem.2, hα₀_mem.2]
      have hle_cnt : near.card ≤ Gℂ.roots.count α₀ := by
        have hsub : near ≤ Multiset.replicate (Gℂ.roots.count α₀) α₀ := by
          rw [Multiset.le_iff_count]
          intro β
          by_cases hβα : β = α₀
          · subst hβα
            rw [Multiset.count_replicate_self]
            exact Multiset.count_le_of_le β (Multiset.filter_le _ _)
          · have h0 : near.count β = 0 :=
              Multiset.count_eq_zero.mpr (fun hm ↦ hβα (huniq β hm))
            rw [h0]
            exact Nat.zero_le _
        simpa using Multiset.card_le_card hsub
      rw [Polynomial.count_roots] at hle_cnt
      exact hle_cnt.trans (hmult α₀)
  have hcard_sum : near.card + far.card = Gℂ.roots.card := by
    rw [← Multiset.card_add, ← hsplit]
  have hcard_deg : Gℂ.roots.card ≤ Gℂ.natDegree := by
    simpa [Gℂ] using Polynomial.card_roots' Gℂ
  have hpow_c : c_min ^ Gℂ.natDegree ≤ c_min ^ near.card * c_min ^ far.card := by
    rw [← pow_add, hcard_sum]
    exact pow_le_pow_of_le_one hc_min_pos.le hc_min_le_one hcard_deg
  have hpow_H : mulHeight₁ x ^ (-5 : ℝ) ≤ (mulHeight₁ x ^ (-(5 / 2 : ℝ))) ^ near.card := by
    have hsq_eq : (mulHeight₁ x ^ (-(5 / 2 : ℝ))) ^ 2 = mulHeight₁ x ^ (-5 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hH_pos.le]
      norm_num
    rw [← hsq_eq]
    exact pow_le_pow_of_le_one (by positivity) hHr_le1 hnear_card
  calc c_min ^ Gℂ.natDegree * mulHeight₁ x ^ (-5 : ℝ)
      ≤ (c_min ^ near.card * c_min ^ far.card) *
          (mulHeight₁ x ^ (-(5 / 2 : ℝ))) ^ near.card :=
        mul_le_mul hpow_c hpow_H (by positivity) (by positivity)
    _ = ((c_min * mulHeight₁ x ^ (-(5 / 2 : ℝ))) ^ near.card) * (c_min ^ far.card) := by
        rw [mul_pow]; ring
    _ = (near.map f_lb).prod * (far.map f_lb).prod := by
        rw [hnear_prod, hfar_prod]
    _ = (Gℂ.roots.map f_lb).prod := by
        conv_rhs => rw [hsplit, Multiset.map_add, Multiset.prod_add]

end RothLowerBound

/-! ### 3. Coset-Wise Siegel Bound and Main Theorem -/

section SiegelMainProof

private lemma abs_rat_le_mulHeight₁ (q : ℚ) : |(q : ℝ)| ≤ mulHeight₁ q := by
  rw [Rat.mulHeight₁_eq_max, Rat.cast_def, abs_div, ← Int.cast_abs, Int.abs_eq_natAbs]
  have hden1 : (1 : ℝ) ≤ (q.den : ℝ) := by exact_mod_cast Nat.succ_le_of_lt q.pos
  rw [abs_of_pos (lt_of_lt_of_le one_pos hden1)]
  refine (div_le_self (Nat.cast_nonneg _) hden1).trans ?_
  exact_mod_cast le_max_left q.num.natAbs q.den

private lemma mulHeight₁_xCoord_some_eq_exp {W : Affine ℚ} {x y : ℚ}
    (hns : W.Nonsingular x y) :
    mulHeight₁ x = Real.exp (Affine.Point.some x y hns).naiveHeight := by
  rw [Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_some, Matrix.cons_val_zero,
    Rat.logHeight₁_eq_log_max, ← Rat.mulHeight₁_eq_max,
    Real.exp_log (Height.mulHeight₁_pos x)]

private lemma exists_coset_bound_zero (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {m : ℕ} (hm : 2 ≤ m) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {Q P : E.toAffine.Point}, P = m • Q →
      P ≠ 0 → |(P.xCoord : ℝ)| ≤ B * Real.exp (10 * Q.naiveHeight) := by
  let Φm : ℝ[X] := (E.Φ (m : ℤ)).map (algebraMap ℚ ℝ)
  let Ψm : ℝ[X] := (E.ΨSq (m : ℤ)).map (algebraMap ℚ ℝ)
  have hm1 : 1 ≤ m := by omega
  have hm_int : (m : ℤ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hΦ_deg : Φm.natDegree ≤ m ^ 2 := by
    refine Polynomial.natDegree_map_le.trans ?_
    have h := E.natDegree_Φ_le (m : ℤ)
    simp only [Int.natAbs_natCast] at h
    exact h
  have hΨ_ne_q : E.ΨSq (m : ℤ) ≠ 0 :=
    WeierstrassCurve.ΨSq_ne_zero_of_Δ_ne_zero E E.isUnit_Δ.ne_zero hm_int
  have hΨ_ne_r : Ψm ≠ 0 := Polynomial.map_ne_zero hΨ_ne_q
  have hΨ_deg_q : (E.ΨSq (m : ℤ)).natDegree = m ^ 2 - 1 := by
    have h := E.natDegree_ΨSq (n := (m : ℤ)) (by exact_mod_cast (by omega : m ≠ 0))
    simpa [Int.natAbs_natCast] using h
  have hΨ_deg : Ψm.natDegree = m ^ 2 - 1 := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective, hΨ_deg_q]
  have hΨ_deg1 : 1 ≤ Ψm.natDegree := by
    rw [hΨ_deg]
    have hm4 : 4 ≤ m ^ 2 := by nlinarith
    omega
  obtain ⟨M, hM1, hΨ_lower⟩ := exists_pos_half_leadingCoeff_mul_pow_le_abs_eval Ψm hΨ_ne_r hΨ_deg1
  have hlead_pos : 0 < |Ψm.leadingCoeff| :=
    abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hΨ_ne_r)
  obtain ⟨c_Ψ, hc_Ψ_pos, hc_Ψ_roth⟩ := exists_pos_roth_lower_bound (E.ΨSq (m : ℤ)) hΨ_ne_q
    fun α ↦ (rootMultiplicity_Φ_sub_and_ΨSq_le_two E hm1 0 α).2
  let C_Φ : ℝ := ∑ i ∈ Finset.range (m ^ 2 + 1), |Φm.coeff i|
  let B₁ : ℝ := 2 * C_Φ / |Ψm.leadingCoeff|
  let B₂ : ℝ := C_Φ * M ^ (m ^ 2) / c_Ψ
  let B : ℝ := max 1 (max B₁ B₂)
  refine ⟨B, le_max_left _ _, fun {Q P} hPQ hP0 ↦ ?_⟩
  rcases eq_or_ne Q 0 with rfl | hQ0
  · rw [nsmul_zero] at hPQ
    exact absurd hPQ hP0
  obtain ⟨xQ, yQ, hnsQ, rfl⟩ := Affine.Point.exists_eq_some_of_ne_zero hQ0
  obtain ⟨xP, yP, hnsP, hP_eq⟩ := Affine.Point.exists_eq_some_of_ne_zero hP0
  rw [hP_eq, Affine.Point.xCoord_some]
  have hmQ_eq : (m : ℤ) • Affine.Point.some xQ yQ hnsQ = Affine.Point.some xP yP hnsP := by
    rw [natCast_zsmul, ← hPQ, hP_eq]
  have hid := mul_eval_ΨSq_eq_eval_Φ_of_zsmul E hnsQ hnsP hmQ_eq
  have hΨ_eval_ne : (E.ΨSq (m : ℤ)).eval xQ ≠ 0 := by
    refine eval_ΨSq_ne_zero_of_zsmul_ne_zero E hnsQ ?_
    rw [natCast_zsmul, ← hPQ]
    exact hP0
  have hΨ_eval_eq : (((E.ΨSq (m : ℤ)).eval xQ : ℚ) : ℝ) = Ψm.eval (xQ : ℝ) :=
    cast_eval_eq_eval_map _ xQ
  have hΦ_eval_eq : (((E.Φ (m : ℤ)).eval xQ : ℚ) : ℝ) = Φm.eval (xQ : ℝ) :=
    cast_eval_eq_eval_map _ xQ
  have hid_r : |(xP : ℝ)| * |Ψm.eval (xQ : ℝ)| = |Φm.eval (xQ : ℝ)| := by
    have hq := congrArg (fun q : ℚ ↦ |(q : ℝ)|) hid
    rw [Rat.cast_mul, abs_mul, hΨ_eval_eq, hΦ_eval_eq] at hq
    exact hq
  have hPhi_bound : |Φm.eval (xQ : ℝ)| ≤ C_Φ * max 1 |(xQ : ℝ)| ^ (m ^ 2) :=
    abs_eval_le_coeffSum_mul_max_pow Φm hΦ_deg (xQ : ℝ)
  have hQ_nn : 0 ≤ (Affine.Point.some xQ yQ hnsQ).naiveHeight := Affine.Point.naiveHeight_nonneg _
  by_cases hlarge : M ≤ |(xQ : ℝ)|
  · have hxQ1 : 1 ≤ |(xQ : ℝ)| := le_trans hM1 hlarge
    have hmax_eq : max 1 |(xQ : ℝ)| = |(xQ : ℝ)| := max_eq_right hxQ1
    have hΨ_lb := hΨ_lower (xQ : ℝ) hlarge
    rw [hΨ_deg] at hΨ_lb
    have hm2_eq : m ^ 2 = (m ^ 2 - 1) + 1 := by
      have hm4 : 4 ≤ m ^ 2 := by nlinarith
      omega
    have hxP_le : |(xP : ℝ)| ≤ B₁ * |(xQ : ℝ)| := by
      have hmul : |(xP : ℝ)| * ((|Ψm.leadingCoeff| / 2) * |(xQ : ℝ)| ^ (m ^ 2 - 1)) ≤
          C_Φ * |(xQ : ℝ)| ^ (m ^ 2) := by
        calc |(xP : ℝ)| * ((|Ψm.leadingCoeff| / 2) * |(xQ : ℝ)| ^ (m ^ 2 - 1))
            ≤ |(xP : ℝ)| * |Ψm.eval (xQ : ℝ)| :=
              mul_le_mul_of_nonneg_left hΨ_lb (abs_nonneg _)
          _ = |Φm.eval (xQ : ℝ)| := hid_r
          _ ≤ C_Φ * |(xQ : ℝ)| ^ (m ^ 2) := by rwa [hmax_eq] at hPhi_bound
      have hdiv : 0 < (|Ψm.leadingCoeff| / 2) * |(xQ : ℝ)| ^ (m ^ 2 - 1) :=
        mul_pos (by positivity) (pow_pos (lt_of_lt_of_le one_pos hxQ1) _)
      have h1 := (le_div_iff₀ hdiv).mpr hmul
      refine h1.trans_eq ?_
      have hpow_ne : |(xQ : ℝ)| ^ (m ^ 2 - 1) ≠ 0 :=
        pow_ne_zero _ (lt_of_lt_of_le one_pos hxQ1).ne'
      have hl_ne : |Ψm.leadingCoeff| ≠ 0 := hlead_pos.ne'
      dsimp only [B₁]
      rw [hm2_eq, pow_succ]
      field_simp [hpow_ne, hl_ne]
      simp
    have hxQ_exp : |(xQ : ℝ)| ≤ Real.exp (10 * (Affine.Point.some xQ yQ hnsQ).naiveHeight) := by
      have h1 := (abs_rat_le_mulHeight₁ xQ).trans_eq (mulHeight₁_xCoord_some_eq_exp hnsQ)
      exact h1.trans (Real.exp_le_exp.mpr (by linarith))
    have hB₁_le : B₁ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
    have hB₁_nn : 0 ≤ B₁ := by positivity
    calc |(xP : ℝ)| ≤ B₁ * |(xQ : ℝ)| := hxP_le
      _ ≤ B * Real.exp (10 * (Affine.Point.some xQ yQ hnsQ).naiveHeight) :=
        mul_le_mul hB₁_le hxQ_exp (abs_nonneg _) (le_trans hB₁_nn hB₁_le)
  · push Not at hlarge
    have hmax_le : max 1 |(xQ : ℝ)| ≤ M := max_le hM1 hlarge.le
    have hΦ_const : |Φm.eval (xQ : ℝ)| ≤ C_Φ * M ^ (m ^ 2) :=
      hPhi_bound.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmax_le _)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    have hroth_lb : c_Ψ * mulHeight₁ xQ ^ (-5 : ℝ) ≤ |Ψm.eval (xQ : ℝ)| := by
      rw [← hΨ_eval_eq]
      exact hc_Ψ_roth xQ hΨ_eval_ne
    have hexp_eq : mulHeight₁ xQ ^ (-5 : ℝ) =
        Real.exp (-5 * (Affine.Point.some xQ yQ hnsQ).naiveHeight) := by
      rw [mulHeight₁_xCoord_some_eq_exp hnsQ, ← Real.exp_mul]
      ring_nf
    rw [hexp_eq] at hroth_lb
    have hxP_le : |(xP : ℝ)| ≤
        B₂ * Real.exp (5 * (Affine.Point.some xQ yQ hnsQ).naiveHeight) := by
      have h1 : |(xP : ℝ)| *
          (c_Ψ * Real.exp (-5 * (Affine.Point.some xQ yQ hnsQ).naiveHeight)) ≤
          C_Φ * M ^ (m ^ 2) :=
        (mul_le_mul_of_nonneg_left hroth_lb (abs_nonneg _)).trans (hid_r.le.trans hΦ_const)
      have hpos_d :
          0 < c_Ψ * Real.exp (-5 * (Affine.Point.some xQ yQ hnsQ).naiveHeight) :=
        mul_pos hc_Ψ_pos (Real.exp_pos _)
      have h2 := (le_div_iff₀ hpos_d).mpr h1
      refine h2.trans_eq ?_
      dsimp only [B₂]
      rw [show (-5 : ℝ) * (Affine.Point.some xQ yQ hnsQ).naiveHeight =
          -(5 * (Affine.Point.some xQ yQ hnsQ).naiveHeight) from by ring,
        Real.exp_neg, div_mul_eq_div_div, div_inv_eq_mul, div_mul_eq_mul_div]
    have hB₂_le : B₂ ≤ B := (le_max_right _ _).trans (le_max_right _ _)
    have hexp_le : Real.exp (5 * (Affine.Point.some xQ yQ hnsQ).naiveHeight) ≤
        Real.exp (10 * (Affine.Point.some xQ yQ hnsQ).naiveHeight) :=
      Real.exp_le_exp.mpr (by linarith)
    calc |(xP : ℝ)| ≤ B₂ * Real.exp (5 * (Affine.Point.some xQ yQ hnsQ).naiveHeight) := hxP_le
      _ ≤ B * Real.exp (10 * (Affine.Point.some xQ yQ hnsQ).naiveHeight) :=
        mul_le_mul hB₂_le hexp_le (Real.exp_pos _).le (by linarith [le_max_left 1 (max B₁ B₂)])

private lemma coset_eval_identities {b₂ b₄ b₆ b₈ xA xR Φq Ψq Fq S₁q P₁q : ℚ}
    (hF : Fq = (xA - xR) * Ψq) (hid : xA * Ψq = Φq)
    (hS : S₁q * (xA - xR) ^ 2 = 2 * (xA + xR) * (xA * xR) + b₂ * (xA * xR) + b₄ * (xA + xR) + b₆)
    (hP : P₁q * (xA - xR) ^ 2 = (xA * xR) ^ 2 - b₄ * (xA * xR) - b₆ * (xA + xR) - b₈) :
    S₁q * Fq ^ 2 = 2 * (Φq + xR * Ψq) * (Φq * xR) + b₂ * (Φq * xR) * Ψq +
        b₄ * (Φq + xR * Ψq) * Ψq + b₆ * Ψq ^ 2 ∧
      P₁q * Fq ^ 2 = (Φq * xR) ^ 2 - b₄ * (Φq * xR) * Ψq -
        b₆ * (Φq + xR * Ψq) * Ψq - b₈ * Ψq ^ 2 := by
  constructor
  · calc S₁q * Fq ^ 2 = (S₁q * (xA - xR) ^ 2) * Ψq ^ 2 := by rw [hF]; ring
      _ = (2 * (xA + xR) * (xA * xR) + b₂ * (xA * xR) + b₄ * (xA + xR) + b₆) * Ψq ^ 2 := by
          rw [hS]
      _ = 2 * (xA * Ψq + xR * Ψq) * ((xA * Ψq) * xR) + b₂ * ((xA * Ψq) * xR) * Ψq +
            b₄ * (xA * Ψq + xR * Ψq) * Ψq + b₆ * Ψq ^ 2 := by ring
      _ = 2 * (Φq + xR * Ψq) * (Φq * xR) + b₂ * (Φq * xR) * Ψq +
            b₄ * (Φq + xR * Ψq) * Ψq + b₆ * Ψq ^ 2 := by rw [hid]
  · calc P₁q * Fq ^ 2 = (P₁q * (xA - xR) ^ 2) * Ψq ^ 2 := by rw [hF]; ring
      _ = ((xA * xR) ^ 2 - b₄ * (xA * xR) - b₆ * (xA + xR) - b₈) * Ψq ^ 2 := by rw [hP]
      _ = ((xA * Ψq) * xR) ^ 2 - b₄ * ((xA * Ψq) * xR) * Ψq -
            b₆ * (xA * Ψq + xR * Ψq) * Ψq - b₈ * Ψq ^ 2 := by ring
      _ = (Φq * xR) ^ 2 - b₄ * (Φq * xR) * Ψq -
            b₆ * (Φq + xR * Ψq) * Ψq - b₈ * Ψq ^ 2 := by rw [hid]

private def cosetBoundConst (b₂ b₄ b₆ b₈ xR C_F C_Φ C_Ψ : ℝ) : ℝ :=
  let rx := |xR|
  let KS := 2 * (C_Φ + rx * C_Ψ) * (C_Φ * rx) + |b₂| * (C_Φ * rx) * C_Ψ +
    |b₄| * (C_Φ + rx * C_Ψ) * C_Ψ + |b₆| * C_Ψ ^ 2
  let KP := (C_Φ * rx) ^ 2 + |b₄| * (C_Φ * rx) * C_Ψ +
    |b₆| * (C_Φ + rx * C_Ψ) * C_Ψ + |b₈| * C_Ψ ^ 2
  C_F ^ 2 + KS + KP

private lemma cosetBoundConst_nonneg (b₂ b₄ b₆ b₈ xR C_F : ℝ) {C_Φ C_Ψ : ℝ}
    (hCΦ : 0 ≤ C_Φ) (hCΨ : 0 ≤ C_Ψ) :
    0 ≤ cosetBoundConst b₂ b₄ b₆ b₈ xR C_F C_Φ C_Ψ := by
  dsimp only [cosetBoundConst]
  positivity

private lemma coset_real_quad_bound {b₂ b₄ b₆ b₈ xR Φv Ψv Fv S₁ P₁ xP C_F C_Φ C_Ψ u : ℝ}
    {d : ℕ} (hquad : xP ^ 2 = S₁ * xP - P₁)
    (hφ : |Φv| ≤ C_Φ * u ^ d) (hψ : |Ψv| ≤ C_Ψ * u ^ d) (hF : |Fv| ≤ C_F * u ^ d)
    (hS_eq : S₁ * Fv ^ 2 = 2 * (Φv + xR * Ψv) * (Φv * xR) + b₂ * (Φv * xR) * Ψv +
      b₄ * (Φv + xR * Ψv) * Ψv + b₆ * Ψv ^ 2)
    (hP_eq : P₁ * Fv ^ 2 = (Φv * xR) ^ 2 - b₄ * (Φv * xR) * Ψv -
      b₆ * (Φv + xR * Ψv) * Ψv - b₈ * Ψv ^ 2) :
    |Fv| ^ 2 * |xP| ≤ cosetBoundConst b₂ b₄ b₆ b₈ xR C_F C_Φ C_Ψ * u ^ (2 * d) := by
  have hxP_le : |xP| ≤ 1 + |S₁| + |P₁| := by
    by_cases h1 : |xP| ≤ 1
    · linarith [abs_nonneg S₁, abs_nonneg P₁]
    · push Not at h1
      have hsq : |xP| ^ 2 ≤ (|S₁| + |P₁|) * |xP| := by
        calc |xP| ^ 2 = |xP ^ 2| := (abs_pow _ 2).symm
          _ = |S₁ * xP - P₁| := by rw [hquad]
          _ ≤ |S₁ * xP| + |P₁| := abs_sub _ _
          _ = |S₁| * |xP| + |P₁| := by rw [abs_mul]
          _ ≤ |S₁| * |xP| + |P₁| * |xP| :=
            add_le_add_right (le_mul_of_one_le_right (abs_nonneg P₁) h1.le) _
          _ = (|S₁| + |P₁|) * |xP| := by ring
      nlinarith [sq_nonneg |xP|]
  have hsum1 : |Φv + xR * Ψv| ≤ (C_Φ + |xR| * C_Ψ) * u ^ d := by
    calc |Φv + xR * Ψv| ≤ |Φv| + |xR| * |Ψv| := by
          simpa only [abs_mul] using abs_add_le Φv (xR * Ψv)
      _ ≤ C_Φ * u ^ d + |xR| * (C_Ψ * u ^ d) :=
          add_le_add hφ (mul_le_mul_of_nonneg_left hψ (abs_nonneg xR))
      _ = (C_Φ + |xR| * C_Ψ) * u ^ d := by ring
  have hprod1 : |Φv * xR| ≤ (C_Φ * |xR|) * u ^ d := by
    rw [abs_mul]
    calc |Φv| * |xR| ≤ (C_Φ * u ^ d) * |xR| := mul_le_mul_of_nonneg_right hφ (abs_nonneg xR)
      _ = (C_Φ * |xR|) * u ^ d := by ring
  have hsum_nn : 0 ≤ (C_Φ + |xR| * C_Ψ) * u ^ d := (abs_nonneg _).trans hsum1
  have hprod_nn : 0 ≤ (C_Φ * |xR|) * u ^ d := (abs_nonneg _).trans hprod1
  have hD_sq_S : |Fv| ^ 2 * |S₁| ≤
      (2 * (C_Φ + |xR| * C_Ψ) * (C_Φ * |xR|) + |b₂| * (C_Φ * |xR|) * C_Ψ +
        |b₄| * (C_Φ + |xR| * C_Ψ) * C_Ψ + |b₆| * C_Ψ ^ 2) * u ^ (2 * d) := by
    have habs_S : |Fv| ^ 2 * |S₁| = |S₁ * Fv ^ 2| := by rw [abs_mul, abs_pow, mul_comm]
    rw [habs_S, hS_eq]
    have hadd4 : ∀ a b c e : ℝ, |a + b + c + e| ≤ |a| + |b| + |c| + |e| := fun a b c e ↦ by
      linarith [abs_add_le (a + b + c) e, abs_add_le (a + b) c, abs_add_le a b]
    refine (hadd4 _ _ _ _).trans ?_
    have ht1 : |2 * (Φv + xR * Ψv) * (Φv * xR)| ≤
        2 * (C_Φ + |xR| * C_Ψ) * (C_Φ * |xR|) * u ^ (2 * d) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * |Φv + xR * Ψv| * |Φv * xR|
          ≤ 2 * ((C_Φ + |xR| * C_Ψ) * u ^ d) * ((C_Φ * |xR|) * u ^ d) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsum1 (by norm_num)) hprod1 (abs_nonneg _)
              (mul_nonneg (by norm_num) hsum_nn)
        _ = 2 * (C_Φ + |xR| * C_Ψ) * (C_Φ * |xR|) * u ^ (2 * d) := by
            rw [two_mul d, pow_add]; ring
    have ht2 : |b₂ * (Φv * xR) * Ψv| ≤ |b₂| * (C_Φ * |xR|) * C_Ψ * u ^ (2 * d) := by
      rw [abs_mul, abs_mul]
      calc |b₂| * |Φv * xR| * |Ψv| ≤ |b₂| * ((C_Φ * |xR|) * u ^ d) * (C_Ψ * u ^ d) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hprod1 (abs_nonneg _)) hψ (abs_nonneg _)
              (mul_nonneg (abs_nonneg _) hprod_nn)
        _ = |b₂| * (C_Φ * |xR|) * C_Ψ * u ^ (2 * d) := by rw [two_mul, pow_add]; ring
    have ht3 : |b₄ * (Φv + xR * Ψv) * Ψv| ≤ |b₄| * (C_Φ + |xR| * C_Ψ) * C_Ψ * u ^ (2 * d) := by
      rw [abs_mul, abs_mul]
      calc |b₄| * |Φv + xR * Ψv| * |Ψv| ≤ |b₄| * ((C_Φ + |xR| * C_Ψ) * u ^ d) * (C_Ψ * u ^ d) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsum1 (abs_nonneg _)) hψ (abs_nonneg _)
              (mul_nonneg (abs_nonneg _) hsum_nn)
        _ = |b₄| * (C_Φ + |xR| * C_Ψ) * C_Ψ * u ^ (2 * d) := by rw [two_mul, pow_add]; ring
    have ht4 : |b₆ * Ψv ^ 2| ≤ |b₆| * C_Ψ ^ 2 * u ^ (2 * d) := by
      rw [abs_mul, abs_pow]
      calc |b₆| * |Ψv| ^ 2 ≤ |b₆| * (C_Ψ * u ^ d) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hψ 2) (abs_nonneg _)
        _ = |b₆| * C_Ψ ^ 2 * u ^ (2 * d) := by rw [mul_pow, ← pow_mul]; ring
    linarith
  have hD_sq_P : |Fv| ^ 2 * |P₁| ≤
      ((C_Φ * |xR|) ^ 2 + |b₄| * (C_Φ * |xR|) * C_Ψ +
        |b₆| * (C_Φ + |xR| * C_Ψ) * C_Ψ + |b₈| * C_Ψ ^ 2) * u ^ (2 * d) := by
    have habs_P : |Fv| ^ 2 * |P₁| = |P₁ * Fv ^ 2| := by rw [abs_mul, abs_pow, mul_comm]
    rw [habs_P, hP_eq]
    have hsub4 : ∀ a b c e : ℝ, |a - b - c - e| ≤ |a| + |b| + |c| + |e| := fun a b c e ↦ by
      linarith [abs_sub (a - b - c) e, abs_sub (a - b) c, abs_sub a b]
    refine (hsub4 _ _ _ _).trans ?_
    have ht1 : |(Φv * xR) ^ 2| ≤ (C_Φ * |xR|) ^ 2 * u ^ (2 * d) := by
      rw [abs_pow]
      calc |Φv * xR| ^ 2 ≤ ((C_Φ * |xR|) * u ^ d) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hprod1 2
        _ = (C_Φ * |xR|) ^ 2 * u ^ (2 * d) := by rw [mul_pow, ← pow_mul]; ring
    have ht2 : |b₄ * (Φv * xR) * Ψv| ≤ |b₄| * (C_Φ * |xR|) * C_Ψ * u ^ (2 * d) := by
      rw [abs_mul, abs_mul]
      calc |b₄| * |Φv * xR| * |Ψv| ≤ |b₄| * ((C_Φ * |xR|) * u ^ d) * (C_Ψ * u ^ d) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hprod1 (abs_nonneg _)) hψ (abs_nonneg _)
              (mul_nonneg (abs_nonneg _) hprod_nn)
        _ = |b₄| * (C_Φ * |xR|) * C_Ψ * u ^ (2 * d) := by rw [two_mul, pow_add]; ring
    have ht3 : |b₆ * (Φv + xR * Ψv) * Ψv| ≤ |b₆| * (C_Φ + |xR| * C_Ψ) * C_Ψ * u ^ (2 * d) := by
      rw [abs_mul, abs_mul]
      calc |b₆| * |Φv + xR * Ψv| * |Ψv| ≤ |b₆| * ((C_Φ + |xR| * C_Ψ) * u ^ d) * (C_Ψ * u ^ d) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsum1 (abs_nonneg _)) hψ (abs_nonneg _)
              (mul_nonneg (abs_nonneg _) hsum_nn)
        _ = |b₆| * (C_Φ + |xR| * C_Ψ) * C_Ψ * u ^ (2 * d) := by rw [two_mul, pow_add]; ring
    have ht4 : |b₈ * Ψv ^ 2| ≤ |b₈| * C_Ψ ^ 2 * u ^ (2 * d) := by
      rw [abs_mul, abs_pow]
      calc |b₈| * |Ψv| ^ 2 ≤ |b₈| * (C_Ψ * u ^ d) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hψ 2) (abs_nonneg _)
        _ = |b₈| * C_Ψ ^ 2 * u ^ (2 * d) := by rw [mul_pow, ← pow_mul]; ring
    linarith
  have hD_sq_1 : |Fv| ^ 2 ≤ C_F ^ 2 * u ^ (2 * d) := by
    calc |Fv| ^ 2 ≤ (C_F * u ^ d) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hF 2
      _ = C_F ^ 2 * u ^ (2 * d) := by rw [mul_pow, ← pow_mul]; ring
  have hmul := mul_le_mul_of_nonneg_left hxP_le (sq_nonneg |Fv|)
  dsimp only [cosetBoundConst]
  linarith

private lemma coset_dichotomy_bound {M c_F K xQ_abs Fv_abs xP_abs hQ : ℝ} {d : ℕ}
    (hM1 : 1 ≤ M) (hc_F : 0 < c_F) (hK : 0 ≤ K) (hhQ : 0 ≤ hQ)
    (hxP_nn : 0 ≤ xP_abs)
    (hquad : Fv_abs ^ 2 * xP_abs ≤ K * max 1 xQ_abs ^ (2 * d))
    (hlarge_imp : M ≤ xQ_abs → 1 / 2 * xQ_abs ^ d ≤ Fv_abs)
    (hsmall_imp : xQ_abs < M → c_F * Real.exp (-5 * hQ) ≤ Fv_abs) :
    xP_abs ≤ max (4 * K) (K * M ^ (2 * d) / c_F ^ 2) * Real.exp (10 * hQ) := by
  have hexp_ge1 : 1 ≤ Real.exp (10 * hQ) := Real.one_le_exp (by linarith)
  by_cases hlarge : M ≤ xQ_abs
  · have hxQ1 : 1 ≤ xQ_abs := le_trans hM1 hlarge
    have hu_eq : max 1 xQ_abs = xQ_abs := max_eq_right hxQ1
    have hFr_lb := hlarge_imp hlarge
    have hD_sq_lb : (1 / 4 : ℝ) * xQ_abs ^ (2 * d) ≤ Fv_abs ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hFr_lb 2
      calc (1 / 4 : ℝ) * xQ_abs ^ (2 * d) = (1 / 2 * xQ_abs ^ d) ^ 2 := by
            rw [mul_pow, ← pow_mul]; ring
        _ ≤ Fv_abs ^ 2 := hsq
    have hu_pos : 0 < xQ_abs ^ (2 * d) := pow_pos (lt_of_lt_of_le one_pos hxQ1) _
    rw [hu_eq] at hquad
    have hmul : (1 / 4 : ℝ) * xQ_abs ^ (2 * d) * xP_abs ≤ K * xQ_abs ^ (2 * d) :=
      (mul_le_mul_of_nonneg_right hD_sq_lb hxP_nn).trans hquad
    have h4K : xP_abs ≤ 4 * K := by nlinarith [hmul, hu_pos]
    have hle_max : 4 * K ≤ max (4 * K) (K * M ^ (2 * d) / c_F ^ 2) := le_max_left _ _
    exact h4K.trans (hle_max.trans (le_mul_of_one_le_right (by positivity) hexp_ge1))
  · push Not at hlarge
    have hu_le : max 1 xQ_abs ≤ M := max_le hM1 hlarge.le
    have hbound_const : Fv_abs ^ 2 * xP_abs ≤ K * M ^ (2 * d) :=
      hquad.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu_le _) hK)
    have hroth := hsmall_imp hlarge
    have hD_sq_lb : c_F ^ 2 * Real.exp (-10 * hQ) ≤ Fv_abs ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hroth 2
      calc c_F ^ 2 * Real.exp (-10 * hQ) = (c_F * Real.exp (-5 * hQ)) ^ 2 := by
            rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
        _ ≤ Fv_abs ^ 2 := hsq
    have hpos_d : 0 < c_F ^ 2 * Real.exp (-10 * hQ) :=
      mul_pos (pow_pos hc_F 2) (Real.exp_pos _)
    have hmul : (c_F ^ 2 * Real.exp (-10 * hQ)) * xP_abs ≤ K * M ^ (2 * d) :=
      (mul_le_mul_of_nonneg_right hD_sq_lb hxP_nn).trans hbound_const
    have h1 := (le_div_iff₀' hpos_d).mpr hmul
    have hB2 : xP_abs ≤ (K * M ^ (2 * d) / c_F ^ 2) * Real.exp (10 * hQ) := by
      refine h1.trans_eq ?_
      rw [show (-10 : ℝ) * hQ = -(10 * hQ) from by ring,
        Real.exp_neg, div_mul_eq_div_div, div_inv_eq_mul, div_mul_eq_mul_div]
    exact hB2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

private lemma exists_coset_bound_of_ne_zero (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {m : ℕ} (hm : 2 ≤ m) {R : E.toAffine.Point} (hR : R ≠ 0) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {Q P : E.toAffine.Point}, P = m • Q + R →
      P ≠ 0 → |(P.xCoord : ℝ)| ≤ B * Real.exp (10 * Q.naiveHeight) := by
  obtain ⟨xR, yR, hnsR, rfl⟩ := Affine.Point.exists_eq_some_of_ne_zero hR
  let F_poly : ℚ[X] := E.Φ (m : ℤ) - C xR * E.ΨSq (m : ℤ)
  have hF_monic_q : F_poly.Monic := E.monic_Φ_sub_C_mul_ΨSq (m : ℤ) xR
  have hF_deg_q : F_poly.natDegree = m ^ 2 := by
    have hle : (C xR * E.ΨSq (m : ℤ)).natDegree < (E.Φ (m : ℤ)).natDegree := by
      rw [natDegree_Φ]
      refine (natDegree_C_mul_le _ _).trans_lt ((E.natDegree_ΨSq_le (m : ℤ)).trans_lt ?_)
      have hm4 : 4 ≤ m ^ 2 := by nlinarith
      simp only [Int.natAbs_natCast]
      omega
    dsimp only [F_poly]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hle, natDegree_Φ]
    simp
  let Fr : ℝ[X] := F_poly.map (algebraMap ℚ ℝ)
  let Φr : ℝ[X] := (E.Φ (m : ℤ)).map (algebraMap ℚ ℝ)
  let Ψr : ℝ[X] := (E.ΨSq (m : ℤ)).map (algebraMap ℚ ℝ)
  have hFr_monic : Fr.Monic := hF_monic_q.map (algebraMap ℚ ℝ)
  have hFr_ne : Fr ≠ 0 := hFr_monic.ne_zero
  have hFr_deg : Fr.natDegree = m ^ 2 := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective, hF_deg_q]
  have hFr_deg1 : 1 ≤ Fr.natDegree := by
    rw [hFr_deg]
    have hm4 : 4 ≤ m ^ 2 := by nlinarith
    omega
  obtain ⟨M, hM1, hFr_lower⟩ :=
    exists_pos_half_leadingCoeff_mul_pow_le_abs_eval Fr hFr_ne hFr_deg1
  have hFr_lead : |Fr.leadingCoeff| = 1 := by rw [hFr_monic.leadingCoeff, abs_one]
  rw [hFr_lead, hFr_deg] at hFr_lower
  obtain ⟨c_F, hc_F_pos, hc_F_roth⟩ := exists_pos_roth_lower_bound F_poly hF_monic_q.ne_zero
    fun α ↦ (rootMultiplicity_Φ_sub_and_ΨSq_le_two E (by omega : 1 ≤ m) xR α).1
  let C_F : ℝ := ∑ i ∈ Finset.range (m ^ 2 + 1), |Fr.coeff i|
  let C_Φ : ℝ := ∑ i ∈ Finset.range (m ^ 2 + 1), |Φr.coeff i|
  let C_Ψ : ℝ := ∑ i ∈ Finset.range (m ^ 2 + 1), |Ψr.coeff i|
  have hΦ_deg : Φr.natDegree ≤ m ^ 2 := Polynomial.natDegree_map_le.trans
    (by simpa only [Int.natAbs_natCast] using E.natDegree_Φ_le (m : ℤ))
  have hΨ_deg : Ψr.natDegree ≤ m ^ 2 := Polynomial.natDegree_map_le.trans
    (by have h := E.natDegree_ΨSq_le (m : ℤ); simp only [Int.natAbs_natCast] at h; omega)
  let K : ℝ := cosetBoundConst E.b₂ E.b₄ E.b₆ E.b₈ xR C_F C_Φ C_Ψ
  have hK_nn : 0 ≤ K := cosetBoundConst_nonneg _ _ _ _ _ _
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  let x2R : ℝ := |((2 • Affine.Point.some xR yR hnsR).xCoord : ℝ)|
  let B₀ : ℝ := max (4 * K) (K * M ^ (2 * (m ^ 2)) / c_F ^ 2)
  let B : ℝ := max 1 (max (max |(xR : ℝ)| x2R) B₀)
  have hB1 : 1 ≤ B := le_max_left _ _
  refine ⟨B, hB1, fun {Q P} hPQ hP0 ↦ ?_⟩
  have hQ_nn : 0 ≤ Q.naiveHeight := Affine.Point.naiveHeight_nonneg Q
  have hexp_ge1 : 1 ≤ Real.exp (10 * Q.naiveHeight) := Real.one_le_exp (by linarith)
  by_cases hmQ0 : m • Q = 0
  · have hPR : P = .some xR yR hnsR := by simpa [hmQ0] using hPQ
    have hrx : |(P.xCoord : ℝ)| = |(xR : ℝ)| := by rw [hPR, Affine.Point.xCoord_some]
    have hrx_le : |(xR : ℝ)| ≤ B :=
      (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    rw [hrx]
    exact hrx_le.trans (le_mul_of_one_le_right ((abs_nonneg _).trans hrx_le) hexp_ge1)
  obtain ⟨xA, yA, hnsA, hmQ_eq⟩ := Affine.Point.exists_eq_some_of_ne_zero hmQ0
  by_cases hxAR : xA = xR
  · have hcoord_eq : (m • Q).xCoord = (Affine.Point.some xR yR hnsR).xCoord := by
      rw [hmQ_eq, Affine.Point.xCoord_some, Affine.Point.xCoord_some, hxAR]
    rcases Affine.Point.eq_or_eq_neg_of_xCoord_eq hmQ0 (Affine.Point.some_ne_zero hnsR)
        hcoord_eq with h_eq | h_neg
    · have hP2 : P = 2 • Affine.Point.some xR yR hnsR := by rw [hPQ, h_eq, two_nsmul]
      have hx2R_le : x2R ≤ B :=
        (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
      calc |(P.xCoord : ℝ)| = x2R := by rw [hP2]
        _ ≤ B := hx2R_le
        _ ≤ B * Real.exp (10 * Q.naiveHeight) :=
          le_mul_of_one_le_right (zero_le_one.trans hB1) hexp_ge1
    · exfalso
      apply hP0
      rw [hPQ, h_neg, neg_add_cancel]
  have hQ0 : Q ≠ 0 := by rintro rfl; exact hmQ0 (nsmul_zero m)
  obtain ⟨xQ, yQ, hnsQ, rfl⟩ := Affine.Point.exists_eq_some_of_ne_zero hQ0
  have hzsmul : (m : ℤ) • Affine.Point.some xQ yQ hnsQ = Affine.Point.some xA yA hnsA := by
    rw [natCast_zsmul, hmQ_eq]
  have hid := mul_eval_ΨSq_eq_eval_Φ_of_zsmul E hnsQ hnsA hzsmul
  have hΨ_ne : (E.ΨSq (m : ℤ)).eval xQ ≠ 0 :=
    eval_ΨSq_ne_zero_of_zsmul_ne_zero E hnsQ (by rw [natCast_zsmul]; exact hmQ0)
  have hF_eval_eq : F_poly.eval xQ = (xA - xR) * (E.ΨSq (m : ℤ)).eval xQ := by
    simp only [F_poly, eval_sub, eval_mul, eval_C]
    linear_combination -hid
  have hF_eval_ne : F_poly.eval xQ ≠ 0 :=
    hF_eval_eq ▸ mul_ne_zero (sub_ne_zero.mpr hxAR) hΨ_ne
  let P' : E.toAffine.Point := Affine.Point.some xA yA hnsA - Affine.Point.some xR yR hnsR
  have hP_add : P = Affine.Point.some xA yA hnsA + Affine.Point.some xR yR hnsR := by
    rw [hPQ, hmQ_eq]
  obtain ⟨hS_id, hP_id⟩ := coset_eval_identities hF_eval_eq hid
    (hP_add ▸ addX_add_subX_eq hnsA hnsR hxAR)
    (hP_add ▸ addX_mul_subX_eq hnsA hnsR hxAR)
  have hF_r : ((F_poly.eval xQ : ℚ) : ℝ) = Fr.eval (xQ : ℝ) := cast_eval_eq_eval_map _ xQ
  have hΦ_r : (((E.Φ (m : ℤ)).eval xQ : ℚ) : ℝ) = Φr.eval (xQ : ℝ) := cast_eval_eq_eval_map _ xQ
  have hΨ_r : (((E.ΨSq (m : ℤ)).eval xQ : ℚ) : ℝ) = Ψr.eval (xQ : ℝ) :=
    cast_eval_eq_eval_map _ xQ
  have hS_r : ((P.xCoord + P'.xCoord : ℚ) : ℝ) * (Fr.eval (xQ : ℝ)) ^ 2 =
      2 * (Φr.eval (xQ : ℝ) + (xR : ℝ) * Ψr.eval (xQ : ℝ)) * (Φr.eval (xQ : ℝ) * (xR : ℝ)) +
        (E.b₂ : ℝ) * (Φr.eval (xQ : ℝ) * (xR : ℝ)) * Ψr.eval (xQ : ℝ) +
        (E.b₄ : ℝ) * (Φr.eval (xQ : ℝ) + (xR : ℝ) * Ψr.eval (xQ : ℝ)) * Ψr.eval (xQ : ℝ) +
        (E.b₆ : ℝ) * (Ψr.eval (xQ : ℝ)) ^ 2 := by
    have hr := congrArg (fun q : ℚ ↦ (q : ℝ)) hS_id
    simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, hF_r, hΦ_r, hΨ_r]
      using hr
  have hP_r : ((P.xCoord * P'.xCoord : ℚ) : ℝ) * (Fr.eval (xQ : ℝ)) ^ 2 =
      (Φr.eval (xQ : ℝ) * (xR : ℝ)) ^ 2 -
        (E.b₄ : ℝ) * (Φr.eval (xQ : ℝ) * (xR : ℝ)) * Ψr.eval (xQ : ℝ) -
        (E.b₆ : ℝ) * (Φr.eval (xQ : ℝ) + (xR : ℝ) * Ψr.eval (xQ : ℝ)) * Ψr.eval (xQ : ℝ) -
        (E.b₈ : ℝ) * (Ψr.eval (xQ : ℝ)) ^ 2 := by
    have hr := congrArg (fun q : ℚ ↦ (q : ℝ)) hP_id
    simpa only [Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, hF_r, hΦ_r, hΨ_r]
      using hr
  have hquad_P : (P.xCoord : ℝ) ^ 2 =
      ((P.xCoord + P'.xCoord : ℚ) : ℝ) * (P.xCoord : ℝ) - ((P.xCoord * P'.xCoord : ℚ) : ℝ) := by
    push_cast; ring
  have hquad_bound := coset_real_quad_bound hquad_P
    (abs_eval_le_coeffSum_mul_max_pow Φr hΦ_deg (xQ : ℝ))
    (abs_eval_le_coeffSum_mul_max_pow Ψr hΨ_deg (xQ : ℝ))
    (abs_eval_le_coeffSum_mul_max_pow Fr hFr_deg.le (xQ : ℝ))
    hS_r hP_r
  have hB₀_bound : |(P.xCoord : ℝ)| ≤
      B₀ * Real.exp (10 * (Affine.Point.some xQ yQ hnsQ).naiveHeight) :=
    coset_dichotomy_bound hM1 hc_F_pos hK_nn hQ_nn (abs_nonneg _)
      hquad_bound (fun hM ↦ hFr_lower (xQ : ℝ) hM) (fun _ ↦ by
        have hr := hc_F_roth xQ hF_eval_ne
        rw [hF_r, mulHeight₁_xCoord_some_eq_exp hnsQ, ← Real.exp_mul] at hr
        convert hr using 3
        ring)
  have hB₀_le : B₀ ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  exact hB₀_bound.trans (mul_le_mul_of_nonneg_right hB₀_le (Real.exp_pos _).le)

private lemma exists_coset_reps (E : WeierstrassCurve ℚ) [E.IsElliptic] {m : ℕ} (hm : 1 ≤ m) :
    ∃ reps : Finset E.toAffine.Point, reps.Nonempty ∧
      ∀ P : E.toAffine.Point, ∃ Q : E.toAffine.Point, ∃ R ∈ reps, P = m • Q + R := by
  classical
  have hFG : Module.Finite ℤ E.toAffine.Point := inferInstance
  obtain ⟨n, s, hs⟩ := hFG.exists_fin
  let box : Finset (Fin n → ℤ) := Fintype.piFinset (fun _ : Fin n ↦ Finset.Ico (0 : ℤ) (m : ℤ))
  have hbox_ne : box.Nonempty := by
    refine ⟨0, Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_Ico.mpr ?_⟩
    simp only [Pi.zero_apply]
    exact ⟨le_rfl, by exact_mod_cast hm⟩
  let toPt : (Fin n → ℤ) → E.toAffine.Point := fun c ↦ ∑ i, c i • s i
  let reps : Finset E.toAffine.Point := box.image toPt
  refine ⟨reps, hbox_ne.image toPt, fun P ↦ ?_⟩
  have hmem : P ∈ Submodule.span ℤ (Set.range s) := hs.symm ▸ Submodule.mem_top
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hmem
  let q : Fin n → ℤ := fun i ↦ c i / (m : ℤ)
  let r : Fin n → ℤ := fun i ↦ c i % (m : ℤ)
  have hm_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hr_mem : r ∈ box := Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Ico.mpr
    ⟨Int.emod_nonneg (c i) hm_pos.ne', Int.emod_lt_of_pos (c i) hm_pos⟩
  refine ⟨toPt q, toPt r, Finset.mem_image_of_mem toPt hr_mem, ?_⟩
  dsimp only [toPt]
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← natCast_zsmul, smul_smul, ← add_zsmul,
    show (m : ℤ) * q i + r i = c i from Int.mul_ediv_add_emod (c i) m]

/-- **Siegel's Quantitative Height Bound** (Silverman 2009, *The Arithmetic of Elliptic Curves*,
2nd ed., Chapter IX, Theorem 3.1, proved unconditionally under standard Lean axioms): for an
elliptic curve `E` over `ℚ` and every `ε > 0`, there exists `C ≥ 0` such that
`Real.log |x| ≤ ε * P.naiveHeight + C` for every affine point `P = (x, y) ∈ E(ℚ)` with `x ≠ 0`.
-/
theorem siegel_log_abs_x_le_mul_naiveHeight (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x y : ℚ} (_ : x ≠ 0) (hns : E.toAffine.Nonsingular x y),
      Real.log |(x : ℝ)| ≤ ε * (WeierstrassCurve.Affine.Point.some x y hns).naiveHeight + C := by
  classical
  let m : ℕ := Nat.ceil (Real.sqrt (20 / ε)) + 2
  have hm2 : 2 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  have hm_sq : 20 / ε ≤ (m : ℝ) ^ 2 := by
    have hsqrt_le : Real.sqrt (20 / ε) ≤ (m : ℝ) := by
      have h1 : Real.sqrt (20 / ε) ≤ (Nat.ceil (Real.sqrt (20 / ε)) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (Real.sqrt (20 / ε)) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega :
        Nat.ceil (Real.sqrt (20 / ε)) ≤ m)
      exact h1.trans h2
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hm_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have h20_le : 20 / (m : ℝ) ^ 2 ≤ ε := by
    rw [div_le_iff₀ hm_pos]
    have := (div_le_iff₀ hε).mp hm_sq
    linarith
  obtain ⟨D, hD⟩ := Affine.Point.abs_canonicalHeight_sub_naiveHeight_le (W := E.toAffine)
  have hD_nn : 0 ≤ D := le_trans (abs_nonneg _) (hD 0)
  obtain ⟨reps, hreps_ne, hreps⟩ := exists_coset_reps E hm1
  have hcoset : ∀ R : E.toAffine.Point, ∃ C_R : ℝ, 0 ≤ C_R ∧
      ∀ {x y : ℚ} (_ : x ≠ 0) (hns : E.toAffine.Nonsingular x y) (Q : E.toAffine.Point),
        Affine.Point.some x y hns = m • Q + R →
        Real.log |(x : ℝ)| ≤ ε * (Affine.Point.some x y hns).naiveHeight + C_R := by
    intro R
    have hB : ∃ B : ℝ, 1 ≤ B ∧ ∀ {Q P : E.toAffine.Point}, P = m • Q + R → P ≠ 0 →
        |(P.xCoord : ℝ)| ≤ B * Real.exp (10 * Q.naiveHeight) := by
      by_cases hR0 : R = 0
      · subst hR0
        obtain ⟨B, hB1, hB⟩ := exists_coset_bound_zero E hm2
        exact ⟨B, hB1, fun hPQ hP0 ↦ hB (by simpa using hPQ) hP0⟩
      · exact exists_coset_bound_of_ne_zero E hm2 hR0
    obtain ⟨B, hB1, hB⟩ := hB
    have hB_pos : 0 < B := lt_of_lt_of_le one_pos hB1
    let C_R : ℝ := Real.log B + 20 / (m : ℝ) ^ 2 * (D + R.canonicalHeight) + 10 * D
    have hCR_nn : 0 ≤ C_R := by
      have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB1
      have hR_nn : 0 ≤ R.canonicalHeight := R.canonicalHeight_nonneg
      positivity
    refine ⟨C_R, hCR_nn, fun {x y} hx hns Q hPQ ↦ ?_⟩
    let P : E.toAffine.Point := Affine.Point.some x y hns
    have hx_pos : 0 < |(x : ℝ)| := abs_pos.mpr (Rat.cast_ne_zero.mpr hx)
    have hB_le := hB hPQ (Affine.Point.some_ne_zero hns)
    rw [Affine.Point.xCoord_some] at hB_le
    have hlog_le : Real.log |(x : ℝ)| ≤ Real.log B + 10 * Q.naiveHeight := by
      have hl := Real.log_le_log hx_pos hB_le
      rwa [Real.log_mul hB_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
    have hQ_can : Q.naiveHeight ≤ Q.canonicalHeight + D := by
      have hq := hD Q
      rw [abs_sub_comm] at hq
      exact sub_le_iff_le_add'.mp (abs_le.mp hq).2
    have hmQ_can : (m : ℝ) ^ 2 * Q.canonicalHeight = (P - R).canonicalHeight := by
      have hsub : P - R = m • Q := sub_eq_of_eq_add hPQ
      rw [hsub, Affine.Point.canonicalHeight_nsmul]
    have hpar : (P - R).canonicalHeight ≤ 2 * (P.canonicalHeight + R.canonicalHeight) := by
      linarith [Affine.Point.canonicalHeight_parallelogram_law P R,
        Affine.Point.canonicalHeight_nonneg (P + R)]
    have hQ_can_le : Q.canonicalHeight ≤
        2 / (m : ℝ) ^ 2 * (P.canonicalHeight + R.canonicalHeight) := by
      rw [div_mul_eq_mul_div, le_div_iff₀' hm_pos]
      linarith
    have hP_can : P.canonicalHeight ≤ P.naiveHeight + D :=
      sub_le_iff_le_add'.mp (abs_le.mp (hD P)).2
    have h10Q : 10 * Q.naiveHeight ≤
        20 / (m : ℝ) ^ 2 * P.naiveHeight + 20 / (m : ℝ) ^ 2 * (D + R.canonicalHeight) + 10 * D := by
      have h1 : 10 * Q.canonicalHeight ≤
          20 / (m : ℝ) ^ 2 * (P.canonicalHeight + R.canonicalHeight) := by
        calc 10 * Q.canonicalHeight
            ≤ 10 * (2 / (m : ℝ) ^ 2 * (P.canonicalHeight + R.canonicalHeight)) :=
              mul_le_mul_of_nonneg_left hQ_can_le (by norm_num : (0 : ℝ) ≤ 10)
          _ = 20 / (m : ℝ) ^ 2 * (P.canonicalHeight + R.canonicalHeight) := by ring
      have h2 : 20 / (m : ℝ) ^ 2 * (P.canonicalHeight + R.canonicalHeight) ≤
          20 / (m : ℝ) ^ 2 * P.naiveHeight + 20 / (m : ℝ) ^ 2 * (D + R.canonicalHeight) := by
        have h3 : P.canonicalHeight + R.canonicalHeight ≤
            P.naiveHeight + (D + R.canonicalHeight) := by linarith
        have hmul := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 20 / (m : ℝ) ^ 2)
        linarith
      linarith
    have hP_nn : 0 ≤ P.naiveHeight := P.naiveHeight_nonneg
    have heps : 20 / (m : ℝ) ^ 2 * P.naiveHeight ≤ ε * P.naiveHeight :=
      mul_le_mul_of_nonneg_right h20_le hP_nn
    linarith
  choose C_fn hC_nn hC_bound using hcoset
  let C : ℝ := reps.sup' hreps_ne C_fn
  have hC_nonneg : 0 ≤ C := by
    obtain ⟨R₀, hR₀⟩ := hreps_ne
    exact (hC_nn R₀).trans (Finset.le_sup' C_fn hR₀)
  refine ⟨C, hC_nonneg, fun {x y} hx hns ↦ ?_⟩
  obtain ⟨Q, R, hR_mem, hPQ⟩ := hreps (Affine.Point.some x y hns)
  linarith [hC_bound R hx hns Q hPQ, Finset.le_sup' C_fn hR_mem]

end SiegelMainProof

/-! ### 4. Hypothesis-Sharpness and Finite-Group Base Case -/

section SharpnessAndFiniteBaseCase

/-- **Sharpness counterexample (necessity of nonsingularity / `IsElliptic` in Siegel's height
bound, under standard Lean axioms)**: the singular cuspidal cubic `W : y² = x³` over `ℚ` is not
elliptic (`Δ = 0`), and its nonsingular rational points `(t², t³)` (`t ≥ 1`) satisfy
`Real.log |x| = (1 / 2) * P.naiveHeight + Real.log t`, violating Siegel's bound at `ε = 1 / 2` for
every constant `C : ℝ`. -/
theorem not_siegel_log_abs_x_le_mul_naiveHeight_cuspidal :
    let W : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, 0⟩
    ¬ W.IsElliptic ∧
      ¬ ∃ C : ℝ, ∀ {x y : ℚ} (_ : x ≠ 0) (hns : W.toAffine.Nonsingular x y),
        Real.log |(x : ℝ)| ≤
          (1 / 2 : ℝ) * (WeierstrassCurve.Affine.Point.some x y hns).naiveHeight + C := by
  intro W
  refine ⟨?_, ?_⟩
  · rw [WeierstrassCurve.isElliptic_iff]
    have hΔ : W.Δ = 0 := by
      norm_num [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    rw [hΔ]
    exact not_isUnit_zero
  · rintro ⟨C, hC⟩
    obtain ⟨t, ht⟩ := exists_nat_gt (Real.exp C)
    set m : ℕ := t + 1
    have hm_pos : 0 < m := Nat.succ_pos t
    have hm_exp : Real.exp C < (m : ℝ) := lt_trans ht (by exact_mod_cast Nat.lt_succ_self t)
    set x : ℚ := (m : ℚ) ^ 2
    set y : ℚ := (m : ℚ) ^ 3
    have hx_ne : x ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hm_pos.ne')
    have hns : W.toAffine.Nonsingular x y := by
      rw [Affine.nonsingular_iff', Affine.equation_iff]
      refine ⟨?_, Or.inr ?_⟩
      · simp only [W, x, y]
        ring
      · simp only [W, x, y]
        positivity
    have hbound := hC hx_ne hns
    have hx_nat : x = ((m ^ 2 : ℕ) : ℚ) := by
      push_cast [x]
      rfl
    have hnaive : (Affine.Point.some x y hns).naiveHeight = 2 * Real.log (m : ℝ) := by
      rw [Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_some, Matrix.cons_val_zero,
        Rat.logHeight₁_eq_log_max, hx_nat, Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast]
      push_cast
      have h1_le : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
        nlinarith
      rw [max_eq_left h1_le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.log_pow (m : ℝ) 2]
    have hlogx : Real.log |(x : ℝ)| = 2 * Real.log (m : ℝ) := by
      have hx_nonneg : (0 : ℝ) ≤ (x : ℝ) := by
        simp only [x]
        positivity
      rw [abs_of_nonneg hx_nonneg]
      simp only [x, Rat.cast_pow, Rat.cast_natCast,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.log_pow (m : ℝ) 2]
    have hlog_le : Real.log (m : ℝ) ≤ C := by
      rw [hlogx, hnaive] at hbound
      linarith
    have hC_lt : C < Real.log (m : ℝ) := by
      rw [← Real.log_exp C]
      exact Real.log_lt_log (Real.exp_pos C) hm_exp
    linarith [hlog_le, hC_lt]

/-- **Unconditional base case of Siegel's height bound when `E(ℚ)` is finite**: if an elliptic
curve `E` over `ℚ` has only finitely many rational points, then Siegel's bound holds for every
`ε > 0`. -/
theorem siegel_log_abs_x_le_mul_naiveHeight_of_finite (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hfin : {_P : E.toAffine.Point | True}.Finite) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x y : ℚ} (_ : x ≠ 0) (hns : E.toAffine.Nonsingular x y),
      Real.log |(x : ℝ)| ≤ ε * (WeierstrassCurve.Affine.Point.some x y hns).naiveHeight + C := by
  obtain ⟨D, hD⟩ := Affine.Point.abs_canonicalHeight_sub_naiveHeight_le (W := E.toAffine)
  have hD_nonneg : 0 ≤ D := le_trans (abs_nonneg _) (hD 0)
  let S : Finset E.toAffine.Point := hfin.toFinset
  have h0_mem : (0 : E.toAffine.Point) ∈ S := hfin.mem_toFinset.mpr trivial
  let f : E.toAffine.Point → ℝ := fun P ↦ match P with
    | 0 => 0
    | .some x y hns =>
      Real.log (max |(x : ℝ)| 1) - ε * (Affine.Point.some x y hns).canonicalHeight
  let M : ℝ := S.sup' ⟨0, h0_mem⟩ f
  have hM_nonneg : 0 ≤ M := by
    have hf0 : f 0 = 0 := rfl
    rw [← hf0]
    exact Finset.le_sup' f h0_mem
  refine ⟨M + ε * D, add_nonneg hM_nonneg (mul_nonneg hε.le hD_nonneg), fun {x y} hx hns ↦ ?_⟩
  let P : E.toAffine.Point := Affine.Point.some x y hns
  have hP_mem : P ∈ S := hfin.mem_toFinset.mpr trivial
  have hle_M : Real.log (max |(x : ℝ)| 1) - ε * P.canonicalHeight ≤ M :=
    Finset.le_sup' f hP_mem
  have hlog_le : Real.log |(x : ℝ)| ≤ Real.log (max |(x : ℝ)| 1) :=
    Real.log_le_log (abs_pos.mpr (Rat.cast_ne_zero.mpr hx)) (le_max_left _ _)
  have hcan_le : P.canonicalHeight ≤ P.naiveHeight + D :=
    sub_le_iff_le_add'.mp (abs_le.mp (hD P)).2
  have hmul_le : ε * P.canonicalHeight ≤ ε * P.naiveHeight + ε * D := by
    nlinarith [hε, hcan_le]
  linarith

end SharpnessAndFiniteBaseCase

end PaperLib.WeierstrassCurve

end
