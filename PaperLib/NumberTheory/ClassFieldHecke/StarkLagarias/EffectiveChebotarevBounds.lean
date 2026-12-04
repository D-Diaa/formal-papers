module

public import PaperLib.NumberTheory.ClassFieldHecke.StarkLagarias.AbelianCharacterAverage
public import Mathlib.Data.ZMod.Basic

/-!
# Signed Smoothed Chebotarev Bounds, Quantitative Prime Counts, and Quadratic Bias

Continuing from `AbelianCharacterAverage` and following J. C. Lagarias and A. M. Odlyzko (1977),
*Effective versions of the Chebotarev density theorem*, in *Algebraic Number Fields* (Durham
Symposium), Academic Press, pp. 409–464, §§6–7, Theorems 1.1, 1.3, and 7.1, together with
H. M. Stark (1974), *Some effective cases of the Brauer–Siegel theorem*, Invent. Math. 23,
pp. 135–152, this module establishes:

1. **Signed exceptional-zero correction and smoothed Chebotarev formula**
   (`\label{def:cfh-lo-abelian-exc-term}`, `\label{thm:cfh-lo-abelian-signed-smoothed}`):
   `loAbelianExceptionalTerm`, `loAbelian_signed_smoothed_chebotarev`, and
   `loAbelian_signed_smoothed_chebotarev_dichotomy`.
2. **Unconditional quantitative Chebyshev and prime-counting lower bounds**
   (`\label{thm:cfh-lo-abelian-effective-lower}`):
   `loAbelian_chebyshev_lower_bound` and `loAbelian_prime_card_lower_bound`.
3. **Chebyshev–Deuring–Heilbronn quadratic bias, concrete witnesses, and sharpness**
   (`\label{thm:cfh-lo-abelian-quadratic-bias}`,
   `\label{prop:cfh-lo-abelian-witnesses-sharpness}`):
   `loAbelianSignedMainTerm`, `loAbelian_quadratic_bias_lt`,
   `loAbelian_smoothedSum_strict_bias_of_small_remainder`,
   `loAbelian_exceptionalTerm_rat`, `loAbelian_rat_smoothed_and_chebyshev_witness`,
   `loAbelianZmodTwoSignChar`, `loAbelian_zmodTwoSignChar_table`,
   `loAbelian_signedMainTerm_eq_of_trivial_char`, and
   `loAbelian_exists_pairKernel_re_gt_three_quarters`.
-/

@[expose] public section

noncomputable section

open Complex Filter IsDedekindDomain NumberField Set Topology
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped ComplexConjugate IsMulCommutative NumberField nonZeroDivisors

namespace NumberField.StarkLagarias

/-! ### 1. Numerical Scale Helpers -/

section ScaleHelpers

private theorem loAbelian_two_pow_twenty_le_exp_twenty :
    (2 : ℝ) ^ (20 : ℕ) ≤ Real.exp 20 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ (20 : ℕ) ≤ (Real.exp 1) ^ (20 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) h2 20
    _ = Real.exp 20 := by
        rw [← Real.exp_nat_mul]
        norm_num

private theorem loAbelian_exp_neg_twenty_le : Real.exp (-20 : ℝ) ≤ 1 / 100 := by
  have h100 : (100 : ℝ) ≤ Real.exp 20 := by
    linarith [loAbelian_two_pow_twenty_le_exp_twenty,
      show (100 : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ) by norm_num]
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) h100

private theorem loAbelian_explicit_err_bound {U : ℝ} (hU : 1 < U) :
    let ω₁ : ℝ := (10 : ℝ) ^ 23 * U
    let m₂ : ℕ := Nat.ceil ((70000000 : ℝ) * U)
    let X : ℝ := 4 * ω₁ + 4 * (m₂ : ℝ)
    U * (4402 * U * (1 + (2 / ω₁) ^ 4) * Real.exp (-X)) ≤
      (1 / 100 : ℝ) * Real.exp (-60000025 * U) := by
  intro ω₁ m₂ X
  have hω₁_ge : (2 : ℝ) ≤ ω₁ := by
    dsimp only [ω₁]
    nlinarith
  have hdiv_le : 2 / ω₁ ≤ 1 := (div_le_one (by linarith)).mpr hω₁_ge
  have hpow4 : (2 / ω₁) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) hdiv_le
  have hX_ge : 4 * (10 : ℝ) ^ 23 * U ≤ X := by
    dsimp only [X, ω₁]
    linarith [Nat.cast_nonneg (α := ℝ) m₂]
  have hUsq : U ^ 2 ≤ Real.exp (2 * U) := by
    have h1 : U ≤ Real.exp U := by linarith [Real.add_one_le_exp U]
    calc U ^ 2 ≤ (Real.exp U) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
      _ = Real.exp (2 * U) := by
          rw [sq, ← Real.exp_add]
          ring_nf
  have hC_le : (880400 : ℝ) ≤ Real.exp (20 * U) := by
    have hmono : Real.exp 20 ≤ Real.exp (20 * U) := Real.exp_le_exp.mpr (by linarith)
    linarith [loAbelian_two_pow_twenty_le_exp_twenty,
      show (880400 : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ) by norm_num]
  have hprod : 880400 * U ^ 2 * Real.exp (-X) ≤ Real.exp (-60000025 * U) := by
    calc 880400 * U ^ 2 * Real.exp (-X)
        ≤ Real.exp (20 * U) * Real.exp (2 * U) * Real.exp (-X) := by
          have h1 : 880400 * U ^ 2 ≤ Real.exp (20 * U) * Real.exp (2 * U) :=
            mul_le_mul hC_le hUsq (by positivity) (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (22 * U - X) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp (-60000025 * U) := Real.exp_le_exp.mpr (by linarith)
  have hleft : U * (4402 * U * (1 + (2 / ω₁) ^ 4) * Real.exp (-X)) ≤
      8804 * U ^ 2 * Real.exp (-X) := by
    have hnn : 0 ≤ 4402 * U ^ 2 * Real.exp (-X) := by positivity
    nlinarith
  linarith

private theorem loAbelian_far_zero_err_bound {U : ℝ} (hU : 1 < U) :
    let ω₁ : ℝ := (10 : ℝ) ^ 23 * U
    let m₂ : ℕ := Nat.ceil ((70000000 : ℝ) * U)
    (1200 * U / ω₁ ^ 4) * (1 / 4 : ℝ) ^ m₂ ≤ (1 / 100 : ℝ) * Real.exp (-60000025 * U) := by
  intro ω₁ m₂
  have hω₁_pos : 0 < ω₁ := by
    dsimp only [ω₁]
    positivity
  have hcoef : 1200 * U / ω₁ ^ 4 ≤ 1 / 100 := by
    rw [div_le_iff₀ (pow_pos hω₁_pos 4)]
    have hge1 : 1 ≤ ω₁ := by
      dsimp only [ω₁]
      nlinarith
    have h4 : (10 : ℝ) ^ 23 * U ≤ ω₁ ^ 4 := by
      calc (10 : ℝ) ^ 23 * U = ω₁ := rfl
        _ = ω₁ * 1 := (mul_one _).symm
        _ ≤ ω₁ * ω₁ ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ hge1) hω₁_pos.le
        _ = ω₁ ^ 4 := by ring
    nlinarith
  have hm₂_ge : 70000000 * U ≤ (m₂ : ℝ) := Nat.le_ceil _
  have hpow : (1 / 4 : ℝ) ^ m₂ ≤ Real.exp (-60000025 * U) := by
    have h14 : (1 / 4 : ℝ) = Real.exp (-Real.log 4) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
    rw [h14, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hlog4 : 1 < Real.log 4 := by
      have hexp : Real.exp 1 < (4 : ℝ) := by linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp
    nlinarith
  exact mul_le_mul hcoef hpow (by positivity) (by norm_num)

private theorem loAbelian_near_zero_bound_no_siegel {U : ℝ} (hU : 1 < U) :
    12 * Real.exp (-4 * ((10 : ℝ) ^ 23 * U) * (1 / (40000 * U))) ≤ 1 / 100 := by
  have hU_ne : U ≠ 0 := by linarith
  have harg : -4 * ((10 : ℝ) ^ 23 * U) * (1 / (40000 * U)) = -((10 : ℝ) ^ 19) := by
    field_simp [hU_ne]
    norm_num
  rw [harg]
  have hle : Real.exp (-((10 : ℝ) ^ 19)) ≤ Real.exp (-20 : ℝ) :=
    Real.exp_le_exp.mpr (by norm_num)
  have hexp20 : 12 * Real.exp (-20 : ℝ) ≤ 1 / 100 := by
    rw [Real.exp_neg]
    have h1200 : (1200 : ℝ) ≤ Real.exp 20 := by
      linarith [loAbelian_two_pow_twenty_le_exp_twenty,
        show (1200 : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ) by norm_num]
    have hinv : (Real.exp 20)⁻¹ ≤ (1200 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1200
    linarith
  exact (mul_le_mul_of_nonneg_left hle (by norm_num)).trans hexp20

private theorem loAbelian_near_zero_bound_siegel {U β₁ : ℝ} (hU : 1 < U) (hβ₁_lt : β₁ < 1)
    (hgap : 1 - β₁ < 1 / ((10 : ℝ) ^ 22 * U))
    (hSiegel : Real.exp (-60000025 * U) ≤ 1 - β₁) :
    let ω₁ : ℝ := (10 : ℝ) ^ 23 * U
    let m₂ : ℕ := Nat.ceil ((70000000 : ℝ) * U)
    let X : ℝ := 4 * ω₁ + 4 * (m₂ : ℝ)
    let δ : ℝ := min (1 / 2 : ℝ)
      ((1 / (120000000 * U)) * Real.log (1 / (12000000000 * U * (1 - β₁))))
    let G : ℝ := min (1 / 2 : ℝ) (X * (1 - β₁) / 2)
    Real.exp (-60000025 * U) ≤ G ∧ 12 * Real.exp (-4 * ω₁ * δ) ≤ G / 100 := by
  intro ω₁ m₂ X δ G
  have hU_pos : 0 < U := by linarith
  have h1β_pos : 0 < 1 - β₁ := by linarith
  have hX_ge : 4 * (10 : ℝ) ^ 23 * U ≤ X := by
    dsimp only [X, ω₁]
    linarith [Nat.cast_nonneg (α := ℝ) m₂]
  have hE_le_half : Real.exp (-60000025 * U) ≤ 1 / 2 := by
    have h1 : Real.exp (-60000025 * U) ≤ Real.exp (-20 : ℝ) := Real.exp_le_exp.mpr (by linarith)
    linarith [loAbelian_exp_neg_twenty_le]
  have hE_le_G : Real.exp (-60000025 * U) ≤ G := by
    refine le_min hE_le_half ?_
    have hX1 : 2 ≤ X := by linarith
    nlinarith
  have h100_le_G : 100 * U * (1 - β₁) ≤ G := by
    refine le_min ?_ ?_
    · have hmul : U * (1 - β₁) < 1 / (10 : ℝ) ^ 22 := by
        have h1 := mul_lt_mul_of_pos_left hgap hU_pos
        have heq : U * (1 / ((10 : ℝ) ^ 22 * U)) = 1 / (10 : ℝ) ^ 22 := by
          field_simp [hU_pos.ne']
        rwa [heq] at h1
      linarith [show (100 : ℝ) * (1 / (10 : ℝ) ^ 22) ≤ 1 / 2 by norm_num]
    · nlinarith
  refine ⟨hE_le_G, ?_⟩
  rcases min_cases (1 / 2 : ℝ)
      ((1 / (120000000 * U)) * Real.log (1 / (12000000000 * U * (1 - β₁)))) with
    ⟨hδ_eq, _⟩ | ⟨hδ_eq, _⟩
  · have hδ : δ = 1 / 2 := hδ_eq
    rw [hδ]
    have h1200 : (1200 : ℝ) ≤ Real.exp 20 := by
      linarith [loAbelian_two_pow_twenty_le_exp_twenty,
        show (1200 : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ) by norm_num]
    have hprod : 1200 * Real.exp (-4 * ω₁ * (1 / 2)) ≤ Real.exp (-60000025 * U) := by
      calc 1200 * Real.exp (-4 * ω₁ * (1 / 2))
          ≤ Real.exp 20 * Real.exp (-4 * ω₁ * (1 / 2)) :=
            mul_le_mul_of_nonneg_right h1200 (Real.exp_pos _).le
        _ = Real.exp (20 - 2 * ω₁) := by
            rw [← Real.exp_add]
            congr 1
            ring
        _ ≤ Real.exp (-60000025 * U) := by
            refine Real.exp_le_exp.mpr ?_
            dsimp only [ω₁]
            linarith
    linarith
  · have hδ : δ = (1 / (120000000 * U)) * Real.log (1 / (12000000000 * U * (1 - β₁))) := hδ_eq
    set u : ℝ := 12000000000 * U * (1 - β₁)
    have hu_pos : 0 < u := by
      dsimp only [u]
      positivity
    have hu_lt : u < 12 * (10 : ℝ) ^ 9 / (10 : ℝ) ^ 22 := by
      have hmul : U * (1 - β₁) < 1 / (10 : ℝ) ^ 22 := by
        have h1 := mul_lt_mul_of_pos_left hgap hU_pos
        have heq : U * (1 / ((10 : ℝ) ^ 22 * U)) = 1 / (10 : ℝ) ^ 22 := by
          field_simp [hU_pos.ne']
        rwa [heq] at h1
      dsimp only [u]
      nlinarith
    have harg_eq : 4 * ω₁ * δ = ((10 : ℝ) ^ 16 / 3) * Real.log (1 / u) := by
      rw [hδ]
      dsimp only [ω₁, u]
      field_simp [hU_pos.ne']
      ring
    have hlog_pos : 0 < Real.log (1 / u) :=
      Real.log_pos ((one_lt_div hu_pos).mpr (lt_trans hu_lt (by norm_num)))
    have hexp_le : Real.exp (-4 * ω₁ * δ) ≤ u ^ 2 := by
      have hle : Real.exp (-4 * ω₁ * δ) ≤ Real.exp (-(2 * Real.log (1 / u))) := by
        refine Real.exp_le_exp.mpr ?_
        have hneg : -4 * ω₁ * δ = -(4 * ω₁ * δ) := by ring
        rw [hneg, harg_eq]
        nlinarith [show (2 : ℝ) ≤ (10 : ℝ) ^ 16 / 3 by norm_num]
      have hsimp : Real.exp (-(2 * Real.log (1 / u))) = u ^ 2 := by
        rw [Real.log_div one_ne_zero hu_pos.ne', Real.log_one, zero_sub]
        have heq : -(2 * -Real.log u) = (2 : ℕ) * Real.log u := by
          push_cast
          ring
        rw [heq, Real.exp_nat_mul, Real.exp_log hu_pos]
      rwa [hsimp] at hle
    have hu2_le : 12 * u ^ 2 ≤ U * (1 - β₁) := by
      have hstep : 12 * u ^ 2 ≤ 12 * (12 * (10 : ℝ) ^ 9 / (10 : ℝ) ^ 22) * u := by
        have h1 : u ^ 2 ≤ (12 * (10 : ℝ) ^ 9 / (10 : ℝ) ^ 22) * u := by
          rw [sq]
          exact mul_le_mul_of_nonneg_right hu_lt.le hu_pos.le
        nlinarith
      have hconst : 12 * (12 * (10 : ℝ) ^ 9 / (10 : ℝ) ^ 22) * 12000000000 ≤ 1 := by norm_num
      dsimp only [u] at hstep ⊢
      have hnn : 0 ≤ U * (1 - β₁) := by positivity
      nlinarith
    linarith

/-- Classical zero-free lower bound `1 / (40000 * U) ≤ 1 - ρ.re` for every zero `ρ` of `ζ_L` in
`‖1 - ρ‖ ≤ 2` lying outside the classical zero-free region when `logConductorHeight 1 0 ≤ U`. -/
private theorem loAbelian_zeroFree_gap_of_not_zf {L : Type} [Field L] [NumberField L]
    {U : ℝ} (hU : logConductorHeight (1 : PrimitiveRayClassCharacter L) 0 ≤ U)
    {ρ : ℂ} (hdist : ‖(1 : ℂ) - ρ‖ ≤ 2)
    (hgt : 1 / (20000 * logConductorHeight (1 : PrimitiveRayClassCharacter L) ρ.im) < 1 - ρ.re) :
    1 / (40000 * U) ≤ 1 - ρ.re := by
  have him2 : |ρ.im| ≤ 2 := by
    have h := Complex.abs_im_le_norm ((1 : ℂ) - ρ)
    simpa using h.trans hdist
  have hL₀_pos : 0 < logConductorHeight (1 : PrimitiveRayClassCharacter L) 0 :=
    lt_trans zero_lt_one (one_lt_logConductorHeight _ 0)
  have hLρ : logConductorHeight (1 : PrimitiveRayClassCharacter L) ρ.im ≤ 2 * U :=
    (logConductorHeight_le_two_mul_zero _ him2).trans (by linarith)
  have hLρ_pos : 0 < logConductorHeight (1 : PrimitiveRayClassCharacter L) ρ.im :=
    lt_trans zero_lt_one (one_lt_logConductorHeight _ _)
  have hinv : 1 / (40000 * U) ≤
      1 / (20000 * logConductorHeight (1 : PrimitiveRayClassCharacter L) ρ.im) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  exact hinv.trans hgt.le

end ScaleHelpers

/-! ### 2. Signed Exceptional-Zero Smoothed Chebotarev Formula -/

section SignedSmoothedChebotarev

/-- Canonical signed exceptional-zero correction term in the smoothed Chebotarev formula: equals
`((χ₀ σ)⁻¹ / [L : E]) * pairKernel ω₁ 4 4 m₂ β₀` when `ζ_L` has a real zero `β₀` in
`1 - β₀ ≤ 1 / (20000 * logConductorHeight 1 0)`, and `0` otherwise. -/
def loAbelianExceptionalTerm (E L : Type)
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    (σ : L ≃ₐ[E] L) (ω₁ : ℝ) (m₂ : ℕ) : ℂ := by
  classical
  exact if h : ∃ β₀ : ℝ,
      heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β₀ : ℂ) ≠ 0 ∧
      1 - β₀ ≤ 1 / (20000 * logConductorHeight (1 : PrimitiveRayClassCharacter L) 0)
  then
    ((((Classical.choose (loAbelian_existsUnique_artinChar_of_simple_real_zero E L
          (Classical.choose h)
          ((heckeZeroMult_one_eq_one_of_zeroFree (Classical.choose_spec h).1 (by
            simp only [Complex.ofReal_re, Complex.ofReal_im]
            exact (Classical.choose_spec h).2)).2))
        σ)⁻¹ : ℂˣ) : ℂ) / (Module.finrank E L : ℂ)) *
      pairKernel ω₁ 4 4 m₂ (Complex.ofReal (Classical.choose h))
  else 0

theorem loAbelian_exceptionalTerm_eq_zero_of_no_zero (E L : Type)
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    (σ : L ≃ₐ[E] L) (ω₁ : ℝ) (m₂ : ℕ)
    (hno : ∀ β₀ : ℝ,
      1 - β₀ ≤ 1 / (20000 * logConductorHeight (1 : PrimitiveRayClassCharacter L) 0) →
        heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β₀ : ℂ) = 0) :
    loAbelianExceptionalTerm E L σ ω₁ m₂ = 0 := by
  classical
  unfold loAbelianExceptionalTerm
  split_ifs with h
  · obtain ⟨β₀, hnz, hle⟩ := h
    exact False.elim (hnz (hno β₀ hle))
  · rfl

@[simp]
theorem loAbelian_exceptionalTerm_rat (σ : ℚ ≃ₐ[ℚ] ℚ) (ω₁ : ℝ) (m₂ : ℕ) :
    loAbelianExceptionalTerm ℚ ℚ σ ω₁ m₂ = 0 :=
  loAbelian_exceptionalTerm_eq_zero_of_no_zero ℚ ℚ σ ω₁ m₂
    fun β₀ _ ↦ loAbelian_heckeZeroMult_rat_ofReal_eq_zero β₀

theorem loAbelian_exceptionalTerm_eq_of_zero (E L : Type)
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    (σ : L ≃ₐ[E] L) (ω₁ : ℝ) (m₂ : ℕ)
    {β₀ : ℝ} (hβ₀_nz : heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β₀ : ℂ) ≠ 0)
    (hβ₀_zf : 1 - β₀ ≤ 1 / (20000 * logConductorHeight (1 : PrimitiveRayClassCharacter L) 0))
    {χ₀ : (L ≃ₐ[E] L) →* ℂˣ}
    (hχ₀_nz : heckeZeroMult (primitiveArtinCharacter E L χ₀) (β₀ : ℂ) ≠ 0) :
    loAbelianExceptionalTerm E L σ ω₁ m₂ =
      ((((χ₀ σ)⁻¹ : ℂˣ) : ℂ) / (Module.finrank E L : ℂ)) * pairKernel ω₁ 4 4 m₂ (β₀ : ℂ) := by
  classical
  unfold loAbelianExceptionalTerm
  split_ifs with hex
  · have hspec := Classical.choose_spec hex
    set β_c : ℝ := Classical.choose hex
    have hβ_eq : β_c = β₀ := by
      have hceq : (β_c : ℂ) = (β₀ : ℂ) := unique_zero_in_zeroFree_heckeL_one
        hspec.1 (by
          simp only [Complex.ofReal_re, Complex.ofReal_im]
          exact hspec.2)
        hβ₀_nz (by
          simp only [Complex.ofReal_re, Complex.ofReal_im]
          exact hβ₀_zf)
      exact Complex.ofReal_inj.mp hceq
    have hmult_c : heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β_c : ℂ) = 1 :=
      (heckeZeroMult_one_eq_one_of_zeroFree hspec.1 (by
        simp only [Complex.ofReal_re, Complex.ofReal_im]
        exact hspec.2)).2
    have hχ_spec :=
      Classical.choose_spec (loAbelian_existsUnique_artinChar_of_simple_real_zero E L β_c hmult_c)
    set χ_c : (L ≃ₐ[E] L) →* ℂˣ :=
      Classical.choose (loAbelian_existsUnique_artinChar_of_simple_real_zero E L β_c hmult_c)
    have hχ_eq : χ_c = χ₀ := by
      by_contra hne
      have hzero := hχ_spec.2 χ₀ (Ne.symm hne)
      rw [hβ_eq] at hzero
      exact hχ₀_nz hzero
    have hβ_eq' : Classical.choose hex = β₀ := hβ_eq
    rw [hχ_eq, hβ_eq']
  · exact False.elim (hex ⟨β₀, hβ₀_nz, hβ₀_zf⟩)

theorem loAbelian_norm_exceptionalTerm_le (E L : Type)
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    (σ : L ≃ₐ[E] L) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (m₂ : ℕ) :
    ‖loAbelianExceptionalTerm E L σ ω₁ m₂‖ ≤ 1 / (Module.finrank E L : ℝ) := by
  classical
  unfold loAbelianExceptionalTerm
  split_ifs with h
  · have hspec := Classical.choose_spec h
    set β₀ : ℝ := Classical.choose h
    have hre := re_mem_Ioo_of_heckeZeroMult_ne_zero _ hspec.1
    simp only [Complex.ofReal_re] at hre
    rw [norm_mul, norm_div, loAbelian_norm_inv_monoidHom_eq_one, Complex.norm_natCast]
    have hpk : ‖pairKernel ω₁ 4 4 m₂ (β₀ : ℂ)‖ ≤ 1 := by
      have h1 := norm_pairKernel_le_exp hω₁ (by norm_num : (0 : ℝ) < 4) 4 m₂
        (s := (β₀ : ℂ)) (by
          simp only [Complex.ofReal_re]
          exact hre.2.le)
      refine h1.trans (Real.exp_le_one_iff.mpr ?_)
      simp only [Complex.ofReal_re]
      have hpos : (0 : ℝ) ≤ ((4 : ℕ) * ω₁ + (m₂ : ℝ) * 4) * (1 - β₀) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    calc (1 / (Module.finrank E L : ℝ)) * ‖pairKernel ω₁ 4 4 m₂ (β₀ : ℂ)‖
        ≤ (1 / (Module.finrank E L : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left hpk (by positivity)
      _ = 1 / (Module.finrank E L : ℝ) := mul_one _
  · rw [norm_zero]
    positivity

/-- **Signed Exceptional-Zero Smoothed Chebotarev Formula**: for any finite abelian Galois extension
`L / E`, Frobenius element `σ ∈ Gal(L / E)`, `ω₁ ≥ 1116 * loAbelianConductorBound L`, and `m₂ ≥ 1`,
`loAbelianFrobeniusSmoothedSum E L σ ω₁ m₂` approximates
`1 / [L : E] - loAbelianExceptionalTerm E L σ ω₁ m₂` within `loAbelianExplicitRemainder L ω₁ m₂`. -/
theorem loAbelian_signed_smoothed_chebotarev (E L : Type)
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    (σ : L ≃ₐ[E] L) {ω₁ : ℝ} (hω₁ : 1116 * loAbelianConductorBound L ≤ ω₁)
    {m₂ : ℕ} (hm₂ : 1 ≤ m₂) :
    ‖(loAbelianFrobeniusSmoothedSum E L σ ω₁ m₂ : ℂ) -
        (1 / (Module.finrank E L : ℂ) - loAbelianExceptionalTerm E L σ ω₁ m₂)‖ ≤
      loAbelianExplicitRemainder L ω₁ m₂ := by
  classical
  set B : ℝ := loAbelianConductorBound L
  set L₀ : ℝ := logConductorHeight (1 : PrimitiveRayClassCharacter L) 0
  have hB_ge2 : 2 ≤ B := loAbelian_two_le_conductorBound L
  have hL₀_le_B : L₀ ≤ B := loAbelian_logConductorHeight_le_conductorBound L
  have hω₁_pos : 0 < ω₁ := by linarith
  have hω₁_L₀ : 1116 * L₀ ≤ ω₁ := by linarith
  have hd_ge1 : (1 : ℝ) ≤ (Module.finrank E L : ℝ) :=
    Nat.one_le_cast.mpr (Module.finrank_pos (R := E) (M := L))
  have hd_pos : (0 : ℝ) < (Module.finrank E L : ℝ) := by linarith
  have hinv_le1 : 1 / (Module.finrank E L : ℝ) ≤ 1 := div_le_one_of_le₀ hd_ge1 hd_pos.le
  have hzero_diff : ‖loAbelianCharAvgZeroSum E L σ ω₁ m₂ -
        loAbelianExceptionalTerm E L σ ω₁ m₂‖ ≤
      12 * Real.exp (-ω₁ / (10000 * B)) + (1200 * B / ω₁ ^ 4) * (1 / 4 : ℝ) ^ m₂ := by
    obtain ⟨hZ_sum, hdom_sum, hZ_norm⟩ :=
      loAbelian_summable_and_norm_charZeroTerm E L σ hω₁_pos m₂
    set Z : ℂ → ℂ := fun ρ ↦
      (∑ χ : (L ≃ₐ[E] L) →* ℂˣ,
        (((χ σ)⁻¹ : ℂˣ) : ℂ) * (heckeZeroMult (primitiveArtinCharacter E L χ) ρ : ℂ)) *
        pairKernel ω₁ 4 4 m₂ ρ
    set δ : ℝ := 1 / (40000 * B)
    have hδ_exp : -4 * ω₁ * δ = -ω₁ / (10000 * B) := by
      dsimp only [δ]
      field_simp [show B ≠ 0 by linarith]
      ring
    have hB_far : (1200 * L₀ / ω₁ ^ 4) * (1 / 4 : ℝ) ^ m₂ ≤
        (1200 * B / ω₁ ^ 4) * (1 / 4 : ℝ) ^ m₂ := by
      gcongr
    by_cases hex : ∃ β₀ : ℝ,
        heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β₀ : ℂ) ≠ 0 ∧
        1 - β₀ ≤ 1 / (20000 * L₀)
    · obtain ⟨β₀, hβ₀_nz, hβ₀_zf⟩ := hex
      have hβ₀_mult : heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β₀ : ℂ) = 1 :=
        (heckeZeroMult_one_eq_one_of_zeroFree hβ₀_nz (by simpa [L₀] using hβ₀_zf)).2
      obtain ⟨χ₀, hχ₀_mult, hχ₀_other⟩ :=
        loAbelian_existsUnique_artinChar_of_simple_real_zero E L β₀ hβ₀_mult
      have hexc_eq := loAbelian_exceptionalTerm_eq_of_zero E L σ ω₁ m₂ hβ₀_nz hβ₀_zf
        (by omega : heckeZeroMult (primitiveArtinCharacter E L χ₀) (β₀ : ℂ) ≠ 0)
      have hZ_β₀ : (1 / (Module.finrank E L : ℂ)) * Z (β₀ : ℂ) =
          loAbelianExceptionalTerm E L σ ω₁ m₂ := by
        rw [hexc_eq]
        dsimp only [Z]
        have hsum_χ₀ : (∑ χ : (L ≃ₐ[E] L) →* ℂˣ,
              (((χ σ)⁻¹ : ℂˣ) : ℂ) *
                (heckeZeroMult (primitiveArtinCharacter E L χ) (β₀ : ℂ) : ℂ)) =
            (((χ₀ σ)⁻¹ : ℂˣ) : ℂ) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ χ₀), hχ₀_mult, Nat.cast_one,
            mul_one]
          have hrest0 : ∑ χ ∈ Finset.univ.erase χ₀,
              (((χ σ)⁻¹ : ℂˣ) : ℂ) *
                (heckeZeroMult (primitiveArtinCharacter E L χ) (β₀ : ℂ) : ℂ) = 0 := by
            refine Finset.sum_eq_zero fun χ hχ ↦ ?_
            rw [hχ₀_other χ (Finset.mem_erase.mp hχ).1, Nat.cast_zero, mul_zero]
          rw [hrest0, add_zero]
        rw [hsum_χ₀]
        ring
      set S_exc : Finset ℂ := {(β₀ : ℂ)}
      have hsplit : ∑' ρ : ℂ, Z ρ =
          Z (β₀ : ℂ) + ∑' ρ : ((S_exc : Set ℂ)ᶜ : Set ℂ), Z ρ.1 := by
        have h := Summable.tsum_add_tsum_compl (s := (S_exc : Set ℂ))
          (hZ_sum.comp_injective Subtype.val_injective)
          (hZ_sum.comp_injective Subtype.val_injective)
        rw [← h, tsum_fintype]
        congr 1
        have hfin : ∑ x : (S_exc : Set ℂ), Z x.1 = ∑ x ∈ S_exc, Z x := Finset.sum_coe_sort S_exc Z
        rw [hfin, Finset.sum_singleton]
      rw [loAbelian_charAvgZeroSum_eq_tsum E L σ hω₁_pos m₂]
      change ‖(1 / (Module.finrank E L : ℂ)) * (∑' ρ : ℂ, Z ρ) -
          loAbelianExceptionalTerm E L σ ω₁ m₂‖ ≤ _
      rw [hsplit, mul_add, hZ_β₀, add_sub_cancel_left, norm_mul, norm_div, norm_one,
        Complex.norm_natCast]
      have hZ_sub_norm : Summable (fun ρ : ((S_exc : Set ℂ)ᶜ : Set ℂ) ↦ ‖Z ρ.1‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ρ ↦ hZ_norm ρ.1)
          (hdom_sum.comp_injective Subtype.val_injective)
      have htail_dom : ‖∑' ρ : ((S_exc : Set ℂ)ᶜ : Set ℂ), Z ρ.1‖ ≤
          ∑' ρ : ((S_exc : Set ℂ)ᶜ : Set ℂ),
            (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ.1 : ℝ) *
              ‖pairKernel ω₁ 4 4 m₂ ρ.1‖ :=
        (norm_tsum_le_tsum_norm hZ_sub_norm).trans
          (hZ_sub_norm.tsum_le_tsum (fun ρ ↦ hZ_norm ρ.1)
            (hdom_sum.comp_injective Subtype.val_injective))
      have hsum_bd := tsum_heckeZeroMult_mul_norm_pairKernel_le (K := L) m₂
        (δ := δ) hω₁_L₀ S_exc fun ρ hρ hnot hdist ↦ by
        have hne : ρ ≠ (β₀ : ℂ) := by simpa [S_exc] using hnot
        refine loAbelian_zeroFree_gap_of_not_zf hL₀_le_B hdist ?_
        by_contra hle
        push Not at hle
        exact hne (unique_zero_in_zeroFree_heckeL_one hρ hle hβ₀_nz (by simpa [L₀] using hβ₀_zf))
      rw [hδ_exp] at hsum_bd
      calc (1 / (Module.finrank E L : ℝ)) * ‖∑' ρ : ((S_exc : Set ℂ)ᶜ : Set ℂ), Z ρ.1‖
          ≤ 1 * ‖∑' ρ : ((S_exc : Set ℂ)ᶜ : Set ℂ), Z ρ.1‖ :=
            mul_le_mul_of_nonneg_right hinv_le1 (norm_nonneg _)
        _ ≤ 12 * Real.exp (-ω₁ / (10000 * B)) + (1200 * B / ω₁ ^ 4) * (1 / 4 : ℝ) ^ m₂ := by
            rw [one_mul]
            exact htail_dom.trans (hsum_bd.trans (add_le_add le_rfl hB_far))
    · have hexc0 : loAbelianExceptionalTerm E L σ ω₁ m₂ = 0 := by
        refine loAbelian_exceptionalTerm_eq_zero_of_no_zero E L σ ω₁ m₂ fun β₀ hle ↦ ?_
        by_contra hnz
        exact hex ⟨β₀, hnz, hle⟩
      rw [hexc0, sub_zero]
      have hdom_le := loAbelian_norm_charAvgZeroSum_le E L σ hω₁_pos m₂
      have heq_empty : (∑' ρ : ℂ, (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ : ℝ) *
            ‖pairKernel ω₁ 4 4 m₂ ρ‖) =
          ∑' ρ : (((∅ : Finset ℂ) : Set ℂ)ᶜ : Set ℂ),
            (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ.1 : ℝ) *
              ‖pairKernel ω₁ 4 4 m₂ ρ.1‖ := by
        symm
        let e : (((∅ : Finset ℂ) : Set ℂ)ᶜ : Set ℂ) ≃ ℂ :=
          ⟨Subtype.val, fun z ↦ ⟨z, by simp⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
        exact e.tsum_eq fun ρ : ℂ ↦
          (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ : ℝ) * ‖pairKernel ω₁ 4 4 m₂ ρ‖
      have hsum_bd := tsum_heckeZeroMult_mul_norm_pairKernel_le (K := L) m₂
        (δ := δ) hω₁_L₀ ∅ fun ρ hρ _ hdist ↦ by
        refine loAbelian_zeroFree_gap_of_not_zf hL₀_le_B hdist ?_
        by_cases him0 : ρ.im = 0
        · by_contra hle
          push Not at hle
          have hρ_eq : ρ = (ρ.re : ℂ) := Complex.ext rfl (by simp [him0])
          rw [hρ_eq] at hρ
          rw [him0] at hle
          exact hex ⟨ρ.re, hρ, hle⟩
        · exact zeroFree_heckeL_one_of_im_ne_zero hρ him0
      rw [hδ_exp] at hsum_bd
      calc ‖loAbelianCharAvgZeroSum E L σ ω₁ m₂‖
          ≤ (1 / (Module.finrank E L : ℝ)) *
              ∑' ρ : ℂ, (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ : ℝ) *
                ‖pairKernel ω₁ 4 4 m₂ ρ‖ := hdom_le
        _ ≤ 1 * ∑' ρ : ℂ, (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ : ℝ) *
              ‖pairKernel ω₁ 4 4 m₂ ρ‖ :=
            mul_le_mul_of_nonneg_right hinv_le1
              (tsum_nonneg fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
        _ ≤ 12 * Real.exp (-ω₁ / (10000 * B)) + (1200 * B / ω₁ ^ 4) * (1 / 4 : ℝ) ^ m₂ := by
            rw [one_mul, heq_empty]
            exact hsum_bd.trans (add_le_add le_rfl hB_far)
  have hchar_le := loAbelian_smoothedSum_sub_charAvg_le E L σ hω₁_pos hm₂
  have hrew : (loAbelianFrobeniusSmoothedSum E L σ ω₁ m₂ : ℂ) -
        (1 / (Module.finrank E L : ℂ) - loAbelianExceptionalTerm E L σ ω₁ m₂) =
      ((loAbelianFrobeniusSmoothedSum E L σ ω₁ m₂ : ℂ) -
        (1 / (Module.finrank E L : ℂ) - loAbelianCharAvgZeroSum E L σ ω₁ m₂)) -
      (loAbelianCharAvgZeroSum E L σ ω₁ m₂ - loAbelianExceptionalTerm E L σ ω₁ m₂) := by
    ring
  rw [hrew, loAbelian_explicitRemainder_def]
  have htri := norm_sub_le
    ((loAbelianFrobeniusSmoothedSum E L σ ω₁ m₂ : ℂ) -
      (1 / (Module.finrank E L : ℂ) - loAbelianCharAvgZeroSum E L σ ω₁ m₂))
    (loAbelianCharAvgZeroSum E L σ ω₁ m₂ - loAbelianExceptionalTerm E L σ ω₁ m₂)
  dsimp only at hchar_le ⊢
  linarith

/-- **Dichotomy form of the Signed Exceptional-Zero Smoothed Chebotarev Formula**: either `ζ_L`
has no zero in the zero-free region and `loAbelianFrobeniusSmoothedSum` lies within
`loAbelianExplicitRemainder` of `1 / [L : E]` for all `σ`, or there exist `β₀ ∈ (0, 1)` and a
quadratic character `χ₀` (`χ₀² = 1`, `χ₀(σ) ∈ {1, -1}`) governing every `σ`. -/
theorem loAbelian_signed_smoothed_chebotarev_dichotomy (E L : Type)
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    {ω₁ : ℝ} (hω₁ : 1116 * loAbelianConductorBound L ≤ ω₁) {m₂ : ℕ} (hm₂ : 1 ≤ m₂) :
    (∀ σ : L ≃ₐ[E] L,
      ‖(loAbelianFrobeniusSmoothedSum E L σ ω₁ m₂ : ℂ) -
          1 / (Module.finrank E L : ℂ)‖ ≤ loAbelianExplicitRemainder L ω₁ m₂) ∨
    (∃ (β₀ : ℝ) (χ₀ : (L ≃ₐ[E] L) →* ℂˣ),
      0 < β₀ ∧
      β₀ < 1 ∧
      heckeZeroMult (primitiveArtinCharacter E L χ₀) (β₀ : ℂ) = 1 ∧
      χ₀ ^ 2 = 1 ∧
      ∀ σ : L ≃ₐ[E] L,
        ((χ₀ σ : ℂ) = 1 ∨ (χ₀ σ : ℂ) = -1) ∧
        ‖(loAbelianFrobeniusSmoothedSum E L σ ω₁ m₂ : ℂ) -
            (1 / (Module.finrank E L : ℂ) -
              ((((χ₀ σ)⁻¹ : ℂˣ) : ℂ) / (Module.finrank E L : ℂ)) *
                pairKernel ω₁ 4 4 m₂ (β₀ : ℂ))‖ ≤
          loAbelianExplicitRemainder L ω₁ m₂) := by
  by_cases hex : ∃ β₀ : ℝ,
      heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β₀ : ℂ) ≠ 0 ∧
      1 - β₀ ≤ 1 / (20000 * logConductorHeight (1 : PrimitiveRayClassCharacter L) 0)
  · right
    obtain ⟨β₀, hβ₀_nz, hβ₀_zf⟩ := hex
    have hre := re_mem_Ioo_of_heckeZeroMult_ne_zero _ hβ₀_nz
    simp only [Complex.ofReal_re] at hre
    have hmult : heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β₀ : ℂ) = 1 :=
      (heckeZeroMult_one_eq_one_of_zeroFree hβ₀_nz (by simpa using hβ₀_zf)).2
    obtain ⟨χ₀, hχ₀_mult, _⟩ :=
      loAbelian_existsUnique_artinChar_of_simple_real_zero E L β₀ hmult
    have hquad := loAbelian_quadratic_of_unique_artinChar_real_zero E L β₀ hmult
      (by omega : heckeZeroMult (primitiveArtinCharacter E L χ₀) (β₀ : ℂ) ≠ 0)
    refine ⟨β₀, χ₀, hre.1, hre.2, hχ₀_mult, hquad.2.1, fun σ ↦ ⟨hquad.2.2.1 σ, ?_⟩⟩
    have hexc_eq := loAbelian_exceptionalTerm_eq_of_zero E L σ ω₁ m₂ hβ₀_nz hβ₀_zf
      (by omega : heckeZeroMult (primitiveArtinCharacter E L χ₀) (β₀ : ℂ) ≠ 0)
    rw [← hexc_eq]
    exact loAbelian_signed_smoothed_chebotarev E L σ hω₁ hm₂
  · left
    intro σ
    have hexc0 : loAbelianExceptionalTerm E L σ ω₁ m₂ = 0 := by
      refine loAbelian_exceptionalTerm_eq_zero_of_no_zero E L σ ω₁ m₂ fun β₀ hle ↦ ?_
      by_contra hnz
      exact hex ⟨β₀, hnz, hle⟩
    have h := loAbelian_signed_smoothed_chebotarev E L σ hω₁ hm₂
    rwa [hexc0, sub_zero] at h

end SignedSmoothedChebotarev

/-! ### 3. Unconditional Quantitative Chebyshev & Prime-Counting Lower Bounds -/

section QuantitativeLowerBounds

/-- Core scale-parameterized zero-sum dominance inequality at any scale
`U ≥ loAbelianConductorBound L`, combining the classical zero-free region, Deuring–Heilbronn
repulsion, and Stark's Siegel-zero lower bound `one_sub_siegelZero_ge`. -/
private theorem loAbelian_zero_sum_gap_at_scale {E L : Type}
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    (σ : L ≃ₐ[E] L) {U : ℝ} (hU : loAbelianConductorBound L ≤ U) :
    let ω₁ : ℝ := (10 : ℝ) ^ 23 * U
    let m₂ : ℕ := Nat.ceil ((70000000 : ℝ) * U)
    ((4 / 100 : ℝ) / (Module.finrank E L : ℝ)) * Real.exp (-60000025 * U) <
      (1 / (Module.finrank E L : ℂ) - loAbelianCharAvgZeroSum E L σ ω₁ m₂).re := by
  classical
  intro ω₁ m₂
  set L₀ : ℝ := logConductorHeight (1 : PrimitiveRayClassCharacter L) 0
  have hB_ge2 : 2 ≤ loAbelianConductorBound L := loAbelian_two_le_conductorBound L
  have hL₀_gt1 : 1 < L₀ := one_lt_logConductorHeight _ 0
  have hL₀_le_U : L₀ ≤ U := (loAbelian_logConductorHeight_le_conductorBound L).trans hU
  have hU_gt1 : 1 < U := by linarith
  have hω₁_pos : 0 < ω₁ := by
    dsimp only [ω₁]
    positivity
  have hω₁_ge : 1116 * L₀ ≤ ω₁ := by
    dsimp only [ω₁]
    linarith
  have hE_pos : 0 < Real.exp (-60000025 * U) := Real.exp_pos _
  have hE_le_one : Real.exp (-60000025 * U) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hfar : (1200 * L₀ / ω₁ ^ 4) * (1 / 4 : ℝ) ^ m₂ ≤
      (1 / 100 : ℝ) * Real.exp (-60000025 * U) := by
    have h1 : (1200 * L₀ / ω₁ ^ 4) * (1 / 4 : ℝ) ^ m₂ ≤
        (1200 * U / ω₁ ^ 4) * (1 / 4 : ℝ) ^ m₂ := by
      gcongr
    exact h1.trans (loAbelian_far_zero_err_bound hU_gt1)
  obtain ⟨hZ_sum, hdom_sum, hZ_norm⟩ :=
    loAbelian_summable_and_norm_charZeroTerm E L σ hω₁_pos m₂
  set Z : ℂ → ℂ := fun ρ ↦
    (∑ χ : (L ≃ₐ[E] L) →* ℂˣ,
      (((χ σ)⁻¹ : ℂˣ) : ℂ) * (heckeZeroMult (primitiveArtinCharacter E L χ) ρ : ℂ)) *
      pairKernel ω₁ 4 4 m₂ ρ
  have hcore : (4 / 100 : ℝ) * Real.exp (-60000025 * U) < (1 - ∑' ρ : ℂ, Z ρ).re := by
    by_cases hex : ∃ ρ₁ : ℂ, heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ₁ ≠ 0 ∧
        1 - ρ₁.re ≤ 1 / (20000 * logConductorHeight (1 : PrimitiveRayClassCharacter L) ρ₁.im) ∧
        ‖(1 : ℂ) - ρ₁‖ ≤ 2
    · obtain ⟨ρ₁, hρ₁_nz, hρ₁_zf, _⟩ := hex
      have ⟨hρ₁_im, hρ₁_mult⟩ := heckeZeroMult_one_eq_one_of_zeroFree hρ₁_nz hρ₁_zf
      set β₁ : ℝ := ρ₁.re
      have hρ₁_eq : ρ₁ = (β₁ : ℂ) := Complex.ext rfl (by simp [hρ₁_im])
      rw [hρ₁_eq] at hρ₁_nz hρ₁_zf hρ₁_mult
      have hβ₁_re : 0 < β₁ ∧ β₁ < 1 := by
        simpa using re_mem_Ioo_of_heckeZeroMult_ne_zero _ hρ₁_nz
      have hβ₁_half : 1 / 2 < β₁ := by
        have h1 : 1 - β₁ ≤ 1 / (20000 * L₀) := by simpa [L₀] using hρ₁_zf
        have h2 : 1 / (20000 * L₀) ≤ 1 / 20000 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      set S_exc : Finset ℂ := {(β₁ : ℂ)}
      have hsplit : ∑' ρ : ℂ, Z ρ =
          Z (β₁ : ℂ) + ∑' ρ : ((S_exc : Set ℂ)ᶜ : Set ℂ), Z ρ.1 := by
        have h := Summable.tsum_add_tsum_compl (s := (S_exc : Set ℂ))
          (hZ_sum.comp_injective Subtype.val_injective)
          (hZ_sum.comp_injective Subtype.val_injective)
        rw [← h, tsum_fintype]
        congr 1
        have hfin : ∑ x : (S_exc : Set ℂ), Z x.1 = ∑ x ∈ S_exc, Z x := Finset.sum_coe_sort S_exc Z
        rw [hfin, Finset.sum_singleton]
      have hZβ_re : (Z (β₁ : ℂ)).re ≤ (pairKernel ω₁ 4 4 m₂ (β₁ : ℂ)).re := by
        have hpk_pos : 0 < (pairKernel ω₁ 4 4 m₂ (β₁ : ℂ)).re :=
          pairKernel_ofReal_re_pos hω₁_pos (by norm_num) 4 m₂ β₁
        have hpk_im : (pairKernel ω₁ 4 4 m₂ (β₁ : ℂ)).im = 0 :=
          pairKernel_ofReal_im_eq_zero hω₁_pos (by norm_num) 4 m₂ β₁
        have hpk_norm : ‖pairKernel ω₁ 4 4 m₂ (β₁ : ℂ)‖ =
            (pairKernel ω₁ 4 4 m₂ (β₁ : ℂ)).re := by
          rw [Complex.norm_def, Complex.normSq_apply, hpk_im, mul_zero, add_zero,
            Real.sqrt_mul_self hpk_pos.le]
        calc (Z (β₁ : ℂ)).re ≤ ‖Z (β₁ : ℂ)‖ := Complex.re_le_norm _
          _ ≤ (heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β₁ : ℂ) : ℝ) *
                ‖pairKernel ω₁ 4 4 m₂ (β₁ : ℂ)‖ := hZ_norm (β₁ : ℂ)
          _ = (pairKernel ω₁ 4 4 m₂ (β₁ : ℂ)).re := by
              rw [hρ₁_mult, Nat.cast_one, one_mul, hpk_norm]
      have hZ_sub_norm : Summable (fun ρ : ((S_exc : Set ℂ)ᶜ : Set ℂ) ↦ ‖Z ρ.1‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ρ ↦ hZ_norm ρ.1)
          (hdom_sum.comp_injective Subtype.val_injective)
      have htail_le : (∑' ρ : ((S_exc : Set ℂ)ᶜ : Set ℂ), Z ρ.1).re ≤
          ∑' ρ : ((S_exc : Set ℂ)ᶜ : Set ℂ),
            (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ.1 : ℝ) *
              ‖pairKernel ω₁ 4 4 m₂ ρ.1‖ :=
        (Complex.re_le_norm _).trans ((norm_tsum_le_tsum_norm hZ_sub_norm).trans
          (hZ_sub_norm.tsum_le_tsum (fun ρ ↦ hZ_norm ρ.1)
            (hdom_sum.comp_injective Subtype.val_injective)))
      set X : ℝ := 4 * ω₁ + 4 * (m₂ : ℝ)
      set G : ℝ := min (1 / 2 : ℝ) (X * (1 - β₁) / 2)
      have hgap_main : G ≤ 1 - (pairKernel ω₁ 4 4 m₂ (β₁ : ℂ)).re := by
        have h := one_sub_re_pairKernel_ge hω₁_pos (by norm_num : (0 : ℝ) < 4) 4 m₂ hβ₁_re.2
        have hXeq : ((4 : ℕ) : ℝ) * ω₁ + (m₂ : ℝ) * 4 = X := by
          dsimp only [X]
          push_cast
          ring
        rwa [hXeq] at h
      have hre_sub : G - ∑' ρ : ((S_exc : Set ℂ)ᶜ : Set ℂ),
            (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ.1 : ℝ) *
              ‖pairKernel ω₁ 4 4 m₂ ρ.1‖ ≤
          (1 - ∑' ρ : ℂ, Z ρ).re := by
        rw [hsplit, Complex.sub_re, Complex.one_re, Complex.add_re]
        linarith
      by_cases hmod : 1 / ((10 : ℝ) ^ 22 * U) ≤ 1 - β₁
      · have hG_half : G = 1 / 2 := by
          refine min_eq_left ?_
          have hX_ge : 4 * (10 : ℝ) ^ 23 * U ≤ X := by
            dsimp only [X, ω₁]
            linarith [Nat.cast_nonneg (α := ℝ) m₂]
          have hprod : 1 / 2 ≤ (4 * (10 : ℝ) ^ 23 * U) * (1 / ((10 : ℝ) ^ 22 * U)) / 2 := by
            have heq : (4 * (10 : ℝ) ^ 23 * U) * (1 / ((10 : ℝ) ^ 22 * U)) / 2 = 20 := by
              field_simp [show U ≠ 0 by linarith]
              norm_num
            linarith
          have hX_nn : 0 ≤ X := by
            dsimp only [X, ω₁]
            positivity
          have hmul : (4 * (10 : ℝ) ^ 23 * U) * (1 / ((10 : ℝ) ^ 22 * U)) ≤ X * (1 - β₁) :=
            mul_le_mul hX_ge hmod (by positivity) hX_nn
          linarith
        have hsum_bd := tsum_heckeZeroMult_mul_norm_pairKernel_le (K := L) m₂
          (δ := 1 / (40000 * U)) hω₁_ge S_exc fun ρ hρ hnot hdist ↦ by
          have hne : ρ ≠ (β₁ : ℂ) := by simpa [S_exc] using hnot
          refine loAbelian_zeroFree_gap_of_not_zf hL₀_le_U hdist ?_
          by_contra hle
          push Not at hle
          exact hne (unique_zero_in_zeroFree_heckeL_one hρ hle hρ₁_nz hρ₁_zf)
        have hnear : 12 * Real.exp (-4 * ω₁ * (1 / (40000 * U))) ≤ 1 / 100 :=
          loAbelian_near_zero_bound_no_siegel hU_gt1
        change _ ≤ 12 * Real.exp (-4 * ω₁ * (1 / (40000 * U))) +
            1200 * L₀ / ω₁ ^ 4 * (1 / 4) ^ m₂ at hsum_bd
        linarith
      · push Not at hmod
        have hSiegel : Real.exp (-60000025 * U) ≤ 1 - β₁ :=
          (Real.exp_le_exp.mpr (by linarith)).trans (one_sub_siegelZero_ge hρ₁_nz)
        have ⟨hE_le_G, hnear⟩ := loAbelian_near_zero_bound_siegel hU_gt1 hβ₁_re.2 hmod hSiegel
        set δ : ℝ := min (1 / 2 : ℝ)
          ((1 / (120000000 * U)) * Real.log (1 / (12000000000 * U * (1 - β₁))))
        have hsum_bd := tsum_heckeZeroMult_mul_norm_pairKernel_le (K := L) m₂
          (δ := δ) hω₁_ge S_exc fun ρ hρ hnot hdist ↦ by
          have hne1 : ρ ≠ (β₁ : ℂ) := by simpa [S_exc] using hnot
          by_cases hne2 : ρ = ((1 - β₁ : ℝ) : ℂ)
          · rw [hne2]
            simp only [Complex.ofReal_re]
            exact (min_le_left _ _).trans (by linarith)
          · have him2 : |ρ.im| ≤ 2 := by
              have h := Complex.abs_im_le_norm ((1 : ℂ) - ρ)
              simpa using h.trans hdist
            have hLρ_le : logConductorHeight (1 : PrimitiveRayClassCharacter L) ρ.im ≤ 2 * U :=
              (logConductorHeight_le_two_mul_zero _ him2).trans (by linarith)
            have hLρ_pos : 0 < logConductorHeight (1 : PrimitiveRayClassCharacter L) ρ.im :=
              lt_trans zero_lt_one (one_lt_logConductorHeight _ _)
            have hDH := deuringHeilbronn_heckeL_one hρ₁_nz hρ hne1 hne2
            have h1β_pos : 0 < 1 - β₁ := by linarith [hβ₁_re.2]
            have harg_le : 1 / (12000000000 * U * (1 - β₁)) ≤
                (1 / 6000000000 : ℝ) /
                  ((1 - β₁) * logConductorHeight (1 : PrimitiveRayClassCharacter L) ρ.im) := by
              have heq : (1 / 6000000000 : ℝ) /
                  ((1 - β₁) * logConductorHeight (1 : PrimitiveRayClassCharacter L) ρ.im) =
                  1 / (6000000000 * (1 - β₁) *
                    logConductorHeight (1 : PrimitiveRayClassCharacter L) ρ.im) := by
                field_simp [h1β_pos.ne', hLρ_pos.ne']
              rw [heq]
              exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
            have harg_gt1 : 1 < 1 / (12000000000 * U * (1 - β₁)) := by
              rw [one_lt_div (by positivity)]
              have hmul : U * (1 - β₁) < 1 / (10 : ℝ) ^ 22 := by
                have h1 := mul_lt_mul_of_pos_left hmod (by linarith : 0 < U)
                have heq : U * (1 / ((10 : ℝ) ^ 22 * U)) = 1 / (10 : ℝ) ^ 22 := by
                  field_simp [show U ≠ 0 by linarith]
                rwa [heq] at h1
              nlinarith [show (12000000000 : ℝ) * (1 / (10 : ℝ) ^ 22) < 1 by norm_num]
            have hlog_le := Real.log_le_log (by positivity) harg_le
            have hlog_pos : 0 < Real.log (1 / (12000000000 * U * (1 - β₁))) := Real.log_pos harg_gt1
            have hdiv_le : (1 / (120000000 * U)) * Real.log (1 / (12000000000 * U * (1 - β₁))) ≤
                (1 / 60000000 : ℝ) * Real.log ((1 / 6000000000 : ℝ) /
                  ((1 - β₁) * logConductorHeight (1 : PrimitiveRayClassCharacter L) ρ.im)) /
                  logConductorHeight (1 : PrimitiveRayClassCharacter L) ρ.im := by
              have hstep1 : (1 / (120000000 * U)) * Real.log (1 / (12000000000 * U * (1 - β₁))) =
                  (1 / 60000000 : ℝ) * Real.log (1 / (12000000000 * U * (1 - β₁))) / (2 * U) := by
                field_simp [show U ≠ 0 by linarith]
                ring
              rw [hstep1]
              calc (1 / 60000000 : ℝ) * Real.log (1 / (12000000000 * U * (1 - β₁))) / (2 * U)
                  ≤ (1 / 60000000 : ℝ) * Real.log (1 / (12000000000 * U * (1 - β₁))) /
                      logConductorHeight (1 : PrimitiveRayClassCharacter L) ρ.im :=
                    div_le_div_of_nonneg_left (by positivity) hLρ_pos hLρ_le
                _ ≤ (1 / 60000000 : ℝ) * Real.log ((1 / 6000000000 : ℝ) /
                      ((1 - β₁) * logConductorHeight (1 : PrimitiveRayClassCharacter L) ρ.im)) /
                      logConductorHeight (1 : PrimitiveRayClassCharacter L) ρ.im :=
                    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (by norm_num))
                      hLρ_pos.le
            exact (min_le_right _ _).trans (hdiv_le.trans (hDH.trans (min_le_left _ _)))
        change Real.exp (-60000025 * U) ≤ G at hE_le_G
        change 12 * Real.exp (-4 * ω₁ * δ) ≤ G / 100 at hnear
        change _ ≤ 12 * Real.exp (-4 * ω₁ * δ) + 1200 * L₀ / ω₁ ^ 4 * (1 / 4) ^ m₂ at hsum_bd
        linarith
    · have hZ_norm_sum : Summable (fun ρ : ℂ ↦ ‖Z ρ‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hZ_norm hdom_sum
      have hre_le : (∑' ρ : ℂ, Z ρ).re ≤
          ∑' ρ : (((∅ : Finset ℂ) : Set ℂ)ᶜ : Set ℂ),
            (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ.1 : ℝ) *
              ‖pairKernel ω₁ 4 4 m₂ ρ.1‖ := by
        have heq : (∑' ρ : ℂ, (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ : ℝ) *
              ‖pairKernel ω₁ 4 4 m₂ ρ‖) =
            ∑' ρ : (((∅ : Finset ℂ) : Set ℂ)ᶜ : Set ℂ),
              (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ.1 : ℝ) *
                ‖pairKernel ω₁ 4 4 m₂ ρ.1‖ := by
          symm
          let e : (((∅ : Finset ℂ) : Set ℂ)ᶜ : Set ℂ) ≃ ℂ :=
            ⟨Subtype.val, fun z ↦ ⟨z, by simp⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
          exact e.tsum_eq fun ρ : ℂ ↦
            (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ : ℝ) * ‖pairKernel ω₁ 4 4 m₂ ρ‖
        rw [← heq]
        exact (Complex.re_le_norm _).trans ((norm_tsum_le_tsum_norm hZ_norm_sum).trans
          (hZ_norm_sum.tsum_le_tsum hZ_norm hdom_sum))
      have hsum_bd := tsum_heckeZeroMult_mul_norm_pairKernel_le (K := L) m₂
        (δ := 1 / (40000 * U)) hω₁_ge ∅ fun ρ hρ _ hdist ↦ by
        refine loAbelian_zeroFree_gap_of_not_zf hL₀_le_U hdist ?_
        by_contra hle
        push Not at hle
        exact hex ⟨ρ, hρ, hle, hdist⟩
      have hnear : 12 * Real.exp (-4 * ω₁ * (1 / (40000 * U))) ≤ 1 / 100 :=
        loAbelian_near_zero_bound_no_siegel hU_gt1
      change _ ≤ 12 * Real.exp (-4 * ω₁ * (1 / (40000 * U))) +
          1200 * L₀ / ω₁ ^ 4 * (1 / 4) ^ m₂ at hsum_bd
      rw [Complex.sub_re, Complex.one_re]
      linarith
  have hd_pos : (0 : ℝ) < (Module.finrank E L : ℝ) :=
    Nat.cast_pos.mpr (Module.finrank_pos (R := E) (M := L))
  have hre_div : (1 / (Module.finrank E L : ℂ) - loAbelianCharAvgZeroSum E L σ ω₁ m₂).re =
      (1 / (Module.finrank E L : ℝ)) * (1 - ∑' ρ : ℂ, Z ρ).re := by
    rw [loAbelian_charAvgZeroSum_eq_tsum E L σ hω₁_pos m₂]
    change (1 / (Module.finrank E L : ℂ) -
        (1 / (Module.finrank E L : ℂ)) * ∑' ρ : ℂ, Z ρ).re = _
    have hfactor : 1 / (Module.finrank E L : ℂ) -
        (1 / (Module.finrank E L : ℂ)) * ∑' ρ : ℂ, Z ρ =
        (((1 / (Module.finrank E L : ℝ) : ℝ) : ℂ)) * (1 - ∑' ρ : ℂ, Z ρ) := by
      push_cast
      ring
    rw [hfactor, Complex.re_ofReal_mul]
  rw [hre_div]
  have hmul := mul_lt_mul_of_pos_left hcore (one_div_pos.mpr hd_pos)
  linarith [show (1 / (Module.finrank E L : ℝ)) * ((4 / 100 : ℝ) * Real.exp (-60000025 * U)) =
      ((4 / 100 : ℝ) / (Module.finrank E L : ℝ)) * Real.exp (-60000025 * U) by ring]

/-- **Unconditional Effective Chebyshev Frobenius Prime Lower Bound**: for every finite abelian
Galois extension `L / E`, every `σ ∈ Gal(L / E)`, and every `x ≥ exp(2 * 10^24 * B(L))`,
`loAbelianFrobeniusChebyshevSum E L σ ⌊x⌋₊ ≥ x ^ (3 / 10) / [L : E]`. -/
theorem loAbelian_chebyshev_lower_bound (E L : Type)
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    (σ : L ≃ₐ[E] L) {x : ℝ}
    (hx : Real.exp (2 * (10 : ℝ) ^ 24 * loAbelianConductorBound L) ≤ x) :
    x ^ (3 / 10 : ℝ) / (Module.finrank E L : ℝ) ≤
      loAbelianFrobeniusChebyshevSum E L σ (Nat.floor x) := by
  set B : ℝ := loAbelianConductorBound L
  have hB_ge2 : 2 ≤ B := loAbelian_two_le_conductorBound L
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlogx_ge : 2 * (10 : ℝ) ^ 24 * B ≤ Real.log x := by
    rw [← Real.log_exp (2 * (10 : ℝ) ^ 24 * B)]
    exact Real.log_le_log (Real.exp_pos _) hx
  set U : ℝ := Real.log x / (10 : ℝ) ^ 24
  have hU_ge : 2 * B ≤ U := by
    dsimp only [U]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hB_le_U : B ≤ U := by linarith
  have hU_gt1 : 1 < U := by linarith
  set ω₁ : ℝ := (10 : ℝ) ^ 23 * U
  have hω₁_pos : 0 < ω₁ := by
    dsimp only [ω₁]
    positivity
  set m₂ : ℕ := Nat.ceil ((70000000 : ℝ) * U)
  have hm₂_pos : 1 ≤ m₂ := by
    have h1 : (1 : ℝ) < (m₂ : ℝ) := lt_of_lt_of_le (by linarith) (Nat.le_ceil _)
    exact_mod_cast h1.le
  set X : ℝ := 4 * ω₁ + 4 * (m₂ : ℝ)
  have hX_ge : 4 * (10 : ℝ) ^ 23 * U ≤ X := by
    dsimp only [X, ω₁]
    linarith [Nat.cast_nonneg (α := ℝ) m₂]
  have hm₂_le : (m₂ : ℝ) ≤ 70000001 * U := by
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 70000000 * U by positivity)
    linarith
  have h2X_le : 2 * X ≤ Real.log x := by
    have hX_le : X ≤ 5 * (10 : ℝ) ^ 23 * U := by
      dsimp only [X, ω₁]
      linarith
    have h10 : 10 * (10 : ℝ) ^ 23 * U = Real.log x := by
      dsimp only [U]
      ring
    linarith
  have hM_le_x : Nat.floor (Real.exp (2 * X)) ≤ Nat.floor x := by
    refine Nat.floor_mono ?_
    rw [← Real.exp_log hx_pos]
    exact Real.exp_le_exp.mpr h2X_le
  set d_rel : ℝ := (Module.finrank E L : ℝ)
  have hd_pos : 0 < d_rel := Nat.cast_pos.mpr (Module.finrank_pos (R := E) (M := L))
  have hn_le_B : (Module.finrank ℚ L : ℝ) ≤ B := by
    dsimp only [B]
    rw [loAbelian_conductorBound_def]
    have hD : 0 ≤ Real.log ((NumberField.discr L).natAbs : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero L)))
    linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ L)]
  have hd_le_U : d_rel ≤ U := by
    have hmul := Module.finrank_mul_finrank ℚ E L
    have hE1 : 1 ≤ Module.finrank ℚ E := Module.finrank_pos
    have hd_le_n : Module.finrank E L ≤ Module.finrank ℚ L := by nlinarith
    have hd_le_nR : d_rel ≤ (Module.finrank ℚ L : ℝ) := Nat.cast_le.mpr hd_le_n
    linarith
  have herr := loAbelian_smoothedSum_sub_charAvg_le E L σ hω₁_pos hm₂_pos
  have herr1 : 4402 * B * (1 + (2 / ω₁) ^ 4) * Real.exp (-X) ≤
      (1 / 100 : ℝ) * Real.exp (-60000025 * U) / d_rel := by
    rw [le_div_iff₀ hd_pos]
    have hfac : B * d_rel ≤ U * U := mul_le_mul hB_le_U hd_le_U hd_pos.le (by linarith)
    have hrest_nn : 0 ≤ 4402 * (1 + (2 / ω₁) ^ 4) * Real.exp (-X) := by positivity
    have h1 : (4402 * B * (1 + (2 / ω₁) ^ 4) * Real.exp (-X)) * d_rel ≤
        U * (4402 * U * (1 + (2 / ω₁) ^ 4) * Real.exp (-X)) := by
      calc (4402 * B * (1 + (2 / ω₁) ^ 4) * Real.exp (-X)) * d_rel
          = (B * d_rel) * (4402 * (1 + (2 / ω₁) ^ 4) * Real.exp (-X)) := by ring
        _ ≤ (U * U) * (4402 * (1 + (2 / ω₁) ^ 4) * Real.exp (-X)) :=
            mul_le_mul_of_nonneg_right hfac hrest_nn
        _ = U * (4402 * U * (1 + (2 / ω₁) ^ 4) * Real.exp (-X)) := by ring
    have h2 : U * (4402 * U * (1 + (2 / ω₁) ^ 4) * Real.exp (-X)) ≤
        (1 / 100 : ℝ) * Real.exp (-60000025 * U) :=
      loAbelian_explicit_err_bound hU_gt1
    exact h1.trans h2
  have herr2 : 30 * (Module.finrank ℚ L : ℝ) * (X / ω₁) * Real.exp (-X / 4) ≤
      (1 / 100 : ℝ) * Real.exp (-60000025 * U) / d_rel := by
    rw [le_div_iff₀ hd_pos]
    have hn_mul_d : (Module.finrank ℚ L : ℝ) * d_rel ≤ U ^ 2 := by
      rw [sq]
      exact mul_le_mul (hn_le_B.trans hB_le_U) hd_le_U hd_pos.le (by linarith)
    have hX_le : X ≤ 5 * ω₁ := by
      dsimp only [X, ω₁]
      linarith
    have hX_div : X / ω₁ ≤ 5 := (div_le_iff₀ hω₁_pos).mpr hX_le
    have hUsq : U ^ 2 ≤ Real.exp (2 * U) := by
      have h1 : U ≤ Real.exp U := by linarith [Real.add_one_le_exp U]
      calc U ^ 2 ≤ (Real.exp U) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
        _ = Real.exp (2 * U) := by
            rw [sq, ← Real.exp_add]
            ring_nf
    have h15000 : (15000 : ℝ) ≤ Real.exp (20 * U) := by
      have hmono : Real.exp 20 ≤ Real.exp (20 * U) := Real.exp_le_exp.mpr (by linarith)
      linarith [loAbelian_two_pow_twenty_le_exp_twenty,
        show (15000 : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ) by norm_num]
    have hprod : 15000 * U ^ 2 * Real.exp (-X / 4) ≤ Real.exp (-60000025 * U) := by
      calc 15000 * U ^ 2 * Real.exp (-X / 4)
          ≤ Real.exp (20 * U) * Real.exp (2 * U) * Real.exp (-X / 4) := by
            have h1 := mul_le_mul h15000 hUsq (by positivity) (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.exp (22 * U - X / 4) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            ring
        _ ≤ Real.exp (-60000025 * U) := Real.exp_le_exp.mpr (by linarith)
    have hX_nn : 0 ≤ X / ω₁ := by
      dsimp only [X]
      positivity
    have hstep : (30 * (Module.finrank ℚ L : ℝ) * (X / ω₁) * Real.exp (-X / 4)) * d_rel ≤
        150 * U ^ 2 * Real.exp (-X / 4) := by
      calc (30 * (Module.finrank ℚ L : ℝ) * (X / ω₁) * Real.exp (-X / 4)) * d_rel
          = 30 * ((Module.finrank ℚ L : ℝ) * d_rel) * (X / ω₁) * Real.exp (-X / 4) := by ring
        _ ≤ 30 * U ^ 2 * 5 * Real.exp (-X / 4) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            exact mul_le_mul (mul_le_mul_of_nonneg_left hn_mul_d (by norm_num)) hX_div hX_nn
              (by positivity)
        _ = 150 * U ^ 2 * Real.exp (-X / 4) := by ring
    linarith
  have herr3 : (Module.finrank ℚ L : ℝ) * Real.log ((NumberField.discr L).natAbs : ℝ) *
      ω₁⁻¹ * Real.exp (-X) ≤
      (1 / 100 : ℝ) * Real.exp (-60000025 * U) / d_rel := by
    rw [le_div_iff₀ hd_pos]
    have hlogD_le : Real.log ((NumberField.discr L).natAbs : ℝ) ≤ B := by
      dsimp only [B]
      rw [loAbelian_conductorBound_def]
      linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ L)]
    have hω_inv_U : B * ω₁⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ hω₁_pos, one_mul]
      dsimp only [ω₁]
      nlinarith
    have hcoef_le : (Module.finrank ℚ L : ℝ) * Real.log ((NumberField.discr L).natAbs : ℝ) *
        ω₁⁻¹ * d_rel ≤ U ^ 2 := by
      have h1 : (Module.finrank ℚ L : ℝ) * d_rel ≤ U ^ 2 := by
        rw [sq]
        exact mul_le_mul (hn_le_B.trans hB_le_U) hd_le_U hd_pos.le (by linarith)
      have h2 : Real.log ((NumberField.discr L).natAbs : ℝ) * ω₁⁻¹ ≤ 1 :=
        (mul_le_mul_of_nonneg_right hlogD_le (inv_nonneg.mpr hω₁_pos.le)).trans hω_inv_U
      calc (Module.finrank ℚ L : ℝ) * Real.log ((NumberField.discr L).natAbs : ℝ) * ω₁⁻¹ * d_rel
          = ((Module.finrank ℚ L : ℝ) * d_rel) *
              (Real.log ((NumberField.discr L).natAbs : ℝ) * ω₁⁻¹) := by ring
        _ ≤ U ^ 2 * 1 := mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = U ^ 2 := mul_one _
    have hexp_le : U * (4402 * U * (1 + (2 / ω₁) ^ 4) * Real.exp (-X)) ≤
        (1 / 100 : ℝ) * Real.exp (-60000025 * U) :=
      loAbelian_explicit_err_bound hU_gt1
    have hnn : 0 ≤ (2 / ω₁) ^ 4 := by positivity
    have hU2 : U ^ 2 * Real.exp (-X) ≤ U * (4402 * U * (1 + (2 / ω₁) ^ 4) * Real.exp (-X)) := by
      have hpos_e : 0 ≤ U ^ 2 * Real.exp (-X) := by positivity
      nlinarith
    have hmul_e : ((Module.finrank ℚ L : ℝ) * Real.log ((NumberField.discr L).natAbs : ℝ) *
        ω₁⁻¹ * Real.exp (-X)) * d_rel ≤ U ^ 2 * Real.exp (-X) := by
      calc ((Module.finrank ℚ L : ℝ) * Real.log ((NumberField.discr L).natAbs : ℝ) *
              ω₁⁻¹ * Real.exp (-X)) * d_rel
          = ((Module.finrank ℚ L : ℝ) * Real.log ((NumberField.discr L).natAbs : ℝ) *
              ω₁⁻¹ * d_rel) * Real.exp (-X) := by ring
        _ ≤ U ^ 2 * Real.exp (-X) := mul_le_mul_of_nonneg_right hcoef_le (Real.exp_pos _).le
    exact hmul_e.trans (hU2.trans hexp_le)
  have herr_tot : ‖(loAbelianFrobeniusSmoothedSum E L σ ω₁ m₂ : ℂ) -
      (1 / (Module.finrank E L : ℂ) - loAbelianCharAvgZeroSum E L σ ω₁ m₂)‖ ≤
      3 * ((1 / 100 : ℝ) * Real.exp (-60000025 * U) / d_rel) := by
    have h0 : ‖(loAbelianFrobeniusSmoothedSum E L σ ω₁ m₂ : ℂ) -
        (1 / (Module.finrank E L : ℂ) - loAbelianCharAvgZeroSum E L σ ω₁ m₂)‖ ≤
        4402 * B * (1 + (2 / ω₁) ^ 4) * Real.exp (-X) +
          30 * (Module.finrank ℚ L : ℝ) * (X / ω₁) * Real.exp (-X / 4) +
          (Module.finrank ℚ L : ℝ) * Real.log ((NumberField.discr L).natAbs : ℝ) *
            ω₁⁻¹ * Real.exp (-X) := herr
    linarith
  have hgap : ((4 / 100 : ℝ) / d_rel) * Real.exp (-60000025 * U) <
      (1 / (Module.finrank E L : ℂ) - loAbelianCharAvgZeroSum E L σ ω₁ m₂).re :=
    loAbelian_zero_sum_gap_at_scale (E := E) (L := L) σ hB_le_U
  have hre_diff : (1 / (Module.finrank E L : ℂ) - loAbelianCharAvgZeroSum E L σ ω₁ m₂).re -
      loAbelianFrobeniusSmoothedSum E L σ ω₁ m₂ ≤
      ‖(loAbelianFrobeniusSmoothedSum E L σ ω₁ m₂ : ℂ) -
        (1 / (Module.finrank E L : ℂ) - loAbelianCharAvgZeroSum E L σ ω₁ m₂)‖ := by
    rw [← norm_neg, neg_sub]
    have h := Complex.re_le_norm
      ((1 / (Module.finrank E L : ℂ) - loAbelianCharAvgZeroSum E L σ ω₁ m₂) -
        (loAbelianFrobeniusSmoothedSum E L σ ω₁ m₂ : ℂ))
    simpa [Complex.sub_re] using h
  have hfour_sub : ((4 / 100 : ℝ) / d_rel) * Real.exp (-60000025 * U) -
      3 * ((1 / 100 : ℝ) * Real.exp (-60000025 * U) / d_rel) =
      (1 / 100 : ℝ) * Real.exp (-60000025 * U) / d_rel := by
    ring
  have hsmooth_lb : (1 / 100 : ℝ) * Real.exp (-60000025 * U) / d_rel ≤
      loAbelianFrobeniusSmoothedSum E L σ ω₁ m₂ := by
    linarith
  have hbridge := loAbelian_frobeniusSmoothedSum_le_chebyshevSum E L σ hω₁_pos hm₂_pos
  dsimp only at hbridge
  have hmono := loAbelian_frobeniusChebyshevSum_mono (E := E) (L := L) σ hM_le_x
  have hω_one : 1 ≤ ω₁ * (1 / 100 : ℝ) := by
    dsimp only [ω₁]
    nlinarith
  have hexp_310 : x ^ (3 / 10 : ℝ) ≤ Real.exp X * Real.exp (-60000025 * U) := by
    rw [Real.rpow_def_of_pos hx_pos, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hlogU : Real.log x = (10 : ℝ) ^ 24 * U := by
      dsimp only [U]
      ring
    rw [hlogU]
    linarith
  calc x ^ (3 / 10 : ℝ) / d_rel
      ≤ (ω₁ * (1 / 100 : ℝ)) * (Real.exp X * Real.exp (-60000025 * U)) / d_rel := by
        refine div_le_div_of_nonneg_right ?_ hd_pos.le
        calc x ^ (3 / 10 : ℝ) = 1 * x ^ (3 / 10 : ℝ) := (one_mul _).symm
          _ ≤ (ω₁ * (1 / 100 : ℝ)) * (Real.exp X * Real.exp (-60000025 * U)) :=
            mul_le_mul hω_one hexp_310 (Real.rpow_nonneg hx_pos.le _) (by positivity)
    _ = ω₁ * Real.exp X * ((1 / 100 : ℝ) * Real.exp (-60000025 * U) / d_rel) := by ring
    _ ≤ ω₁ * Real.exp X * loAbelianFrobeniusSmoothedSum E L σ ω₁ m₂ :=
        mul_le_mul_of_nonneg_left hsmooth_lb (by positivity)
    _ ≤ loAbelianFrobeniusChebyshevSum E L σ (Nat.floor (Real.exp (2 * X))) := hbridge
    _ ≤ loAbelianFrobeniusChebyshevSum E L σ (Nat.floor x) := hmono

/-- **Unconditional Effective Frobenius Prime-Counting Lower Bound**: for every finite abelian
Galois extension `L / E`, every `σ ∈ Gal(L / E)`, and every `x ≥ exp(2 * 10^24 * B(L))`, at least
`x ^ (3 / 10) / ([L : E] * log x)` unramified degree-1 primes of `𝓞 E` of norm `≤ x` have
Frobenius automorphism `σ`. -/
theorem loAbelian_prime_card_lower_bound (E L : Type)
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    (σ : L ≃ₐ[E] L) {x : ℝ}
    (hx : Real.exp (2 * (10 : ℝ) ^ 24 * loAbelianConductorBound L) ≤ x) :
    x ^ (3 / 10 : ℝ) / ((Module.finrank E L : ℝ) * Real.log x) ≤
      ((loAbelianFrobeniusPrimeFinset E L σ (Nat.floor x)).card : ℝ) := by
  have hB_ge2 : 2 ≤ loAbelianConductorBound L := loAbelian_two_le_conductorBound L
  have hx_gt1 : 1 < x :=
    lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by positivity)) hx
  have hlog_pos : 0 < Real.log x := Real.log_pos hx_gt1
  have hcheb := loAbelian_chebyshev_lower_bound E L σ hx
  have hcard := loAbelian_chebyshevSum_le_card_mul_log E L σ hx_gt1.le
  rw [div_le_iff₀ (mul_pos (Nat.cast_pos.mpr (Module.finrank_pos (R := E) (M := L))) hlog_pos)]
  have h1 := (div_le_iff₀ (Nat.cast_pos.mpr (Module.finrank_pos (R := E) (M := L)))).mp
    (hcheb.trans hcard)
  linarith

end QuantitativeLowerBounds

/-! ### 4. Quadratic Bias Theorem, Concrete Witnesses, and Sharpness -/

section QuadraticBiasAndWitnesses

/-- Signed main + secondary density `(1 - Re(χ₀(σ)) * K_β) / d` governing Frobenius prime counts
in the presence of a quadratic exceptional character `χ₀`. -/
def loAbelianSignedMainTerm (d : ℕ) {G : Type*} [Group G] (χ₀ : G →* ℂˣ) (σ : G)
    (K_β : ℝ) : ℝ :=
  (1 - (χ₀ σ : ℂ).re * K_β) / (d : ℝ)

@[simp]
theorem loAbelian_signedMainTerm_one_char (d : ℕ) {G : Type*} [Group G] (σ : G) (K_β : ℝ) :
    loAbelianSignedMainTerm d (1 : G →* ℂˣ) σ K_β = (1 - K_β) / (d : ℝ) := by
  simp [loAbelianSignedMainTerm]

theorem loAbelian_signedMainTerm_of_mem_ker (d : ℕ) {G : Type*} [Group G] (χ₀ : G →* ℂˣ)
    {σ : G} (hσ : σ ∈ χ₀.ker) (K_β : ℝ) :
    loAbelianSignedMainTerm d χ₀ σ K_β = (1 - K_β) / (d : ℝ) := by
  unfold loAbelianSignedMainTerm
  rw [MonoidHom.mem_ker.mp hσ, Units.val_one, Complex.one_re, one_mul]

theorem loAbelian_signedMainTerm_of_notMem_ker (d : ℕ) {G : Type*} [Group G] {χ₀ : G →* ℂˣ}
    (hsq : χ₀ ^ 2 = 1) {σ : G} (hσ : σ ∉ χ₀.ker) (K_β : ℝ) :
    loAbelianSignedMainTerm d χ₀ σ K_β = (1 + K_β) / (d : ℝ) := by
  unfold loAbelianSignedMainTerm
  have hsq_val : (χ₀ σ : ℂ) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, hsq, MonoidHom.one_apply, Units.val_one]
  rcases sq_eq_one_iff.mp hsq_val with h1 | hm1
  · exfalso
    exact hσ (MonoidHom.mem_ker.mpr (Units.ext h1))
  · rw [hm1, Complex.neg_re, Complex.one_re]
    ring

/-- **Chebyshev–Deuring–Heilbronn Quadratic Bias Theorem**: for any nontrivial quadratic character
`χ₀` (`χ₀ ≠ 1`, `χ₀² = 1`) and positive kernel weight `K_β > 0`, there exists `σ_inert ∉ χ₀.ker`,
and on every `σ_split ∈ χ₀.ker` versus `σ_inert ∉ χ₀.ker` the signed main + secondary density
satisfies `(1 - K_β) / [L : E] < 1 / [L : E] < (1 + K_β) / [L : E]` with exact excess
`2 * K_β / [L : E]`. -/
theorem loAbelian_quadratic_bias_lt (E L : Type)
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L]
    {χ₀ : (L ≃ₐ[E] L) →* ℂˣ} (hne1 : χ₀ ≠ 1) (hsq : χ₀ ^ 2 = 1)
    {K_β : ℝ} (hK : 0 < K_β) :
    (∃ σ_inert : L ≃ₐ[E] L, σ_inert ∉ χ₀.ker) ∧
      ∀ (σ_split σ_inert : L ≃ₐ[E] L), σ_split ∈ χ₀.ker → σ_inert ∉ χ₀.ker →
        loAbelianSignedMainTerm (Module.finrank E L) χ₀ σ_split K_β <
          1 / (Module.finrank E L : ℝ) ∧
        1 / (Module.finrank E L : ℝ) <
          loAbelianSignedMainTerm (Module.finrank E L) χ₀ σ_inert K_β ∧
        loAbelianSignedMainTerm (Module.finrank E L) χ₀ σ_inert K_β -
          loAbelianSignedMainTerm (Module.finrank E L) χ₀ σ_split K_β =
          2 * K_β / (Module.finrank E L : ℝ) := by
  have hex : ∃ σ_inert : L ≃ₐ[E] L, σ_inert ∉ χ₀.ker := by
    by_contra hall
    push Not at hall
    exact hne1 (MonoidHom.ext fun g ↦ MonoidHom.mem_ker.mp (hall g))
  refine ⟨hex, fun σ_split σ_inert hs hi ↦ ?_⟩
  have hd_pos : (0 : ℝ) < (Module.finrank E L : ℝ) :=
    Nat.cast_pos.mpr (Module.finrank_pos (R := E) (M := L))
  rw [loAbelian_signedMainTerm_of_mem_ker _ χ₀ hs K_β,
    loAbelian_signedMainTerm_of_notMem_ker _ hsq hi K_β]
  refine ⟨?_, ?_, ?_⟩
  · exact div_lt_div_of_pos_right (by linarith) hd_pos
  · exact div_lt_div_of_pos_right (by linarith) hd_pos
  · ring

/-- **Empirical smoothed prime-sum bias**: when `ζ_L` has an exceptional zero `β₀` in the classical
zero-free region associated to `χ₀` and `loAbelianExplicitRemainder L ω₁ m₂ < Re(K(β₀)) / [L : E]`,
the smoothed Frobenius prime sum is strictly larger on `σ_inert ∉ χ₀.ker` than on
`σ_split ∈ χ₀.ker`. -/
theorem loAbelian_smoothedSum_strict_bias_of_small_remainder (E L : Type)
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    {β₀ : ℝ} (hβ₀_nz : heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β₀ : ℂ) ≠ 0)
    (hβ₀_zf : 1 - β₀ ≤ 1 / (20000 * logConductorHeight (1 : PrimitiveRayClassCharacter L) 0))
    {χ₀ : (L ≃ₐ[E] L) →* ℂˣ}
    (hχ₀_nz : heckeZeroMult (primitiveArtinCharacter E L χ₀) (β₀ : ℂ) ≠ 0)
    {ω₁ : ℝ} (hω₁ : 1116 * loAbelianConductorBound L ≤ ω₁) {m₂ : ℕ} (hm₂ : 1 ≤ m₂)
    (hrem : loAbelianExplicitRemainder L ω₁ m₂ <
      (pairKernel ω₁ 4 4 m₂ (β₀ : ℂ)).re / (Module.finrank E L : ℝ))
    {σ_split σ_inert : L ≃ₐ[E] L} (hs : σ_split ∈ χ₀.ker) (hi : σ_inert ∉ χ₀.ker) :
    loAbelianFrobeniusSmoothedSum E L σ_split ω₁ m₂ <
      loAbelianFrobeniusSmoothedSum E L σ_inert ω₁ m₂ := by
  have hB_ge2 : 2 ≤ loAbelianConductorBound L := loAbelian_two_le_conductorBound L
  have hω₁_pos : 0 < ω₁ := by linarith
  have hmult : heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β₀ : ℂ) = 1 :=
    (heckeZeroMult_one_eq_one_of_zeroFree hβ₀_nz (by simpa using hβ₀_zf)).2
  have hquad := loAbelian_quadratic_of_unique_artinChar_real_zero E L β₀ hmult hχ₀_nz
  have hsq : χ₀ ^ 2 = 1 := hquad.2.1
  have hinv_eq : χ₀⁻¹ = χ₀ := hquad.1
  set K_β : ℝ := (pairKernel ω₁ 4 4 m₂ (β₀ : ℂ)).re
  set d_rel : ℝ := (Module.finrank E L : ℝ)
  have hbd_s := loAbelian_signed_smoothed_chebotarev E L σ_split hω₁ hm₂
  have hbd_i := loAbelian_signed_smoothed_chebotarev E L σ_inert hω₁ hm₂
  rw [loAbelian_exceptionalTerm_eq_of_zero E L σ_split ω₁ m₂ hβ₀_nz hβ₀_zf hχ₀_nz] at hbd_s
  rw [loAbelian_exceptionalTerm_eq_of_zero E L σ_inert ω₁ m₂ hβ₀_nz hβ₀_zf hχ₀_nz] at hbd_i
  have hχ_s : (((χ₀ σ_split)⁻¹ : ℂˣ) : ℂ) = 1 := by
    rw [MonoidHom.mem_ker.mp hs, inv_one, Units.val_one]
  have hχ_i : (((χ₀ σ_inert)⁻¹ : ℂˣ) : ℂ) = -1 := by
    have hsq_val : (χ₀ σ_inert : ℂ) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, hsq, MonoidHom.one_apply,
        Units.val_one]
    rcases sq_eq_one_iff.mp hsq_val with h1 | hm1
    · exfalso
      exact hi (MonoidHom.mem_ker.mpr (Units.ext h1))
    · have hinv_app : (χ₀ σ_inert)⁻¹ = χ₀ σ_inert := by
        change (χ₀⁻¹) σ_inert = χ₀ σ_inert
        rw [hinv_eq]
      rw [hinv_app, hm1]
  rw [hχ_s] at hbd_s
  rw [hχ_i] at hbd_i
  have hre_s : ((loAbelianFrobeniusSmoothedSum E L σ_split ω₁ m₂ : ℂ) -
        (1 / (Module.finrank E L : ℂ) -
          ((1 : ℂ) / (Module.finrank E L : ℂ)) * pairKernel ω₁ 4 4 m₂ (β₀ : ℂ))).re ≤
      loAbelianExplicitRemainder L ω₁ m₂ :=
    (Complex.re_le_norm _).trans hbd_s
  have hre_i : ((1 / (Module.finrank E L : ℂ) -
          ((-1 : ℂ) / (Module.finrank E L : ℂ)) * pairKernel ω₁ 4 4 m₂ (β₀ : ℂ)) -
        (loAbelianFrobeniusSmoothedSum E L σ_inert ω₁ m₂ : ℂ)).re ≤
      loAbelianExplicitRemainder L ω₁ m₂ := by
    have hneg : ‖(1 / (Module.finrank E L : ℂ) -
          ((-1 : ℂ) / (Module.finrank E L : ℂ)) * pairKernel ω₁ 4 4 m₂ (β₀ : ℂ)) -
        (loAbelianFrobeniusSmoothedSum E L σ_inert ω₁ m₂ : ℂ)‖ =
        ‖(loAbelianFrobeniusSmoothedSum E L σ_inert ω₁ m₂ : ℂ) -
          (1 / (Module.finrank E L : ℂ) -
            ((-1 : ℂ) / (Module.finrank E L : ℂ)) * pairKernel ω₁ 4 4 m₂ (β₀ : ℂ))‖ := by
      rw [← norm_neg, neg_sub]
    exact (Complex.re_le_norm _).trans (hneg.trans_le hbd_i)
  have hpk_im : (pairKernel ω₁ 4 4 m₂ (β₀ : ℂ)).im = 0 :=
    pairKernel_ofReal_im_eq_zero hω₁_pos (by norm_num) 4 m₂ β₀
  have hpk_eq : pairKernel ω₁ 4 4 m₂ (β₀ : ℂ) = (K_β : ℂ) :=
    Complex.ext rfl hpk_im
  have hd_eq : (Module.finrank E L : ℂ) = (d_rel : ℂ) := by
    dsimp only [d_rel]
    norm_cast
  rw [hpk_eq, hd_eq] at hre_s hre_i
  have hsimp_s : ((loAbelianFrobeniusSmoothedSum E L σ_split ω₁ m₂ : ℂ) -
      (1 / (d_rel : ℂ) - ((1 : ℂ) / (d_rel : ℂ)) * (K_β : ℂ))).re =
      loAbelianFrobeniusSmoothedSum E L σ_split ω₁ m₂ - (1 - K_β) / d_rel := by
    have hc : (loAbelianFrobeniusSmoothedSum E L σ_split ω₁ m₂ : ℂ) -
        (1 / (d_rel : ℂ) - ((1 : ℂ) / (d_rel : ℂ)) * (K_β : ℂ)) =
        (((loAbelianFrobeniusSmoothedSum E L σ_split ω₁ m₂ - (1 - K_β) / d_rel : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [hc, Complex.ofReal_re]
  have hsimp_i : ((1 / (d_rel : ℂ) - ((-1 : ℂ) / (d_rel : ℂ)) * (K_β : ℂ)) -
      (loAbelianFrobeniusSmoothedSum E L σ_inert ω₁ m₂ : ℂ)).re =
      (1 + K_β) / d_rel - loAbelianFrobeniusSmoothedSum E L σ_inert ω₁ m₂ := by
    have hc : (1 / (d_rel : ℂ) - ((-1 : ℂ) / (d_rel : ℂ)) * (K_β : ℂ)) -
        (loAbelianFrobeniusSmoothedSum E L σ_inert ω₁ m₂ : ℂ) =
        ((((1 + K_β) / d_rel - loAbelianFrobeniusSmoothedSum E L σ_inert ω₁ m₂ : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [hc, Complex.ofReal_re]
  rw [hsimp_s] at hre_s
  rw [hsimp_i] at hre_i
  have hgap_alg : (1 + K_β) / d_rel - (1 - K_β) / d_rel = 2 * (K_β / d_rel) := by ring
  change loAbelianExplicitRemainder L ω₁ m₂ < K_β / d_rel at hrem
  linarith

/-- **Concrete rational base-field instantiation (`E = L = ℚ`)**: instantiates both the smoothed
Chebotarev formula (with zero exceptional correction) and the quantitative Chebyshev lower bound
unconditionally on `ℚ / ℚ`. -/
theorem loAbelian_rat_smoothed_and_chebyshev_witness
    {ω₁ : ℝ} (hω₁ : 2232 ≤ ω₁) {m₂ : ℕ} (hm₂ : 1 ≤ m₂)
    {x : ℝ} (hx : Real.exp (4 * (10 : ℝ) ^ 24) ≤ x) :
    ‖(loAbelianFrobeniusSmoothedSum ℚ ℚ (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ) ω₁ m₂ : ℂ) - 1‖ ≤
      loAbelianExplicitRemainder ℚ ω₁ m₂ ∧
    x ^ (3 / 10 : ℝ) ≤
      loAbelianFrobeniusChebyshevSum ℚ ℚ (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ) (Nat.floor x) := by
  have hω₁' : 1116 * loAbelianConductorBound ℚ ≤ ω₁ := by
    rw [loAbelian_conductorBound_rat]
    linarith
  have hx' : Real.exp (2 * (10 : ℝ) ^ 24 * loAbelianConductorBound ℚ) ≤ x := by
    rw [loAbelian_conductorBound_rat]
    refine (Real.exp_le_exp.mpr ?_).trans hx
    norm_num
  have hsm := loAbelian_signed_smoothed_chebotarev ℚ ℚ (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ) hω₁' hm₂
  rw [loAbelian_exceptionalTerm_rat, sub_zero, Module.finrank_self, Nat.cast_one, div_one] at hsm
  have hch := loAbelian_chebyshev_lower_bound ℚ ℚ (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ) hx'
  rw [Module.finrank_self, Nat.cast_one, div_one] at hch
  exact ⟨hsm, hch⟩

/-- Concrete nontrivial quadratic character `χ_sgn : Multiplicative (ZMod 2) →* ℂˣ` sending `0` to
`+1` and `1` to `-1`. -/
def loAbelianZmodTwoSignChar : Multiplicative (ZMod 2) →* ℂˣ where
  toFun x := if x.toAdd = 0 then 1 else -1
  map_one' := by simp
  map_mul' x y := by
    change (if (x.toAdd + y.toAdd) = 0 then (1 : ℂˣ) else -1) =
      (if x.toAdd = 0 then (1 : ℂˣ) else -1) * (if y.toAdd = 0 then (1 : ℂˣ) else -1)
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) x.toAdd with hx0 | hx1
    · rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) y.toAdd with hy0 | hy1
      · simp [hx0, hy0]
      · simp [hx0, hy1]
    · rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) y.toAdd with hy0 | hy1
      · simp [hx1, hy0]
      · have hsum : (1 : ZMod 2) + 1 = 0 := by decide
        rw [hx1, hy1, hsum]
        have h10 : (1 : ZMod 2) ≠ 0 := by decide
        simp only [↓reduceIte, h10]
        apply Units.ext
        norm_num

theorem loAbelian_zmodTwoSignChar_one :
    (loAbelianZmodTwoSignChar 1 : ℂ) = 1 := by
  simp

@[scoped simp]
theorem loAbelian_zmodTwoSignChar_ofAdd_one :
    (loAbelianZmodTwoSignChar (Multiplicative.ofAdd 1) : ℂ) = -1 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [loAbelianZmodTwoSignChar, h10]

/-- **Concrete `ℤ/2ℤ` quadratic character-sign witness**: `loAbelianZmodTwoSignChar` is nontrivial,
has order `2` (`χ² = 1`), evaluates to `+1` on `1` (`0 mod 2`) and `-1` on the generator
`Multiplicative.ofAdd 1` (`1 mod 2`). -/
theorem loAbelian_zmodTwoSignChar_table :
    loAbelianZmodTwoSignChar ≠ 1 ∧
      loAbelianZmodTwoSignChar ^ 2 = 1 ∧
      (loAbelianZmodTwoSignChar 1 : ℂ) = 1 ∧
      (loAbelianZmodTwoSignChar (Multiplicative.ofAdd 1) : ℂ) = -1 := by
  refine ⟨?_, ?_, loAbelian_zmodTwoSignChar_one, loAbelian_zmodTwoSignChar_ofAdd_one⟩
  · intro h1
    have hev := congrArg (fun χ : Multiplicative (ZMod 2) →* ℂˣ ↦
      (χ (Multiplicative.ofAdd 1) : ℂ)) h1
    simp only [loAbelian_zmodTwoSignChar_ofAdd_one, MonoidHom.one_apply, Units.val_one] at hev
    norm_num at hev
  · refine MonoidHom.ext fun x ↦ Units.ext ?_
    rw [MonoidHom.pow_apply, Units.val_pow_eq_pow_val, MonoidHom.one_apply, Units.val_one]
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) x.toAdd with hx0 | hx1
    · have hx_eq : x = 1 := Multiplicative.toAdd.injective hx0
      rw [hx_eq, loAbelian_zmodTwoSignChar_one]
      norm_num
    · have hx_eq : x = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective hx1
      rw [hx_eq, loAbelian_zmodTwoSignChar_ofAdd_one]
      norm_num

/-- **Sharpness of `χ₀ ≠ 1` in the quadratic bias theorem**: for the trivial character `1`,
`loAbelianSignedMainTerm` takes the identical value `(1 - K_β) / d` on all `σ₁, σ₂ ∈ G`. -/
theorem loAbelian_signedMainTerm_eq_of_trivial_char (d : ℕ) {G : Type*} [Group G]
    (σ₁ σ₂ : G) (K_β : ℝ) :
    loAbelianSignedMainTerm d (1 : G →* ℂˣ) σ₁ K_β =
      loAbelianSignedMainTerm d (1 : G →* ℂˣ) σ₂ K_β := by
  simp [loAbelianSignedMainTerm]

/-- **Sharpness of subtracting the exceptional-zero term**: for every `ω₁ > 0` and `m₂ : ℕ`,
there exists `β₀ ∈ (0, 1)` with `Re(pairKernel ω₁ 4 4 m₂ β₀) > 3 / 4`, showing that any error bound
around `1 / [L : E]` uniform as `β₀ → 1⁻` with bound `< 3 / (4 * [L : E])` requires subtracting
the exceptional zero term. -/
theorem loAbelian_exists_pairKernel_re_gt_three_quarters {ω₁ : ℝ} (hω₁ : 0 < ω₁) (m₂ : ℕ) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ β₀ < 1 ∧ 3 / 4 < (pairKernel ω₁ 4 4 m₂ (β₀ : ℂ)).re := by
  let f : ℝ → ℝ := fun β ↦ (pairKernel ω₁ 4 4 m₂ (β : ℂ)).re
  have hcont : Continuous f :=
    Complex.continuous_re.comp ((differentiable_pairKernel hω₁ (by norm_num : (0 : ℝ) < 4)
      4 m₂).continuous.comp Complex.continuous_ofReal)
  have hval1 : f 1 = 1 := by
    dsimp only [f]
    simp [pairKernel_one]
  have hmem : (1 : ℝ) ∈ {β : ℝ | 3 / 4 < f β} := by
    change 3 / 4 < f 1
    rw [hval1]
    norm_num
  have hev : ∀ᶠ β : ℝ in 𝓝 (1 : ℝ), 3 / 4 < f β :=
    (isOpen_lt continuous_const hcont).mem_nhds hmem
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set r : ℝ := min (δ / 2) (1 / 2)
  have hr_pos : 0 < r := lt_min (by positivity) (by norm_num)
  have hr_lt_δ : r < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr_le_half : r ≤ 1 / 2 := min_le_right _ _
  refine ⟨1 - r, by linarith, by linarith, hball ?_⟩
  rw [Real.dist_eq, show (1 - r) - 1 = -r by ring, abs_neg, abs_of_pos hr_pos]
  exact hr_lt_δ

end QuadraticBiasAndWitnesses

end NumberField.StarkLagarias

end
