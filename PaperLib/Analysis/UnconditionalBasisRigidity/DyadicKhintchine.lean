module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.RCLike.Basic

/-!
# Elementary $\ell_2$-Khintchine Inequality for $0 < p < 2$

This module proves the elementary $\ell_2$-valued Khintchine inequality for $0 < p < 2$ over
`ℝ` or `ℂ` directly from the exact second-moment identity and the fourth-moment bound
$\mathbb{E}[Z^4] \le 3 S^2$.

## Main declarations

- `PolydiscHardy.radSignReal`, `PolydiscHardy.radSign`
- `PolydiscHardy.rademacher_ell2_second_moment`
- `PolydiscHardy.rademacher_ell2_fourth_moment`
- `PolydiscHardy.rademacher_ell2_khintchine_upper`
- `PolydiscHardy.rademacher_ell2_khintchine_lower`
-/

public section

open Finset Function

namespace PolydiscHardy

/-! ### Section 1: Elementary $\ell_2$-Khintchine inequality for $0 < p < 2$ -/

/-- Real Rademacher sign `±1` associated with `b : Bool`. -/
def radSignReal (b : Bool) : ℝ := if b then 1 else -1

/-- Scalar Rademacher sign `±1` in any ring `𝕜`. -/
def radSign (𝕜 : Type*) [Ring 𝕜] (b : Bool) : 𝕜 := if b then 1 else -1

@[simp]
theorem radSignReal_sq (b : Bool) : (radSignReal b) ^ 2 = 1 := by
  cases b <;> norm_num [radSignReal]

@[simp]
theorem radSignReal_mul_self (b : Bool) : radSignReal b * radSignReal b = 1 := by
  cases b <;> norm_num [radSignReal]

@[simp]
theorem radSignReal_not (b : Bool) : radSignReal (!b) = -radSignReal b := by
  cases b <;> norm_num [radSignReal]

theorem norm_radSign {𝕜 : Type*} [RCLike 𝕜] (b : Bool) : ‖radSign 𝕜 b‖ = 1 := by
  cases b <;> simp [radSign]

theorem ofReal_radSignReal {𝕜 : Type*} [RCLike 𝕜] (b : Bool) :
    (radSignReal b : 𝕜) = radSign 𝕜 b := by
  cases b <;> simp [radSignReal, radSign]

private lemma sum_radSignReal_flip_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι) (f : (ι → Bool) → ℝ)
    (hflip : ∀ ε : ι → Bool, f (Function.update ε a (!ε a)) = -f ε) :
    ∑ ε : ι → Bool, f ε = 0 := by
  let flip : (ι → Bool) ≃ (ι → Bool) :=
    { toFun := fun ε ↦ Function.update ε a (!ε a)
      invFun := fun ε ↦ Function.update ε a (!ε a)
      left_inv := fun ε ↦ by
        funext i; by_cases hi : i = a
        · subst hi; simp
        · simp [hi]
      right_inv := fun ε ↦ by
        funext i; by_cases hi : i = a
        · subst hi; simp
        · simp [hi] }
  have h1 : ∑ ε : ι → Bool, f ε = ∑ ε : ι → Bool, f (flip ε) := (flip.sum_comp f).symm
  have h2 : ∑ ε : ι → Bool, f (flip ε) = -∑ ε : ι → Bool, f ε := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun ε _ ↦ hflip ε
  linarith

private lemma sum_radSignReal_pair {ι : Type*} [Fintype ι] [DecidableEq ι] (i₁ i₂ : ι) :
    ∑ ε : ι → Bool, radSignReal (ε i₁) * radSignReal (ε i₂) =
      if i₁ = i₂ then (2 : ℝ) ^ Fintype.card ι else 0 := by
  by_cases h : i₁ = i₂
  · subst h
    simp only [↓reduceIte, radSignReal_mul_self, sum_const, card_univ, Fintype.card_fun,
      Fintype.card_bool, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [h, ↓reduceIte]
    refine sum_radSignReal_flip_zero i₁ _ fun ε ↦ ?_
    simp [Function.update, Ne.symm h]

private lemma sum_radSignReal_quad {ι : Type*} [Fintype ι] [DecidableEq ι] (i₁ i₂ i₃ i₄ : ι) :
    ∑ ε : ι → Bool,
        radSignReal (ε i₁) * radSignReal (ε i₂) * radSignReal (ε i₃) * radSignReal (ε i₄) =
      if (i₁ = i₂ ∧ i₃ = i₄) ∨ (i₁ = i₃ ∧ i₂ = i₄) ∨ (i₁ = i₄ ∧ i₂ = i₃) then
        (2 : ℝ) ^ Fintype.card ι
      else 0 := by
  by_cases hp : (i₁ = i₂ ∧ i₃ = i₄) ∨ (i₁ = i₃ ∧ i₂ = i₄) ∨ (i₁ = i₄ ∧ i₂ = i₃)
  · simp only [hp, ↓reduceIte]
    have hone : ∀ ε : ι → Bool,
        radSignReal (ε i₁) * radSignReal (ε i₂) * radSignReal (ε i₃) * radSignReal (ε i₄) = 1 := by
      intro ε
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [radSignReal_mul_self, one_mul, radSignReal_mul_self]
      · calc radSignReal (ε i₁) * radSignReal (ε i₂) * radSignReal (ε i₁) * radSignReal (ε i₂)
            = (radSignReal (ε i₁) * radSignReal (ε i₁)) *
                (radSignReal (ε i₂) * radSignReal (ε i₂)) := by ring
          _ = 1 := by rw [radSignReal_mul_self, radSignReal_mul_self, mul_one]
      · calc radSignReal (ε i₁) * radSignReal (ε i₂) * radSignReal (ε i₂) * radSignReal (ε i₁)
            = (radSignReal (ε i₁) * radSignReal (ε i₁)) *
                (radSignReal (ε i₂) * radSignReal (ε i₂)) := by ring
          _ = 1 := by rw [radSignReal_mul_self, radSignReal_mul_self, mul_one]
    simp_rw [hone]
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
  · simp only [hp, ↓reduceIte]
    have huniq : (i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₁ ≠ i₄) ∨ (i₂ ≠ i₁ ∧ i₂ ≠ i₃ ∧ i₂ ≠ i₄) ∨
        (i₃ ≠ i₁ ∧ i₃ ≠ i₂ ∧ i₃ ≠ i₄) ∨ (i₄ ≠ i₁ ∧ i₄ ≠ i₂ ∧ i₄ ≠ i₃) := by
      by_contra hall
      push Not at hp hall
      rcases hp with ⟨h12, h13, h14⟩
      rcases hall with ⟨ha1, ha2, ha3, ha4⟩
      by_cases e12 : i₁ = i₂
      · subst e12
        have n34 : i₃ ≠ i₄ := h12 rfl
        by_cases e31 : i₃ = i₁
        · subst e31
          exact n34 (ha4 n34.symm n34.symm).symm
        · exact n34 (ha3 e31 e31)
      · by_cases e13 : i₁ = i₃
        · subst e13
          exact h13 rfl (ha2 (Ne.symm e12) (Ne.symm e12))
        · by_cases e14 : i₁ = i₄
          · subst e14
            by_cases e23 : i₂ = i₃
            · exact h14 rfl e23
            · exact e12 (ha2 (Ne.symm e12) e23).symm
          · exact e14 (ha1 e12 e13)
    rcases huniq with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · refine sum_radSignReal_flip_zero i₁ _ fun ε ↦ ?_
      simp only [Function.update, ↓reduceDIte, h1.symm, h2.symm, h3.symm, radSignReal_not]; ring
    · refine sum_radSignReal_flip_zero i₂ _ fun ε ↦ ?_
      simp only [Function.update, ↓reduceDIte, h1.symm, h2.symm, h3.symm, radSignReal_not]; ring
    · refine sum_radSignReal_flip_zero i₃ _ fun ε ↦ ?_
      simp only [Function.update, ↓reduceDIte, h1.symm, h2.symm, h3.symm, radSignReal_not]; ring
    · refine sum_radSignReal_flip_zero i₄ _ fun ε ↦ ?_
      simp only [Function.update, ↓reduceDIte, h1.symm, h2.symm, h3.symm, radSignReal_not]; ring

private lemma norm_sq_sum_radSign {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    (ε : ι → Bool) (x : ι → 𝕜) :
    ‖∑ i : ι, radSign 𝕜 (ε i) * x i‖ ^ 2 =
      ∑ i₁ : ι, ∑ i₂ : ι,
        radSignReal (ε i₁) * radSignReal (ε i₂) * RCLike.re (x i₁ * star (x i₂)) := by
  have hre : ∀ z : 𝕜, ‖z‖ ^ 2 = RCLike.re (z * star z) := fun z ↦ by
    rw [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  rw [hre, star_sum, sum_mul_sum, map_sum]
  refine sum_congr rfl fun i₁ _ ↦ ?_
  rw [map_sum]
  refine sum_congr rfl fun i₂ _ ↦ ?_
  rw [star_mul', ← ofReal_radSignReal (ε i₁), ← ofReal_radSignReal (ε i₂), RCLike.star_def,
    RCLike.conj_ofReal, ← RCLike.star_def]
  have halg : (radSignReal (ε i₁) : 𝕜) * x i₁ * ((radSignReal (ε i₂) : 𝕜) * star (x i₂)) =
      ((radSignReal (ε i₁) * radSignReal (ε i₂) : ℝ) : 𝕜) * (x i₁ * star (x i₂)) := by
    push_cast; ring
  rw [halg, RCLike.re_ofReal_mul]

/-- Exact 2nd moment identity for Rademacher sums in `ℓ^2(T, 𝕜)`. -/
theorem rademacher_ell2_second_moment {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (T : Finset κ) (v : ι → κ → 𝕜) :
    ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ ε : ι → Bool, ∑ j ∈ T, ‖∑ i : ι, radSign 𝕜 (ε i) * v i j‖ ^ 2 =
      ∑ j ∈ T, ∑ i : ι, ‖v i j‖ ^ 2 := by
  have hswap : ∑ ε : ι → Bool, ∑ j ∈ T, ‖∑ i : ι, radSign 𝕜 (ε i) * v i j‖ ^ 2 =
      ∑ j ∈ T, ∑ ε : ι → Bool, ‖∑ i : ι, radSign 𝕜 (ε i) * v i j‖ ^ 2 := sum_comm
  rw [hswap, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  simp_rw [norm_sq_sum_radSign]
  rw [sum_comm]
  have hinner : ∀ i₁ : ι,
      ∑ ε : ι → Bool, ∑ i₂ : ι,
          radSignReal (ε i₁) * radSignReal (ε i₂) * RCLike.re (v i₁ j * star (v i₂ j)) =
        (2 : ℝ) ^ Fintype.card ι * ‖v i₁ j‖ ^ 2 := fun i₁ ↦ by
    rw [sum_comm]
    have hterm : ∀ i₂ : ι,
        ∑ ε : ι → Bool,
            radSignReal (ε i₁) * radSignReal (ε i₂) * RCLike.re (v i₁ j * star (v i₂ j)) =
          if i₁ = i₂ then (2 : ℝ) ^ Fintype.card ι * ‖v i₁ j‖ ^ 2 else 0 := fun i₂ ↦ by
      rw [← sum_mul, sum_radSignReal_pair]
      split_ifs with h
      · subst h
        rw [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
      · rw [zero_mul]
    simp only [hterm, sum_ite_eq, mem_univ, ↓reduceIte]
  simp_rw [hinner, ← mul_sum]
  have h2ne : (2 : ℝ) ^ Fintype.card ι ≠ 0 := by positivity
  field_simp

/-- Elementary 4th moment bound `E[(Z^2)^2] ≤ 3 * S^2` for Rademacher sums in `ℓ^2(T, 𝕜)`. -/
theorem rademacher_ell2_fourth_moment {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (T : Finset κ) (v : ι → κ → 𝕜) :
    ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ ε : ι → Bool, (∑ j ∈ T, ‖∑ i : ι, radSign 𝕜 (ε i) * v i j‖ ^ 2) ^ 2 ≤
      3 * (∑ j ∈ T, ∑ i : ι, ‖v i j‖ ^ 2) ^ 2 := by
  let a : κ → ι → ι → ℝ := fun j i₁ i₂ ↦ RCLike.re (v i₁ j * star (v i₂ j))
  have ha_abs : ∀ j i₁ i₂, |a j i₁ i₂| ≤ ‖v i₁ j‖ * ‖v i₂ j‖ := fun j i₁ i₂ ↦ by
    calc |RCLike.re (v i₁ j * star (v i₂ j))|
        ≤ ‖v i₁ j * star (v i₂ j)‖ := RCLike.abs_re_le_norm _
      _ = ‖v i₁ j‖ * ‖v i₂ j‖ := by rw [norm_mul, norm_star]
  have hexp : ∀ ε : ι → Bool,
      (∑ j ∈ T, ‖∑ i : ι, radSign 𝕜 (ε i) * v i j‖ ^ 2) ^ 2 =
        ∑ j₁ ∈ T, ∑ j₂ ∈ T, ∑ i₁ : ι, ∑ i₂ : ι, ∑ i₃ : ι, ∑ i₄ : ι,
          (radSignReal (ε i₁) * radSignReal (ε i₂) * radSignReal (ε i₃) * radSignReal (ε i₄)) *
            (a j₁ i₁ i₂ * a j₂ i₃ i₄) := fun ε ↦ by
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun j₁ _ ↦ sum_congr rfl fun j₂ _ ↦ ?_
    rw [norm_sq_sum_radSign, norm_sq_sum_radSign, sum_mul_sum]
    refine sum_congr rfl fun i₁ _ ↦ ?_
    simp_rw [sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i₂ _ ↦ sum_congr rfl fun i₃ _ ↦ sum_congr rfl fun i₄ _ ↦ ?_
    dsimp [a]; ring
  simp_rw [hexp]
  have h2ne : (2 : ℝ) ^ Fintype.card ι ≠ 0 := by positivity
  have havg_eq : ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ ε : ι → Bool, ∑ j₁ ∈ T, ∑ j₂ ∈ T, ∑ i₁ : ι, ∑ i₂ : ι, ∑ i₃ : ι, ∑ i₄ : ι,
          (radSignReal (ε i₁) * radSignReal (ε i₂) * radSignReal (ε i₃) * radSignReal (ε i₄)) *
            (a j₁ i₁ i₂ * a j₂ i₃ i₄) =
      ∑ j₁ ∈ T, ∑ j₂ ∈ T, ∑ i₁ : ι, ∑ i₂ : ι, ∑ i₃ : ι, ∑ i₄ : ι,
        if (i₁ = i₂ ∧ i₃ = i₄) ∨ (i₁ = i₃ ∧ i₂ = i₄) ∨ (i₁ = i₄ ∧ i₂ = i₃) then
          a j₁ i₁ i₂ * a j₂ i₃ i₄
        else 0 := by
    rw [sum_comm, mul_sum]; refine sum_congr rfl fun j₁ _ ↦ ?_
    rw [sum_comm, mul_sum]; refine sum_congr rfl fun j₂ _ ↦ ?_
    rw [sum_comm, mul_sum]; refine sum_congr rfl fun i₁ _ ↦ ?_
    rw [sum_comm, mul_sum]; refine sum_congr rfl fun i₂ _ ↦ ?_
    rw [sum_comm, mul_sum]; refine sum_congr rfl fun i₃ _ ↦ ?_
    rw [sum_comm, mul_sum]; refine sum_congr rfl fun i₄ _ ↦ ?_
    rw [← sum_mul, sum_radSignReal_quad]
    split_ifs
    · rw [← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]
    · simp
  rw [havg_eq]
  have hpt : ∀ j₁ j₂ i₁ i₂ i₃ i₄,
      (if (i₁ = i₂ ∧ i₃ = i₄) ∨ (i₁ = i₃ ∧ i₂ = i₄) ∨ (i₁ = i₄ ∧ i₂ = i₃) then
        a j₁ i₁ i₂ * a j₂ i₃ i₄ else 0) ≤
      (if i₁ = i₂ ∧ i₃ = i₄ then (‖v i₁ j₁‖ * ‖v i₂ j₁‖) * (‖v i₃ j₂‖ * ‖v i₄ j₂‖) else 0) +
      (if i₁ = i₃ ∧ i₂ = i₄ then (‖v i₁ j₁‖ * ‖v i₂ j₁‖) * (‖v i₃ j₂‖ * ‖v i₄ j₂‖) else 0) +
      (if i₁ = i₄ ∧ i₂ = i₃ then (‖v i₁ j₁‖ * ‖v i₂ j₁‖) * (‖v i₃ j₂‖ * ‖v i₄ j₂‖) else 0) := by
    intro j₁ j₂ i₁ i₂ i₃ i₄
    have hab : a j₁ i₁ i₂ * a j₂ i₃ i₄ ≤ (‖v i₁ j₁‖ * ‖v i₂ j₁‖) * (‖v i₃ j₂‖ * ‖v i₄ j₂‖) := by
      calc a j₁ i₁ i₂ * a j₂ i₃ i₄
          ≤ |a j₁ i₁ i₂ * a j₂ i₃ i₄| := le_abs_self _
        _ = |a j₁ i₁ i₂| * |a j₂ i₃ i₄| := abs_mul _ _
        _ ≤ (‖v i₁ j₁‖ * ‖v i₂ j₁‖) * (‖v i₃ j₂‖ * ‖v i₄ j₂‖) :=
            mul_le_mul (ha_abs j₁ i₁ i₂) (ha_abs j₂ i₃ i₄) (abs_nonneg _) (by positivity)
    have hnn : 0 ≤ (‖v i₁ j₁‖ * ‖v i₂ j₁‖) * (‖v i₃ j₂‖ * ‖v i₄ j₂‖) := by positivity
    split_ifs <;> first | linarith | exact False.elim (by tauto)
  have hle_sum : ∑ j₁ ∈ T, ∑ j₂ ∈ T, ∑ i₁ : ι, ∑ i₂ : ι, ∑ i₃ : ι, ∑ i₄ : ι,
        (if (i₁ = i₂ ∧ i₃ = i₄) ∨ (i₁ = i₃ ∧ i₂ = i₄) ∨ (i₁ = i₄ ∧ i₂ = i₃) then
          a j₁ i₁ i₂ * a j₂ i₃ i₄ else 0) ≤
      (∑ j₁ ∈ T, ∑ j₂ ∈ T, ∑ i₁ : ι, ∑ i₂ : ι, ∑ i₃ : ι, ∑ i₄ : ι,
        if i₁ = i₂ ∧ i₃ = i₄ then (‖v i₁ j₁‖ * ‖v i₂ j₁‖) * (‖v i₃ j₂‖ * ‖v i₄ j₂‖) else 0) +
      (∑ j₁ ∈ T, ∑ j₂ ∈ T, ∑ i₁ : ι, ∑ i₂ : ι, ∑ i₃ : ι, ∑ i₄ : ι,
        if i₁ = i₃ ∧ i₂ = i₄ then (‖v i₁ j₁‖ * ‖v i₂ j₁‖) * (‖v i₃ j₂‖ * ‖v i₄ j₂‖) else 0) +
      (∑ j₁ ∈ T, ∑ j₂ ∈ T, ∑ i₁ : ι, ∑ i₂ : ι, ∑ i₃ : ι, ∑ i₄ : ι,
        if i₁ = i₄ ∧ i₂ = i₃ then (‖v i₁ j₁‖ * ‖v i₂ j₁‖) * (‖v i₃ j₂‖ * ‖v i₄ j₂‖) else 0) := by
    simp_rw [← sum_add_distrib]
    exact sum_le_sum fun j₁ _ ↦ sum_le_sum fun j₂ _ ↦
      sum_le_sum fun i₁ _ ↦ sum_le_sum fun i₂ _ ↦
        sum_le_sum fun i₃ _ ↦ sum_le_sum fun i₄ _ ↦ hpt j₁ j₂ i₁ i₂ i₃ i₄
  let S : ℝ := ∑ j ∈ T, ∑ i : ι, ‖v i j‖ ^ 2
  have hP1 : (∑ j₁ ∈ T, ∑ j₂ ∈ T, ∑ i₁ : ι, ∑ i₂ : ι, ∑ i₃ : ι, ∑ i₄ : ι,
        if i₁ = i₂ ∧ i₃ = i₄ then (‖v i₁ j₁‖ * ‖v i₂ j₁‖) * (‖v i₃ j₂‖ * ‖v i₄ j₂‖) else 0) =
      S ^ 2 := by
    have hinner : ∀ j₁ j₂,
        (∑ i₁ : ι, ∑ i₂ : ι, ∑ i₃ : ι, ∑ i₄ : ι,
          if i₁ = i₂ ∧ i₃ = i₄ then (‖v i₁ j₁‖ * ‖v i₂ j₁‖) * (‖v i₃ j₂‖ * ‖v i₄ j₂‖) else 0) =
        (∑ i : ι, ‖v i j₁‖ ^ 2) * (∑ i : ι, ‖v i j₂‖ ^ 2) := fun j₁ j₂ ↦ by
      rw [sum_mul_sum]
      refine sum_congr rfl fun i₁ _ ↦ ?_
      have hite : ∀ i₂ : ι,
          (∑ i₃ : ι, ∑ i₄ : ι,
            if i₁ = i₂ ∧ i₃ = i₄ then (‖v i₁ j₁‖ * ‖v i₂ j₁‖) * (‖v i₃ j₂‖ * ‖v i₄ j₂‖) else 0) =
          if i₁ = i₂ then ∑ i₃ : ι, ‖v i₁ j₁‖ ^ 2 * ‖v i₃ j₂‖ ^ 2 else 0 := fun i₂ ↦ by
        split_ifs with h
        · subst h
          refine sum_congr rfl fun i₃ _ ↦ ?_
          simp only [true_and, sum_ite_eq, mem_univ, ↓reduceIte, sq]
        · exact sum_eq_zero fun i₃ _ ↦ sum_eq_zero fun i₄ _ ↦ by simp [h]
      simp only [hite, sum_ite_eq, mem_univ, ↓reduceIte]
    simp_rw [hinner]; rw [← sum_mul_sum, ← sq]
  have hcs : ∀ j₁ j₂, (∑ i : ι, ‖v i j₁‖ * ‖v i j₂‖) ^ 2 ≤
      (∑ i : ι, ‖v i j₁‖ ^ 2) * (∑ i : ι, ‖v i j₂‖ ^ 2) := fun j₁ j₂ ↦
    Finset.sum_mul_sq_le_sq_mul_sq univ (fun i ↦ ‖v i j₁‖) (fun i ↦ ‖v i j₂‖)
  have hP2 : (∑ j₁ ∈ T, ∑ j₂ ∈ T, ∑ i₁ : ι, ∑ i₂ : ι, ∑ i₃ : ι, ∑ i₄ : ι,
        if i₁ = i₃ ∧ i₂ = i₄ then (‖v i₁ j₁‖ * ‖v i₂ j₁‖) * (‖v i₃ j₂‖ * ‖v i₄ j₂‖) else 0) ≤
      S ^ 2 := by
    have hinner : ∀ j₁ j₂,
        (∑ i₁ : ι, ∑ i₂ : ι, ∑ i₃ : ι, ∑ i₄ : ι,
          if i₁ = i₃ ∧ i₂ = i₄ then (‖v i₁ j₁‖ * ‖v i₂ j₁‖) * (‖v i₃ j₂‖ * ‖v i₄ j₂‖) else 0) =
        (∑ i : ι, ‖v i j₁‖ * ‖v i j₂‖) ^ 2 := fun j₁ j₂ ↦ by
      rw [sq, sum_mul_sum]
      refine sum_congr rfl fun i₁ _ ↦ sum_congr rfl fun i₂ _ ↦ ?_
      have h3 : ∀ i₃ : ι,
          (∑ i₄ : ι,
            if i₁ = i₃ ∧ i₂ = i₄ then (‖v i₁ j₁‖ * ‖v i₂ j₁‖) * (‖v i₃ j₂‖ * ‖v i₄ j₂‖) else 0) =
          if i₁ = i₃ then (‖v i₁ j₁‖ * ‖v i₂ j₁‖) * (‖v i₁ j₂‖ * ‖v i₂ j₂‖) else 0 := fun i₃ ↦ by
        split_ifs with h
        · subst h; simp only [true_and, sum_ite_eq, mem_univ, ↓reduceIte]
        · exact sum_eq_zero fun i₄ _ ↦ by simp [h]
      simp only [h3, sum_ite_eq, mem_univ, ↓reduceIte]; ring
    simp_rw [hinner]
    calc ∑ j₁ ∈ T, ∑ j₂ ∈ T, (∑ i : ι, ‖v i j₁‖ * ‖v i j₂‖) ^ 2
        ≤ ∑ j₁ ∈ T, ∑ j₂ ∈ T, (∑ i : ι, ‖v i j₁‖ ^ 2) * (∑ i : ι, ‖v i j₂‖ ^ 2) :=
          sum_le_sum fun j₁ _ ↦ sum_le_sum fun j₂ _ ↦ hcs j₁ j₂
      _ = S ^ 2 := by rw [← sum_mul_sum, sq]
  have hP3 : (∑ j₁ ∈ T, ∑ j₂ ∈ T, ∑ i₁ : ι, ∑ i₂ : ι, ∑ i₃ : ι, ∑ i₄ : ι,
        if i₁ = i₄ ∧ i₂ = i₃ then (‖v i₁ j₁‖ * ‖v i₂ j₁‖) * (‖v i₃ j₂‖ * ‖v i₄ j₂‖) else 0) ≤
      S ^ 2 := by
    have hinner : ∀ j₁ j₂,
        (∑ i₁ : ι, ∑ i₂ : ι, ∑ i₃ : ι, ∑ i₄ : ι,
          if i₁ = i₄ ∧ i₂ = i₃ then (‖v i₁ j₁‖ * ‖v i₂ j₁‖) * (‖v i₃ j₂‖ * ‖v i₄ j₂‖) else 0) =
        (∑ i : ι, ‖v i j₁‖ * ‖v i j₂‖) ^ 2 := fun j₁ j₂ ↦ by
      rw [sq, sum_mul_sum]
      refine sum_congr rfl fun i₁ _ ↦ sum_congr rfl fun i₂ _ ↦ ?_
      have h3 : ∀ i₃ : ι,
          (∑ i₄ : ι,
            if i₁ = i₄ ∧ i₂ = i₃ then (‖v i₁ j₁‖ * ‖v i₂ j₁‖) * (‖v i₃ j₂‖ * ‖v i₄ j₂‖) else 0) =
          if i₂ = i₃ then (‖v i₁ j₁‖ * ‖v i₂ j₁‖) * (‖v i₂ j₂‖ * ‖v i₁ j₂‖) else 0 := fun i₃ ↦ by
        split_ifs with h
        · subst h; simp only [and_true, sum_ite_eq, mem_univ, ↓reduceIte]
        · exact sum_eq_zero fun i₄ _ ↦ by simp [h]
      simp only [h3, sum_ite_eq, mem_univ, ↓reduceIte]; ring
    simp_rw [hinner]
    calc ∑ j₁ ∈ T, ∑ j₂ ∈ T, (∑ i : ι, ‖v i j₁‖ * ‖v i j₂‖) ^ 2
        ≤ ∑ j₁ ∈ T, ∑ j₂ ∈ T, (∑ i : ι, ‖v i j₁‖ ^ 2) * (∑ i : ι, ‖v i j₂‖ ^ 2) :=
          sum_le_sum fun j₁ _ ↦ sum_le_sum fun j₂ _ ↦ hcs j₁ j₂
      _ = S ^ 2 := by rw [← sum_mul_sum, sq]
  linarith

/-- **Upper $\ell_2$-Khintchine inequality** for `0 < p < 2`:
`E_ε[(∑_{j ∈ T} ‖∑_i ε_i v_{i,j}‖^2)^(p/2)] ≤ (∑_{j ∈ T} ∑_i ‖v_{i,j}‖^2)^(p/2)`. -/
theorem rademacher_ell2_khintchine_upper {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 0 < p) (hp2 : p < 2) (T : Finset κ) (v : ι → κ → 𝕜) :
    ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ ε : ι → Bool, (∑ j ∈ T, ‖∑ i : ι, radSign 𝕜 (ε i) * v i j‖ ^ 2) ^ (p / 2) ≤
      (∑ j ∈ T, ∑ i : ι, ‖v i j‖ ^ 2) ^ (p / 2) := by
  let Z : (ι → Bool) → ℝ := fun ε ↦ ∑ j ∈ T, ‖∑ i : ι, radSign 𝕜 (ε i) * v i j‖ ^ 2
  have hZ_nn : ∀ ε, 0 ≤ Z ε := fun ε ↦ sum_nonneg fun j _ ↦ sq_nonneg _
  let q : ℝ := 2 / p
  let q' : ℝ := 2 / (2 - p)
  have hq : 1 < q := by dsimp [q]; rw [one_lt_div hp]; exact hp2
  have hconj : q.HolderConjugate q' := by
    rw [Real.holderConjugate_iff]
    refine ⟨hq, ?_⟩
    dsimp [q, q']; field_simp [hp.ne', (sub_pos.mpr hp2).ne']; ring
  have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg (s := (univ : Finset (ι → Bool))) hconj
    (fun ε _ ↦ Real.rpow_nonneg (hZ_nn ε) (p / 2)) (fun _ _ ↦ zero_le_one)
  have hpow : ∀ ε : ι → Bool, (Z ε ^ (p / 2)) ^ q = Z ε := fun ε ↦ by
    rw [← Real.rpow_mul (hZ_nn ε), show p / 2 * q = 1 by dsimp [q]; field_simp [hp.ne'],
      Real.rpow_one]
  simp_rw [mul_one, Real.one_rpow, hpow, sum_const, card_univ, Fintype.card_fun,
    Fintype.card_bool, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat] at hhold
  have h2pow : ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ((2 : ℝ) ^ Fintype.card ι) ^ (1 / q') =
      (((2 : ℝ) ^ Fintype.card ι)⁻¹) ^ (p / 2) := by
    have h1q' : 1 / q' = 1 - p / 2 := by dsimp [q']; field_simp [(sub_pos.mpr hp2).ne']
    rw [h1q', Real.inv_rpow (by positivity), ← Real.rpow_neg_one ((2 : ℝ) ^ Fintype.card ι),
      ← Real.rpow_add (by positivity), ← Real.rpow_neg (by positivity)]
    congr 1; ring
  have h1q : 1 / q = p / 2 := by dsimp [q]; field_simp [hp.ne']
  rw [h1q] at hhold
  calc ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ ε : ι → Bool, Z ε ^ (p / 2)
      ≤ ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
          ((∑ ε : ι → Bool, Z ε) ^ (p / 2) * ((2 : ℝ) ^ Fintype.card ι) ^ (1 / q')) :=
        mul_le_mul_of_nonneg_left hhold (by positivity)
    _ = (((2 : ℝ) ^ Fintype.card ι)⁻¹ * ((2 : ℝ) ^ Fintype.card ι) ^ (1 / q')) *
          (∑ ε : ι → Bool, Z ε) ^ (p / 2) := by ring
    _ = (((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ ε : ι → Bool, Z ε) ^ (p / 2) := by
        rw [h2pow, ← Real.mul_rpow (by positivity) (sum_nonneg fun ε _ ↦ hZ_nn ε)]
    _ = (∑ j ∈ T, ∑ i : ι, ‖v i j‖ ^ 2) ^ (p / 2) := by
        rw [rademacher_ell2_second_moment]

/-- **Lower $\ell_2$-Khintchine inequality** for `0 < p < 2`:
`3 ^ (-(2 - p) / 2) * (∑_{j ∈ T} ∑_i ‖v_{i,j}‖^2)^(p/2) ≤
  E_ε[(∑_{j ∈ T} ‖∑_i ε_i v_{i,j}‖^2)^(p/2)]`.
-/
theorem rademacher_ell2_khintchine_lower {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 0 < p) (hp2 : p < 2) (T : Finset κ) (v : ι → κ → 𝕜) :
    (3 : ℝ) ^ (-(2 - p) / 2) * (∑ j ∈ T, ∑ i : ι, ‖v i j‖ ^ 2) ^ (p / 2) ≤
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ ε : ι → Bool, (∑ j ∈ T, ‖∑ i : ι, radSign 𝕜 (ε i) * v i j‖ ^ 2) ^ (p / 2) := by
  let Z : (ι → Bool) → ℝ := fun ε ↦ ∑ j ∈ T, ‖∑ i : ι, radSign 𝕜 (ε i) * v i j‖ ^ 2
  have hZ_nn : ∀ ε, 0 ≤ Z ε := fun ε ↦ sum_nonneg fun j _ ↦ sq_nonneg _
  let S : ℝ := ∑ j ∈ T, ∑ i : ι, ‖v i j‖ ^ 2
  have hS_nn : 0 ≤ S := sum_nonneg fun j _ ↦ sum_nonneg fun i _ ↦ sq_nonneg _
  change (3 : ℝ) ^ (-(2 - p) / 2) * S ^ (p / 2) ≤ _
  rcases hS_nn.eq_or_lt with hS0 | hS_pos
  · rw [← hS0, Real.zero_rpow (half_pos hp).ne', mul_zero]
    exact mul_nonneg (by positivity) (sum_nonneg fun ε _ ↦ Real.rpow_nonneg (hZ_nn ε) _)
  let r : ℝ := (4 - p) / 2
  let r' : ℝ := (4 - p) / (2 - p)
  have h4p : 0 < 4 - p := by linarith
  have h2p : 0 < 2 - p := sub_pos.mpr hp2
  have hr : 1 < r := by dsimp [r]; linarith
  have hconj : r.HolderConjugate r' := by
    rw [Real.holderConjugate_iff]
    refine ⟨hr, ?_⟩
    dsimp [r, r']; field_simp [h4p.ne', h2p.ne']; ring
  let a : (ι → Bool) → ℝ := fun ε ↦ Z ε ^ (p / (4 - p))
  let b : (ι → Bool) → ℝ := fun ε ↦ Z ε ^ (2 * (2 - p) / (4 - p))
  have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg (s := (univ : Finset (ι → Bool))) (f := a)
    (g := b) hconj (fun ε _ ↦ Real.rpow_nonneg (hZ_nn ε) _)
    (fun ε _ ↦ Real.rpow_nonneg (hZ_nn ε) _)
  have hab : ∀ ε, a ε * b ε = Z ε := fun ε ↦ by
    dsimp [a, b]
    rcases (hZ_nn ε).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (div_pos hp h4p).ne', zero_mul]
    · rw [← Real.rpow_add hpos,
        show p / (4 - p) + 2 * (2 - p) / (4 - p) = 1 by field_simp [h4p.ne']; ring,
        Real.rpow_one]
  have ha_r : ∀ ε, a ε ^ r = Z ε ^ (p / 2) := fun ε ↦ by
    dsimp [a, r]; rw [← Real.rpow_mul (hZ_nn ε)]
    congr 1; field_simp [h4p.ne']
  have hb_r' : ∀ ε, b ε ^ r' = Z ε ^ 2 := fun ε ↦ by
    dsimp [b, r']; rw [← Real.rpow_mul (hZ_nn ε),
      show 2 * (2 - p) / (4 - p) * ((4 - p) / (2 - p)) = (2 : ℝ) by
        field_simp [h4p.ne', h2p.ne'], Real.rpow_two]
  simp_rw [hab, ha_r, hb_r'] at hhold
  let E_p : ℝ := ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ ε : ι → Bool, Z ε ^ (p / 2)
  let E_4 : ℝ := ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ ε : ι → Bool, Z ε ^ 2
  have hEp_nn : 0 ≤ E_p := mul_nonneg (by positivity)
    (sum_nonneg fun ε _ ↦ Real.rpow_nonneg (hZ_nn ε) _)
  have hE4_nn : 0 ≤ E_4 := mul_nonneg (by positivity) (sum_nonneg fun ε _ ↦ sq_nonneg _)
  have h2split : ((2 : ℝ) ^ Fintype.card ι)⁻¹ =
      (((2 : ℝ) ^ Fintype.card ι)⁻¹) ^ (1 / r) * (((2 : ℝ) ^ Fintype.card ι)⁻¹) ^ (1 / r') := by
    rw [← Real.rpow_add (by positivity), one_div, one_div, hconj.inv_add_inv_eq_one,
      Real.rpow_one]
  have hS_le : S ≤ E_p ^ (1 / r) * E_4 ^ (1 / r') := by
    calc S = ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ ε : ι → Bool, Z ε :=
          (rademacher_ell2_second_moment T v).symm
      _ ≤ ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
            ((∑ ε : ι → Bool, Z ε ^ (p / 2)) ^ (1 / r) *
              (∑ ε : ι → Bool, Z ε ^ 2) ^ (1 / r')) :=
          mul_le_mul_of_nonneg_left hhold (by positivity)
      _ = E_p ^ (1 / r) * E_4 ^ (1 / r') := by
          rw [h2split,
            Real.mul_rpow (by positivity) (sum_nonneg fun ε _ ↦ Real.rpow_nonneg (hZ_nn ε) _),
            Real.mul_rpow (by positivity) (sum_nonneg fun ε _ ↦ sq_nonneg _)]
          ring
  have h4 : E_4 ≤ 3 * S ^ 2 := rademacher_ell2_fourth_moment T v
  have hS_le2 : S ≤ E_p ^ (1 / r) * (3 * S ^ 2) ^ (1 / r') :=
    hS_le.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hE4_nn h4 (one_div_pos.mpr hconj.symm.pos).le)
      (Real.rpow_nonneg hEp_nn _))
  have hpow_r := Real.rpow_le_rpow hS_pos.le hS_le2 hconj.pos.le
  rw [Real.mul_rpow (Real.rpow_nonneg hEp_nn _) (Real.rpow_nonneg (by positivity) _),
    ← Real.rpow_mul hEp_nn, one_div_mul_cancel hconj.pos.ne', Real.rpow_one,
    ← Real.rpow_mul (by positivity),
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg S),
    ← Real.rpow_natCast S 2, ← Real.rpow_mul hS_pos.le] at hpow_r
  have hexp1 : 1 / r' * r = (2 - p) / 2 := by dsimp [r, r']; field_simp [h4p.ne', h2p.ne']
  rw [hexp1] at hpow_r
  have hcoeff_pos : 0 < (3 : ℝ) ^ ((2 - p) / 2) * S ^ ((2 : ℕ) * ((2 - p) / 2)) := by positivity
  have hdiv : S ^ r * ((3 : ℝ) ^ ((2 - p) / 2) * S ^ ((2 : ℕ) * ((2 - p) / 2)))⁻¹ ≤ E_p := by
    have hmul := mul_le_mul_of_nonneg_right hpow_r (inv_nonneg.mpr hcoeff_pos.le)
    rwa [mul_assoc, mul_inv_cancel₀ hcoeff_pos.ne', mul_one] at hmul
  have hlhs : S ^ r * ((3 : ℝ) ^ ((2 - p) / 2) * S ^ ((2 : ℕ) * ((2 - p) / 2)))⁻¹ =
      (3 : ℝ) ^ (-(2 - p) / 2) * S ^ (p / 2) := by
    rw [mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_neg hS_pos.le,
      mul_comm ((3 : ℝ) ^ _), ← mul_assoc, ← Real.rpow_add hS_pos, mul_comm]
    congr 1
    · congr 1; ring
    · congr 1; dsimp [r]; ring
  rwa [hlhs] at hdiv


end PolydiscHardy

end
