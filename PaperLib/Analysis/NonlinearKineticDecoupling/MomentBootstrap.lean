module

public import PaperLib.Analysis.NonlinearKineticDecoupling.MomentMove

/-!
# Bilinear Iteration, Master Recurrence, and Broad–Narrow Bootstrap

Formalizes the Bourgain–Demeter–Guth (2016) iteration on scales and broad–narrow bootstrap
(`critical_sepDecoupling_step`):
1. Uniform `Move1` constant across all lower dimensions `1 ≤ r < k`, iterated `Move1` jumps, and
   Bernoulli step-count bounds.
2. The `n`-step bilinear induction (`hasBilinearBound_n_step`) using the exact gain function
   `g(n, r) = n * r * (k - r) / k^2` and inner induction `g_mid(n, r) = g(n, r) + (k - r) / k`.
3. The pointwise broad–narrow inequality (`enorm_sum_broad_narrow`), scale induction on
   `h ∈ [K ^ (-j), 1]`, and the infimum-exponent contradiction `α₀ = 0`, establishing critical
   `p = k(k + 1)` separated-center decoupling in dimension `k` from dimensions `1 ≤ r < k`.

## Main declarations

- `MeasureTheory.critical_sepDecoupling_step`.
-/

@[expose] public section

namespace MeasureTheory

open Real FourierTransform
open scoped ENNReal SchwartzMap RealInnerProductSpace

/-! ### Section 1: Iterated `Move1` and Bernoulli Jump Bounds -/

section IteratedMove

private lemma bernoulli_ratio_le_half {m : ℕ} (hm : 1 ≤ m) :
    ((m : ℝ) / ((m : ℝ) + 1)) ^ m ≤ 1 / 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have ha : (-2 : ℝ) ≤ 1 / (m : ℝ) := by linarith [show (0 : ℝ) < 1 / (m : ℝ) by positivity]
  have hbern := one_add_mul_le_pow ha m
  have h2 : (2 : ℝ) ≤ (1 + 1 / (m : ℝ)) ^ m := by
    have hmul : (m : ℝ) * (1 / (m : ℝ)) = 1 := mul_one_div_cancel hm_pos.ne'
    linarith
  have h1add : (1 + 1 / (m : ℝ)) = ((m : ℝ) + 1) / (m : ℝ) := by
    field_simp [hm_pos.ne']
  rw [h1add] at h2
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 2) h2
  rw [← inv_pow, inv_div] at hinv
  simpa only [one_div] using hinv

/-- Iterated `Move1(r)`: repeating `Move1(r)` `N` times jumps from `(h ^ b, h ^ c, r(r + 1))`
to `(h ^ a, h ^ c, r(r + 1))` whenever `((r / (r + 1)) ^ N) * b ≤ a ≤ b ≤ ((k - r + 1) / r) * c`. -/
private lemma hasBilinearBound_move1_iter {k r : ℕ} (hr : 1 ≤ r)
    {h ν Λ : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hΛ : 1 ≤ Λ)
    (hmove : ∀ {σ₁ σ₂ τ M : ℝ}, h ≤ τ → τ ≤ σ₁ → σ₁ ≤ 1 → h ≤ σ₂ → σ₂ ≤ 1 →
      σ₁ ^ (r + 1) ≤ τ ^ r → σ₂ ^ (k - r + 1) ≤ τ ^ r → 0 ≤ M →
      HasBilinearBound k h ν τ σ₂ (r * (r + 1) : ℝ) M →
      HasBilinearBound k h ν σ₁ σ₂ (r * (r + 1) : ℝ) (Λ * M))
    {a b c M : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb₁ : b ≤ 1)
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hbc : (r : ℝ) * b ≤ ((k - r + 1 : ℕ) : ℝ) * c) (hM : 0 ≤ M)
    {N : ℕ} (hN : ((r : ℝ) / ((r : ℝ) + 1)) ^ N * b ≤ a)
    (hb : HasBilinearBound k h ν (h ^ b) (h ^ c) (r * (r + 1) : ℝ) M) :
    HasBilinearBound k h ν (h ^ a) (h ^ c) (r * (r + 1) : ℝ) (Λ ^ N * M) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hrat_le1 : (r : ℝ) / ((r : ℝ) + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hrat_nn : 0 ≤ (r : ℝ) / ((r : ℝ) + 1) := by positivity
  let e : ℕ → ℝ := fun j ↦ max a (((r : ℝ) / ((r : ℝ) + 1)) ^ j * b)
  have hstep : ∀ j : ℕ,
      HasBilinearBound k h ν (h ^ (e j)) (h ^ c) (r * (r + 1) : ℝ) (Λ ^ j * M) := by
    intro j
    induction j with
    | zero =>
      have he0 : e 0 = b := by
        dsimp [e]; rw [pow_zero, one_mul, max_eq_right hab]
      simpa only [he0, pow_zero, one_mul] using hb
    | succ j ih =>
      have hej_le_b : e j ≤ b := max_le hab (mul_le_of_le_one_left (ha.trans hab)
        (pow_le_one₀ hrat_nn hrat_le1))
      have hej_le1 : e j ≤ 1 := hej_le_b.trans hb₁
      have hej1_le_ej : e (j + 1) ≤ e j := by
        refine max_le (le_max_left _ _) ?_
        refine le_trans ?_ (le_max_right _ _)
        rw [pow_succ]
        have h1 : ((r : ℝ) / ((r : ℝ) + 1)) ^ j * ((r : ℝ) / ((r : ℝ) + 1)) ≤
            ((r : ℝ) / ((r : ℝ) + 1)) ^ j :=
          mul_le_of_le_one_right (pow_nonneg hrat_nn j) hrat_le1
        exact mul_le_mul_of_nonneg_right h1 (ha.trans hab)
      have hej1_nn : 0 ≤ e (j + 1) := ha.trans (le_max_left _ _)
      have hτ_ge : h ≤ h ^ (e j) := by
        calc h = h ^ (1 : ℝ) := (Real.rpow_one h).symm
          _ ≤ h ^ (e j) := Real.rpow_le_rpow_of_exponent_ge hh hh₁ hej_le1
      have hτ_le_σ₁ : h ^ (e j) ≤ h ^ (e (j + 1)) :=
        Real.rpow_le_rpow_of_exponent_ge hh hh₁ hej1_le_ej
      have hσ₁_le1 : h ^ (e (j + 1)) ≤ 1 := Real.rpow_le_one hh.le hh₁ hej1_nn
      have hσ₂_ge : h ≤ h ^ c := by
        calc h = h ^ (1 : ℝ) := (Real.rpow_one h).symm
          _ ≤ h ^ c := Real.rpow_le_rpow_of_exponent_ge hh hh₁ hc₁
      have hσ₂_le1 : h ^ c ≤ 1 := Real.rpow_le_one hh.le hh₁ hc₀
      have hrel₁ : (h ^ (e (j + 1))) ^ (r + 1) ≤ (h ^ (e j)) ^ r := by
        rw [← Real.rpow_natCast (h ^ (e (j + 1))) (r + 1), ← Real.rpow_natCast (h ^ (e j)) r,
          ← Real.rpow_mul hh.le, ← Real.rpow_mul hh.le]
        refine Real.rpow_le_rpow_of_exponent_ge hh hh₁ ?_
        push_cast
        have hmul : e j * (r : ℝ) ≤ e (j + 1) * ((r : ℝ) + 1) := by
          dsimp only [e]
          rcases le_total a (((r : ℝ) / ((r : ℝ) + 1)) ^ j * b) with hle | hle
          · rw [max_eq_right hle]
            have h2 : ((r : ℝ) / ((r : ℝ) + 1)) ^ (j + 1) * b ≤
                max a (((r : ℝ) / ((r : ℝ) + 1)) ^ (j + 1) * b) := le_max_right _ _
            have h3 : ((r : ℝ) / ((r : ℝ) + 1)) ^ (j + 1) * b * ((r : ℝ) + 1) =
                ((r : ℝ) / ((r : ℝ) + 1)) ^ j * b * (r : ℝ) := by
              rw [pow_succ]; field_simp [show (r : ℝ) + 1 ≠ 0 by linarith]
            nlinarith
          · rw [max_eq_left hle]
            have h1 : a ≤ max a (((r : ℝ) / ((r : ℝ) + 1)) ^ (j + 1) * b) := le_max_left _ _
            nlinarith
        linarith
      have hrel₂ : (h ^ c) ^ (k - r + 1) ≤ (h ^ (e j)) ^ r := by
        rw [← Real.rpow_natCast (h ^ c) (k - r + 1), ← Real.rpow_natCast (h ^ (e j)) r,
          ← Real.rpow_mul hh.le, ← Real.rpow_mul hh.le]
        refine Real.rpow_le_rpow_of_exponent_ge hh hh₁ ?_
        have h1 : (r : ℝ) * e j ≤ (r : ℝ) * b := mul_le_mul_of_nonneg_left hej_le_b hr_pos.le
        linarith
      have hres := hmove hτ_ge hτ_le_σ₁ hσ₁_le1 hσ₂_ge hσ₂_le1 hrel₁ hrel₂ (by positivity) ih
      refine hasBilinearBound_mono le_rfl le_rfl le_rfl (le_of_eq ?_) hres
      rw [pow_succ]; ring
  have heN : e N = a := max_eq_left hN
  simpa only [heN] using hstep N

/-- Scale exponent ratio `ρ k r = (k - r + 1) / r`. -/
private noncomputable def bdgRho (k r : ℕ) : ℝ := ((k - r + 1 : ℕ) : ℝ) / (r : ℝ)

/-- Critical lower-dimensional exponent `q r = r * (r + 1)`. -/
private noncomputable def bdgQ (r : ℕ) : ℝ := (r * (r + 1) : ℝ)

/-- Gain coefficient at step `n` and dimension `r`: `n * r * (k - r) / k^2`. -/
private noncomputable def bdgGain (k n r : ℕ) : ℝ :=
  (n : ℝ) * (r : ℝ) * ((k - r : ℕ) : ℝ) / ((k : ℝ) ^ 2)

/-- Mid-step gain coefficient during `n → n + 1`: `bdgGain k n r + (k - r) / k`. -/
private noncomputable def bdgGainMid (k n r : ℕ) : ℝ :=
  bdgGain k n r + ((k - r : ℕ) : ℝ) / (k : ℝ)

private lemma bdgRho_pos {k r : ℕ} (hr : 1 ≤ r) : 0 < bdgRho k r := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hnum_pos : (0 : ℝ) < ((k - r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  exact div_pos hnum_pos hr_pos

private lemma bdgRho_le_k {k r : ℕ} (hr : 1 ≤ r) (hrk : r < k) : bdgRho k r ≤ (k : ℝ) := by
  have hr_ge : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hnum : ((k - r + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show k - r + 1 ≤ k by omega)
  dsimp [bdgRho]
  rw [div_le_iff₀ (by linarith)]
  nlinarith

private lemma bdgRho_prod_le_four {k r : ℕ} (hr : 1 ≤ r) (hrk : r < k) :
    bdgRho k (k - r) * bdgRho k r ≤ 4 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hkr_pos : (0 : ℝ) < ((k - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : k - (k - r) + 1 = r + 1 := by omega
  dsimp [bdgRho]
  rw [hsub]
  have h1 : (((r + 1 : ℕ) : ℝ) / (r : ℝ)) ≤ 2 := by
    rw [div_le_iff₀ hr_pos]; push_cast; linarith [show (1 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr]
  have h2 : (((k - r + 1 : ℕ) : ℝ) / ((k - r : ℕ) : ℝ)) ≤ 2 := by
    rw [div_le_iff₀ hkr_pos]; push_cast
    linarith [show (1 : ℝ) ≤ ((k - r : ℕ) : ℝ) by exact_mod_cast (show 1 ≤ k - r by omega)]
  have hprod : ((r + 1 : ℕ) : ℝ) / ((k - r : ℕ) : ℝ) * (((k - r + 1 : ℕ) : ℝ) / (r : ℝ)) =
      (((r + 1 : ℕ) : ℝ) / (r : ℝ)) * (((k - r + 1 : ℕ) : ℝ) / ((k - r : ℕ) : ℝ)) := by ring
  rw [hprod]
  have h1_nn : 0 ≤ ((r + 1 : ℕ) : ℝ) / (r : ℝ) := by positivity
  have h2_nn : 0 ≤ ((k - r + 1 : ℕ) : ℝ) / ((k - r : ℕ) : ℝ) := by positivity
  nlinarith

/-- Jump 1: from `(h ^ (ρ(k - r) * ρ(r) * t), h ^ (ρ(r) * t), q(k - r))` to
`(h ^ t, h ^ (ρ(r) * t), q(k - r))`, using `k - r + 1 ≤ k` applications of `Move1(k - r)`. -/
private lemma hasBilinearBound_jump1 {k r : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r) (hrk : r < k)
    {h ν Λ t M : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hΛ : 1 ≤ Λ)
    (ht₀ : 0 ≤ t) (ht_small : (2 * (k : ℝ)) * t ≤ 1) (hM : 0 ≤ M)
    (hmove : ∀ {σ₁ σ₂ τ M' : ℝ}, h ≤ τ → τ ≤ σ₁ → σ₁ ≤ 1 → h ≤ σ₂ → σ₂ ≤ 1 →
      σ₁ ^ (k - r + 1) ≤ τ ^ (k - r) → σ₂ ^ (k - (k - r) + 1) ≤ τ ^ (k - r) → 0 ≤ M' →
      HasBilinearBound k h ν τ σ₂ (bdgQ (k - r)) M' →
      HasBilinearBound k h ν σ₁ σ₂ (bdgQ (k - r)) (Λ * M'))
    (hb : HasBilinearBound k h ν (h ^ (bdgRho k (k - r) * (bdgRho k r * t)))
      (h ^ (bdgRho k r * t)) (bdgQ (k - r)) M) :
    HasBilinearBound k h ν (h ^ t) (h ^ (bdgRho k r * t)) (bdgQ (k - r)) (Λ ^ k * M) := by
  let m : ℕ := k - r
  have hm : 1 ≤ m := by omega
  have hmk : m < k := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hsub : k - m + 1 = r + 1 := by omega
  have hprod_ge1 : 1 ≤ bdgRho k m * bdgRho k r := by
    dsimp [bdgRho]
    rw [hsub]
    have h1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) / (r : ℝ) := by
      rw [one_le_div hr_pos]; push_cast; linarith
    have h2 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (m : ℝ) := by
      rw [one_le_div hm_pos]; push_cast; linarith
    have heq : ((r + 1 : ℕ) : ℝ) / (m : ℝ) * (((m + 1 : ℕ) : ℝ) / (r : ℝ)) =
        (((r + 1 : ℕ) : ℝ) / (r : ℝ)) * (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by ring
    rw [heq]; nlinarith
  have hb_ge_a : t ≤ bdgRho k m * (bdgRho k r * t) := by
    rw [← mul_assoc]; nlinarith
  have hb_le1 : bdgRho k m * (bdgRho k r * t) ≤ 1 := by
    rw [← mul_assoc]
    have h4 : bdgRho k m * bdgRho k r ≤ 4 := bdgRho_prod_le_four hr hrk
    have h4k : (4 : ℝ) ≤ 2 * (k : ℝ) := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    nlinarith
  have hc_nn : 0 ≤ bdgRho k r * t := mul_nonneg (bdgRho_pos hr).le ht₀
  have hc_le1 : bdgRho k r * t ≤ 1 := by
    have h1 := bdgRho_le_k hr hrk
    nlinarith
  have hbc : (m : ℝ) * (bdgRho k m * (bdgRho k r * t)) ≤
      ((k - m + 1 : ℕ) : ℝ) * (bdgRho k r * t) := by
    dsimp [bdgRho]
    rw [← mul_assoc, mul_div_cancel₀ _ hm_pos.ne']
  have hN : ((m : ℝ) / ((m : ℝ) + 1)) ^ (m + 1) * (bdgRho k m * (bdgRho k r * t)) ≤ t := by
    have hbern := bernoulli_ratio_le_half hm
    have h1 : ((r + 1 : ℕ) : ℝ) / (r : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hr_pos]; push_cast
      linarith [show (1 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr]
    have halg : ((m : ℝ) / ((m : ℝ) + 1)) ^ (m + 1) * (bdgRho k m * (bdgRho k r * t)) =
        ((m : ℝ) / ((m : ℝ) + 1)) ^ m * (((r + 1 : ℕ) : ℝ) / (r : ℝ)) * t := by
      dsimp [bdgRho]
      rw [hsub, pow_succ]
      push_cast
      field_simp [hm_pos.ne', hr_pos.ne', show (m : ℝ) + 1 ≠ 0 by linarith]
      rfl
    rw [halg]
    have hprod_le1 : ((m : ℝ) / ((m : ℝ) + 1)) ^ m * (((r + 1 : ℕ) : ℝ) / (r : ℝ)) ≤ 1 := by
      have ha_nn : 0 ≤ ((m : ℝ) / ((m : ℝ) + 1)) ^ m := by positivity
      have hb_nn : 0 ≤ ((r + 1 : ℕ) : ℝ) / (r : ℝ) := by positivity
      nlinarith
    nlinarith
  have hiter := hasBilinearBound_move1_iter hm hh hh₁ hΛ
    (fun h1 h2 h3 h4 h5 h6 h7 h8 h9 ↦ hmove h1 h2 h3 h4 h5 h6 h7 h8 h9)
    ht₀ hb_ge_a hb_le1 hc_nn hc_le1 hbc hM hN hb
  refine hasBilinearBound_mono le_rfl le_rfl le_rfl ?_ hiter
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hΛ (by omega : m + 1 ≤ k)) hM

/-- Jump 2 (for `2 ≤ r < k`): from `(h ^ (ρ(r - 1) * t), h ^ t, q(r - 1))` to
`(h ^ (ρ(r) * t), h ^ t, q(r - 1))`, using `r ≤ k` applications of `Move1(r - 1)`. -/
private lemma hasBilinearBound_jump2 {k r : ℕ} (hr2 : 2 ≤ r) (hrk : r < k)
    {h ν Λ t M : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hΛ : 1 ≤ Λ)
    (ht₀ : 0 ≤ t) (ht_small : (2 * (k : ℝ)) * t ≤ 1) (hM : 0 ≤ M)
    (hmove : ∀ {σ₁ σ₂ τ M' : ℝ}, h ≤ τ → τ ≤ σ₁ → σ₁ ≤ 1 → h ≤ σ₂ → σ₂ ≤ 1 →
      σ₁ ^ (r - 1 + 1) ≤ τ ^ (r - 1) → σ₂ ^ (k - (r - 1) + 1) ≤ τ ^ (r - 1) → 0 ≤ M' →
      HasBilinearBound k h ν τ σ₂ (bdgQ (r - 1)) M' →
      HasBilinearBound k h ν σ₁ σ₂ (bdgQ (r - 1)) (Λ * M'))
    (hb : HasBilinearBound k h ν (h ^ (bdgRho k (r - 1) * t)) (h ^ t) (bdgQ (r - 1)) M) :
    HasBilinearBound k h ν (h ^ (bdgRho k r * t)) (h ^ t) (bdgQ (r - 1)) (Λ ^ k * M) := by
  let m : ℕ := r - 1
  have hm : 1 ≤ m := by omega
  have hmk : m < k := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1 : m + 1 = r := by omega
  have ha_nn : 0 ≤ bdgRho k r * t := mul_nonneg (bdgRho_pos (by omega)).le ht₀
  have hrho_le : bdgRho k r ≤ bdgRho k m := by
    dsimp [bdgRho]
    have hnum : ((k - r + 1 : ℕ) : ℝ) ≤ ((k - m + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show k - r + 1 ≤ k - m + 1 by omega)
    have hden : (m : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show m ≤ r by omega)
    calc ((k - r + 1 : ℕ) : ℝ) / (r : ℝ) ≤ ((k - m + 1 : ℕ) : ℝ) / (r : ℝ) :=
          div_le_div_of_nonneg_right hnum hr_pos.le
      _ ≤ ((k - m + 1 : ℕ) : ℝ) / (m : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hm_pos hden
  have hab : bdgRho k r * t ≤ bdgRho k m * t := mul_le_mul_of_nonneg_right hrho_le ht₀
  have hb₁ : bdgRho k m * t ≤ 1 := by
    have h1 := bdgRho_le_k hm hmk
    nlinarith
  have hc₁ : t ≤ 1 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    nlinarith
  have hbc : (m : ℝ) * (bdgRho k m * t) ≤ ((k - m + 1 : ℕ) : ℝ) * t := by
    dsimp [bdgRho]; rw [← mul_assoc, mul_div_cancel₀ _ hm_pos.ne']
  have hN : ((m : ℝ) / ((m : ℝ) + 1)) ^ (m + 1) * (bdgRho k m * t) ≤ bdgRho k r * t := by
    have hbern := bernoulli_ratio_le_half hm
    have hkr1_pos : (0 : ℝ) < ((k - r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hkr2 : k - m + 1 = (k - r + 1) + 1 := by omega
    have hrat2 : ((k - m + 1 : ℕ) : ℝ) / ((k - r + 1 : ℕ) : ℝ) ≤ 2 := by
      rw [hkr2, div_le_iff₀ hkr1_pos]; push_cast
      have h1 : (1 : ℝ) ≤ ((k - r + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ k - r + 1 by omega)
      linarith
    have halg : ((m : ℝ) / ((m : ℝ) + 1)) ^ (m + 1) * (bdgRho k m * t) =
        ((m : ℝ) / ((m : ℝ) + 1)) ^ m * (((k - m + 1 : ℕ) : ℝ) / ((k - r + 1 : ℕ) : ℝ)) *
          (bdgRho k r * t) := by
      dsimp [bdgRho]
      have hm1R : (m : ℝ) + 1 = (r : ℝ) := by exact_mod_cast hm1
      rw [pow_succ, hm1R]
      field_simp [hm_pos.ne', hr_pos.ne', hkr1_pos.ne']
    rw [halg]
    have hprod_le1 : ((m : ℝ) / ((m : ℝ) + 1)) ^ m *
        (((k - m + 1 : ℕ) : ℝ) / ((k - r + 1 : ℕ) : ℝ)) ≤ 1 := by
      have h1_nn : 0 ≤ ((m : ℝ) / ((m : ℝ) + 1)) ^ m := by positivity
      have h2_nn : 0 ≤ ((k - m + 1 : ℕ) : ℝ) / ((k - r + 1 : ℕ) : ℝ) := by positivity
      nlinarith
    nlinarith
  have hiter := hasBilinearBound_move1_iter hm hh hh₁ hΛ
    (fun h1 h2 h3 h4 h5 h6 h7 h8 h9 ↦ hmove h1 h2 h3 h4 h5 h6 h7 h8 h9)
    ha_nn hab hb₁ ht₀ hc₁ hbc hM hN hb
  refine hasBilinearBound_mono le_rfl le_rfl le_rfl ?_ hiter
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hΛ (by omega : m + 1 ≤ k)) hM

end IteratedMove

/-! ### Section 2: Exact `n`-Step Bilinear Induction -/

section NStepInduction

/-- Helper to combine two bilinear bounds sharing the same prefactor `C ≥ 0` via Hölder. -/
private lemma hasBilinearBound_holder_rpow {k : ℕ} (hk : 1 ≤ k)
    {h ν σ₁ σ₂ c₁ c₂ θ C e₁ e₂ : ℝ} (hh : 0 < h) (hC : 0 ≤ C)
    (hc₁ : 0 ≤ c₁) (hc₁p : c₁ ≤ (k * (k + 1) : ℝ))
    (hc₂ : 0 ≤ c₂) (hc₂p : c₂ ≤ (k * (k + 1) : ℝ))
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (h₁ : HasBilinearBound k h ν σ₁ σ₂ c₁ (C * h ^ e₁))
    (h₂ : HasBilinearBound k h ν σ₁ σ₂ c₂ (C * h ^ e₂)) :
    HasBilinearBound k h ν σ₁ σ₂ ((1 - θ) * c₁ + θ * c₂)
      (C * h ^ ((1 - θ) * e₁ + θ * e₂)) := by
  have hhold := hasBilinearBound_holder hk hc₁ hc₁p hc₂ hc₂p hθ₀ hθ₁
    (by positivity) (by positivity) h₁ h₂
  refine hasBilinearBound_mono le_rfl le_rfl le_rfl (le_of_eq ?_) hhold
  rw [Real.mul_rpow hC (Real.rpow_nonneg hh.le _), Real.mul_rpow hC (Real.rpow_nonneg hh.le _),
    ← Real.rpow_mul hh.le, ← Real.rpow_mul hh.le, mul_mul_mul_comm, ← Real.rpow_add hh]
  congr 1
  · rcases hC.eq_or_lt with rfl | hC_pos
    · rcases hθ₀.eq_or_lt with rfl | hθ_pos
      · simp
      · simp [Real.zero_rpow hθ_pos.ne']
    · rw [← Real.rpow_add hC_pos, sub_add_cancel, Real.rpow_one]
  · congr 1; ring

/-- **Master `n`-step bilinear induction**: for every `n : ℕ`, every `1 ≤ r < k`, and every
`t ≥ 0` with `(2k) ^ (n + 1) * t ≤ 1`, the bilinear bound at `(h ^ (ρ(r) * t), h ^ t, r(r + 1))`
gains `bdgGain k n r * t = (n * r * (k - r) / k^2) * t` in the exponent of `h ^ (-α)`. -/
private theorem hasBilinearBound_n_step {k : ℕ} (hk : 2 ≤ k)
    {h ν α A Λ : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hα : 0 ≤ α) (hA : 0 ≤ A) (hΛ : 1 ≤ Λ)
    (hdec : ∀ h' ∈ Set.Ioc (0 : ℝ) 1,
      HasSepDecoupling k 1 (k * (k + 1) : ℝ) h' (A * h' ^ (-α)))
    (hmove : ∀ (r : ℕ), 1 ≤ r → r < k →
      ∀ {σ₁ σ₂ τ M : ℝ}, h ≤ τ → τ ≤ σ₁ → σ₁ ≤ 1 → h ≤ σ₂ → σ₂ ≤ 1 →
        σ₁ ^ (r + 1) ≤ τ ^ r → σ₂ ^ (k - r + 1) ≤ τ ^ r → 0 ≤ M →
        HasBilinearBound k h ν τ σ₂ (bdgQ r) M →
        HasBilinearBound k h ν σ₁ σ₂ (bdgQ r) (Λ * M)) :
    ∀ (n : ℕ) (r : ℕ), 1 ≤ r → r < k →
      ∀ (t : ℝ), 0 ≤ t → ((2 * (k : ℝ)) ^ (n + 1)) * t ≤ 1 →
        HasBilinearBound k h ν (h ^ (bdgRho k r * t)) (h ^ t) (bdgQ r)
          (Λ ^ (k * k * n) * A * h ^ (-α * (1 - bdgGain k n r * t))) := by
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have h2k_ge1 : (1 : ℝ) ≤ 2 * (k : ℝ) := by linarith
  let p : ℝ := (k * (k + 1) : ℝ)
  intro n
  induction n with
  | zero =>
    intro r hr hrk t _ _
    have hq0 : 0 ≤ bdgQ r := by dsimp [bdgQ]; positivity
    have hqp : bdgQ r ≤ p := by
      have hrkR : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk.le
      dsimp [bdgQ, p]; nlinarith
    have hbase := hasBilinearBound_of_decoupling hk1 (ν := ν)
      (σ₁ := h ^ (bdgRho k r * t)) (σ₂ := h ^ t) (by positivity) hq0 hqp (hdec h ⟨hh, hh₁⟩)
    refine hasBilinearBound_mono le_rfl le_rfl le_rfl (le_of_eq ?_) hbase
    simp [bdgGain]
  | succ n ih =>
    -- Inner induction on `r` (`1 ≤ r < k`) proving the mid-step gain `bdgGainMid k n r`.
    have hmid : ∀ (r : ℕ), 1 ≤ r → r < k →
        ∀ (t : ℝ), 0 ≤ t → ((2 * (k : ℝ)) ^ (n + 2)) * t ≤ 1 →
          HasBilinearBound k h ν (h ^ (bdgRho k r * t)) (h ^ t) (bdgQ r)
            (Λ ^ (k * k * n + k * r) * A * h ^ (-α * (1 - bdgGainMid k n r * t))) := by
      intro r
      induction r with
      | zero => intro hr; omega
      | succ r' ihr =>
        intro _ hrk t ht₀ ht_bd
        have h2kt : (2 * (k : ℝ)) * t ≤ 1 := by
          have hpow : (2 * (k : ℝ)) ^ 1 ≤ (2 * (k : ℝ)) ^ (n + 2) :=
            pow_le_pow_right₀ h2k_ge1 (by omega)
          rw [pow_one] at hpow
          nlinarith
        -- Apply outer IH at `(k - (r' + 1), t' = ρ(r' + 1) * t)` and Jump 1, then symm.
        let r : ℕ := r' + 1
        have hr1 : 1 ≤ r := Nat.succ_pos r'
        have ht'_nn : 0 ≤ bdgRho k r * t := mul_nonneg (bdgRho_pos hr1).le ht₀
        have ht'_bd : ((2 * (k : ℝ)) ^ (n + 1)) * (bdgRho k r * t) ≤ 1 := by
          have hrho := bdgRho_le_k hr1 hrk
          have h1 : bdgRho k r * t ≤ (2 * (k : ℝ)) * t := by nlinarith
          calc ((2 * (k : ℝ)) ^ (n + 1)) * (bdgRho k r * t)
              ≤ ((2 * (k : ℝ)) ^ (n + 1)) * ((2 * (k : ℝ)) * t) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = ((2 * (k : ℝ)) ^ (n + 2)) * t := by rw [pow_succ]; ring
            _ ≤ 1 := ht_bd
        have hIH2 := ih (k - r) (by omega) (by omega) (bdgRho k r * t) ht'_nn ht'_bd
        have hJ1 := hasBilinearBound_jump1 hk hr1 hrk hh hh₁ hΛ ht₀ h2kt (by positivity)
          (fun h1 h2 h3 h4 h5 h6 h7 h8 h9 ↦ hmove (k - r) (by omega) (by omega)
            h1 h2 h3 h4 h5 h6 h7 h8 h9) hIH2
        have hTerm2 : HasBilinearBound k h ν (h ^ (bdgRho k r * t)) (h ^ t) (p - bdgQ (k - r))
            (Λ ^ (k * k * n + k * r) * A *
              h ^ (-α * (1 - bdgGain k n (k - r) * bdgRho k r * t))) := by
          have hsym := hasBilinearBound_symm hJ1
          refine hasBilinearBound_mono le_rfl le_rfl le_rfl ?_ hsym
          rw [← mul_assoc, ← mul_assoc, ← pow_add, mul_assoc (bdgGain k n (k - r))]
          have hexp_le : k + k * k * n ≤ k * k * n + k * r := by
            have : k ≤ k * r := Nat.le_mul_of_pos_right k hr1
            omega
          have hΛ_le : Λ ^ (k + k * k * n) ≤ Λ ^ (k * k * n + k * r) :=
            pow_le_pow_right₀ hΛ hexp_le
          gcongr
        have hc₂_le : p - bdgQ (k - r) ≤ p := by
          have : 0 ≤ bdgQ (k - r) := by dsimp [bdgQ]; positivity
          linarith
        have hc₂_nn : 0 ≤ p - bdgQ (k - r) := by
          have : ((k - r : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k r
          dsimp [bdgQ, p]; nlinarith
        -- Case split `r' = 0` (`r = 1`) vs `r' ≥ 1` (`r ≥ 2`).
        cases r' with
        | zero =>
          -- `r = 1`: combine `c₁ = 0` with `c₂ = p - q(k - 1)` using `θ = 1 / k`.
          have ht_le1 : t ≤ 1 := by nlinarith
          have hht_ge : h ≤ h ^ t := by
            calc h = h ^ (1 : ℝ) := (Real.rpow_one h).symm
              _ ≤ h ^ t := Real.rpow_le_rpow_of_exponent_ge hh hh₁ ht_le1
          have h0 := hasBilinearBound_zero_of_le hk1 (ν := ν) (σ₁ := h ^ (bdgRho k 1 * t))
            hh hht_ge hdec
          have hTerm1 : HasBilinearBound k h ν (h ^ (bdgRho k 1 * t)) (h ^ t) 0
              (Λ ^ (k * k * n + k * 1) * A * h ^ (-α * (1 - t))) := by
            refine hasBilinearBound_mono le_rfl le_rfl le_rfl ?_ h0
            have hpow_eq : ((h ^ t) / h) ^ α = h ^ (-α * (1 - t)) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg_one h, ← Real.rpow_add hh,
                ← Real.rpow_mul hh.le]
              congr 1; ring
            rw [hpow_eq]
            have hΛ1 : 1 ≤ Λ ^ (k * k * n + k * 1) := one_le_pow₀ hΛ
            have h1 : A ≤ Λ ^ (k * k * n + k * 1) * A := le_mul_of_one_le_left hA hΛ1
            exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hh.le _)
          have hθ₀ : 0 ≤ 1 / (k : ℝ) := by positivity
          have hθ₁ : 1 / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (by exact_mod_cast hk1)
          have hcomb := hasBilinearBound_holder_rpow hk1 hh (by positivity) le_rfl
            (by positivity) hc₂_nn hc₂_le hθ₀ hθ₁ hTerm1 hTerm2
          have hc_eq : (1 - 1 / (k : ℝ)) * 0 + 1 / (k : ℝ) * (p - bdgQ (k - 1)) = bdgQ 1 := by
            have hksub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
            dsimp [p, bdgQ]; rw [hksub]; field_simp [hk_pos.ne']; ring
          have he_eq : (1 - 1 / (k : ℝ)) * (-α * (1 - t)) +
              1 / (k : ℝ) * (-α * (1 - bdgGain k n (k - 1) * bdgRho k 1 * t)) =
              -α * (1 - bdgGainMid k n 1 * t) := by
            have hksub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
            have hksub2 : k - (k - 1) = 1 := by omega
            have hksub3 : k - 1 + 1 = k := by omega
            dsimp [bdgGainMid, bdgGain, bdgRho]
            rw [hksub2, hksub3, hksub]
            push_cast
            field_simp [hk_pos.ne']
            ring
          rwa [hc_eq, he_eq] at hcomb
        | succ r'' =>
          -- `r = r'' + 2 ≥ 2`: combine `ihr` + Jump 2 (`c₁ = q(r - 1)`) with `hTerm2`.
          have hr2 : 2 ≤ r := by omega
          have hrm1_eq : r - 1 = r'' + 1 := by omega
          have hIH1 := ihr (Nat.succ_pos r'') (by omega) t ht₀ ht_bd
          rw [← hrm1_eq] at hIH1
          have hJ2 := hasBilinearBound_jump2 hr2 hrk hh hh₁ hΛ ht₀ h2kt (by positivity)
            (fun h1 h2 h3 h4 h5 h6 h7 h8 h9 ↦ hmove (r - 1) (by omega) (by omega)
              h1 h2 h3 h4 h5 h6 h7 h8 h9) hIH1
          have hTerm1 : HasBilinearBound k h ν (h ^ (bdgRho k r * t)) (h ^ t) (bdgQ (r - 1))
              (Λ ^ (k * k * n + k * r) * A *
                h ^ (-α * (1 - bdgGainMid k n (r - 1) * t))) := by
            refine hasBilinearBound_mono le_rfl le_rfl le_rfl ?_ hJ2
            rw [← mul_assoc, ← mul_assoc, ← pow_add]
            have hexp_eq : k + (k * k * n + k * (r - 1)) = k * k * n + k * r := by
              have h1 : k * r = k * (r - 1) + k := by
                dsimp only [r]; rw [Nat.add_sub_cancel, Nat.mul_add, mul_one]
              omega
            rw [hexp_eq]
          have hc₁_nn : 0 ≤ bdgQ (r - 1) := by dsimp [bdgQ]; positivity
          have hc₁_le : bdgQ (r - 1) ≤ p := by
            have : ((r - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show r - 1 ≤ k by omega)
            dsimp [bdgQ, p]; nlinarith
          let denom : ℝ := ((k - r + 1 : ℕ) : ℝ)
          have hden_pos : 0 < denom := Nat.cast_pos.mpr (by omega)
          have hθ₀ : 0 ≤ 1 / denom := by positivity
          have hθ₁ : 1 / denom ≤ 1 :=
            (div_le_one hden_pos).mpr (by
              dsimp only [denom]; exact_mod_cast (show 1 ≤ k - r + 1 by omega))
          have hcomb := hasBilinearBound_holder_rpow hk1 hh (by positivity) hc₁_nn hc₁_le
            hc₂_nn hc₂_le hθ₀ hθ₁ hTerm1 hTerm2
          have hkr_cast : ((k - r : ℕ) : ℝ) = (k : ℝ) - (r : ℝ) := Nat.cast_sub hrk.le
          have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1, Nat.cast_one]
          have hden_eq : denom = (k : ℝ) - (r : ℝ) + 1 := by
            dsimp [denom]; push_cast [hkr_cast]; ring
          have hc_eq : (1 - 1 / denom) * bdgQ (r - 1) + 1 / denom * (p - bdgQ (k - r)) =
              bdgQ r := by
            dsimp [p, bdgQ]
            rw [hden_eq, hr1_cast, hkr_cast]
            have hden_ne : (k : ℝ) - (r : ℝ) + 1 ≠ 0 := by linarith [hden_eq]
            field_simp [hden_ne]
            ring
          have he_eq : (1 - 1 / denom) * (-α * (1 - bdgGainMid k n (r - 1) * t)) +
              1 / denom * (-α * (1 - bdgGain k n (k - r) * bdgRho k r * t)) =
              -α * (1 - bdgGainMid k n r * t) := by
            have hsub1 : k - (r - 1) = k - r + 1 := by omega
            have hsub2 : k - (k - r) = r := by omega
            have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
            dsimp [bdgGainMid, bdgGain, bdgRho]
            rw [hsub1, hsub2, hden_eq, hr1_cast]
            have hden_ne : (k : ℝ) - (r : ℝ) + 1 ≠ 0 := by linarith [hden_eq]
            have hkr1_cast : ((k - r + 1 : ℕ) : ℝ) = (k : ℝ) - (r : ℝ) + 1 := by
              push_cast [hkr_cast]; ring
            rw [hkr1_cast, hkr_cast]
            field_simp [hden_ne, hk_pos.ne', hr_pos.ne']
            ring
          rwa [hc_eq, he_eq] at hcomb
    -- Downgrade `bdgGainMid k n r` to `bdgGain k (n + 1) r` and `k*k*n + k*r` to `k*k*(n + 1)`.
    intro r hr hrk t ht₀ ht_bd
    have hm := hmid r hr hrk t ht₀ ht_bd
    refine hasBilinearBound_mono le_rfl le_rfl le_rfl ?_ hm
    have hΛ_le : Λ ^ (k * k * n + k * r) ≤ Λ ^ (k * k * (n + 1)) := by
      refine pow_le_pow_right₀ hΛ ?_
      have hkr : k * r ≤ k * k := Nat.mul_le_mul_left k hrk.le
      nlinarith
    have hgain_le : bdgGain k (n + 1) r ≤ bdgGainMid k n r := by
      have hkr_cast : ((k - r : ℕ) : ℝ) = (k : ℝ) - (r : ℝ) := Nat.cast_sub hrk.le
      have hdiff : bdgGainMid k n r - bdgGain k (n + 1) r =
          ((k : ℝ) - (r : ℝ)) ^ 2 / (k : ℝ) ^ 2 := by
        dsimp [bdgGainMid, bdgGain]
        rw [hkr_cast]
        push_cast
        field_simp [hk_pos.ne']
        ring
      have hnn : 0 ≤ ((k : ℝ) - (r : ℝ)) ^ 2 / (k : ℝ) ^ 2 := by positivity
      linarith
    have hexp_le : -α * (1 - bdgGain k (n + 1) r * t) ≤ -α * (1 - bdgGainMid k n r * t) := by
      have h1 : bdgGain k (n + 1) r * t ≤ bdgGainMid k n r * t :=
        mul_le_mul_of_nonneg_right hgain_le ht₀
      nlinarith
    have hh_le : h ^ (-α * (1 - bdgGainMid k n r * t)) ≤
        h ^ (-α * (1 - bdgGain k (n + 1) r * t)) :=
      Real.rpow_le_rpow_of_exponent_ge hh hh₁ hexp_le
    gcongr

end NStepInduction

/-! ### Section 3: Broad–Narrow Inequality and Infimum Contradiction (`α₀ = 0`) -/

section BroadNarrow

/-- Monotonicity of `ℓ^p` vs `ℓ^2` for finite sums in `ℝ≥0∞` when `2 ≤ p`. -/
private lemma sum_rpow_le_sum_sq {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞)
    {p : ℝ} (hp : 2 ≤ p) :
    (∑ i ∈ s, a i ^ p) ^ (1 / p) ≤ (∑ i ∈ s, a i ^ 2) ^ (1 / 2 : ℝ) := by
  have hp_pos : 0 < p := by linarith
  set S : ℝ≥0∞ := (∑ i ∈ s, a i ^ 2) ^ (1 / 2 : ℝ)
  have hai_le : ∀ i ∈ s, a i ≤ S := fun i hi ↦ by
    have h1 : a i ^ 2 ≤ ∑ j ∈ s, a j ^ 2 :=
      Finset.single_le_sum (f := fun j ↦ a j ^ 2) (fun _ _ ↦ bot_le) hi
    have h2 := ENNReal.rpow_le_rpow h1 (by positivity : (0 : ℝ) ≤ 1 / 2)
    rw [← ENNReal.rpow_natCast (a i) 2, ← ENNReal.rpow_mul,
      show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at h2
    exact h2
  have hsum : ∑ i ∈ s, a i ^ p ≤ S ^ p := by
    have hterm : ∀ i ∈ s, a i ^ p ≤ S ^ (p - 2) * a i ^ 2 := fun i hi ↦ by
      have hp_split : a i ^ p = a i ^ (p - 2) * a i ^ 2 := by
        rw [← ENNReal.rpow_natCast (a i) 2, ← ENNReal.rpow_add_of_nonneg _ _ (by linarith)
          (by norm_num)]
        congr 1; norm_num
      rw [hp_split]
      exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow (hai_le i hi) (by linarith)) bot_le
    calc ∑ i ∈ s, a i ^ p ≤ ∑ i ∈ s, S ^ (p - 2) * a i ^ 2 := Finset.sum_le_sum hterm
      _ = S ^ (p - 2) * ∑ i ∈ s, a i ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = S ^ (p - 2) * S ^ 2 := by
          congr 1; dsimp [S]
          rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul,
            show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one]
      _ = S ^ p := by
          rw [← ENNReal.rpow_natCast S 2, ← ENNReal.rpow_add_of_nonneg _ _ (by linarith)
            (by norm_num)]
          congr 1; norm_num
  have hrp := ENNReal.rpow_le_rpow hsum (by positivity : (0 : ℝ) ≤ 1 / p)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one] at hrp

/-- Pointwise broad–narrow inequality on `K ≥ 1` terms:
`‖∑ m, a m‖ₑ ≤ 3 * sup_m ‖a m‖ₑ + K * sup_{|m₁ - m₂| ≥ 2} (‖a m₁‖ₑ * ‖a m₂‖ₑ)^{1/2}`. -/
private lemma enorm_sum_broad_narrow {K : ℕ} (hK : 1 ≤ K) (a : Fin K → ℂ) :
    let sepPairs : Finset (Fin K × Fin K) :=
      Finset.univ.filter (fun p ↦ p.1.1 + 2 ≤ p.2.1 ∨ p.2.1 + 2 ≤ p.1.1)
    ‖∑ m : Fin K, a m‖ₑ ≤
      3 * Finset.univ.sup (fun m : Fin K ↦ ‖a m‖ₑ) +
        (K : ℝ≥0∞) * sepPairs.sup (fun p ↦ (‖a p.1‖ₑ * ‖a p.2‖ₑ) ^ (1 / 2 : ℝ)) := by
  intro sepPairs
  have hne : (Finset.univ : Finset (Fin K)).Nonempty :=
    ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  obtain ⟨m₀, _, hm₀_max⟩ := Finset.exists_max_image Finset.univ (fun m : Fin K ↦ ‖a m‖ₑ) hne
  let near : Finset (Fin K) :=
    Finset.univ.filter (fun m ↦ ¬ (m.1 + 2 ≤ m₀.1 ∨ m₀.1 + 2 ≤ m.1))
  let far : Finset (Fin K) :=
    Finset.univ.filter (fun m ↦ m.1 + 2 ≤ m₀.1 ∨ m₀.1 + 2 ≤ m.1)
  have hnear_card : near.card ≤ 3 := by
    let f : Fin K → Fin 3 := fun m ↦
      if h : m.1 + 1 - m₀.1 < 3 then ⟨m.1 + 1 - m₀.1, h⟩ else ⟨0, by omega⟩
    have hinj : Set.InjOn f near := by
      intro m₁ hm₁ m₂ hm₂ hEq
      have h1 : ¬ (m₁.1 + 2 ≤ m₀.1 ∨ m₀.1 + 2 ≤ m₁.1) := (Finset.mem_filter.mp hm₁).2
      have h2 : ¬ (m₂.1 + 2 ≤ m₀.1 ∨ m₀.1 + 2 ≤ m₂.1) := (Finset.mem_filter.mp hm₂).2
      have hlt₁ : m₁.1 + 1 - m₀.1 < 3 := by omega
      have hlt₂ : m₂.1 + 1 - m₀.1 < 3 := by omega
      have hval := congrArg Fin.val hEq
      simp [f, hlt₁, hlt₂] at hval
      exact Fin.ext (by omega)
    have hcard := Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) hinj
    simpa only [Finset.card_univ, Fintype.card_fin] using hcard
  have hnear_sum : ∑ m ∈ near, ‖a m‖ₑ ≤ 3 * Finset.univ.sup (fun m : Fin K ↦ ‖a m‖ₑ) := by
    calc ∑ m ∈ near, ‖a m‖ₑ
        ≤ ∑ _m ∈ near, Finset.univ.sup (fun m : Fin K ↦ ‖a m‖ₑ) :=
          Finset.sum_le_sum fun m _ ↦
            Finset.le_sup (f := fun m : Fin K ↦ ‖a m‖ₑ) (Finset.mem_univ m)
      _ = (near.card : ℝ≥0∞) * Finset.univ.sup (fun m : Fin K ↦ ‖a m‖ₑ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * Finset.univ.sup (fun m : Fin K ↦ ‖a m‖ₑ) := by
          gcongr; exact_mod_cast hnear_card
  have hfar_sum : ∑ m ∈ far, ‖a m‖ₑ ≤
      (K : ℝ≥0∞) * sepPairs.sup (fun p ↦ (‖a p.1‖ₑ * ‖a p.2‖ₑ) ^ (1 / 2 : ℝ)) := by
    have hterm : ∀ m ∈ far, ‖a m‖ₑ ≤
        sepPairs.sup (fun p ↦ (‖a p.1‖ₑ * ‖a p.2‖ₑ) ^ (1 / 2 : ℝ)) := fun m hm ↦ by
      have hsep : m.1 + 2 ≤ m₀.1 ∨ m₀.1 + 2 ≤ m.1 := (Finset.mem_filter.mp hm).2
      have hmem : (m, m₀) ∈ sepPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsep⟩
      have hle_m₀ : ‖a m‖ₑ ≤ ‖a m₀‖ₑ := hm₀_max m (Finset.mem_univ m)
      have hsq : ‖a m‖ₑ = (‖a m‖ₑ * ‖a m‖ₑ) ^ (1 / 2 : ℝ) := by
        rw [← sq, ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul,
          show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
      calc ‖a m‖ₑ = (‖a m‖ₑ * ‖a m‖ₑ) ^ (1 / 2 : ℝ) := hsq
        _ ≤ (‖a m‖ₑ * ‖a m₀‖ₑ) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left hle_m₀ bot_le) (by positivity)
        _ ≤ sepPairs.sup (fun p ↦ (‖a p.1‖ₑ * ‖a p.2‖ₑ) ^ (1 / 2 : ℝ)) :=
            Finset.le_sup (f := fun p : Fin K × Fin K ↦ (‖a p.1‖ₑ * ‖a p.2‖ₑ) ^ (1 / 2 : ℝ)) hmem
    have hfar_card : far.card ≤ K := by
      calc far.card ≤ (Finset.univ : Finset (Fin K)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = K := by rw [Finset.card_univ, Fintype.card_fin]
    calc ∑ m ∈ far, ‖a m‖ₑ
        ≤ ∑ _m ∈ far, sepPairs.sup (fun p ↦ (‖a p.1‖ₑ * ‖a p.2‖ₑ) ^ (1 / 2 : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (far.card : ℝ≥0∞) * sepPairs.sup (fun p ↦ (‖a p.1‖ₑ * ‖a p.2‖ₑ) ^ (1 / 2 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K : ℝ≥0∞) * sepPairs.sup (fun p ↦ (‖a p.1‖ₑ * ‖a p.2‖ₑ) ^ (1 / 2 : ℝ)) := by
          gcongr
  have hsplit : ∑ m : Fin K, ‖a m‖ₑ = ∑ m ∈ far, ‖a m‖ₑ + ∑ m ∈ near, ‖a m‖ₑ :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun m : Fin K ↦ m.1 + 2 ≤ m₀.1 ∨ m₀.1 + 2 ≤ m.1) (fun m ↦ ‖a m‖ₑ)).symm
  calc ‖∑ m : Fin K, a m‖ₑ ≤ ∑ m : Fin K, ‖a m‖ₑ := eNorm_sum_le Finset.univ a
    _ = ∑ m ∈ near, ‖a m‖ₑ + ∑ m ∈ far, ‖a m‖ₑ := by rw [hsplit, add_comm]
    _ ≤ 3 * Finset.univ.sup (fun m : Fin K ↦ ‖a m‖ₑ) +
          (K : ℝ≥0∞) * sepPairs.sup (fun p ↦ (‖a p.1‖ₑ * ‖a p.2‖ₑ) ^ (1 / 2 : ℝ)) :=
        add_le_add hnear_sum hfar_sum

private lemma measurable_finset_sup_ennreal {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x ↦ s.sup (fun i ↦ f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [measurable_const]
  | insert a s _ ih =>
    have hfa : Measurable (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Measurable (fun x ↦ s.sup (fun i ↦ f i x)) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sup_insert] using hfa.max hfs

private lemma broad_narrow_narrow_term {k K M : ℕ} (hk : 2 ≤ k) (hK1 : 1 ≤ K)
    {h α' B : ℝ} (hh_pos : 0 < h) (hbig : h < (K : ℝ)⁻¹) (hB_pos : 0 < B)
    (hK_narrow : 3 * (K : ℝ) ^ (-α') ≤ 1 / 2)
    (hIH : HasSepDecoupling k 1 (k * (k + 1) : ℝ) ((K : ℝ) * h) (B * ((K : ℝ) * h) ^ (-α')))
    (t_c : Fin M → ℝ) (f : Fin M → 𝓢(EuclideanSpace ℝ (Fin k), ℂ))
    (hsep_c : ∀ i j, i ≠ j → h ≤ |t_c i - t_c j|)
    (hsupp_c : ∀ i, tsupport (𝓕 (f i : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆
      momentFrenetBall k 1 h (t_c i))
    (bin : Fin M → Fin K)
    (ht_in_bin : ∀ (m : Fin K) (i : Fin M), bin i = m →
      t_c i ∈ Set.Icc ((m.1 : ℝ) * (K : ℝ)⁻¹) (((m.1 : ℝ) + 1) * (K : ℝ)⁻¹)) :
    let p : ℝ := (k * (k + 1) : ℝ)
    let B_bin : Fin K → Finset (Fin M) := fun m ↦ Finset.univ.filter (fun i ↦ bin i = m)
    let F : Fin K → 𝓢(EuclideanSpace ℝ (Fin k), ℂ) := fun m ↦ ∑ i ∈ B_bin m, f i
    let u_nar : EuclideanSpace ℝ (Fin k) → ℝ≥0∞ :=
      fun x ↦ 3 * Finset.univ.sup (fun m : Fin K ↦ ‖F m x‖ₑ)
    (∫⁻ x, u_nar x ^ p) ^ (1 / p) ≤
      ENNReal.ofReal ((1 / 2) * B * h ^ (-α')) *
        (∑ i : Fin M, eLpNorm (f i) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ) := by
  intro p B_bin F u_nar
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hp_ge2 : (2 : ℝ) ≤ p := by
    have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp only [p]; nlinarith
  have hp_pos : 0 < p := by linarith
  have hnar_pt : ∀ x, u_nar x ^ p ≤ (3 : ℝ≥0∞) ^ p * ∑ m : Fin K, ‖F m x‖ₑ ^ p := fun x ↦ by
    dsimp only [u_nar]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
    refine mul_le_mul_of_nonneg_left ?_ bot_le
    have hneK : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK1⟩, Finset.mem_univ _⟩
    obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ (fun m ↦ ‖F m x‖ₑ) hneK
    have hsup_le : Finset.univ.sup (fun m : Fin K ↦ ‖F m x‖ₑ) ≤ ‖F m x‖ₑ :=
      Finset.sup_le fun m' _ ↦ hm m' (Finset.mem_univ m')
    exact (ENNReal.rpow_le_rpow hsup_le hp_pos.le).trans
      (Finset.single_le_sum (f := fun m : Fin K ↦ ‖F m x‖ₑ ^ p)
        (fun _ _ ↦ bot_le) (Finset.mem_univ m))
  have hint : ∫⁻ x, u_nar x ^ p ≤
      (3 : ℝ≥0∞) ^ p * ∑ m : Fin K, eLpNorm (F m) (ENNReal.ofReal p) volume ^ p := by
    calc ∫⁻ x, u_nar x ^ p
        ≤ ∫⁻ x, (3 : ℝ≥0∞) ^ p * ∑ m : Fin K, ‖F m x‖ₑ ^ p := lintegral_mono hnar_pt
      _ = (3 : ℝ≥0∞) ^ p * ∑ m : Fin K, ∫⁻ x, ‖F m x‖ₑ ^ p := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp_pos.le (by norm_num))]
          congr 1
          exact lintegral_finsetSum' Finset.univ fun m _ ↦
            (F m).continuous.eNorm.aemeasurable.pow_const p
      _ = (3 : ℝ≥0∞) ^ p * ∑ m : Fin K, eLpNorm (F m) (ENNReal.ofReal p) volume ^ p := by
          congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
            ENNReal.ofReal_ne_top (F m).continuous.aestronglyMeasurable,
            ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
  have hnar_1 : (∫⁻ x, u_nar x ^ p) ^ (1 / p) ≤
      3 * (∑ m : Fin K, eLpNorm (F m) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ) := by
    have h1 := ENNReal.rpow_le_rpow hint (by positivity : (0 : ℝ) ≤ 1 / p)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (sum_rpow_le_sum_sq Finset.univ (fun m ↦ eLpNorm (F m) (ENNReal.ofReal p) volume)
        hp_ge2) bot_le)
  have hbin_dec : ∀ m : Fin K, eLpNorm (F m) (ENNReal.ofReal p) volume ^ 2 ≤
      ENNReal.ofReal (B * ((K : ℝ) * h) ^ (-α')) ^ 2 *
        ∑ i ∈ B_bin m, eLpNorm (f i) (ENNReal.ofReal p) volume ^ 2 := fun m ↦ by
    let eB := (B_bin m).equivFin
    let tm : Fin (B_bin m).card → ℝ := fun idx ↦ t_c (eB.symm idx).1
    let fm : Fin (B_bin m).card → 𝓢(EuclideanSpace ℝ (Fin k), ℂ) :=
      fun idx ↦ f (eB.symm idx).1
    have hdiv_eq : h / (K : ℝ)⁻¹ = (K : ℝ) * h := by rw [div_inv_eq_mul, mul_comm]
    have hIH' : HasSepDecoupling k 1 p (h / (K : ℝ)⁻¹) (B * ((K : ℝ) * h) ^ (-α')) := by
      rwa [hdiv_eq]
    have hres := hasSepDecoupling_subinterval_rescale hp_pos hh_pos hbig.le hIH'
      (a := (m.1 : ℝ) * (K : ℝ)⁻¹) (b := ((m.1 : ℝ) + 1) * (K : ℝ)⁻¹)
      (by ring_nf; rfl)
      (fun idx ↦ ht_in_bin m _ (Finset.mem_filter.mp (eB.symm idx).2).2)
      (fun i₁ i₂ hne ↦ hsep_c _ _ fun hEq ↦ hne (eB.symm.injective (Subtype.ext hEq)))
      (fun idx ↦ hsupp_c _)
    have hsum_fm : ∑ idx : Fin (B_bin m).card, fm idx = F m :=
      (Fintype.sum_equiv eB.symm _ (fun x : B_bin m ↦ f x.1) (fun _ ↦ rfl)).trans
        (Finset.sum_coe_sort (B_bin m) f)
    have hsum_nm : ∑ idx : Fin (B_bin m).card,
        eLpNorm (fm idx) (ENNReal.ofReal p) volume ^ 2 =
        ∑ i ∈ B_bin m, eLpNorm (f i) (ENNReal.ofReal p) volume ^ 2 :=
      (Fintype.sum_equiv eB.symm _
        (fun x : B_bin m ↦ eLpNorm (f x.1) (ENNReal.ofReal p) volume ^ 2)
        (fun _ ↦ rfl)).trans
        (Finset.sum_coe_sort (B_bin m)
          (fun i ↦ eLpNorm (f i) (ENNReal.ofReal p) volume ^ 2))
    rw [← coe_finset_sum_schwartz, hsum_fm, hsum_nm] at hres
    have hsq := pow_le_pow_left' hres 2
    rw [mul_pow, ← ENNReal.rpow_natCast ((∑ i ∈ B_bin m, _) ^ (1 / 2 : ℝ)) 2,
      ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one] at hsq
    exact hsq
  have hsum_bins : ∑ m : Fin K, eLpNorm (F m) (ENNReal.ofReal p) volume ^ 2 ≤
      ENNReal.ofReal (B * ((K : ℝ) * h) ^ (-α')) ^ 2 *
        ∑ i : Fin M, eLpNorm (f i) (ENNReal.ofReal p) volume ^ 2 := by
    calc ∑ m : Fin K, eLpNorm (F m) (ENNReal.ofReal p) volume ^ 2
        ≤ ∑ m : Fin K, ENNReal.ofReal (B * ((K : ℝ) * h) ^ (-α')) ^ 2 *
            ∑ i ∈ B_bin m, eLpNorm (f i) (ENNReal.ofReal p) volume ^ 2 :=
          Finset.sum_le_sum fun m _ ↦ hbin_dec m
      _ = ENNReal.ofReal (B * ((K : ℝ) * h) ^ (-α')) ^ 2 *
            ∑ m : Fin K, ∑ i ∈ B_bin m, eLpNorm (f i) (ENNReal.ofReal p) volume ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ = ENNReal.ofReal (B * ((K : ℝ) * h) ^ (-α')) ^ 2 *
            ∑ i : Fin M, eLpNorm (f i) (ENNReal.ofReal p) volume ^ 2 := by
          congr 1
          exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  refine hnar_1.trans ?_
  have hrp := ENNReal.rpow_le_rpow hsum_bins (by positivity : (0 : ℝ) ≤ 1 / 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_natCast (ENNReal.ofReal _) 2, ← ENNReal.rpow_mul,
    show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at hrp
  refine (mul_le_mul_of_nonneg_left hrp bot_le).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ bot_le
  rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.mul_rpow hK_pos.le hh_pos.le]
  have hrearr : 3 * (B * ((K : ℝ) ^ (-α') * h ^ (-α'))) =
      (3 * (K : ℝ) ^ (-α')) * (B * h ^ (-α')) := by ring
  rw [hrearr]
  have h1 := mul_le_mul_of_nonneg_right hK_narrow
    (mul_nonneg hB_pos.le (Real.rpow_nonneg hh_pos.le (-α')))
  linarith

private lemma broad_narrow_broad_term {k K M : ℕ} (hk : 2 ≤ k) (hK1 : 1 ≤ K)
    {h α' B C_br0 : ℝ} (hh_pos : 0 < h)
    (hB_broad : (K : ℝ) ^ 2 * C_br0 ≤ (1 / 2) * B)
    (hbilin : HasBilinearBound k h (K : ℝ)⁻¹ 1 1 ((k * (k + 1) : ℝ) / 2) (C_br0 * h ^ (-α')))
    (t_c : Fin M → ℝ) (f : Fin M → 𝓢(EuclideanSpace ℝ (Fin k), ℂ))
    (hsep_c : ∀ i j, i ≠ j → h ≤ |t_c i - t_c j|)
    (hsupp_c : ∀ i, tsupport (𝓕 (f i : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆
      momentFrenetBall k 1 h (t_c i))
    (bin : Fin M → Fin K)
    (ht_in_bin : ∀ (m : Fin K) (i : Fin M), bin i = m →
      t_c i ∈ Set.Icc ((m.1 : ℝ) * (K : ℝ)⁻¹) (((m.1 : ℝ) + 1) * (K : ℝ)⁻¹)) :
    let p : ℝ := (k * (k + 1) : ℝ)
    let B_bin : Fin K → Finset (Fin M) := fun m ↦ Finset.univ.filter (fun i ↦ bin i = m)
    let F : Fin K → 𝓢(EuclideanSpace ℝ (Fin k), ℂ) := fun m ↦ ∑ i ∈ B_bin m, f i
    let sepPairs : Finset (Fin K × Fin K) :=
      Finset.univ.filter (fun q ↦ q.1.1 + 2 ≤ q.2.1 ∨ q.2.1 + 2 ≤ q.1.1)
    let u_br : EuclideanSpace ℝ (Fin k) → ℝ≥0∞ :=
      fun x ↦ (K : ℝ≥0∞) * sepPairs.sup (fun q ↦ (‖F q.1 x‖ₑ * ‖F q.2 x‖ₑ) ^ (1 / 2 : ℝ))
    (∫⁻ x, u_br x ^ p) ^ (1 / p) ≤
      ENNReal.ofReal ((1 / 2) * B * h ^ (-α')) *
        (∑ i : Fin M, eLpNorm (f i) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ) := by
  intro p B_bin F sepPairs u_br
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  have hν_pos : 0 < (K : ℝ)⁻¹ := inv_pos.mpr hK_pos
  have hν_le1 : (K : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK_ge1
  have hp_ge2 : (2 : ℝ) ≤ p := by
    have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp only [p]; nlinarith
  have hp_pos : 0 < p := by linarith
  set S_tot : ℝ≥0∞ :=
    (∑ i : Fin M, eLpNorm (f i) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ)
  have hbr_pt : ∀ x, u_br x ^ p ≤
      (K : ℝ≥0∞) ^ p * ∑ q ∈ sepPairs, ‖F q.1 x‖ₑ ^ (p / 2) * ‖F q.2 x‖ₑ ^ (p / 2) := fun x ↦ by
    dsimp only [u_br]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
    refine mul_le_mul_of_nonneg_left ?_ bot_le
    by_cases hneP : sepPairs.Nonempty
    · obtain ⟨q₀, hq₀, hmax⟩ := Finset.exists_max_image sepPairs
        (fun q ↦ (‖F q.1 x‖ₑ * ‖F q.2 x‖ₑ) ^ (1 / 2 : ℝ)) hneP
      have hsup_le : sepPairs.sup (fun q ↦ (‖F q.1 x‖ₑ * ‖F q.2 x‖ₑ) ^ (1 / 2 : ℝ)) ≤
          (‖F q₀.1 x‖ₑ * ‖F q₀.2 x‖ₑ) ^ (1 / 2 : ℝ) :=
        Finset.sup_le fun q hq ↦ hmax q hq
      have hrp := ENNReal.rpow_le_rpow hsup_le hp_pos.le
      rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * p = p / 2 by ring,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)] at hrp
      exact hrp.trans (Finset.single_le_sum
        (f := fun q : Fin K × Fin K ↦ ‖F q.1 x‖ₑ ^ (p / 2) * ‖F q.2 x‖ₑ ^ (p / 2))
        (fun _ _ ↦ bot_le) hq₀)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hneP]
      simp [ENNReal.zero_rpow_of_pos hp_pos]
  have hpair_bd : ∀ q ∈ sepPairs,
      ∫⁻ x, ‖F q.1 x‖ₑ ^ (p / 2) * ‖F q.2 x‖ₑ ^ (p / 2) ≤
        ENNReal.ofReal (C_br0 * h ^ (-α')) ^ p * S_tot ^ p := fun q hq ↦ by
    have hsep_q : q.1.1 + 2 ≤ q.2.1 ∨ q.2.1 + 2 ≤ q.1.1 := (Finset.mem_filter.mp hq).2
    let e1 := (B_bin q.1).equivFin
    let e2 := (B_bin q.2).equivFin
    let t1 : Fin (B_bin q.1).card → ℝ := fun idx ↦ t_c (e1.symm idx).1
    let t2 : Fin (B_bin q.2).card → ℝ := fun idx ↦ t_c (e2.symm idx).1
    let f1 : Fin (B_bin q.1).card → 𝓢(EuclideanSpace ℝ (Fin k), ℂ) :=
      fun idx ↦ f (e1.symm idx).1
    let f2 : Fin (B_bin q.2).card → 𝓢(EuclideanSpace ℝ (Fin k), ℂ) :=
      fun idx ↦ f (e2.symm idx).1
    let a1 : ℝ := (q.1.1 : ℝ) * (K : ℝ)⁻¹
    let b1 : ℝ := ((q.1.1 : ℝ) + 1) * (K : ℝ)⁻¹
    let a2 : ℝ := (q.2.1 : ℝ) * (K : ℝ)⁻¹
    let b2 : ℝ := ((q.2.1 : ℝ) + 1) * (K : ℝ)⁻¹
    have hb1_le1 : b1 ≤ 1 := by
      have hq1 : ((q.1.1 + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast q.1.2
      push_cast at hq1
      dsimp only [b1]; rw [mul_inv_le_iff₀ hK_pos]; linarith
    have hb2_le1 : b2 ≤ 1 := by
      have hq2 : ((q.2.1 + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast q.2.2
      push_cast at hq2
      dsimp only [b2]; rw [mul_inv_le_iff₀ hK_pos]; linarith
    have hsep_ab : b1 + (K : ℝ)⁻¹ ≤ a2 ∨ b2 + (K : ℝ)⁻¹ ≤ a1 := by
      rcases hsep_q with h12 | h21
      · left
        have h12R : ((q.1.1 : ℝ) + 2) ≤ (q.2.1 : ℝ) := by exact_mod_cast h12
        dsimp only [b1, a2]; nlinarith
      · right
        have h21R : ((q.2.1 : ℝ) + 2) ≤ (q.1.1 : ℝ) := by exact_mod_cast h21
        dsimp only [b2, a1]; nlinarith
    have hres := hbilin (B_bin q.1).card (B_bin q.2).card
      a1 b1 a2 b2 t1 t2 f1 f2 (by dsimp only [a1]; positivity)
      (by dsimp only [a1, b1]; nlinarith) hb1_le1 (by dsimp only [a1, b1]; linarith)
      (by dsimp only [a2]; positivity) (by dsimp only [a2, b2]; nlinarith) hb2_le1
      (by dsimp only [a2, b2]; linarith) hsep_ab
      (fun idx ↦ ht_in_bin q.1 _ (Finset.mem_filter.mp (e1.symm idx).2).2)
      (fun i₁ i₂ hne ↦ hsep_c _ _ fun hEq ↦ hne (e1.symm.injective (Subtype.ext hEq)))
      (fun idx ↦ hsupp_c _)
      (fun idx ↦ ht_in_bin q.2 _ (Finset.mem_filter.mp (e2.symm idx).2).2)
      (fun j₁ j₂ hne ↦ hsep_c _ _ fun hEq ↦ hne (e2.symm.injective (Subtype.ext hEq)))
      (fun idx ↦ hsupp_c _)
    have hsum1 : ∑ idx : Fin (B_bin q.1).card, f1 idx = F q.1 :=
      (Fintype.sum_equiv e1.symm _ (fun x : B_bin q.1 ↦ f x.1) (fun _ ↦ rfl)).trans
        (Finset.sum_coe_sort (B_bin q.1) f)
    have hsum2 : ∑ idx : Fin (B_bin q.2).card, f2 idx = F q.2 :=
      (Fintype.sum_equiv e2.symm _ (fun x : B_bin q.2 ↦ f x.1) (fun _ ↦ rfl)).trans
        (Finset.sum_coe_sort (B_bin q.2) f)
    have hS1_le : (∑ idx : Fin (B_bin q.1).card,
        eLpNorm (f1 idx) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ) ≤ S_tot := by
      refine ENNReal.rpow_le_rpow ?_ (by positivity)
      have hEq := (Fintype.sum_equiv e1.symm _
        (fun x : B_bin q.1 ↦ eLpNorm (f x.1) (ENNReal.ofReal p) volume ^ 2)
        (fun _ ↦ rfl)).trans
        (Finset.sum_coe_sort (B_bin q.1)
          (fun i ↦ eLpNorm (f i) (ENNReal.ofReal p) volume ^ 2))
      rw [hEq]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hS2_le : (∑ idx : Fin (B_bin q.2).card,
        eLpNorm (f2 idx) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ) ≤ S_tot := by
      refine ENNReal.rpow_le_rpow ?_ (by positivity)
      have hEq := (Fintype.sum_equiv e2.symm _
        (fun x : B_bin q.2 ↦ eLpNorm (f x.1) (ENNReal.ofReal p) volume ^ 2)
        (fun _ ↦ rfl)).trans
        (Finset.sum_coe_sort (B_bin q.2)
          (fun i ↦ eLpNorm (f i) (ENNReal.ofReal p) volume ^ 2))
      rw [hEq]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hp_sub : p - p / 2 = p / 2 := by ring
    change (∫⁻ x, ‖(∑ idx : Fin (B_bin q.1).card, f1 idx) x‖ₑ ^ (p / 2) *
        ‖(∑ idx : Fin (B_bin q.2).card, f2 idx) x‖ₑ ^ (p - p / 2)) ^ (1 / p) ≤
      ENNReal.ofReal (C_br0 * h ^ (-α')) *
        ((∑ idx : Fin (B_bin q.1).card,
          eLpNorm (f1 idx) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ)) ^ ((p / 2) / p) *
        ((∑ idx : Fin (B_bin q.2).card,
          eLpNorm (f2 idx) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ)) ^ ((p - p / 2) / p) at hres
    have hres' : (∫⁻ x, ‖F q.1 x‖ₑ ^ (p / 2) * ‖F q.2 x‖ₑ ^ (p / 2)) ^ (1 / p) ≤
        ENNReal.ofReal (C_br0 * h ^ (-α')) * S_tot := by
      rw [hsum1, hsum2, hp_sub] at hres
      refine hres.trans ?_
      have hmul_le : ENNReal.ofReal (C_br0 * h ^ (-α')) *
          ((∑ idx : Fin (B_bin q.1).card,
            eLpNorm (f1 idx) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ)) ^
            ((p / 2) / p) *
          ((∑ idx : Fin (B_bin q.2).card,
            eLpNorm (f2 idx) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ)) ^
            ((p / 2) / p) ≤
          ENNReal.ofReal (C_br0 * h ^ (-α')) * S_tot ^ ((p / 2) / p) *
            S_tot ^ ((p / 2) / p) := by gcongr
      refine hmul_le.trans_eq ?_
      rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
        show (p / 2) / p + (p / 2) / p = 1 by field_simp [hp_pos.ne']; ring,
        ENNReal.rpow_one]
    have hrp := ENNReal.rpow_le_rpow hres' hp_pos.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le] at hrp
  have hcard_sep : sepPairs.card ≤ K ^ 2 := by
    calc sepPairs.card ≤ (Finset.univ : Finset (Fin K × Fin K)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = K ^ 2 := by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
  have hint : ∫⁻ x, u_br x ^ p ≤
      (K : ℝ≥0∞) ^ (2 * p) * (ENNReal.ofReal (C_br0 * h ^ (-α')) ^ p * S_tot ^ p) := by
    calc ∫⁻ x, u_br x ^ p
        ≤ ∫⁻ x, (K : ℝ≥0∞) ^ p *
            ∑ q ∈ sepPairs, ‖F q.1 x‖ₑ ^ (p / 2) * ‖F q.2 x‖ₑ ^ (p / 2) :=
          lintegral_mono hbr_pt
      _ = (K : ℝ≥0∞) ^ p *
            ∑ q ∈ sepPairs, ∫⁻ x, ‖F q.1 x‖ₑ ^ (p / 2) * ‖F q.2 x‖ₑ ^ (p / 2) := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp_pos.le
            (ENNReal.natCast_ne_top K))]
          congr 1
          exact lintegral_finsetSum' sepPairs fun q _ ↦
            (((F q.1).continuous.eNorm.aemeasurable).pow_const (p / 2)).mul
              (((F q.2).continuous.eNorm.aemeasurable).pow_const (p / 2))
      _ ≤ (K : ℝ≥0∞) ^ p *
            ∑ _q ∈ sepPairs, (ENNReal.ofReal (C_br0 * h ^ (-α')) ^ p * S_tot ^ p) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpair_bd) bot_le
      _ = (K : ℝ≥0∞) ^ p * (sepPairs.card : ℝ≥0∞) *
            (ENNReal.ofReal (C_br0 * h ^ (-α')) ^ p * S_tot ^ p) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ (K : ℝ≥0∞) ^ (2 * p) *
            (ENNReal.ofReal (C_br0 * h ^ (-α')) ^ p * S_tot ^ p) := by
          refine mul_le_mul_of_nonneg_right ?_ bot_le
          have h1 : (sepPairs.card : ℝ≥0∞) ≤ (K : ℝ≥0∞) ^ p := by
            calc (sepPairs.card : ℝ≥0∞) ≤ ((K ^ 2 : ℕ) : ℝ≥0∞) := by exact_mod_cast hcard_sep
              _ = (K : ℝ≥0∞) ^ (2 : ℝ) := by rw [Nat.cast_pow, ENNReal.rpow_two]
              _ ≤ (K : ℝ≥0∞) ^ p := ENNReal.rpow_le_rpow_of_exponent_le
                  (by exact_mod_cast hK1) hp_ge2
          calc (K : ℝ≥0∞) ^ p * (sepPairs.card : ℝ≥0∞)
              ≤ (K : ℝ≥0∞) ^ p * (K : ℝ≥0∞) ^ p := mul_le_mul_of_nonneg_left h1 bot_le
            _ = (K : ℝ≥0∞) ^ (2 * p) := by
                rw [← ENNReal.rpow_add_of_nonneg _ _ hp_pos.le hp_pos.le]
                congr 1; ring
  have hrp := ENNReal.rpow_le_rpow hint (by positivity : (0 : ℝ) ≤ 1 / p)
  refine hrp.trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul (K : ℝ≥0∞), ← ENNReal.rpow_mul (ENNReal.ofReal _),
    ← ENNReal.rpow_mul S_tot,
    show 2 * p * (1 / p) = 2 by field_simp [hp_pos.ne'],
    mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one, ENNReal.rpow_one, ENNReal.rpow_two,
    ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (zero_le : (0 : ℝ≥0∞) ≤ _)
  rw [show (K : ℝ≥0∞) ^ 2 = ENNReal.ofReal ((K : ℝ) ^ 2) by
      rw [ENNReal.ofReal_pow hK_pos.le, ENNReal.ofReal_natCast],
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := mul_le_mul_of_nonneg_right hB_broad (Real.rpow_nonneg hh_pos.le (-α'))
  linarith

private lemma broad_narrow_fine_step {k K : ℕ} (hk : 2 ≤ k) (hK1 : 1 ≤ K)
    {h α' B C_br0 : ℝ} (hh_pos : 0 < h) (hbig : h < (K : ℝ)⁻¹)
    (hB_pos : 0 < B) (hK_narrow : 3 * (K : ℝ) ^ (-α') ≤ 1 / 2)
    (hB_broad : (K : ℝ) ^ 2 * C_br0 ≤ (1 / 2) * B)
    (hIH : HasSepDecoupling k 1 (k * (k + 1) : ℝ) ((K : ℝ) * h) (B * ((K : ℝ) * h) ^ (-α')))
    (hbilin : HasBilinearBound k h (K : ℝ)⁻¹ 1 1 ((k * (k + 1) : ℝ) / 2) (C_br0 * h ^ (-α'))) :
    HasSepDecoupling k 1 (k * (k + 1) : ℝ) h (B * h ^ (-α')) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  let p : ℝ := (k * (k + 1) : ℝ)
  have hp_ge2 : (2 : ℝ) ≤ p := by
    have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp only [p]; nlinarith
  have hp_pos : 0 < p := by linarith
  intro M t_c f ht_c hsep_c hsupp_c
  let bin : Fin M → Fin K := fun i ↦
    ⟨min (K - 1) (Nat.floor ((K : ℝ) * t_c i)), by omega⟩
  let B_bin : Fin K → Finset (Fin M) := fun m ↦ Finset.univ.filter (fun i ↦ bin i = m)
  let F : Fin K → 𝓢(EuclideanSpace ℝ (Fin k), ℂ) := fun m ↦ ∑ i ∈ B_bin m, f i
  have hsum_F : ∑ i : Fin M, f i = ∑ m : Fin K, F m :=
    (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) f).symm
  have ht_in_bin : ∀ (m : Fin K) (i : Fin M), bin i = m →
      t_c i ∈ Set.Icc ((m.1 : ℝ) * (K : ℝ)⁻¹) (((m.1 : ℝ) + 1) * (K : ℝ)⁻¹) := fun m i hi ↦ by
    have hbm : min (K - 1) (Nat.floor ((K : ℝ) * t_c i)) = m.1 := congrArg Fin.val hi
    have hKt_nn : 0 ≤ (K : ℝ) * t_c i := mul_nonneg hK_pos.le (ht_c i).1
    have hKt_le : (K : ℝ) * t_c i ≤ (K : ℝ) := by nlinarith [(ht_c i).2]
    rcases lt_or_eq_of_le (ht_c i).2 with hlt1 | heq1
    · have hfl_lt : Nat.floor ((K : ℝ) * t_c i) < K :=
        (Nat.floor_lt hKt_nn).mpr (by nlinarith)
      have hfl_eq : Nat.floor ((K : ℝ) * t_c i) = m.1 := by
        rw [min_eq_right (by omega : Nat.floor ((K : ℝ) * t_c i) ≤ K - 1)] at hbm
        exact hbm
      have hlo' : (m.1 : ℝ) ≤ (K : ℝ) * t_c i := by rw [← hfl_eq]; exact Nat.floor_le hKt_nn
      have hhi' : (K : ℝ) * t_c i < (m.1 : ℝ) + 1 := by
        rw [← hfl_eq]; exact Nat.lt_floor_add_one _
      refine ⟨?_, ?_⟩
      · rw [mul_inv_le_iff₀ hK_pos]; linarith
      · rw [le_mul_inv_iff₀ hK_pos]; linarith
    · rw [heq1, mul_one, Nat.floor_natCast, min_eq_left (by omega : K - 1 ≤ K)] at hbm
      have hm_eq : m.1 = K - 1 := hbm.symm
      rw [heq1, hm_eq]
      have hKm1 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by rw [Nat.cast_sub hK1, Nat.cast_one]
      rw [hKm1]
      refine ⟨?_, ?_⟩
      · rw [mul_inv_le_iff₀ hK_pos]; linarith
      · rw [sub_add_cancel, mul_inv_cancel₀ hK_pos.ne']
  let sepPairs : Finset (Fin K × Fin K) :=
    Finset.univ.filter (fun q ↦ q.1.1 + 2 ≤ q.2.1 ∨ q.2.1 + 2 ≤ q.1.1)
  let u_nar : EuclideanSpace ℝ (Fin k) → ℝ≥0∞ :=
    fun x ↦ 3 * Finset.univ.sup (fun m : Fin K ↦ ‖F m x‖ₑ)
  let u_br : EuclideanSpace ℝ (Fin k) → ℝ≥0∞ :=
    fun x ↦ (K : ℝ≥0∞) * sepPairs.sup (fun q ↦ (‖F q.1 x‖ₑ * ‖F q.2 x‖ₑ) ^ (1 / 2 : ℝ))
  have hsplit_Lp : eLpNorm (∑ i : Fin M, f i) (ENNReal.ofReal p) volume ≤
      (∫⁻ x, u_nar x ^ p) ^ (1 / p) + (∫⁻ x, u_br x ^ p) ^ (1 / p) := by
    rw [← coe_finset_sum_schwartz, hsum_F,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
        ENNReal.ofReal_ne_top (∑ m : Fin K, F m).continuous.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp_pos.le]
    have hpt : ∀ x, ‖(∑ m : Fin K, F m) x‖ₑ ^ p ≤ (u_nar x + u_br x) ^ p := fun x ↦ by
      rw [sum_apply]
      exact ENNReal.rpow_le_rpow (enorm_sum_broad_narrow hK1 (fun m ↦ F m x)) hp_pos.le
    have h1 : (∫⁻ x, ‖(∑ m : Fin K, F m) x‖ₑ ^ p) ^ (1 / p) ≤
        (∫⁻ x, (u_nar x + u_br x) ^ p) ^ (1 / p) :=
      ENNReal.rpow_le_rpow (lintegral_mono hpt) (by positivity)
    refine h1.trans ?_
    let g2 : Fin 2 → EuclideanSpace ℝ (Fin k) → ℝ≥0∞ := ![u_nar, u_br]
    have hg2_meas : ∀ a ∈ (Finset.univ : Finset (Fin 2)), AEMeasurable (g2 a) volume := by
      intro a _
      fin_cases a
      · refine AEMeasurable.const_mul ?_ 3
        exact (measurable_finset_sup_ennreal Finset.univ fun m _ ↦
          (F m).continuous.eNorm.measurable).aemeasurable
      · refine AEMeasurable.const_mul ?_ (K : ℝ≥0∞)
        exact (measurable_finset_sup_ennreal sepPairs fun q _ ↦
          (((F q.1).continuous.eNorm.measurable).mul
            ((F q.2).continuous.eNorm.measurable)).pow_const (1 / 2 : ℝ)).aemeasurable
    have hmink2 := lintegral_sum_rpow_le Finset.univ hg2_meas (p := p) (by linarith)
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, g2] using hmink2
  have hnar_bd := broad_narrow_narrow_term hk hK1 hh_pos hbig hB_pos hK_narrow hIH t_c f
    hsep_c hsupp_c bin ht_in_bin
  have hbr_bd := broad_narrow_broad_term hk hK1 hh_pos hB_broad hbilin t_c f
    hsep_c hsupp_c bin ht_in_bin
  set S_tot : ℝ≥0∞ :=
    (∑ i : Fin M, eLpNorm (f i) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ)
  calc eLpNorm (∑ i : Fin M, f i) (ENNReal.ofReal p) volume
      ≤ (∫⁻ x, u_nar x ^ p) ^ (1 / p) + (∫⁻ x, u_br x ^ p) ^ (1 / p) := hsplit_Lp
    _ ≤ ENNReal.ofReal ((1 / 2) * B * h ^ (-α')) * S_tot +
          ENNReal.ofReal ((1 / 2) * B * h ^ (-α')) * S_tot :=
        add_le_add hnar_bd hbr_bd
    _ = ENNReal.ofReal (B * h ^ (-α')) * S_tot := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2; ring

private lemma hasBilinearBound_half_of_step {k n : ℕ} (hk : 2 ≤ k)
    {h ν α α' A C_all t δ_gain ε₁ : ℝ}
    (hh : h ∈ Set.Ioc (0 : ℝ) 1) (hν_pos : 0 < ν) (hν_le1 : ν ≤ 1)
    (hα_nn : 0 ≤ α) (hA_ge1 : 1 ≤ A) (hC_all_ge1 : 1 ≤ C_all)
    (ht_pos : 0 < t) (ht_bd : ((2 * (k : ℝ)) ^ (n + 1)) * t ≤ 1)
    (hδ_eq : δ_gain = ((k : ℝ) + 1) * t) (hε₁_pos : 0 < ε₁)
    (hexp : -α' ≤ -2 * δ_gain + -(((k * k * n : ℕ) : ℝ) * ε₁) + -α * (1 - bdgGain k n 1 * t))
    (hdec_A : ∀ h' ∈ Set.Ioc (0 : ℝ) 1,
      HasSepDecoupling k 1 (k * (k + 1) : ℝ) h' (A * h' ^ (-α)))
    (hC_all_move : ∀ (r : ℕ), 1 ≤ r → r < k →
      ∀ {σ₁ σ₂ τ M : ℝ}, h ≤ τ → τ ≤ σ₁ → σ₁ ≤ 1 → h ≤ σ₂ → σ₂ ≤ 1 →
        σ₁ ^ (r + 1) ≤ τ ^ r → σ₂ ^ (k - r + 1) ≤ τ ^ r → 0 ≤ M →
        HasBilinearBound k h ν τ σ₂ (bdgQ r) M →
        HasBilinearBound k h ν σ₁ σ₂ (bdgQ r) (C_all * ν ^ (-(k : ℝ) / 2) * h ^ (-ε₁) * M)) :
    HasBilinearBound k h ν 1 1 ((k * (k + 1) : ℝ) / 2)
      ((16 * (C_all * ν ^ (-(k : ℝ) / 2)) ^ (k * k * n) * A) * h ^ (-α')) := by
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  let p : ℝ := (k * (k + 1) : ℝ)
  have hp_ge2 : (2 : ℝ) ≤ p := by
    have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp only [p]; nlinarith
  let C_br0 : ℝ := 16 * (C_all * ν ^ (-(k : ℝ) / 2)) ^ (k * k * n) * A
  have hC_br0_pos : 0 < C_br0 := by
    have : 0 < ν ^ (-(k : ℝ) / 2) := Real.rpow_pos_of_pos hν_pos _
    have hC_pos : 0 < C_all := by linarith
    have hA_pos : 0 < A := by linarith
    dsimp only [C_br0]; positivity
  let Λ : ℝ := C_all * ν ^ (-(k : ℝ) / 2) * h ^ (-ε₁)
  have hΛ_ge1 : 1 ≤ Λ := by
    have h1 : 1 ≤ ν ^ (-(k : ℝ) / 2) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hν_pos hν_le1 (by linarith)
    have h2 : 1 ≤ h ^ (-ε₁) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh.1 hh.2 (by linarith)
    have h3 : 1 ≤ C_all * ν ^ (-(k : ℝ) / 2) := one_le_mul_of_one_le_of_one_le hC_all_ge1 h1
    exact one_le_mul_of_one_le_of_one_le h3 h2
  have hh_pos : 0 < h := hh.1
  have hΛ_pos : 0 < Λ := by linarith
  have hA_pos : 0 < A := by linarith
  have hn_r1 := hasBilinearBound_n_step hk hh.1 hh.2 hα_nn hA_pos.le hΛ_ge1 hdec_A
    (fun r hr1 hrk {_ _ _ _} h1 h2 h3 h4 h5 h6 h7 h8 h9 ↦
      hC_all_move r hr1 hrk h1 h2 h3 h4 h5 h6 h7 h8 h9)
    n 1 le_rfl (by omega) t ht_pos.le ht_bd
  have hrho1 : bdgRho k 1 = (k : ℝ) := by
    dsimp only [bdgRho]; rw [Nat.sub_add_cancel hk1, Nat.cast_one, div_one]
  have hq1 : bdgQ 1 = 2 := by dsimp only [bdgQ]; norm_num
  rw [hrho1, hq1] at hn_r1
  have hsp := hasBilinearBound_split_both (σ₁' := 1) (σ₂' := 1) hk1
    (Real.rpow_pos_of_pos hh.1 (k * t))
    (Real.rpow_pos_of_pos hh.1 t) (by norm_num) hp_ge2
    (by positivity) hn_r1
  have h2_bd : HasBilinearBound k h ν 1 1 2 (C_br0 * h ^ (-α')) := by
    refine hasBilinearBound_mono le_rfl le_rfl le_rfl ?_ hsp
    have hL1_le : ((Nat.floor (1 / h ^ ((k : ℝ) * t)) + 1 : ℕ) : ℝ) ≤
        2 * h ^ (-((k : ℝ) * t)) := by
      have h1 : 1 / h ^ ((k : ℝ) * t) = h ^ (-((k : ℝ) * t)) := by
        rw [one_div, ← Real.rpow_neg hh.1.le]
      rw [h1]
      have hge1 : 1 ≤ h ^ (-((k : ℝ) * t)) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh.1 hh.2 (by nlinarith)
      have hfl : (Nat.floor (h ^ (-((k : ℝ) * t))) : ℝ) ≤ h ^ (-((k : ℝ) * t)) :=
        Nat.floor_le (by positivity)
      push_cast; linarith
    have hL2_le : ((Nat.floor (1 / h ^ t) + 1 : ℕ) : ℝ) ≤ 2 * h ^ (-t) := by
      have h1 : 1 / h ^ t = h ^ (-t) := by rw [one_div, ← Real.rpow_neg hh.1.le]
      rw [h1]
      have hge1 : 1 ≤ h ^ (-t) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh.1 hh.2 (by linarith)
      have hfl : (Nat.floor (h ^ (-t)) : ℝ) ≤ h ^ (-t) := Nat.floor_le (by positivity)
      push_cast; linarith
    have hprod_L : ((Nat.floor (1 / h ^ ((k : ℝ) * t)) + 1 : ℕ) : ℝ) ^ 2 *
        ((Nat.floor (1 / h ^ t) + 1 : ℕ) : ℝ) ^ 2 ≤ 16 * h ^ (-2 * δ_gain) := by
      have h1 : ((Nat.floor (1 / h ^ ((k : ℝ) * t)) + 1 : ℕ) : ℝ) ^ 2 ≤
          4 * (h ^ (-((k : ℝ) * t))) ^ 2 := by nlinarith
      have h2 : ((Nat.floor (1 / h ^ t) + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (h ^ (-t)) ^ 2 := by nlinarith
      calc ((Nat.floor (1 / h ^ ((k : ℝ) * t)) + 1 : ℕ) : ℝ) ^ 2 *
            ((Nat.floor (1 / h ^ t) + 1 : ℕ) : ℝ) ^ 2
          ≤ (4 * (h ^ (-((k : ℝ) * t))) ^ 2) * (4 * (h ^ (-t)) ^ 2) :=
            mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
        _ = 16 * ((h ^ (-((k : ℝ) * t))) ^ (2 : ℝ) * (h ^ (-t)) ^ (2 : ℝ)) := by
            rw [Real.rpow_two, Real.rpow_two]; ring
        _ = 16 * h ^ (-2 * δ_gain) := by
            rw [← Real.rpow_mul hh.1.le, ← Real.rpow_mul hh.1.le, ← Real.rpow_add hh.1]
            congr 2; rw [hδ_eq]; ring
    have hΛ_pow : Λ ^ (k * k * n) =
        (C_all * ν ^ (-(k : ℝ) / 2)) ^ (k * k * n) * h ^ (-(((k * k * n : ℕ) : ℝ) * ε₁)) := by
      dsimp only [Λ]
      rw [mul_pow, ← Real.rpow_natCast (h ^ (-ε₁)), ← Real.rpow_mul hh.1.le]
      congr 2; ring
    calc ((Nat.floor (1 / h ^ ((k : ℝ) * t)) + 1 : ℕ) : ℝ) ^ 2 *
          ((Nat.floor (1 / h ^ t) + 1 : ℕ) : ℝ) ^ 2 *
          (Λ ^ (k * k * n) * A * h ^ (-α * (1 - bdgGain k n 1 * t)))
        ≤ (16 * h ^ (-2 * δ_gain)) *
            (Λ ^ (k * k * n) * A * h ^ (-α * (1 - bdgGain k n 1 * t))) :=
          mul_le_mul_of_nonneg_right hprod_L (by positivity)
      _ = C_br0 * h ^ (-2 * δ_gain + -(((k * k * n : ℕ) : ℝ) * ε₁) +
            -α * (1 - bdgGain k n 1 * t)) := by
          rw [hΛ_pow]
          dsimp only [C_br0]
          have hadd1 : h ^ (-2 * δ_gain) * h ^ (-(((k * k * n : ℕ) : ℝ) * ε₁)) *
              h ^ (-α * (1 - bdgGain k n 1 * t)) =
              h ^ (-2 * δ_gain + -(((k * k * n : ℕ) : ℝ) * ε₁) +
                -α * (1 - bdgGain k n 1 * t)) := by
            rw [← Real.rpow_add hh.1, ← Real.rpow_add hh.1]
          rw [← hadd1]; ring
      _ ≤ C_br0 * h ^ (-α') :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 hexp) hC_br0_pos.le
  have hp2_bd := hasBilinearBound_symm h2_bd
  have hcomb := hasBilinearBound_holder hk1 (by norm_num) hp_ge2 (by linarith)
    (by linarith) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by positivity) (by positivity) h2_bd hp2_bd
  have hc_mid : (1 - 1 / 2 : ℝ) * 2 + (1 / 2 : ℝ) * (p - 2) = p / 2 := by ring
  have hM_mid : (C_br0 * h ^ (-α')) ^ (1 - 1 / 2 : ℝ) *
      (C_br0 * h ^ (-α')) ^ (1 / 2 : ℝ) = C_br0 * h ^ (-α') := by
    rw [← Real.rpow_add (by positivity)]; norm_num
  rwa [hc_mid, hM_mid] at hcomb

private lemma hasSepDecoupling_of_broad_narrow {k K : ℕ} (hk : 2 ≤ k) (hK2 : 2 ≤ K)
    {α' C_br0 : ℝ} (hα'_pos : 0 < α')
    (hK_narrow : 3 * (K : ℝ) ^ (-α') ≤ 1 / 2)
    (hbilin_half : ∀ h ∈ Set.Ioc (0 : ℝ) 1,
      HasBilinearBound k h (K : ℝ)⁻¹ 1 1 ((k * (k + 1) : ℝ) / 2) (C_br0 * h ^ (-α'))) :
    ∃ B : ℝ, 0 < B ∧ ∀ h ∈ Set.Ioc (0 : ℝ) 1,
      HasSepDecoupling k 1 (k * (k + 1) : ℝ) h (B * h ^ (-α')) := by
  have hK1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
  let p : ℝ := (k * (k + 1) : ℝ)
  have hp_ge2 : (2 : ℝ) ≤ p := by
    have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp only [p]; nlinarith
  let B : ℝ := max (2 * ((K : ℝ) ^ 2 * C_br0)) (Real.sqrt (2 * (K : ℝ)) + 1)
  have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hB_broad : (K : ℝ) ^ 2 * C_br0 ≤ (1 / 2) * B := by
    have : 2 * ((K : ℝ) ^ 2 * C_br0) ≤ B := le_max_left _ _
    linarith
  have hB_triv : Real.sqrt (2 * (K : ℝ)) ≤ B := by
    have : Real.sqrt (2 * (K : ℝ)) + 1 ≤ B := le_max_right _ _
    linarith
  have hscale_ind : ∀ j : ℕ, ∀ h : ℝ, ((K : ℝ) ^ (-(j : ℤ))) ≤ h → h ≤ 1 →
      HasSepDecoupling k 1 p h (B * h ^ (-α')) := by
    intro j
    induction j with
    | zero =>
      intro h hlo hhi
      rw [Nat.cast_zero, neg_zero, zpow_zero] at hlo
      have hh1 : h = 1 := le_antisymm hhi hlo
      subst hh1
      have htriv := hasSepDecoupling_trivial (k := k) (lam := 1) (p := p)
        (by linarith) zero_lt_one le_rfl
      refine hasSepDecoupling_mono zero_le_one le_rfl zero_le_one ?_ htriv
      rw [Real.one_rpow, mul_one, div_one]
      exact (Real.sqrt_le_sqrt (by linarith : (2 : ℝ) ≤ 2 * (K : ℝ))).trans hB_triv
    | succ j ih =>
      intro h hlo hhi
      have hh_pos : 0 < h := lt_of_lt_of_le (zpow_pos hK_pos _) hlo
      by_cases hbig : (K : ℝ)⁻¹ ≤ h
      · have htriv := hasSepDecoupling_trivial (k := k) (lam := 1) (p := p)
          (by linarith) hh_pos hhi
        refine hasSepDecoupling_mono zero_le_one le_rfl hh_pos.le ?_ htriv
        have h1 : 2 / h ≤ 2 * (K : ℝ) := by
          rw [div_le_iff₀ hh_pos]
          have := mul_le_mul_of_nonneg_left hbig hK_pos.le
          rw [mul_inv_cancel₀ hK_pos.ne'] at this
          linarith
        have h2 : 1 ≤ h ^ (-α') :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh_pos hhi (by linarith)
        exact ((Real.sqrt_le_sqrt h1).trans hB_triv).trans (le_mul_of_one_le_right hB_pos.le h2)
      · push Not at hbig
        have hKh_le1 : (K : ℝ) * h ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hbig.le hK_pos.le
          rwa [mul_inv_cancel₀ hK_pos.ne'] at this
        have hKh_ge : (K : ℝ) ^ (-(j : ℤ)) ≤ (K : ℝ) * h := by
          have h1 := mul_le_mul_of_nonneg_left hlo hK_pos.le
          have hpow : (K : ℝ) * (K : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) = (K : ℝ) ^ (-(j : ℤ)) := by
            rw [← zpow_one_add₀ hK_pos.ne']; congr 1; push_cast; ring
          rwa [hpow] at h1
        exact broad_narrow_fine_step hk hK1 hh_pos hbig hB_pos hK_narrow hB_broad
          (ih ((K : ℝ) * h) hKh_ge hKh_le1) (hbilin_half h ⟨hh_pos, hhi⟩)
  refine ⟨B, hB_pos, fun h hh ↦ ?_⟩
  let j : ℕ := Nat.ceil h⁻¹
  have hj : h⁻¹ ≤ (K : ℝ) ^ j := by
    have hbern := one_add_mul_le_pow (a := (K : ℝ) - 1) (by linarith) j
    rw [add_sub_cancel] at hbern
    have hceil : h⁻¹ ≤ (j : ℝ) := Nat.le_ceil h⁻¹
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    nlinarith
  have hlo : (K : ℝ) ^ (-(j : ℤ)) ≤ h := by
    rw [zpow_neg, zpow_natCast]
    have h1 := inv_anti₀ (inv_pos.mpr hh.1) hj
    rwa [inv_inv] at h1
  exact hscale_ind j h hlo hh.2

/-- **Critical-exponent dimension-induction step**: assuming critical separated-center decoupling
holds in all lower dimensions `1 ≤ r < k`, it holds in dimension `k` for every `ε > 0`. -/
theorem critical_sepDecoupling_step (k : ℕ) (hk : 2 ≤ k)
    (hlower : ∀ (r : ℕ), 1 ≤ r → r < k → ∀ {ε : ℝ}, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ h ∈ Set.Ioc (0 : ℝ) 1,
        HasSepDecoupling r 1 (r * (r + 1) : ℝ) h (C * h ^ (-ε))) :
    ∀ {ε : ℝ}, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ h ∈ Set.Ioc (0 : ℝ) 1,
        HasSepDecoupling k 1 (k * (k + 1) : ℝ) h (C * h ^ (-ε)) := by
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  let p : ℝ := (k * (k + 1) : ℝ)
  have hp_ge2 : (2 : ℝ) ≤ p := by
    have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp [p]; nlinarith
  let S_k : Set ℝ := {α : ℝ | 0 ≤ α ∧ ∃ C : ℝ, 0 < C ∧
    ∀ h ∈ Set.Ioc (0 : ℝ) 1, HasSepDecoupling k 1 p h (C * h ^ (-α))}
  have hS_ne : S_k.Nonempty := by
    refine ⟨1 / 2, by norm_num, Real.sqrt 2, Real.sqrt_pos.mpr (by norm_num), fun h hh ↦ ?_⟩
    have htriv := hasSepDecoupling_trivial (k := k) (lam := 1) (p := p) (by linarith) hh.1 hh.2
    refine hasSepDecoupling_mono zero_le_one le_rfl hh.1.le (le_of_eq ?_) htriv
    rw [div_eq_mul_inv, Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_neg_one h, ← Real.rpow_mul hh.1.le]
    congr 2; ring
  have hS_bdd : BddBelow S_k := ⟨0, fun _ hα ↦ hα.1⟩
  let α₀ : ℝ := sInf S_k
  have hα₀_nn : 0 ≤ α₀ := le_csInf hS_ne fun _ hα ↦ hα.1
  have hα₀_zero : α₀ = 0 := by
    by_contra hne
    have hα₀_pos : 0 < α₀ := lt_of_le_of_ne hα₀_nn (Ne.symm hne)
    have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    let n : ℕ := Nat.ceil ((3 * ((k : ℝ) + 1) * (k : ℝ) ^ 2) / (α₀ * ((k - 1 : ℕ) : ℝ))) + 1
    have hn_gain : 3 * ((k : ℝ) + 1) ≤ α₀ * bdgGain k n 1 := by
      have hceil : (3 * ((k : ℝ) + 1) * (k : ℝ) ^ 2) / (α₀ * ((k - 1 : ℕ) : ℝ)) ≤ (n : ℝ) := by
        have h1 := Nat.le_ceil ((3 * ((k : ℝ) + 1) * (k : ℝ) ^ 2) / (α₀ * ((k - 1 : ℕ) : ℝ)))
        dsimp [n]; push_cast; linarith
      have hmul := (div_le_iff₀ (mul_pos hα₀_pos hkm1_pos)).mp hceil
      dsimp [bdgGain]
      rw [Nat.cast_one, mul_one, mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hk_pos)]
      nlinarith
    let t : ℝ := ((2 * (k : ℝ)) ^ (n + 1))⁻¹
    have ht_pos : 0 < t := inv_pos.mpr (pow_pos (by positivity) _)
    have ht_bd : ((2 * (k : ℝ)) ^ (n + 1)) * t ≤ 1 := by
      dsimp [t]; rw [mul_inv_cancel₀ (pow_ne_zero _ (by positivity))]
    let δ_gain : ℝ := ((k : ℝ) + 1) * t
    have hδ_pos : 0 < δ_gain := by positivity
    let γ : ℝ := min (α₀ / 2) (δ_gain / 2)
    have hγ_pos : 0 < γ := lt_min (half_pos hα₀_pos) (half_pos hδ_pos)
    let α' : ℝ := α₀ - γ
    have hα'_ge : α₀ / 2 ≤ α' := by dsimp [α', γ]; linarith [min_le_left (α₀ / 2) (δ_gain / 2)]
    have hα'_pos : 0 < α' := lt_of_lt_of_le (half_pos hα₀_pos) hα'_ge
    have hα'_lt : α' < α₀ := by dsimp [α']; linarith
    let K : ℕ := max 4 (Nat.ceil ((6 : ℝ) ^ (2 / α₀)))
    have hK4 : 4 ≤ K := le_max_left _ _
    have hK1 : 1 ≤ K := by omega
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
    have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have hK_narrow : 3 * (K : ℝ) ^ (-α') ≤ 1 / 2 := by
      have hK_ge_pow : (6 : ℝ) ^ (2 / α₀) ≤ (K : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 4 (Nat.ceil ((6 : ℝ) ^ (2 / α₀))))
      have hpow1 : (6 : ℝ) ≤ (K : ℝ) ^ (α₀ / 2) := by
        have h1 := Real.rpow_le_rpow (by positivity) hK_ge_pow (half_pos hα₀_pos).le
        rw [← Real.rpow_mul (by norm_num),
          show (2 / α₀) * (α₀ / 2) = 1 by field_simp [hα₀_pos.ne'], Real.rpow_one] at h1
        exact h1
      have hpow2 : (K : ℝ) ^ (α₀ / 2) ≤ (K : ℝ) ^ α' :=
        Real.rpow_le_rpow_of_exponent_le hK_ge1 hα'_ge
      have h6 : (6 : ℝ) ≤ (K : ℝ) ^ α' := hpow1.trans hpow2
      rw [Real.rpow_neg hK_pos.le]
      have hinv : ((K : ℝ) ^ α')⁻¹ ≤ 6⁻¹ := inv_anti₀ (by norm_num) h6
      linarith
    let ν : ℝ := (K : ℝ)⁻¹
    have hν_pos : 0 < ν := inv_pos.mpr hK_pos
    have hν_le1 : ν ≤ 1 := inv_le_one_of_one_le₀ hK_ge1
    let ε₁ : ℝ := δ_gain / (4 * ((k * k * n + 1 : ℕ) : ℝ))
    have hε₁_pos : 0 < ε₁ := by
      have : (0 : ℝ) < ((k * k * n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
      dsimp [ε₁]; positivity
    have hε₁_mul : ((k * k * n : ℕ) : ℝ) * ε₁ ≤ δ_gain / 4 := by
      dsimp [ε₁]
      have hden_pos : (0 : ℝ) < ((k * k * n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
      have hle : ((k * k * n : ℕ) : ℝ) ≤ ((k * k * n + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_succ _
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    obtain ⟨α, hα_mem, hα_lt⟩ := (csInf_lt_iff hS_bdd hS_ne).mp
      (show α₀ < α₀ + δ_gain / 4 by linarith)
    have hα_ge : α₀ ≤ α := csInf_le hS_bdd hα_mem
    obtain ⟨hα_nn, A₀, hA₀_pos, hA₀⟩ := hα_mem
    let A : ℝ := max 1 A₀
    have hA_ge1 : 1 ≤ A := le_max_left _ _
    have hdec_A : ∀ h' ∈ Set.Ioc (0 : ℝ) 1, HasSepDecoupling k 1 p h' (A * h' ^ (-α)) :=
      fun h' hh' ↦ hasSepDecoupling_mono zero_le_one le_rfl hh'.1.le
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hh'.1.le _))
        (hA₀ h' hh')
    have hmove_all : ∃ C_all : ℝ, 1 ≤ C_all ∧
        ∀ (r : ℕ), 1 ≤ r → r < k →
          ∀ {h σ₁ σ₂ τ M : ℝ}, 0 < h → h ≤ τ → τ ≤ σ₁ → σ₁ ≤ 1 → h ≤ σ₂ → σ₂ ≤ 1 →
            σ₁ ^ (r + 1) ≤ τ ^ r → σ₂ ^ (k - r + 1) ≤ τ ^ r → 0 ≤ M →
            HasBilinearBound k h ν τ σ₂ (bdgQ r) M →
            HasBilinearBound k h ν σ₁ σ₂ (bdgQ r)
              (C_all * ν ^ (-(k : ℝ) / 2) * h ^ (-ε₁) * M) := by
      have hex : ∀ r ∈ Finset.Ico 1 k, ∃ C_mv : ℝ, 1 ≤ C_mv ∧
          ∀ {h σ₁ σ₂ τ M : ℝ}, 0 < h → h ≤ τ → τ ≤ σ₁ → σ₁ ≤ 1 → h ≤ σ₂ → σ₂ ≤ 1 →
            σ₁ ^ (r + 1) ≤ τ ^ r → σ₂ ^ (k - r + 1) ≤ τ ^ r → 0 ≤ M →
            HasBilinearBound k h ν τ σ₂ (bdgQ r) M →
            HasBilinearBound k h ν σ₁ σ₂ (bdgQ r)
              (C_mv * ν ^ (-(k : ℝ) / 2) * h ^ (-ε₁) * M) := fun r hr ↦ by
        rcases Finset.mem_Ico.mp hr with ⟨hr1, hrk⟩
        obtain ⟨C_mv, hC_ge1, hC_mv⟩ := hasBilinearBound_move1 k r hr1 hrk hε₁_pos
          (hlower r hr1 hrk hε₁_pos)
        exact ⟨C_mv, hC_ge1, fun {_ _ _ _ _} hh hτ hτσ₁ hσ₁₁ hσ₂ hσ₂₁ hrel₁ hrel₂ hM hb ↦
          hC_mv hh hν_pos hν_le1 hτ hτσ₁ hσ₁₁ hσ₂ hσ₂₁ hrel₁ hrel₂ hM hb⟩
      choose C_of hC_of_ge1 hC_of_spec using hex
      let C_all : ℝ := 1 + ∑ r ∈ (Finset.Ico 1 k).attach, C_of r.1 r.2
      have hC_all_ge1 : 1 ≤ C_all := by
        dsimp [C_all]
        have : 0 ≤ ∑ r ∈ (Finset.Ico 1 k).attach, C_of r.1 r.2 :=
          Finset.sum_nonneg fun r _ ↦ le_trans zero_le_one (hC_of_ge1 r.1 r.2)
        linarith
      refine ⟨C_all, hC_all_ge1,
        fun r hr1 hrk {_ _ _ _ _} hh hτ hτσ₁ hσ₁₁ hσ₂ hσ₂₁ hrel₁ hrel₂ hM hb ↦ ?_⟩
      have hmem : r ∈ Finset.Ico 1 k := Finset.mem_Ico.mpr ⟨hr1, hrk⟩
      have hres := hC_of_spec r hmem hh hτ hτσ₁ hσ₁₁ hσ₂ hσ₂₁ hrel₁ hrel₂ hM hb
      refine hasBilinearBound_mono le_rfl le_rfl le_rfl ?_ hres
      have hC_le : C_of r hmem ≤ C_all := by
        dsimp [C_all]
        have h1 : C_of r hmem ≤ ∑ x ∈ (Finset.Ico 1 k).attach, C_of x.1 x.2 :=
          Finset.single_le_sum (f := fun x : {x // x ∈ Finset.Ico 1 k} ↦ C_of x.1 x.2)
            (fun x _ ↦ le_trans zero_le_one (hC_of_ge1 x.1 x.2)) (Finset.mem_attach _ ⟨r, hmem⟩)
        linarith
      gcongr
    obtain ⟨C_all, hC_all_ge1, hC_all_move⟩ := hmove_all
    have hexp : -α' ≤ -2 * δ_gain + -(((k * k * n : ℕ) : ℝ) * ε₁) +
        -α * (1 - bdgGain k n 1 * t) := by
      have hgain_t : 3 * δ_gain ≤ α * bdgGain k n 1 * t := by
        have h1 : α₀ * bdgGain k n 1 ≤ α * bdgGain k n 1 :=
          mul_le_mul_of_nonneg_right hα_ge (by dsimp [bdgGain]; positivity)
        have h2 : 3 * ((k : ℝ) + 1) * t ≤ α * bdgGain k n 1 * t :=
          mul_le_mul_of_nonneg_right (hn_gain.trans h1) ht_pos.le
        dsimp only [δ_gain]; linarith
      have hγ_le : γ ≤ δ_gain / 2 := min_le_right _ _
      dsimp only [α']; linarith
    let C_br0 : ℝ := 16 * (C_all * ν ^ (-(k : ℝ) / 2)) ^ (k * k * n) * A
    have hbilin_half : ∀ h ∈ Set.Ioc (0 : ℝ) 1,
        HasBilinearBound k h (K : ℝ)⁻¹ 1 1 (p / 2) (C_br0 * h ^ (-α')) := fun h hh ↦
      hasBilinearBound_half_of_step hk hh hν_pos hν_le1 hα_nn hA_ge1 hC_all_ge1 ht_pos ht_bd rfl
        hε₁_pos hexp hdec_A
        (fun r hr1 hrk {_ _ _ _} h1 h2 h3 h4 h5 h6 h7 h8 h9 ↦
          hC_all_move r hr1 hrk hh.1 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    obtain ⟨B, hB_pos, hB⟩ :=
      hasSepDecoupling_of_broad_narrow hk (by omega : 2 ≤ K) hα'_pos hK_narrow hbilin_half
    have hcontra : α₀ ≤ α' := csInf_le hS_bdd ⟨hα'_pos.le, B, hB_pos, hB⟩
    linarith
  intro ε hε
  obtain ⟨α, hα_mem, hα_lt⟩ := (csInf_lt_iff hS_bdd hS_ne).mp (by rwa [hα₀_zero] : α₀ < ε)
  obtain ⟨_, C, hC_pos, hC⟩ := hα_mem
  refine ⟨C, hC_pos, fun h hh ↦ ?_⟩
  refine hasSepDecoupling_mono zero_le_one le_rfl hh.1.le ?_ (hC h hh)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 (by linarith)) hC_pos.le

end BroadNarrow

end MeasureTheory
