/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.DysonCaccioppoli

/-!
# Dyson Brownian Motion Smooth-Bump and Discrete Gronwall Estimates

This file establishes the deterministic smooth-bump and discrete Gronwall ingredients for the
forward De Giorgi--Nash--Moser parabolic regularity scheme on discrete Dyson Brownian motion:
1. Cumulative-perturbation discrete Gronwall upper and lower inequalities
   (`discrete_gronwall_upper`, `discrete_gronwall_lower`).
2. `C^{2,1}` regularity, support-size, cutoff Dirichlet-sum, and nonlocal truncation bounds for
   `smoothBump` (`smoothBump_sq_c21`, `smoothBump_support_card_le`,
   `smoothBump_cutoff_dirichlet_sum_le`, `smoothBump_trunc_nonlocal_le`).
3. Bulk spectral-ball cardinality (`bulk_card_spNear_le`), far principal-value
   (`bulk_pv_spFar_le`), and near-pair truncation (`smoothBump_near_trunc_pair_le`) bounds.
-/

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped ENNReal NNReal BigOperators Matrix ComplexConjugate

@[expose] public section

noncomputable section

namespace ProbabilityTheory

/-! ### Section 1: Cumulative-perturbation discrete Gronwall bounds -/

section DiscreteGronwall

/-- Discrete Gronwall upper bound with cumulative martingale/forcing perturbation:
if `X (m + 1) - X m ≤ α * X m + (S (m + 1) - S m)` with `α ≥ 0`, `S 0 = 0`, `S k ≤ M`, and
`0 ≤ X 0 + M`, then `X n ≤ Real.exp ((n : ℝ) * α) * (X 0 + M)`. -/
theorem discrete_gronwall_upper {X S : ℕ → ℝ} {α M : ℝ} (hα : 0 ≤ α)
    (hS0 : S 0 = 0) {n : ℕ} (hSM : ∀ k ≤ n, S k ≤ M) (hX0 : 0 ≤ X 0 + M)
    (hstep : ∀ m < n, X (m + 1) - X m ≤ α * X m + (S (m + 1) - S m)) :
    X n ≤ Real.exp ((n : ℝ) * α) * (X 0 + M) := by
  let Z : ℕ → ℝ := fun k ↦ X k - S k + M
  have hZ0 : Z 0 = X 0 + M := by dsimp only [Z]; rw [hS0]; ring
  have hZ_step : ∀ m < n, Z (m + 1) ≤ (1 + α) * Z m := fun m hm ↦ by
    have hs := hstep m hm
    have hdiff : M - S m ≥ 0 := by linarith only [hSM m (Nat.le_of_lt hm)]
    dsimp only [Z]; nlinarith only [hs, hα, hdiff]
  have hZ_ind : ∀ k ≤ n, Z k ≤ (1 + α) ^ k * Z 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      calc Z (m + 1) ≤ (1 + α) * Z m := hZ_step m (Nat.lt_of_succ_le hk)
        _ ≤ (1 + α) * ((1 + α) ^ m * Z 0) :=
            mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) (by linarith)
        _ = (1 + α) ^ (m + 1) * Z 0 := by rw [pow_succ']; ring
  have h1 : (1 + α) ^ n ≤ Real.exp ((n : ℝ) * α) := by
    calc (1 + α) ^ n ≤ (Real.exp α) ^ n :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp α]) n
      _ = Real.exp ((n : ℝ) * α) := by rw [← Real.exp_nat_mul]
  have hXn : X n ≤ Z n := by dsimp only [Z]; linarith only [hSM n le_rfl]
  calc X n ≤ Z n := hXn
    _ ≤ (1 + α) ^ n * (X 0 + M) := by rw [← hZ0]; exact hZ_ind n le_rfl
    _ ≤ Real.exp ((n : ℝ) * α) * (X 0 + M) := mul_le_mul_of_nonneg_right h1 hX0

/-- Discrete Gronwall lower bound with cumulative perturbation:
if `-α * X m + (S (m + 1) - S m) ≤ X (m + 1) - X m` with `0 ≤ α ≤ 1 / 2`, `0 ≤ M`,
`S 0 = 0`,
`|S k| ≤ M`, and `0 ≤ X 0`, then `Real.exp (-2 * (n : ℝ) * α) * X 0 - 2 * M ≤ X n`. -/
theorem discrete_gronwall_lower {X S : ℕ → ℝ} {α M : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1 / 2) (hM : 0 ≤ M) (hS0 : S 0 = 0) {n : ℕ}
    (hSM : ∀ k ≤ n, |S k| ≤ M) (hX0 : 0 ≤ X 0)
    (hstep : ∀ m < n, -α * X m + (S (m + 1) - S m) ≤ X (m + 1) - X m) :
    Real.exp (-2 * (n : ℝ) * α) * X 0 - 2 * M ≤ X n := by
  let U : ℕ → ℝ := fun k ↦ X k - S k + M
  have hU0 : U 0 = X 0 + M := by dsimp only [U]; rw [hS0]; ring
  have hU_step : ∀ m < n, (1 - α) * U m ≤ U (m + 1) := fun m hm ↦ by
    have hs := hstep m hm
    have hSm : S m ≤ M := (abs_le.mp (hSM m (Nat.le_of_lt hm))).2
    dsimp only [U]; nlinarith only [hs, hα0, hSm]
  have hU_ind : ∀ k ≤ n, (1 - α) ^ k * U 0 ≤ U k := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      calc (1 - α) ^ (m + 1) * U 0 = (1 - α) * ((1 - α) ^ m * U 0) := by rw [pow_succ']; ring
        _ ≤ (1 - α) * U m := mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) (by linarith)
        _ ≤ U (m + 1) := hU_step m (Nat.lt_of_succ_le hk)
  have hexp_le : Real.exp (-2 * α) ≤ 1 - α := by
    have h1 : 1 + 2 * α ≤ Real.exp (2 * α) := by linarith [Real.add_one_le_exp (2 * α)]
    have h2 : (1 - α) * (1 + 2 * α) ≥ 1 := by nlinarith only [hα0, hα1]
    rw [show -2 * α = -(2 * α) by ring, Real.exp_neg]
    exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr
      (le_trans h2 (mul_le_mul_of_nonneg_left h1 (by linarith)))
  have hpow : Real.exp (-2 * (n : ℝ) * α) ≤ (1 - α) ^ n := by
    calc Real.exp (-2 * (n : ℝ) * α)
        = Real.exp ((n : ℝ) * (-2 * α)) := by congr 1; ring
      _ = (Real.exp (-2 * α)) ^ n := Real.exp_nat_mul (-2 * α) n
      _ ≤ (1 - α) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le hexp_le n
  have hSn : -M ≤ S n := (abs_le.mp (hSM n le_rfl)).1
  have hUn : Real.exp (-2 * (n : ℝ) * α) * X 0 ≤ U n := by
    calc Real.exp (-2 * (n : ℝ) * α) * X 0
        ≤ (1 - α) ^ n * X 0 := mul_le_mul_of_nonneg_right hpow hX0
      _ ≤ (1 - α) ^ n * (X 0 + M) :=
          mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) n)
      _ = (1 - α) ^ n * U 0 := by rw [hU0]
      _ ≤ U n := hU_ind n le_rfl
  dsimp only [U] at hUn
  linarith only [hUn, hSn]

end DiscreteGronwall

/-! ### Section 2: Smooth-bump `C^{2,1}`, support, Dirichlet, and nonlocal truncation bounds -/

section SmoothBumpEstimates

private lemma half_bulk_rigidity_setup {κ' : ℝ} (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {N : ℕ} (hκN32 : 32 ≤ κ' * (N : ℝ)) {z : Fin N → ℝ} {δ : ℝ}
    (hrig : ∀ a : Fin N, (κ' / 4) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
      (a.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) →
      |z a - semicircleClassicalLocation N a.rev| ≤ δ) :
    0 < κ' ∧ κ' / 2 ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ 16 ≤ (κ' / 2) * (N : ℝ) ∧
      4 ≤ (κ' / 2) * (N : ℝ) ∧ (0 : ℝ) < N ∧
      (∀ a : Fin N, ((κ' / 2) / 2) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
        (a.val : ℝ) + 1 ≤ (1 - (κ' / 2) / 2) * (N : ℝ) →
        |z a - semicircleClassicalLocation N a.rev| ≤ δ) := by
  refine ⟨hκ'.1, ⟨by linarith [hκ'.1], by linarith [hκ'.2]⟩, by linarith only [hκN32],
    by linarith only [hκN32], by nlinarith [hκ'.1, hκN32], fun a ha1 ha2 ↦
      hrig a (by linarith) (by linarith)⟩

private theorem idxDist_eq_natAbs' {N : ℕ} (x y : Fin N) :
    idxDist x y = (Int.natAbs ((y.val : ℤ) - (x.val : ℤ)) : ℝ) := by
  rw [idxDist_def, abs_sub_comm, ← Int.cast_natCast (R := ℝ) y.val,
    ← Int.cast_natCast (R := ℝ) x.val, ← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs]
  rfl

/-- `smoothBumpDeriv z₀ r₁ r₂` vanishes outside `[z₀ - r₂, z₀ + r₂]`. -/
theorem smoothBumpDeriv_of_le_abs {z₀ r₁ r₂ z : ℝ} (hr : r₁ < r₂)
    (hz : r₂ ≤ |z - z₀|) :
    smoothBumpDeriv z₀ r₁ r₂ z = 0 := by
  have hdef : smoothBumpDeriv z₀ r₁ r₂ z =
      (if z ≤ z₀ then (1 : ℝ) else -1) / (r₂ - r₁) *
        smoothRampDeriv ((r₂ - |z - z₀|) / (r₂ - r₁)) := rfl
  rw [hdef, smoothRampDeriv_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero]

/-- `smoothBumpDeriv2 z₀ r₁ r₂` vanishes outside `[z₀ - r₂, z₀ + r₂]`. -/
theorem smoothBumpDeriv2_of_le_abs {z₀ r₁ r₂ z : ℝ} (hr : r₁ < r₂)
    (hz : r₂ ≤ |z - z₀|) :
    smoothBumpDeriv2 z₀ r₁ r₂ z = 0 := by
  have hdef : smoothBumpDeriv2 z₀ r₁ r₂ z =
      (1 / (r₂ - r₁) ^ 2) * smoothRampDeriv2 ((r₂ - |z - z₀|) / (r₂ - r₁)) := rfl
  rw [hdef, smoothRampDeriv2_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero]

/-- Global Lipschitz bound `2 / (r₂ - r₁)` for `smoothBump z₀ r₁ r₂`. -/
theorem smoothBump_lip {z₀ r₁ r₂ : ℝ} (hr1 : 0 < r₁) (hr : r₁ < r₂) (a b : ℝ) :
    |smoothBump z₀ r₁ r₂ a - smoothBump z₀ r₁ r₂ b| ≤
      (2 / (r₂ - r₁)) * |a - b| := by
  obtain ⟨hd1, _, hb1, _, _⟩ := smoothBump_c21 (z₀ := z₀) hr1 hr
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun ξ _ ↦ (hd1 ξ).hasDerivWithinAt)
    (fun ξ _ ↦ by rw [Real.norm_eq_abs]; exact hb1 ξ)
    convex_univ (Set.mem_univ b) (Set.mem_univ a)
  simpa only [Real.norm_eq_abs] using hm

/-- Global Lipschitz bound `15 / (r₂ - r₁)^2` for `smoothBumpDeriv z₀ r₁ r₂`. -/
theorem smoothBumpDeriv_lip {z₀ r₁ r₂ : ℝ} (hr1 : 0 < r₁) (hr : r₁ < r₂) (a b : ℝ) :
    |smoothBumpDeriv z₀ r₁ r₂ a - smoothBumpDeriv z₀ r₁ r₂ b| ≤
      (15 / (r₂ - r₁) ^ 2) * |a - b| := by
  obtain ⟨_, hd2, _, hb2, _⟩ := smoothBump_c21 (z₀ := z₀) hr1 hr
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun ξ _ ↦ (hd2 ξ).hasDerivWithinAt)
    (fun ξ _ ↦ by rw [Real.norm_eq_abs]; exact hb2 ξ)
    convex_univ (Set.mem_univ b) (Set.mem_univ a)
  simpa only [Real.norm_eq_abs] using hm

/-- Exact `C^{2,1}` regularity and derivative bounds for `(smoothBump z₀ r₁ r₂)^2`. -/
theorem smoothBump_sq_c21 {z₀ r₁ r₂ : ℝ} (hr1 : 0 < r₁) (hr : r₁ < r₂) :
    let φ := smoothBump z₀ r₁ r₂
    let φ' := smoothBumpDeriv z₀ r₁ r₂
    let φ'' := smoothBumpDeriv2 z₀ r₁ r₂
    let w := r₂ - r₁
    let f1 : ℝ → ℝ := fun z ↦ 2 * φ z * φ' z
    let f2 : ℝ → ℝ := fun z ↦ 2 * φ' z ^ 2 + 2 * φ z * φ'' z
    (∀ z, HasDerivAt (fun x ↦ φ x ^ 2) (f1 z) z) ∧
    (∀ z, HasDerivAt f1 (f2 z) z) ∧
    (∀ z, |f1 z| ≤ 4 / w) ∧
    (∀ z, |f2 z| ≤ 38 / w ^ 2) ∧
    (∀ a b, |f2 a - f2 b| ≤ 300 / w ^ 3 * |a - b|) := by
  intro φ φ' φ'' w f1 f2
  have hw : 0 < w := by dsimp only [w]; linarith
  obtain ⟨hd1, hd2, hb1, hb2, hlip⟩ := smoothBump_c21 (z₀ := z₀) hr1 hr
  have hφ_le1 : ∀ z, |φ z| ≤ 1 := fun z ↦ by
    have hm := smoothBump_mem_Icc z₀ r₁ r₂ z
    rw [abs_of_nonneg hm.1]; exact hm.2
  have hmul := hasDerivAt_mul_c21 (M₀ := 1) (M₁ := 2 / w)
    (M₂ := 15 / w ^ 2) (L₂ := 60 / w ^ 3)
    (N₀ := 1) (N₁ := 2 / w) (N₂ := 15 / w ^ 2) (K₂ := 60 / w ^ 3)
    zero_le_one (by positivity) (by positivity) zero_le_one (by positivity) (by positivity)
    hd1 hd2 hd1 hd2 hφ_le1 hb1 hb2 hlip hφ_le1 hb1 hb2 hlip
  have hsq_eq : (fun x ↦ φ x ^ 2) = fun x ↦ φ x * φ x := funext fun x ↦ sq (φ x)
  have hf1_eq : (fun z ↦ φ' z * φ z + φ z * φ' z) = f1 :=
    funext fun z ↦ by dsimp only [f1]; ring
  have hf2_eq : (fun z ↦ φ'' z * φ z + 2 * φ' z * φ' z + φ z * φ'' z) = f2 :=
    funext fun z ↦ by dsimp only [f2]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z; rw [hsq_eq, ← hf1_eq]; exact hmul.1 z
  · intro z; rw [← hf1_eq, ← hf2_eq]; exact hmul.2.1 z
  · intro z
    dsimp only [f1]
    simp only [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    calc 2 * |φ z| * |φ' z| ≤ 2 * 1 * (2 / w) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hφ_le1 z) (by norm_num))
            (hb1 z) (abs_nonneg _) (by norm_num)
      _ = 4 / w := by ring
  · intro z
    dsimp only [f2]
    calc |2 * φ' z ^ 2 + 2 * φ z * φ'' z|
        ≤ |2 * φ' z ^ 2| + |2 * φ z * φ'' z| := abs_add_le _ _
      _ = 2 * |φ' z| ^ 2 + 2 * |φ z| * |φ'' z| := by
          simp only [abs_mul, abs_pow, show |(2 : ℝ)| = 2 by norm_num]
      _ ≤ 2 * (2 / w) ^ 2 + 2 * 1 * (15 / w ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hb1 z) 2)
            (by norm_num)) (mul_le_mul (mul_le_mul_of_nonneg_left (hφ_le1 z) (by norm_num))
            (hb2 z) (abs_nonneg _) (by norm_num))
      _ = 38 / w ^ 2 := by field_simp [hw.ne']; ring
  · intro a b
    have h := hmul.2.2 a b
    rw [hf2_eq] at h
    have hc : 60 / w ^ 3 * 1 + 3 * (15 / w ^ 2) * (2 / w) +
        3 * (2 / w) * (15 / w ^ 2) + 1 * (60 / w ^ 3) = 300 / w ^ 3 := by
      field_simp [hw.ne']; ring
    rwa [hc] at h

/-- Any site inside the spectral ball `|z x - γ_i| ≤ r` around a `κ'`-bulk site `i` lies in
the `(κ' / 2)`-bulk under rigidity. -/
theorem smoothBump_mem_bulk {κ' : ℝ} (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {N : ℕ} (hκN16 : 16 ≤ κ' * (N : ℝ)) {z : Fin N → ℝ} (hz_mono : Monotone z)
    {δ r : ℝ} (hδκ : δ ≤ κ' / 32) (hrκ : r ≤ κ' / 16)
    (hrig : ∀ a : Fin N, (κ' / 4) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
      (a.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) →
      |z a - semicircleClassicalLocation N a.rev| ≤ δ)
    {i x : Fin N} (hi1 : κ' * (N : ℝ) ≤ (i.val : ℝ) + 1)
    (hi2 : (i.val : ℝ) + 1 ≤ (1 - κ') * (N : ℝ))
    (hx : |z x - semicircleClassicalLocation N i.rev| ≤ r) :
    (κ' / 2) * (N : ℝ) ≤ (x.val : ℝ) + 1 ∧
      (x.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ) := by
  by_contra hnot
  have hrig1 : ∀ a : Fin N, (κ' / 2) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
      (a.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ) →
      |z a - semicircleClassicalLocation N a.rev| ≤ δ := fun a ha1 ha2 ↦
    hrig a (by linarith [hκ'.1]) (by linarith [hκ'.1])
  have hedge := abs_sub_ge_of_bulk_edge hκ' hκN16 hz_mono
    (by linarith [hκ'.1] : δ ≤ κ' / 8) hrig1 hi1 hi2 hnot
  have hzi : |z i - semicircleClassicalLocation N i.rev| ≤ δ :=
    hrig1 i (by linarith [hκ'.1]) (by linarith [hκ'.1])
  have htri : |z i - z x| ≤ |z x - semicircleClassicalLocation N i.rev| +
      |z i - semicircleClassicalLocation N i.rev| := by
    have heq : z i - z x = (z i - semicircleClassicalLocation N i.rev) -
        (z x - semicircleClassicalLocation N i.rev) := by ring
    rw [heq]; linarith only [abs_sub (z i - semicircleClassicalLocation N i.rev)
      (z x - semicircleClassicalLocation N i.rev)]
  linarith only [hedge, hzi, htri, hδκ, hrκ, hx, hκ'.1]

/-- Cardinality bound `≤ 5 * N * r` for the spectral ball `{x | |z x - γ_i| ≤ r}` under
bulk rigidity. -/
theorem smoothBump_support_card_le {κ' : ℝ} (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {N : ℕ} (hκN32 : 32 ≤ κ' * (N : ℝ)) {z : Fin N → ℝ} (hz_mono : Monotone z)
    {δ r : ℝ} (hδκ : δ ≤ κ' / 32) (hrκ : r ≤ κ' / 16)
    (hδr : δ ≤ r) (hNr : 1 ≤ (N : ℝ) * r)
    (hrig : ∀ a : Fin N, (κ' / 4) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
      (a.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) →
      |z a - semicircleClassicalLocation N a.rev| ≤ δ)
    {i : Fin N} (hi1 : κ' * (N : ℝ) ≤ (i.val : ℝ) + 1)
    (hi2 : (i.val : ℝ) + 1 ≤ (1 - κ') * (N : ℝ)) :
    ((Finset.univ.filter
      (fun x : Fin N ↦ |z x - semicircleClassicalLocation N i.rev| ≤ r)).card : ℝ) ≤
      5 * (N : ℝ) * r := by
  obtain ⟨hκ'_pos, hκ2_mem, _, hκ2N4, hN_pos, hrig2⟩ :=
    half_bulk_rigidity_setup hκ' hκN32 hrig
  let L : ℕ := Nat.floor (2 * (N : ℝ) * r)
  have hsub : Finset.univ.filter
      (fun x : Fin N ↦ |z x - semicircleClassicalLocation N i.rev| ≤ r) ⊆
      Finset.univ.filter (fun x : Fin N ↦ Int.natAbs ((x.val : ℤ) - (i.val : ℤ)) ≤ L) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hbx := smoothBump_mem_bulk hκ' (by linarith : 16 ≤ κ' * N) hz_mono
      hδκ hrκ hrig hi1 hi2 hx
    have hzi : |z i - semicircleClassicalLocation N i.rev| ≤ δ :=
      hrig i (by linarith [hi1, hκN32]) (by linarith [hi2, hκN32])
    have hzx_zi : |z x - z i| ≤ 2 * r := by
      have heq : z x - z i = (z x - semicircleClassicalLocation N i.rev) -
          (z i - semicircleClassicalLocation N i.rev) := by ring
      rw [heq]; linarith only [abs_sub (z x - semicircleClassicalLocation N i.rev)
        (z i - semicircleClassicalLocation N i.rev), hx, hzi, hδr]
    have hidx : idxDist x i ≤ 2 * (N : ℝ) * r := by
      by_cases hsep : 2 * (N : ℝ) * δ ≤ idxDist x i
      · have hbg := abs_sub_ge_idxDist_div_N hκ2_mem hκ2N4 hrig2
          (by linarith [hbx.1, hκN32]) (by linarith [hbx.2, hκN32])
          (by linarith [hi1, hκN32]) (by linarith [hi2, hκN32]) hsep
        have h1 : idxDist x i / (N : ℝ) ≤ 2 * r := hbg.trans hzx_zi
        exact (div_le_iff₀ hN_pos).mp h1 |>.trans_eq (by ring)
      · push Not at hsep; nlinarith [hδr, hN_pos]
    have hnat : (Int.natAbs ((x.val : ℤ) - (i.val : ℤ)) : ℝ) ≤ 2 * (N : ℝ) * r := by
      rw [← idxDist_eq_natAbs', idxDist_comm]; exact hidx
    exact Nat.le_floor hnat
  have hc1 : ((Finset.univ.filter
      (fun x : Fin N ↦ |z x - semicircleClassicalLocation N i.rev| ≤ r)).card : ℝ) ≤
      2 * (L : ℝ) + 1 := by
    exact_mod_cast (Finset.card_le_card hsub).trans (card_filter_natAbs_le i L)
  have hL_le : (L : ℝ) ≤ 2 * (N : ℝ) * r := Nat.floor_le (by linarith only [hNr])
  linarith only [hc1, hL_le, hNr]

private theorem sum_dysonRate_smoothBump_sub_sq_x_le {κ' : ℝ}
    (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2)) {N : ℕ} (hκN32 : 32 ≤ κ' * (N : ℝ))
    {z : Fin N → ℝ} (hz_sm : StrictMono z) {δ z₀ r₁ r₂ : ℝ}
    (hδκ : δ ≤ κ' / 32) (hr1 : 0 < r₁) (hr : r₁ < r₂) (hr2 : r₂ ≤ 1)
    (hNw : 1 ≤ (N : ℝ) * (r₂ - r₁)) (hδw : 8 * δ ≤ r₂ - r₁)
    (hrig : ∀ a : Fin N, (κ' / 4) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
      (a.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) →
      |z a - semicircleClassicalLocation N a.rev| ≤ δ)
    {x : Fin N} (hx1 : (κ' / 2) * (N : ℝ) ≤ (x.val : ℝ) + 1)
    (hx2 : (x.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ)) :
    ∑ y : Fin N, dysonRate z x y *
        (smoothBump z₀ r₁ r₂ (z x) - smoothBump z₀ r₁ r₂ (z y)) ^ 2 ≤
      (16 + 64 / κ' ^ 2) / (r₂ - r₁) := by
  set w : ℝ := r₂ - r₁
  have hw : 0 < w := by dsimp only [w]; linarith
  have hw1 : w ≤ 1 := by dsimp only [w]; linarith
  have hκ'_pos : 0 < κ' := hκ'.1
  have hκ2_mem : κ' / 2 ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith [hκ'.2]⟩
  have hκ2N16 : 16 ≤ (κ' / 2) * (N : ℝ) := by linarith only [hκN32]
  have hN_pos : (0 : ℝ) < N := by nlinarith [hκ'_pos, hκN32]
  have hrig2 : ∀ a : Fin N, ((κ' / 2) / 2) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
      (a.val : ℝ) + 1 ≤ (1 - (κ' / 2) / 2) * (N : ℝ) →
      |z a - semicircleClassicalLocation N a.rev| ≤ δ := fun a ha1 ha2 ↦
    hrig a (by linarith) (by linarith)
  let L : ℕ := Nat.floor ((N : ℝ) * w)
  have hL_le : (L : ℝ) ≤ (N : ℝ) * w := Nat.floor_le (by linarith only [hNw])
  have hL_pos : 1 ≤ L := Nat.le_floor (by exact_mod_cast hNw)
  have hL_rpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL_pos
  have hL_ge_half : (N : ℝ) * w / 2 ≤ (L : ℝ) := by
    have h1 : (1 : ℝ) ≤ L := by exact_mod_cast hL_pos
    linarith only [Nat.lt_floor_add_one ((N : ℝ) * w), h1]
  let isNear : Fin N → Prop := fun y ↦ Int.natAbs ((y.val : ℤ) - (x.val : ℤ)) ≤ L
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ isNear]
  have hnear : ∑ y ∈ Finset.univ.filter isNear, dysonRate z x y *
        (smoothBump z₀ r₁ r₂ (z x) - smoothBump z₀ r₁ r₂ (z y)) ^ 2 ≤ 12 / w := by
    have hpt : ∀ y ∈ Finset.univ.filter isNear, dysonRate z x y *
        (smoothBump z₀ r₁ r₂ (z x) - smoothBump z₀ r₁ r₂ (z y)) ^ 2 ≤
        4 / ((N : ℝ) * w ^ 2) := fun y _ ↦ by
      by_cases hxy : x = y
      · subst hxy; simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero]; positivity
      · rw [dysonRate_of_ne z hxy]
        have hlip := smoothBump_lip (z₀ := z₀) hr1 hr (z x) (z y)
        have hsq : (smoothBump z₀ r₁ r₂ (z x) - smoothBump z₀ r₁ r₂ (z y)) ^ 2 ≤
            (2 / w) ^ 2 * (z x - z y) ^ 2 := by
          rw [← sq_abs (smoothBump z₀ r₁ r₂ (z x) - smoothBump z₀ r₁ r₂ (z y)),
            ← sq_abs (z x - z y), ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
        have hzne : z x - z y ≠ 0 := sub_ne_zero.mpr (hz_sm.injective.ne hxy)
        calc ((N : ℝ) * (z x - z y) ^ 2)⁻¹ *
              (smoothBump z₀ r₁ r₂ (z x) - smoothBump z₀ r₁ r₂ (z y)) ^ 2
            ≤ ((N : ℝ) * (z x - z y) ^ 2)⁻¹ * ((2 / w) ^ 2 * (z x - z y) ^ 2) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = 4 / ((N : ℝ) * w ^ 2) := by field_simp [hN_pos.ne', hw.ne', hzne]; norm_num
    have hcard : ((Finset.univ.filter isNear).card : ℝ) ≤ 3 * (N : ℝ) * w := by
      have hc : ((Finset.univ.filter isNear).card : ℝ) ≤ 2 * (L : ℝ) + 1 := by
        dsimp only [isNear]; exact_mod_cast card_filter_natAbs_le x L
      linarith only [hc, hL_le, hNw]
    calc ∑ y ∈ Finset.univ.filter isNear, _
        ≤ ∑ _y ∈ Finset.univ.filter isNear, (4 / ((N : ℝ) * w ^ 2)) := Finset.sum_le_sum hpt
      _ = ((Finset.univ.filter isNear).card : ℝ) * (4 / ((N : ℝ) * w ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * (N : ℝ) * w) * (4 / ((N : ℝ) * w ^ 2)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 12 / w := by field_simp [hN_pos.ne', hw.ne']; norm_num
  have hfar : ∑ y ∈ Finset.univ.filter (fun y ↦ ¬ isNear y), dysonRate z x y *
        (smoothBump z₀ r₁ r₂ (z x) - smoothBump z₀ r₁ r₂ (z y)) ^ 2 ≤
      (4 + 64 / κ' ^ 2) / w := by
    have hfilt : Finset.univ.filter (fun y ↦ ¬ isNear y) =
        Finset.univ.filter (fun y : Fin N ↦ L < Int.natAbs ((y.val : ℤ) - (x.val : ℤ))) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, isNear, not_le]
    rw [hfilt]
    have hpt : ∀ y ∈ Finset.univ.filter
        (fun y : Fin N ↦ L < Int.natAbs ((y.val : ℤ) - (x.val : ℤ))),
        dysonRate z x y *
          (smoothBump z₀ r₁ r₂ (z x) - smoothBump z₀ r₁ r₂ (z y)) ^ 2 ≤
        dysonRate z x y := fun y _ ↦ by
      have hmx := smoothBump_mem_Icc z₀ r₁ r₂ (z x)
      have hmy := smoothBump_mem_Icc z₀ r₁ r₂ (z y)
      have hsq : (smoothBump z₀ r₁ r₂ (z x) - smoothBump z₀ r₁ r₂ (z y)) ^ 2 ≤ 1 := by
        nlinarith [hmx.1, hmx.2, hmy.1, hmy.2]
      exact (mul_le_mul_of_nonneg_left hsq (dysonRate_nonneg z x y)).trans_eq (mul_one _)
    have hr_far := sum_dysonRate_far_le_of_rigidity hκ2_mem hκ2N16 hz_sm.monotone
      (by linarith : δ ≤ (κ' / 2) / 8) hrig2 hx1 hx2 hL_pos
      (by nlinarith [hL_ge_half, hδw, hN_pos] : 2 * (N : ℝ) * δ ≤ (L : ℝ))
    have h1 : 2 * (N : ℝ) / (L : ℝ) ≤ 4 / w := by
      rw [div_le_div_iff₀ hL_rpos hw]; linarith only [hL_ge_half]
    have h2 : 16 / (κ' / 2) ^ 2 ≤ (64 / κ' ^ 2) / w := by
      have heq : 16 / (κ' / 2) ^ 2 = 64 / κ' ^ 2 := by field_simp [hκ'_pos.ne']; ring
      rw [heq, le_div_iff₀ hw]; nlinarith [show (0 : ℝ) ≤ 64 / κ' ^ 2 by positivity]
    calc ∑ y ∈ Finset.univ.filter _, _ ≤ ∑ y ∈ Finset.univ.filter _, dysonRate z x y :=
          Finset.sum_le_sum hpt
      _ ≤ 2 * (N : ℝ) / (L : ℝ) + 16 / (κ' / 2) ^ 2 := hr_far
      _ ≤ (4 + 64 / κ' ^ 2) / w := by linarith only [h1, h2, add_div (4 : ℝ) (64 / κ' ^ 2) w]
  have hsum : 12 / w + (4 + 64 / κ' ^ 2) / w = (16 + 64 / κ' ^ 2) / w := by ring
  linarith only [hnear, hfar, hsum]

/-- Cutoff Dirichlet-energy bound
`∑_x ∑_y dysonRate z x y * (φ(z x) - φ(z y))^2 ≤ C * N * r₂ / w`
for `φ = smoothBump (γ_i) r₁ r₂`. -/
theorem smoothBump_cutoff_dirichlet_sum_le {κ' : ℝ} (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {N : ℕ} (hκN32 : 32 ≤ κ' * (N : ℝ)) {z : Fin N → ℝ} (hz_sm : StrictMono z)
    {δ r₁ r₂ : ℝ} (hδκ : δ ≤ κ' / 32) (hr1 : 0 < r₁) (hr : r₁ < r₂)
    (hr2κ : r₂ ≤ κ' / 16) (hNw : 1 ≤ (N : ℝ) * (r₂ - r₁))
    (hδw : 8 * δ ≤ r₂ - r₁)
    (hrig : ∀ a : Fin N, (κ' / 4) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
      (a.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) →
      |z a - semicircleClassicalLocation N a.rev| ≤ δ)
    {i : Fin N} (hi1 : κ' * (N : ℝ) ≤ (i.val : ℝ) + 1)
    (hi2 : (i.val : ℝ) + 1 ≤ (1 - κ') * (N : ℝ)) :
    let z₀ := semicircleClassicalLocation N i.rev
    let φ := smoothBump z₀ r₁ r₂
    ∑ x : Fin N, ∑ y : Fin N, dysonRate z x y * (φ (z x) - φ (z y)) ^ 2 ≤
      10 * (16 + 64 / κ' ^ 2) * (N : ℝ) * r₂ / (r₂ - r₁) := by
  intro z₀ φ
  have hκ'_pos : 0 < κ' := hκ'.1
  have hw : 0 < r₂ - r₁ := by linarith
  have hN_pos : (0 : ℝ) < N := by nlinarith [hκ'_pos, hκN32]
  let S₂ := Finset.univ.filter (fun a : Fin N ↦ |z a - z₀| ≤ r₂)
  have hcard : (S₂.card : ℝ) ≤ 5 * (N : ℝ) * r₂ :=
    smoothBump_support_card_le hκ' hκN32 hz_sm.monotone hδκ hr2κ (by linarith)
      (by nlinarith [hNw, hr1, hN_pos]) hrig hi1 hi2
  have hpt_split : ∀ x y : Fin N, dysonRate z x y * (φ (z x) - φ (z y)) ^ 2 ≤
      (if x ∈ S₂ then dysonRate z x y * (φ (z x) - φ (z y)) ^ 2 else 0) +
      (if y ∈ S₂ then dysonRate z x y * (φ (z x) - φ (z y)) ^ 2 else 0) := fun x y ↦ by
    have hnn : 0 ≤ dysonRate z x y * (φ (z x) - φ (z y)) ^ 2 :=
      mul_nonneg (dysonRate_nonneg z x y) (sq_nonneg _)
    by_cases hx : x ∈ S₂ <;> by_cases hy : y ∈ S₂
    · simp only [hx, hy, ↓reduceIte]; linarith
    · simp only [hx, hy, ↓reduceIte, add_zero, le_rfl]
    · simp only [hx, hy, ↓reduceIte, zero_add, le_rfl]
    · simp only [hx, hy, ↓reduceIte, add_zero]
      have hx' : r₂ ≤ |z x - z₀| := by
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx; exact hx.le
      have hy' : r₂ ≤ |z y - z₀| := by
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hy; exact hy.le
      dsimp only [φ]
      rw [smoothBump_of_le_abs hr hx', smoothBump_of_le_abs hr hy', sub_self,
        zero_pow (by norm_num : 2 ≠ 0), mul_zero]
  have hfirst : ∑ x : Fin N, ∑ y : Fin N,
        (if x ∈ S₂ then dysonRate z x y * (φ (z x) - φ (z y)) ^ 2 else 0) =
      ∑ x ∈ S₂, ∑ y : Fin N, dysonRate z x y * (φ (z x) - φ (z y)) ^ 2 := by
    have h1 : ∀ x : Fin N,
        (∑ y : Fin N, if x ∈ S₂ then dysonRate z x y * (φ (z x) - φ (z y)) ^ 2 else 0) =
        if x ∈ S₂ then ∑ y : Fin N, dysonRate z x y * (φ (z x) - φ (z y)) ^ 2 else 0 :=
      fun x ↦ by split_ifs <;> simp
    simp_rw [h1, ← Finset.sum_filter]
    congr 1; ext x; simp
  have hsymm : ∑ x : Fin N, ∑ y : Fin N,
        (if y ∈ S₂ then dysonRate z x y * (φ (z x) - φ (z y)) ^ 2 else 0) =
      ∑ x ∈ S₂, ∑ y : Fin N, dysonRate z x y * (φ (z x) - φ (z y)) ^ 2 := by
    rw [Finset.sum_comm]
    calc ∑ y : Fin N, ∑ x : Fin N,
          (if y ∈ S₂ then dysonRate z x y * (φ (z x) - φ (z y)) ^ 2 else 0)
        = ∑ y : Fin N, ∑ x : Fin N,
          (if y ∈ S₂ then dysonRate z y x * (φ (z y) - φ (z x)) ^ 2 else 0) :=
          Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by
            split_ifs
            · rw [dysonRate_symm z x y]; ring
            · rfl
      _ = ∑ x ∈ S₂, ∑ y : Fin N, dysonRate z x y * (φ (z x) - φ (z y)) ^ 2 := hfirst
  have hsum_le : ∑ x ∈ S₂, ∑ y : Fin N, dysonRate z x y * (φ (z x) - φ (z y)) ^ 2 ≤
      5 * (16 + 64 / κ' ^ 2) * (N : ℝ) * r₂ / (r₂ - r₁) := by
    calc ∑ x ∈ S₂, ∑ y : Fin N, dysonRate z x y * (φ (z x) - φ (z y)) ^ 2
        ≤ ∑ _x ∈ S₂, ((16 + 64 / κ' ^ 2) / (r₂ - r₁)) := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          have hbx := smoothBump_mem_bulk hκ' (by linarith : 16 ≤ κ' * N)
            hz_sm.monotone hδκ hr2κ
            hrig hi1 hi2 (Finset.mem_filter.mp hx).2
          exact sum_dysonRate_smoothBump_sub_sq_x_le hκ' hκN32 hz_sm hδκ hr1 hr
            (by linarith [hκ'.2]) hNw hδw hrig hbx.1 hbx.2
      _ = (S₂.card : ℝ) * ((16 + 64 / κ' ^ 2) / (r₂ - r₁)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (5 * (N : ℝ) * r₂) * ((16 + 64 / κ' ^ 2) / (r₂ - r₁)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 5 * (16 + 64 / κ' ^ 2) * (N : ℝ) * r₂ / (r₂ - r₁) := by ring
  calc ∑ x : Fin N, ∑ y : Fin N, dysonRate z x y * (φ (z x) - φ (z y)) ^ 2
      ≤ ∑ x : Fin N, ∑ y : Fin N,
          ((if x ∈ S₂ then dysonRate z x y * (φ (z x) - φ (z y)) ^ 2 else 0) +
           (if y ∈ S₂ then dysonRate z x y * (φ (z x) - φ (z y)) ^ 2 else 0)) :=
        Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hpt_split x y
    _ = 2 * ∑ x ∈ S₂, ∑ y : Fin N, dysonRate z x y * (φ (z x) - φ (z y)) ^ 2 := by
        simp_rw [Finset.sum_add_distrib]; rw [hfirst, hsymm]; ring
    _ ≤ 2 * (5 * (16 + 64 / κ' ^ 2) * (N : ℝ) * r₂ / (r₂ - r₁)) :=
        mul_le_mul_of_nonneg_left hsum_le (by norm_num)
    _ = 10 * (16 + 64 / κ' ^ 2) * (N : ℝ) * r₂ / (r₂ - r₁) := by ring

/-- Nonlocal truncation energy bound for De Giorgi steps: bounds the cutoff-commutator term
`∑_x ∑_y B_{xy} (φ_x - φ_y)^2 q₂(x) q₂(y)` using the previous-level localized `L^2`
norm on `S₃ = {x | |z x - γ_i| ≤ r₃}` and the weighted `L^1` tail of `q₁`. -/
theorem smoothBump_trunc_nonlocal_le {κ' : ℝ} (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {N : ℕ} (hκN32 : 32 ≤ κ' * (N : ℝ)) {z : Fin N → ℝ} (hz_sm : StrictMono z)
    {δ r₁ r₂ r₃ d : ℝ} (hδκ : δ ≤ κ' / 32) (hr1 : 0 < r₁) (hr12 : r₁ < r₂)
    (hr23 : r₂ < r₃) (hr3d : r₃ ≤ d) (hr3κ : r₃ ≤ κ' / 16)
    (hNw : 1 ≤ (N : ℝ) * (r₂ - r₁)) (hδw : 8 * δ ≤ r₂ - r₁)
    (hrig : ∀ a : Fin N, (κ' / 4) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
      (a.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) →
      |z a - semicircleClassicalLocation N a.rev| ≤ δ)
    {i : Fin N} (hi1 : κ' * (N : ℝ) ≤ (i.val : ℝ) + 1)
    (hi2 : (i.val : ℝ) + 1 ≤ (1 - κ') * (N : ℝ))
    {v : Fin N → ℝ} {lam₁ lam₂ : ℝ} (hlam : lam₁ < lam₂) :
    let z₀ := semicircleClassicalLocation N i.rev
    let φ := smoothBump z₀ r₁ r₂
    let q₁ : Fin N → ℝ := fun x ↦ max (v x - lam₁) 0
    let q₂ : Fin N → ℝ := fun x ↦ max (v x - lam₂) 0
    let S₃ := Finset.univ.filter (fun x : Fin N ↦ |z x - z₀| ≤ r₃)
    ∑ x : Fin N, ∑ y : Fin N,
        dysonRate z x y * (φ (z x) - φ (z y)) ^ 2 * (q₂ x * q₂ y) ≤
      ((16 + 64 / κ' ^ 2) / (r₂ - r₁) +
        4 * (∑ y : Fin N, polyWeight z₀ d (z y) * q₁ y) /
          ((N : ℝ) * (r₃ - r₂) ^ 2 * (lam₂ - lam₁))) *
      ∑ x ∈ S₃, q₁ x ^ 2 := by
  intro z₀ φ q₁ q₂ S₃
  have hκ'_pos : 0 < κ' := hκ'.1
  have hN_pos : (0 : ℝ) < N := by nlinarith [hκ'_pos, hκN32]
  have hw23 : 0 < r₃ - r₂ := by linarith
  have hΔlam : 0 < lam₂ - lam₁ := by linarith
  have hd_pos : 0 < d := by linarith
  have hq1_nn : ∀ a, 0 ≤ q₁ a := fun a ↦ le_max_right _ _
  have hq2_nn : ∀ a, 0 ≤ q₂ a := fun a ↦ le_max_right _ _
  have hq2_le_q1 : ∀ a, q₂ a ≤ q₁ a := fun a ↦ max_le_max_right 0 (by linarith)
  have hq2_sq : ∀ a, q₂ a ≤ q₁ a ^ 2 / (lam₂ - lam₁) := fun a ↦ by
    by_cases hv : lam₂ ≤ v a
    · have h1 : q₂ a = v a - lam₂ := max_eq_left (by linarith)
      have h2 : q₁ a = v a - lam₁ := max_eq_left (by linarith)
      rw [h1, h2, le_div_iff₀ hΔlam]; nlinarith
    · push Not at hv
      have h1 : q₂ a = 0 := max_eq_right (by linarith)
      rw [h1]; exact div_nonneg (sq_nonneg _) hΔlam.le
  let P : Fin N → Fin N → ℝ := fun x y ↦
    dysonRate z x y * (φ (z x) - φ (z y)) ^ 2 * (q₂ x * q₂ y)
  have hP_symm : ∀ x y, P x y = P y x := fun x y ↦ by
    dsimp only [P]; rw [dysonRate_symm z x y]; ring
  have hsplit : ∑ x : Fin N, ∑ y : Fin N, P x y =
      (∑ x ∈ S₃, ∑ y ∈ S₃, P x y) +
        2 * (∑ x ∈ S₃, ∑ y ∈ Finset.univ \ S₃, P x y) := by
    have hrow : ∀ x : Fin N, ∑ y : Fin N, P x y =
        (∑ y ∈ S₃, P x y) + ∑ y ∈ Finset.univ \ S₃, P x y := fun x ↦ by
      rw [← Finset.sum_union (Finset.disjoint_sdiff (s := S₃) (t := Finset.univ)),
        Finset.union_sdiff_of_subset (Finset.subset_univ S₃)]
    have hout_zero : ∑ x ∈ Finset.univ \ S₃, ∑ y ∈ Finset.univ \ S₃, P x y = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y hy ↦ ?_
      have hx' : r₂ ≤ |z x - z₀| := by
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S₃, Finset.mem_filter,
          not_le] at hx
        linarith
      have hy' : r₂ ≤ |z y - z₀| := by
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S₃, Finset.mem_filter,
          not_le] at hy
        linarith
      dsimp only [P, φ]
      rw [smoothBump_of_le_abs hr12 hx', smoothBump_of_le_abs hr12 hy', sub_self,
        zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul]
    have hcross : ∑ x ∈ Finset.univ \ S₃, ∑ y ∈ S₃, P x y =
        ∑ x ∈ S₃, ∑ y ∈ Finset.univ \ S₃, P x y := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ hP_symm y x
    have hall : ∑ x : Fin N, ∑ y : Fin N, P x y =
        (∑ x ∈ S₃, ∑ y : Fin N, P x y) +
          ∑ x ∈ Finset.univ \ S₃, ∑ y : Fin N, P x y := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff (s := S₃) (t := Finset.univ)),
        Finset.union_sdiff_of_subset (Finset.subset_univ S₃)]
    rw [hall]; simp_rw [hrow, Finset.sum_add_distrib]; rw [hcross, hout_zero]; ring
  have hinner : ∑ x ∈ S₃, ∑ y ∈ S₃, P x y ≤
      ((16 + 64 / κ' ^ 2) / (r₂ - r₁)) * ∑ x ∈ S₃, q₁ x ^ 2 := by
    have ham : ∀ x y : Fin N, P x y ≤
        dysonRate z x y * (φ (z x) - φ (z y)) ^ 2 *
          ((q₁ x ^ 2 + q₁ y ^ 2) / 2) := fun x y ↦ by
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (dysonRate_nonneg z x y) (sq_nonneg _))
      have h1 : q₂ x * q₂ y ≤ q₁ x * q₁ y :=
        mul_le_mul (hq2_le_q1 x) (hq2_le_q1 y) (hq2_nn y) (hq1_nn x)
      nlinarith [sq_nonneg (q₁ x - q₁ y)]
    have hsymm2 : ∑ x ∈ S₃, ∑ y ∈ S₃,
          dysonRate z x y * (φ (z x) - φ (z y)) ^ 2 * ((q₁ x ^ 2 + q₁ y ^ 2) / 2) =
        ∑ x ∈ S₃,
          (∑ y ∈ S₃, dysonRate z x y * (φ (z x) - φ (z y)) ^ 2) * q₁ x ^ 2 := by
      have hsp : ∑ x ∈ S₃, ∑ y ∈ S₃,
            dysonRate z x y * (φ (z x) - φ (z y)) ^ 2 * ((q₁ x ^ 2 + q₁ y ^ 2) / 2) =
          (1 / 2 : ℝ) * ∑ x ∈ S₃, ∑ y ∈ S₃,
              dysonRate z x y * (φ (z x) - φ (z y)) ^ 2 * q₁ x ^ 2 +
          (1 / 2 : ℝ) * ∑ x ∈ S₃, ∑ y ∈ S₃,
              dysonRate z x y * (φ (z x) - φ (z y)) ^ 2 * q₁ y ^ 2 := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have hsw : ∑ x ∈ S₃, ∑ y ∈ S₃,
            dysonRate z x y * (φ (z x) - φ (z y)) ^ 2 * q₁ y ^ 2 =
          ∑ x ∈ S₃, ∑ y ∈ S₃,
            dysonRate z x y * (φ (z x) - φ (z y)) ^ 2 * q₁ x ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
          rw [dysonRate_symm z y x]; ring
      rw [hsp, hsw]; simp_rw [Finset.sum_mul]; ring
    calc ∑ x ∈ S₃, ∑ y ∈ S₃, P x y
        ≤ ∑ x ∈ S₃, ∑ y ∈ S₃,
            dysonRate z x y * (φ (z x) - φ (z y)) ^ 2 * ((q₁ x ^ 2 + q₁ y ^ 2) / 2) :=
          Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ham x y
      _ = ∑ x ∈ S₃,
          (∑ y ∈ S₃, dysonRate z x y * (φ (z x) - φ (z y)) ^ 2) * q₁ x ^ 2 := hsymm2
      _ ≤ ∑ x ∈ S₃, ((16 + 64 / κ' ^ 2) / (r₂ - r₁)) * q₁ x ^ 2 := by
          refine Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hbx := smoothBump_mem_bulk hκ' (by linarith : 16 ≤ κ' * N)
            hz_sm.monotone hδκ hr3κ
            hrig hi1 hi2 (Finset.mem_filter.mp hx).2
          exact (Finset.sum_le_univ_sum_of_nonneg fun y ↦
            mul_nonneg (dysonRate_nonneg z x y) (sq_nonneg _)).trans
            (sum_dysonRate_smoothBump_sub_sq_x_le hκ' hκN32 hz_sm hδκ hr1 hr12
              (by linarith [hκ'.2]) hNw hδw hrig hbx.1 hbx.2)
      _ = ((16 + 64 / κ' ^ 2) / (r₂ - r₁)) * ∑ x ∈ S₃, q₁ x ^ 2 :=
          (Finset.mul_sum _ _ _).symm
  have houter : ∑ x ∈ S₃, ∑ y ∈ Finset.univ \ S₃, P x y ≤
      (2 * (∑ y : Fin N, polyWeight z₀ d (z y) * q₁ y) /
        ((N : ℝ) * (r₃ - r₂) ^ 2 * (lam₂ - lam₁))) * ∑ x ∈ S₃, q₁ x ^ 2 := by
    have hpt : ∀ x ∈ S₃, ∀ y ∈ Finset.univ \ S₃, P x y ≤
        (2 / ((N : ℝ) * (r₃ - r₂) ^ 2 * (lam₂ - lam₁))) *
          q₁ x ^ 2 * (polyWeight z₀ d (z y) * q₁ y) := fun x _ y hy ↦ by
      have hy_gt : r₃ < |z y - z₀| := by
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S₃, Finset.mem_filter,
          not_le] at hy
        exact hy
      by_cases hx2 : |z x - z₀| ≤ r₂
      · have hne : x ≠ y := fun h ↦ by subst h; linarith
        have hgap1 : r₃ - r₂ ≤ |z x - z y| := by
          have heq : z y - z₀ = (z y - z x) + (z x - z₀) := by ring
          have htri : |z y - z₀| ≤ |z x - z y| + |z x - z₀| := by
            rw [abs_sub_comm (z x) (z y)]; exact heq ▸ abs_add_le _ _
          linarith only [htri, hx2, hy_gt]
        have hgap2 : ((r₃ - r₂) / r₃) * |z y - z₀| ≤ |z x - z y| := by
          have heq : z y - z₀ = (z y - z x) + (z x - z₀) := by ring
          have htri : |z y - z₀| ≤ |z x - z y| + |z x - z₀| := by
            rw [abs_sub_comm (z x) (z y)]; exact heq ▸ abs_add_le _ _
          have hr3_pos : 0 < r₃ := by linarith
          have h1 : (r₂ / r₃) * |z y - z₀| ≥ r₂ := by
            rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ hr3_pos]; nlinarith [hr1, hr12, hy_gt]
          have h2 : |z y - z₀| - (r₂ / r₃) * |z y - z₀| =
              ((r₃ - r₂) / r₃) * |z y - z₀| := by
            field_simp [hr3_pos.ne']
          linarith only [htri, hx2, h1, h2]
        have hsq : ((r₃ - r₂) ^ 2 / 2) * (1 + ((z y - z₀) / d) ^ 2) ≤ (z x - z y) ^ 2 := by
          have hr3_pos : 0 < r₃ := by linarith
          have h1 : (r₃ - r₂) ^ 2 ≤ (z x - z y) ^ 2 := by
            rw [← sq_abs (z x - z y)]; exact pow_le_pow_left₀ hw23.le hgap1 2
          have h2 : (((r₃ - r₂) / r₃) * |z y - z₀|) ^ 2 ≤ (z x - z y) ^ 2 := by
            rw [← sq_abs (z x - z y)]; exact pow_le_pow_left₀ (by positivity) hgap2 2
          have h3 : ((z y - z₀) / d) ^ 2 ≤ ((z y - z₀) / r₃) ^ 2 := by
            rw [div_pow, div_pow]
            exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hr3_pos)
              (pow_le_pow_left₀ hr3_pos.le hr3d 2)
          have hrew : (((r₃ - r₂) / r₃) * |z y - z₀|) ^ 2 =
              (r₃ - r₂) ^ 2 * ((z y - z₀) / r₃) ^ 2 := by
            rw [mul_pow, div_pow, div_pow, sq_abs]; ring
          rw [hrew] at h2
          nlinarith [sq_nonneg (r₃ - r₂), h1, h2, h3]
        have hB : dysonRate z x y ≤
            (2 / ((N : ℝ) * (r₃ - r₂) ^ 2)) * polyWeight z₀ d (z y) := by
          rw [dysonRate_of_ne z hne]
          have hw_eq : polyWeight z₀ d (z y) = (1 + ((z y - z₀) / d) ^ 2)⁻¹ := rfl
          rw [hw_eq]
          have hpos : 0 < (N : ℝ) * (((r₃ - r₂) ^ 2 / 2) * (1 + ((z y - z₀) / d) ^ 2)) := by
            positivity
          calc ((N : ℝ) * (z x - z y) ^ 2)⁻¹
              ≤ ((N : ℝ) * (((r₃ - r₂) ^ 2 / 2) * (1 + ((z y - z₀) / d) ^ 2)))⁻¹ :=
                inv_anti₀ hpos (mul_le_mul_of_nonneg_left hsq hN_pos.le)
            _ = (2 / ((N : ℝ) * (r₃ - r₂) ^ 2)) * (1 + ((z y - z₀) / d) ^ 2)⁻¹ := by
                field_simp [hN_pos.ne', hw23.ne',
                  (show 0 < 1 + ((z y - z₀) / d) ^ 2 by positivity).ne']
        have hφ2 : (φ (z x) - φ (z y)) ^ 2 ≤ 1 := by
          have hmx := smoothBump_mem_Icc z₀ r₁ r₂ (z x)
          have hmy := smoothBump_mem_Icc z₀ r₁ r₂ (z y)
          nlinarith [hmx.1, hmx.2, hmy.1, hmy.2]
        calc P x y ≤ dysonRate z x y * 1 * (q₂ x * q₂ y) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hφ2 (dysonRate_nonneg z x y))
                (mul_nonneg (hq2_nn x) (hq2_nn y))
          _ = dysonRate z x y * (q₂ x * q₂ y) := by rw [mul_one]
          _ ≤ ((2 / ((N : ℝ) * (r₃ - r₂) ^ 2)) * polyWeight z₀ d (z y)) *
                ((q₁ x ^ 2 / (lam₂ - lam₁)) * q₁ y) :=
              mul_le_mul hB (mul_le_mul (hq2_sq x) (hq2_le_q1 y) (hq2_nn y)
                (div_nonneg (sq_nonneg _) hΔlam.le)) (mul_nonneg (hq2_nn x) (hq2_nn y))
                (mul_nonneg (by positivity) (polyWeight_pos z₀ d (z y)).le)
          _ = (2 / ((N : ℝ) * (r₃ - r₂) ^ 2 * (lam₂ - lam₁))) *
                q₁ x ^ 2 * (polyWeight z₀ d (z y) * q₁ y) := by
                field_simp [hN_pos.ne', hw23.ne', hΔlam.ne']
      · push Not at hx2
        dsimp only [P, φ]
        rw [smoothBump_of_le_abs hr12 hx2.le,
          smoothBump_of_le_abs hr12 (by linarith : r₂ ≤ |z y - z₀|),
          sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul]
        exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
          (mul_nonneg (polyWeight_pos z₀ d (z y)).le (hq1_nn y))
    calc ∑ x ∈ S₃, ∑ y ∈ Finset.univ \ S₃, P x y
        ≤ ∑ x ∈ S₃, ∑ y ∈ Finset.univ \ S₃,
            (2 / ((N : ℝ) * (r₃ - r₂) ^ 2 * (lam₂ - lam₁))) *
              q₁ x ^ 2 * (polyWeight z₀ d (z y) * q₁ y) :=
          Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ hpt x hx y hy
      _ ≤ ∑ x ∈ S₃, ∑ y : Fin N,
            (2 / ((N : ℝ) * (r₃ - r₂) ^ 2 * (lam₂ - lam₁))) *
              q₁ x ^ 2 * (polyWeight z₀ d (z y) * q₁ y) :=
          Finset.sum_le_sum fun x _ ↦ Finset.sum_le_univ_sum_of_nonneg fun y ↦
            mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
              (mul_nonneg (polyWeight_pos z₀ d (z y)).le (hq1_nn y))
      _ = (2 * (∑ y : Fin N, polyWeight z₀ d (z y) * q₁ y) /
            ((N : ℝ) * (r₃ - r₂) ^ 2 * (lam₂ - lam₁))) * ∑ x ∈ S₃, q₁ x ^ 2 := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]; ring
  rw [hsplit]
  have hrhs : ((16 + 64 / κ' ^ 2) / (r₂ - r₁) +
        4 * (∑ y : Fin N, polyWeight z₀ d (z y) * q₁ y) /
          ((N : ℝ) * (r₃ - r₂) ^ 2 * (lam₂ - lam₁))) * ∑ x ∈ S₃, q₁ x ^ 2 =
      ((16 + 64 / κ' ^ 2) / (r₂ - r₁)) * ∑ x ∈ S₃, q₁ x ^ 2 +
      2 * ((2 * (∑ y : Fin N, polyWeight z₀ d (z y) * q₁ y) /
        ((N : ℝ) * (r₃ - r₂) ^ 2 * (lam₂ - lam₁))) *
        ∑ x ∈ S₃, q₁ x ^ 2) := by ring
  linarith only [hinner, houter, hrhs]

end SmoothBumpEstimates

/-! ### Section 3: Bulk spectral-ball and near-pair smooth-bump helpers -/

section SmoothBumpDriftHelpers

/-- Spectral near-ball cardinality bound around a `(κ' / 2)`-bulk site `x`. -/
theorem bulk_card_spNear_le {κ' : ℝ} (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {N : ℕ} (hκN32 : 32 ≤ κ' * (N : ℝ)) {z : Fin N → ℝ} (hz_mono : Monotone z)
    {δ w : ℝ} (hδκ : δ ≤ κ' / 32) (hw : 0 < w) (hNw : 1 ≤ (N : ℝ) * w)
    (hδw : 8 * δ ≤ w)
    (hrig : ∀ a : Fin N, (κ' / 4) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
      (a.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) →
      |z a - semicircleClassicalLocation N a.rev| ≤ δ)
    {x : Fin N} (hx1 : (κ' / 2) * (N : ℝ) ≤ (x.val : ℝ) + 1)
    (hx2 : (x.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ)) :
    ((Finset.univ.filter (fun y : Fin N ↦ x ≠ y ∧ |z x - z y| ≤ w)).card : ℝ) ≤
      (3 + 8 / κ') * (N : ℝ) * w := by
  obtain ⟨hκ'_pos, hκ2_mem, hκ2N16, hκ2N4, hN_pos, hrig2⟩ :=
    half_bulk_rigidity_setup hκ' hκN32 hrig
  by_cases hw_sm : w < κ' / 8
  · let L : ℕ := Nat.floor ((N : ℝ) * w)
    have hL_le : (L : ℝ) ≤ (N : ℝ) * w := Nat.floor_le (by linarith only [hNw])
    have hsub : Finset.univ.filter (fun y : Fin N ↦ x ≠ y ∧ |z x - z y| ≤ w) ⊆
        Finset.univ.filter
          (fun y : Fin N ↦ Int.natAbs ((y.val : ℤ) - (x.val : ℤ)) ≤ L) := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      by_contra hgt; push Not at hgt
      have hdist_gt : (N : ℝ) * w < idxDist x y :=
        lt_of_lt_of_le (Nat.lt_floor_add_one _)
          (by rw [idxDist_eq_natAbs']; exact_mod_cast Nat.succ_le_of_lt hgt)
      by_cases hyb : (κ' / 4) * (N : ℝ) ≤ (y.val : ℝ) + 1 ∧
          (y.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ)
      · have hsep : 2 * (N : ℝ) * δ ≤ idxDist x y := by nlinarith [hδw, hdist_gt, hN_pos, hw]
        have hbg := abs_sub_ge_idxDist_div_N hκ2_mem hκ2N4 hrig2
          (by linarith [hx1, hκN32]) (by linarith [hx2, hκN32])
          (by rw [show (κ' / 2) / 2 = κ' / 4 by ring]; exact hyb.1)
          (by rw [show 1 - (κ' / 2) / 2 = 1 - κ' / 4 by ring]; exact hyb.2) hsep
        have hgt_w : w < idxDist x y / (N : ℝ) :=
          (lt_div_iff₀ hN_pos).mpr (by linarith only [hdist_gt])
        linarith only [hbg, hgt_w, hy.2]
      · have hedge := abs_sub_ge_of_bulk_edge hκ2_mem hκ2N16 hz_mono
          (by linarith only [hδκ, hκ'_pos] : δ ≤ (κ' / 2) / 8) hrig2 (y := y) hx1 hx2
          (fun h ↦ hyb ⟨by rw [show κ' / 4 = (κ' / 2) / 2 by ring]; exact h.1,
            by rw [show 1 - κ' / 4 = 1 - (κ' / 2) / 2 by ring]; exact h.2⟩)
        linarith only [hedge, hw_sm, hy.2]
    have hc3 : ((Finset.univ.filter
        (fun y : Fin N ↦ x ≠ y ∧ |z x - z y| ≤ w)).card : ℝ) ≤
        2 * (L : ℝ) + 1 := by
      exact_mod_cast (Finset.card_le_card hsub).trans (card_filter_natAbs_le x L)
    nlinarith [hc3, hL_le, hNw, show (0 : ℝ) < 8 / κ' by positivity]
  · push Not at hw_sm
    have hle_N : ((Finset.univ.filter
        (fun y : Fin N ↦ x ≠ y ∧ |z x - z y| ≤ w)).card : ℝ) ≤
        (N : ℝ) := by
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
    have h1 : (1 : ℝ) ≤ (8 / κ') * w := by
      have h := mul_le_mul_of_nonneg_left hw_sm (show (0 : ℝ) ≤ 8 / κ' by positivity)
      rwa [show 8 / κ' * (κ' / 8) = 1 by field_simp [hκ'_pos.ne']] at h
    have hNw0 : 0 ≤ (N : ℝ) * w := mul_nonneg hN_pos.le hw.le
    exact hle_N.trans (by nlinarith [h1, hNw0, hN_pos])

/-- Spectral far principal-value bound around a `(κ' / 2)`-bulk site `x`, transferring from an
index-truncated principal-value bound. -/
theorem bulk_pv_spFar_le {κ' : ℝ} (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {N : ℕ} (hκN32 : 32 ≤ κ' * (N : ℝ)) {z : Fin N → ℝ} (hz_mono : Monotone z)
    {δ w C_pv : ℝ} (hδκ : δ ≤ κ' / 32) (hw : 0 < w) (hNw : 1 ≤ (N : ℝ) * w)
    (hδw : 8 * δ ≤ w)
    (hrig : ∀ a : Fin N, (κ' / 4) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
      (a.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) →
      |z a - semicircleClassicalLocation N a.rev| ≤ δ)
    {x : Fin N} (hx1 : (κ' / 2) * (N : ℝ) ≤ (x.val : ℝ) + 1)
    (hx2 : (x.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ))
    (hpv_x : |(N : ℝ)⁻¹ * ∑ y ∈ Finset.univ.filter
      (fun y : Fin N ↦ Nat.floor ((N : ℝ) * w) < Int.natAbs ((y.val : ℤ) - (x.val : ℤ))),
      (z x - z y)⁻¹| ≤ C_pv) :
    |(N : ℝ)⁻¹ * ∑ y ∈ Finset.univ.filter (fun y : Fin N ↦ x ≠ y ∧ w < |z x - z y|),
      (z x - z y)⁻¹| ≤ C_pv + 3 + 8 / κ' := by
  obtain ⟨hκ'_pos, hκ2_mem, hκ2N16, hκ2N4, hN_pos, hrig2⟩ :=
    half_bulk_rigidity_setup hκ' hκN32 hrig
  let L : ℕ := Nat.floor ((N : ℝ) * w)
  have hL_le : (L : ℝ) ≤ (N : ℝ) * w := Nat.floor_le (by linarith only [hNw])
  let Ssp := Finset.univ.filter (fun y : Fin N ↦ x ≠ y ∧ w < |z x - z y|)
  let Sidx := Finset.univ.filter (fun y : Fin N ↦ L < Int.natAbs ((y.val : ℤ) - (x.val : ℤ)))
  have hdiff_1 : (N : ℝ)⁻¹ * ∑ y ∈ Ssp \ Sidx, |(z x - z y)⁻¹| ≤ 3 := by
    have hsub : Ssp \ Sidx ⊆ Finset.univ.filter
        (fun y : Fin N ↦ Int.natAbs ((y.val : ℤ) - (x.val : ℤ)) ≤ L) := by
      intro y hy
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Ssp, Sidx, not_lt] at hy ⊢
      exact hy.2
    have hcard : ((Ssp \ Sidx).card : ℝ) ≤ 3 * (N : ℝ) * w := by
      have hc : ((Ssp \ Sidx).card : ℝ) ≤ 2 * (L : ℝ) + 1 := by
        exact_mod_cast (Finset.card_le_card hsub).trans (card_filter_natAbs_le x L)
      linarith only [hc, hL_le, hNw]
    have hpt : ∀ y ∈ Ssp \ Sidx, |(z x - z y)⁻¹| ≤ w⁻¹ := fun y hy ↦ by
      rw [abs_inv]; exact inv_anti₀ hw (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2.2.le
    calc (N : ℝ)⁻¹ * ∑ y ∈ Ssp \ Sidx, |(z x - z y)⁻¹|
        ≤ (N : ℝ)⁻¹ * ∑ _y ∈ Ssp \ Sidx, w⁻¹ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
      _ = (N : ℝ)⁻¹ * ((Ssp \ Sidx).card : ℝ) * w⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ (N : ℝ)⁻¹ * (3 * (N : ℝ) * w) * w⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcard (by positivity)) (by positivity)
      _ = 3 := by field_simp [hN_pos.ne', hw.ne']
  have hdiff_2 : (N : ℝ)⁻¹ * ∑ y ∈ Sidx \ Ssp, |(z x - z y)⁻¹| ≤ 8 / κ' := by
    have hpt : ∀ y ∈ Sidx \ Ssp, |(z x - z y)⁻¹| ≤ 8 / κ' := fun y hy ↦ by
      have hy1 : L < Int.natAbs ((y.val : ℤ) - (x.val : ℤ)) :=
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2
      have hy2 : ¬ (x ≠ y ∧ w < |z x - z y|) := fun h ↦
        (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)
      have hne : x ≠ y := fun h ↦ by subst h; simp at hy1
      have hle_w : |z x - z y| ≤ w := by
        by_contra hgt; push Not at hgt; exact hy2 ⟨hne, hgt⟩
      have hdist_gt : (N : ℝ) * w < idxDist x y :=
        lt_of_lt_of_le (Nat.lt_floor_add_one _)
          (by rw [idxDist_eq_natAbs']; exact_mod_cast Nat.succ_le_of_lt hy1)
      have hnot_bulk : ¬ ((κ' / 4) * (N : ℝ) ≤ (y.val : ℝ) + 1 ∧
          (y.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ)) := by
        intro hyb
        have hsep : 2 * (N : ℝ) * δ ≤ idxDist x y := by nlinarith [hδw, hdist_gt, hN_pos, hw]
        have hbg := abs_sub_ge_idxDist_div_N hκ2_mem hκ2N4 hrig2
          (by linarith [hx1, hκN32]) (by linarith [hx2, hκN32])
          (by rw [show (κ' / 2) / 2 = κ' / 4 by ring]; exact hyb.1)
          (by rw [show 1 - (κ' / 2) / 2 = 1 - κ' / 4 by ring]; exact hyb.2) hsep
        have hgt_w : w < idxDist x y / (N : ℝ) :=
          (lt_div_iff₀ hN_pos).mpr (by linarith only [hdist_gt])
        linarith only [hbg, hgt_w, hle_w]
      have hedge := abs_sub_ge_of_bulk_edge hκ2_mem hκ2N16 hz_mono
        (by linarith : δ ≤ (κ' / 2) / 8) hrig2 (y := y) hx1 hx2
        (fun h ↦ hnot_bulk ⟨by rw [show κ' / 4 = (κ' / 2) / 2 by ring]; exact h.1,
          by rw [show 1 - κ' / 4 = 1 - (κ' / 2) / 2 by ring]; exact h.2⟩)
      rw [abs_inv]
      calc |z x - z y|⁻¹ ≤ ((κ' / 2) / 4)⁻¹ := inv_anti₀ (by positivity) hedge
        _ = 8 / κ' := by field_simp [hκ'_pos.ne']; ring
    have hcard : ((Sidx \ Ssp).card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Finset.card_le_univ (Sidx \ Ssp)).trans_eq (Fintype.card_fin N)
    calc (N : ℝ)⁻¹ * ∑ y ∈ Sidx \ Ssp, |(z x - z y)⁻¹|
        ≤ (N : ℝ)⁻¹ * ∑ _y ∈ Sidx \ Ssp, (8 / κ') :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
      _ = (N : ℝ)⁻¹ * ((Sidx \ Ssp).card : ℝ) * (8 / κ') := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ (N : ℝ)⁻¹ * (N : ℝ) * (8 / κ') :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcard (by positivity)) (by positivity)
      _ = 8 / κ' := by field_simp [hN_pos.ne']
  have hsp_eq : ∑ y ∈ Ssp, (z x - z y)⁻¹ =
      (∑ y ∈ Sidx, (z x - z y)⁻¹) + (∑ y ∈ Ssp \ Sidx, (z x - z y)⁻¹) -
      (∑ y ∈ Sidx \ Ssp, (z x - z y)⁻¹) := by
    have h1 := Finset.sum_sdiff (f := fun y ↦ (z x - z y)⁻¹)
      (Finset.inter_subset_left (s₁ := Ssp) (s₂ := Sidx))
    have h2 := Finset.sum_sdiff (f := fun y ↦ (z x - z y)⁻¹)
      (Finset.inter_subset_left (s₁ := Sidx) (s₂ := Ssp))
    rw [Finset.sdiff_inter_self_left] at h1 h2
    rw [Finset.inter_comm] at h2; linarith only [h1, h2]
  rw [show Finset.univ.filter (fun y : Fin N ↦ x ≠ y ∧ w < |z x - z y|) = Ssp from rfl,
    hsp_eq, mul_sub, mul_add]
  have h1 : |(N : ℝ)⁻¹ * ∑ y ∈ Ssp \ Sidx, (z x - z y)⁻¹| ≤ 3 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
    exact (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans hdiff_1
  have h2 : |(N : ℝ)⁻¹ * ∑ y ∈ Sidx \ Ssp, (z x - z y)⁻¹| ≤ 8 / κ' := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
    exact (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans hdiff_2
  calc |(N : ℝ)⁻¹ * ∑ y ∈ Sidx, (z x - z y)⁻¹ +
        (N : ℝ)⁻¹ * ∑ y ∈ Ssp \ Sidx, (z x - z y)⁻¹ -
        (N : ℝ)⁻¹ * ∑ y ∈ Sidx \ Ssp, (z x - z y)⁻¹|
      ≤ |(N : ℝ)⁻¹ * ∑ y ∈ Sidx, (z x - z y)⁻¹ +
          (N : ℝ)⁻¹ * ∑ y ∈ Ssp \ Sidx, (z x - z y)⁻¹| +
        |(N : ℝ)⁻¹ * ∑ y ∈ Sidx \ Ssp, (z x - z y)⁻¹| := abs_sub _ _
    _ ≤ |(N : ℝ)⁻¹ * ∑ y ∈ Sidx, (z x - z y)⁻¹| +
        |(N : ℝ)⁻¹ * ∑ y ∈ Ssp \ Sidx, (z x - z y)⁻¹| +
        |(N : ℝ)⁻¹ * ∑ y ∈ Sidx \ Ssp, (z x - z y)⁻¹| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ C_pv + 3 + 8 / κ' := by linarith only [hpv_x, h1, h2]

/-- Pairwise near-diagonal truncation drift bound for `(smoothBump)^2 * q^2`, absorbing the
first-order term into half the Dirichlet form. -/
theorem smoothBump_near_trunc_pair_le {N : ℕ} (hN_pos : (0 : ℝ) < N)
    {z : Fin N → ℝ} (hz_sm : StrictMono z) {z₀ r₁ r₂ : ℝ}
    (hr1 : 0 < r₁) (hr : r₁ < r₂)
    {q : Fin N → ℝ} (hq0 : ∀ a, 0 ≤ q a) {x y : Fin N} (hne : x ≠ y) :
    let φ := smoothBump z₀ r₁ r₂
    let φ' := smoothBumpDeriv z₀ r₁ r₂
    let w := r₂ - r₁
    (N : ℝ)⁻¹ * ((φ (z x) * φ' (z x) * q x ^ 2 -
      φ (z y) * φ' (z y) * q y ^ 2) / (z x - z y)) ≤
      (1 / 2 : ℝ) * (dysonRate z x y * (φ (z x) * q x - φ (z y) * q y) ^ 2) +
        (14 / ((N : ℝ) * w ^ 2)) * (q x ^ 2 + q y ^ 2) := by
  intro φ φ' w
  have hw : 0 < w := by dsimp only [w]; linarith
  have hzne : z x ≠ z y := hz_sm.injective.ne hne
  obtain ⟨_, _, hb1, _, _⟩ := smoothBump_c21 (z₀ := z₀) hr1 hr
  have havg : |(φ' (z x) + φ' (z y)) / 2| ≤ 2 / w := by
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num, div_le_iff₀ two_pos]
    calc |φ' (z x) + φ' (z y)| ≤ |φ' (z x)| + |φ' (z y)| := abs_add_le _ _
      _ ≤ 2 / w + 2 / w := add_le_add (hb1 (z x)) (hb1 (z y))
      _ = 2 / w * 2 := by ring
  have hφ_lip : |(φ (z x) - φ (z y)) / (z x - z y)| ≤ 2 / w := by
    rw [abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hzne))]
    exact smoothBump_lip (z₀ := z₀) hr1 hr (z x) (z y)
  have hφ'_lip : |(φ' (z x) - φ' (z y)) / (2 * (z x - z y))| ≤ 8 / w ^ 2 := by
    simp only [abs_div, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    rw [div_le_iff₀ (mul_pos two_pos (abs_pos.mpr (sub_ne_zero.mpr hzne)))]
    calc |φ' (z x) - φ' (z y)| ≤ 15 / w ^ 2 * |z x - z y| :=
          smoothBumpDeriv_lip (z₀ := z₀) hr1 hr (z x) (z y)
      _ ≤ 8 / w ^ 2 * (2 * |z x - z y|) := by
          have h1 : 15 / w ^ 2 ≤ 16 / w ^ 2 :=
            div_le_div_of_nonneg_right (by norm_num) (sq_nonneg w)
          exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans_eq (by ring)
  have ht1 : (N : ℝ)⁻¹ * (((φ' (z x) + φ' (z y)) / 2) *
        ((φ (z x) * q x - φ (z y) * q y) * (q x + q y) / (z x - z y))) ≤
      (1 / 2 : ℝ) * (dysonRate z x y * (φ (z x) * q x - φ (z y) * q y) ^ 2) +
        (4 / ((N : ℝ) * w ^ 2)) * (q x ^ 2 + q y ^ 2) := by
    set A := (φ (z x) * q x - φ (z y) * q y) / (z x - z y)
    set B := ((φ' (z x) + φ' (z y)) / 2) * (q x + q y)
    have hAB : (N : ℝ)⁻¹ * (((φ' (z x) + φ' (z y)) / 2) *
        ((φ (z x) * q x - φ (z y) * q y) * (q x + q y) / (z x - z y))) =
        (N : ℝ)⁻¹ * (A * B) := by dsimp only [A, B]; ring
    have hA2 : (N : ℝ)⁻¹ * ((1 / 2 : ℝ) * A ^ 2) =
        (1 / 2 : ℝ) * (dysonRate z x y * (φ (z x) * q x - φ (z y) * q y) ^ 2) := by
      rw [dysonRate_of_ne z hne]; dsimp only [A]; field_simp [hN_pos.ne', sub_ne_zero.mpr hzne]
    have hB2 : (1 / 2 : ℝ) * B ^ 2 ≤ (4 / w ^ 2) * (q x ^ 2 + q y ^ 2) := by
      have hq2 : (q x + q y) ^ 2 ≤ 2 * q x ^ 2 + 2 * q y ^ 2 := by
        nlinarith [sq_nonneg (q x - q y)]
      have hsq : ((φ' (z x) + φ' (z y)) / 2) ^ 2 ≤ (2 / w) ^ 2 := by
        rw [← sq_abs ((φ' (z x) + φ' (z y)) / 2)]
        exact pow_le_pow_left₀ (abs_nonneg _) havg 2
      calc (1 / 2 : ℝ) * B ^ 2
          = (1 / 2 : ℝ) * (((φ' (z x) + φ' (z y)) / 2) ^ 2 * (q x + q y) ^ 2) := by
            dsimp only [B]; ring
        _ ≤ (1 / 2 : ℝ) * ((2 / w) ^ 2 * (2 * q x ^ 2 + 2 * q y ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hsq hq2 (sq_nonneg _) (by positivity)) (by norm_num)
        _ = (4 / w ^ 2) * (q x ^ 2 + q y ^ 2) := by field_simp [hw.ne']; ring
    rw [hAB]
    calc (N : ℝ)⁻¹ * (A * B)
        ≤ (N : ℝ)⁻¹ * ((1 / 2 : ℝ) * A ^ 2 + (1 / 2 : ℝ) * B ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (A - B)]) (by positivity)
      _ = (1 / 2 : ℝ) * (dysonRate z x y * (φ (z x) * q x - φ (z y) * q y) ^ 2) +
            (N : ℝ)⁻¹ * ((1 / 2 : ℝ) * B ^ 2) := by rw [mul_add, hA2]
      _ ≤ (1 / 2 : ℝ) * (dysonRate z x y * (φ (z x) * q x - φ (z y) * q y) ^ 2) +
            (N : ℝ)⁻¹ * ((4 / w ^ 2) * (q x ^ 2 + q y ^ 2)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hB2 (by positivity))
      _ = (1 / 2 : ℝ) * (dysonRate z x y * (φ (z x) * q x - φ (z y) * q y) ^ 2) +
            (4 / ((N : ℝ) * w ^ 2)) * (q x ^ 2 + q y ^ 2) := by field_simp [hN_pos.ne', hw.ne']
  have ht2 : -((N : ℝ)⁻¹ * (((φ' (z x) + φ' (z y)) / 2) *
        ((φ (z x) - φ (z y)) / (z x - z y)) * (q x * q y))) ≤
      (2 / ((N : ℝ) * w ^ 2)) * (q x ^ 2 + q y ^ 2) := by
    have ham : 2 * (q x * q y) ≤ q x ^ 2 + q y ^ 2 := by nlinarith [sq_nonneg (q x - q y)]
    calc -((N : ℝ)⁻¹ * (((φ' (z x) + φ' (z y)) / 2) *
          ((φ (z x) - φ (z y)) / (z x - z y)) * (q x * q y)))
        ≤ |(N : ℝ)⁻¹ * (((φ' (z x) + φ' (z y)) / 2) *
          ((φ (z x) - φ (z y)) / (z x - z y)) * (q x * q y))| := neg_le_abs _
      _ = (N : ℝ)⁻¹ * (|(φ' (z x) + φ' (z y)) / 2| *
          |(φ (z x) - φ (z y)) / (z x - z y)| * (q x * q y)) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hN_pos),
            abs_of_nonneg (mul_nonneg (hq0 x) (hq0 y))]
      _ ≤ (N : ℝ)⁻¹ * ((2 / w) * (2 / w) * (q x * q y)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul havg hφ_lip (abs_nonneg _) (by positivity))
            (mul_nonneg (hq0 x) (hq0 y))) (by positivity)
      _ = (2 / ((N : ℝ) * w ^ 2)) * (2 * (q x * q y)) := by field_simp [hN_pos.ne', hw.ne']
      _ ≤ (2 / ((N : ℝ) * w ^ 2)) * (q x ^ 2 + q y ^ 2) :=
          mul_le_mul_of_nonneg_left ham (by positivity)
  have ht3 : (N : ℝ)⁻¹ * (((φ' (z x) - φ' (z y)) / (2 * (z x - z y))) *
        (φ (z x) * q x ^ 2 + φ (z y) * q y ^ 2)) ≤
      (8 / ((N : ℝ) * w ^ 2)) * (q x ^ 2 + q y ^ 2) := by
    have hmx := smoothBump_mem_Icc z₀ r₁ r₂ (z x)
    have hmy := smoothBump_mem_Icc z₀ r₁ r₂ (z y)
    have hsum_nn : 0 ≤ φ (z x) * q x ^ 2 + φ (z y) * q y ^ 2 :=
      add_nonneg (mul_nonneg hmx.1 (sq_nonneg _)) (mul_nonneg hmy.1 (sq_nonneg _))
    have hsum_le : φ (z x) * q x ^ 2 + φ (z y) * q y ^ 2 ≤ q x ^ 2 + q y ^ 2 :=
      add_le_add ((mul_le_mul_of_nonneg_right hmx.2 (sq_nonneg _)).trans_eq (one_mul _))
        ((mul_le_mul_of_nonneg_right hmy.2 (sq_nonneg _)).trans_eq (one_mul _))
    calc (N : ℝ)⁻¹ * (((φ' (z x) - φ' (z y)) / (2 * (z x - z y))) *
          (φ (z x) * q x ^ 2 + φ (z y) * q y ^ 2))
        ≤ (N : ℝ)⁻¹ * ((8 / w ^ 2) * (q x ^ 2 + q y ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul ((le_abs_self _).trans hφ'_lip) hsum_le hsum_nn (by positivity))
            (by positivity)
      _ = (8 / ((N : ℝ) * w ^ 2)) * (q x ^ 2 + q y ^ 2) := by field_simp [hN_pos.ne', hw.ne']
  rw [drift_cutoff_pair_eq hzne, mul_add, mul_sub]
  have h14 : (14 / ((N : ℝ) * w ^ 2)) * (q x ^ 2 + q y ^ 2) =
      (4 / ((N : ℝ) * w ^ 2)) * (q x ^ 2 + q y ^ 2) +
      (2 / ((N : ℝ) * w ^ 2)) * (q x ^ 2 + q y ^ 2) +
      (8 / ((N : ℝ) * w ^ 2)) * (q x ^ 2 + q y ^ 2) := by ring
  linarith only [ht1, ht2, ht3, h14]

end SmoothBumpDriftHelpers

end ProbabilityTheory
