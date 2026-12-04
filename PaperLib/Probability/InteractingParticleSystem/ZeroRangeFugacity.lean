module

public import PaperLib.Probability.InteractingParticleSystem.ZeroRangeEquilibrium

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Regularity and Uniform Ellipticity of Zero-Range Inverse Fugacity

This module establishes the covariance identity, differentiability, right-derivative at zero,
and uniform ellipticity of the inverse fugacity $\varphi(\rho)$ for a zero-range process on
$\mathbb{Z}^d$, proved under standard Lean axioms:

1. Covariance identity $\mathbb{E}_\varphi[(K - R(\varphi))(\lambda(K) - \varphi)] = \varphi$.
2. Exact derivative $\varphi'(\rho) = \varphi(\rho) / \mathrm{Var}_{\varphi(\rho)}(K)$ for all
   $\rho > 0$ and right-derivative $\varphi'_+(0) = \lambda(1)$.
3. Uniform ellipticity of $\varphi$ under `JumpRateSublinear` and `JumpRateSpectralGap`:
   there exist $0 < a \le A$ such that $a \le \varphi'(\xi) \le A$ for all $\xi > 0$ and
   $a \xi \le \varphi(\xi) \le A \xi$ for all $\xi \ge 0$.
-/

open Filter Topology

namespace ProbabilityTheory.ZeroRange

public section

private lemma summable_sub_sq_mul_partitionTerm {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop) (φ c : ℝ) :
    Summable (fun k : ℕ ↦ ((k : ℝ) - c) ^ 2 * partitionTerm lam φ k) := by
  have h0 := summable_partitionTerm hpos hinf φ
  have h1 := summable_mul_partitionTerm hpos hinf φ
  have h2 := summable_sq_mul_partitionTerm hpos hinf φ
  have hcomb := (h2.sub (h1.mul_left (2 * c))).add (h0.mul_left (c ^ 2))
  convert hcomb using 1
  ext k
  ring

private lemma tsum_lam_mul_partitionTerm {lam : ℕ → ℝ}
    (h0 : lam 0 = 0) (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop)
    (φ : ℝ) :
    ∑' k : ℕ, lam k * partitionTerm lam φ k = φ * partitionFunction lam φ := by
  have hshift : Summable (fun k : ℕ ↦ lam (k + 1) * partitionTerm lam φ (k + 1)) := by
    have h := (summable_partitionTerm hpos hinf φ).mul_left φ
    convert h using 1
    ext k
    exact mul_lam_partitionTerm_succ hpos φ k
  have hsum : Summable (fun k : ℕ ↦ lam k * partitionTerm lam φ k) :=
    (summable_nat_add_iff 1).mp hshift
  rw [hsum.tsum_eq_zero_add, h0, zero_mul, zero_add]
  have heq : (fun k : ℕ ↦ lam (k + 1) * partitionTerm lam φ (k + 1)) =
      fun k : ℕ ↦ φ * partitionTerm lam φ k := by
    ext k
    exact mul_lam_partitionTerm_succ hpos φ k
  rw [heq, tsum_mul_left, partitionFunction_apply]

private lemma tsum_mul_lam_mul_partitionTerm {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop)
    (φ : ℝ) :
    ∑' k : ℕ, (k : ℝ) * lam k * partitionTerm lam φ k =
      φ * ((∑' k : ℕ, (k : ℝ) * partitionTerm lam φ k) + partitionFunction lam φ) := by
  have hshift : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * lam (k + 1) *
      partitionTerm lam φ (k + 1)) := by
    have h1 := (summable_mul_partitionTerm hpos hinf φ).add (summable_partitionTerm hpos hinf φ)
    convert h1.mul_left φ using 1
    ext k
    rw [mul_assoc, mul_lam_partitionTerm_succ hpos φ k]
    push_cast
    ring
  have hsum : Summable (fun k : ℕ ↦ (k : ℝ) * lam k * partitionTerm lam φ k) :=
    (summable_nat_add_iff 1).mp hshift
  rw [hsum.tsum_eq_zero_add, Nat.cast_zero, zero_mul, zero_mul, zero_add]
  have heq : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * lam (k + 1) * partitionTerm lam φ (k + 1)) =
      fun k : ℕ ↦ φ * ((k : ℝ) * partitionTerm lam φ k + partitionTerm lam φ k) := by
    ext k
    rw [mul_assoc, mul_lam_partitionTerm_succ hpos φ k]
    push_cast
    ring
  rw [heq, tsum_mul_left,
    (summable_mul_partitionTerm hpos hinf φ).tsum_add (summable_partitionTerm hpos hinf φ),
    partitionFunction_apply]

/-- Covariance identity: $\mathbb{E}_\varphi[(K - R(\varphi))(\lambda(K) - \varphi)] = \varphi$. -/
theorem covariance_jumpRate_eq {lam : ℕ → ℝ}
    (h0 : lam 0 = 0) (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop)
    {φ : ℝ} (hφ : 0 ≤ φ) :
    (∑' k : ℕ, ((k : ℝ) - meanDensity lam φ) * (lam k - φ) * partitionTerm lam φ k) /
      partitionFunction lam φ = φ := by
  set R := meanDensity lam φ
  set Z := partitionFunction lam φ
  have hZ_ne : Z ≠ 0 := (partitionFunction_pos hpos hinf hφ).ne'
  have hsum_0 := summable_partitionTerm hpos hinf φ
  have hsum_1 := summable_mul_partitionTerm hpos hinf φ
  have hsum_lam : Summable (fun k : ℕ ↦ lam k * partitionTerm lam φ k) := by
    refine (summable_nat_add_iff 1).mp ?_
    convert (hsum_0.mul_left φ) using 1
    ext k; exact mul_lam_partitionTerm_succ hpos φ k
  have hsum_klam : Summable (fun k : ℕ ↦ (k : ℝ) * lam k * partitionTerm lam φ k) := by
    refine (summable_nat_add_iff 1).mp ?_
    convert ((hsum_1.add hsum_0).mul_left φ) using 1
    ext k
    rw [mul_assoc, mul_lam_partitionTerm_succ hpos φ k]
    push_cast; ring
  have hexp : (fun k : ℕ ↦ ((k : ℝ) - R) * (lam k - φ) * partitionTerm lam φ k) =
      fun k : ℕ ↦ (((k : ℝ) * lam k * partitionTerm lam φ k -
        φ * ((k : ℝ) * partitionTerm lam φ k)) -
        R * (lam k * partitionTerm lam φ k)) + (R * φ) * partitionTerm lam φ k := by
    ext k; ring
  rw [hexp,
    ((hsum_klam.sub (hsum_1.mul_left φ)).sub (hsum_lam.mul_left R)).tsum_add
      (hsum_0.mul_left (R * φ)),
    (hsum_klam.sub (hsum_1.mul_left φ)).tsum_sub (hsum_lam.mul_left R),
    hsum_klam.tsum_sub (hsum_1.mul_left φ),
    tsum_mul_left, tsum_mul_left, tsum_mul_left,
    tsum_mul_lam_mul_partitionTerm hpos hinf φ,
    tsum_lam_mul_partitionTerm h0 hpos hinf φ]
  have hRZ : ∑' k : ℕ, (k : ℝ) * partitionTerm lam φ k = R * Z := by
    rw [show R = (∑' k : ℕ, (k : ℝ) * partitionTerm lam φ k) / Z from rfl, div_mul_cancel₀ _ hZ_ne]
  rw [hRZ, show ∑' k : ℕ, partitionTerm lam φ k = Z from rfl]
  field_simp [hZ_ne]
  ring

private lemma tsum_div_partitionFunction_eq_one {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop)
    {φ : ℝ} (hφ : 0 ≤ φ) :
    ∑' m : ℕ, partitionTerm lam φ m / partitionFunction lam φ = 1 := by
  rw [tsum_div_const, ← partitionFunction_apply]
  exact div_self (partitionFunction_pos hpos hinf hφ).ne'

private lemma tsum_sub_mean_div_partitionFunction_eq_zero {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop)
    {φ : ℝ} (hφ : 0 ≤ φ) :
    ∑' m : ℕ, ((m : ℝ) - meanDensity lam φ) *
      (partitionTerm lam φ m / partitionFunction lam φ) = 0 := by
  set R := meanDensity lam φ
  set Z := partitionFunction lam φ
  have hZ_ne : Z ≠ 0 := (partitionFunction_pos hpos hinf hφ).ne'
  have heq : (fun m : ℕ ↦ ((m : ℝ) - R) * (partitionTerm lam φ m / Z)) =
      fun m : ℕ ↦ ((m : ℝ) * partitionTerm lam φ m - R * partitionTerm lam φ m) / Z := by
    ext m; ring
  rw [heq, tsum_div_const,
    (summable_mul_partitionTerm hpos hinf φ).tsum_sub
      ((summable_partitionTerm hpos hinf φ).mul_left R),
    tsum_mul_left, ← partitionFunction_apply]
  have hRZ : ∑' m : ℕ, (m : ℝ) * partitionTerm lam φ m = R * Z := by
    rw [show R = (∑' m : ℕ, (m : ℝ) * partitionTerm lam φ m) / Z from rfl,
      div_mul_cancel₀ _ hZ_ne]
  rw [hRZ, sub_self, zero_div]

private lemma double_tsum_sq_sub_eq_two_mul_variance {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop)
    {φ : ℝ} (hφ : 0 ≤ φ) :
    ∑' k : ℕ, ∑' m : ℕ,
      ((k : ℝ) - (m : ℝ)) ^ 2 *
        (partitionTerm lam φ k / partitionFunction lam φ) *
        (partitionTerm lam φ m / partitionFunction lam φ) =
      2 * varianceDensity lam φ := by
  set R := meanDensity lam φ
  set Z := partitionFunction lam φ
  have hZ_ne : Z ≠ 0 := (partitionFunction_pos hpos hinf hφ).ne'
  set p : ℕ → ℝ := fun k ↦ partitionTerm lam φ k / Z
  have hp0 : Summable p := (summable_partitionTerm hpos hinf φ).div_const Z
  have hp1 : Summable (fun k : ℕ ↦ ((k : ℝ) - R) * p k) := by
    have h := ((summable_mul_partitionTerm hpos hinf φ).sub
      ((summable_partitionTerm hpos hinf φ).mul_left R)).div_const Z
    convert h using 1; ext k; simp only [p]; ring
  have hp2 : Summable (fun k : ℕ ↦ ((k : ℝ) - R) ^ 2 * p k) := by
    have h := (summable_sub_sq_mul_partitionTerm hpos hinf φ R).div_const Z
    convert h using 1; ext k; simp only [p]; ring
  have hsum_p0 : ∑' m : ℕ, p m = 1 := tsum_div_partitionFunction_eq_one hpos hinf hφ
  have hsum_p1 : ∑' m : ℕ, ((m : ℝ) - R) * p m = 0 :=
    tsum_sub_mean_div_partitionFunction_eq_zero hpos hinf hφ
  have hsum_p2 : ∑' m : ℕ, ((m : ℝ) - R) ^ 2 * p m = varianceDensity lam φ := by
    simp only [p, varianceDensity_apply, ← tsum_div_const]
    congr 1; ext m; ring
  have hinner : ∀ k : ℕ,
      (∑' m : ℕ, ((k : ℝ) - (m : ℝ)) ^ 2 * p k * p m) =
        ((k : ℝ) - R) ^ 2 * p k + varianceDensity lam φ * p k := by
    intro k
    have hexp : (fun m : ℕ ↦ ((k : ℝ) - (m : ℝ)) ^ 2 * p k * p m) =
        fun m : ℕ ↦ ((((k : ℝ) - R) ^ 2 * p k) * p m -
          (2 * ((k : ℝ) - R) * p k) * (((m : ℝ) - R) * p m)) +
          p k * (((m : ℝ) - R) ^ 2 * p m) := by
      ext m; ring
    rw [hexp,
      ((hp0.mul_left _).sub (hp1.mul_left _)).tsum_add (hp2.mul_left _),
      (hp0.mul_left _).tsum_sub (hp1.mul_left _),
      tsum_mul_left, tsum_mul_left, tsum_mul_left, hsum_p0, hsum_p1, hsum_p2]
    ring
  simp_rw [show ∀ k m : ℕ, ((k : ℝ) - (m : ℝ)) ^ 2 * (partitionTerm lam φ k / Z) *
      (partitionTerm lam φ m / Z) = ((k : ℝ) - (m : ℝ)) ^ 2 * p k * p m from fun _ _ ↦ rfl]
  simp_rw [hinner]
  rw [hp2.tsum_add (hp0.mul_left (varianceDensity lam φ)), tsum_mul_left, hsum_p2, hsum_p0]
  ring

private lemma double_tsum_cov_eq_two_mul_phi {lam : ℕ → ℝ}
    (h0 : lam 0 = 0) (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop)
    {φ : ℝ} (hφ : 0 ≤ φ) :
    ∑' k : ℕ, ∑' m : ℕ,
      ((k : ℝ) - (m : ℝ)) * (lam k - lam m) *
        (partitionTerm lam φ k / partitionFunction lam φ) *
        (partitionTerm lam φ m / partitionFunction lam φ) =
      2 * φ := by
  set R := meanDensity lam φ
  set Z := partitionFunction lam φ
  have hZ_ne : Z ≠ 0 := (partitionFunction_pos hpos hinf hφ).ne'
  set p : ℕ → ℝ := fun k ↦ partitionTerm lam φ k / Z
  have hp0 : Summable p := (summable_partitionTerm hpos hinf φ).div_const Z
  have hp1 : Summable (fun k : ℕ ↦ ((k : ℝ) - R) * p k) := by
    have h := ((summable_mul_partitionTerm hpos hinf φ).sub
      ((summable_partitionTerm hpos hinf φ).mul_left R)).div_const Z
    convert h using 1; ext k; simp only [p]; ring
  have hsum_lam : Summable (fun k : ℕ ↦ lam k * partitionTerm lam φ k) := by
    refine (summable_nat_add_iff 1).mp ?_
    convert ((summable_partitionTerm hpos hinf φ).mul_left φ) using 1
    ext k; exact mul_lam_partitionTerm_succ hpos φ k
  have hsum_klam : Summable (fun k : ℕ ↦ (k : ℝ) * lam k * partitionTerm lam φ k) := by
    refine (summable_nat_add_iff 1).mp ?_
    convert (((summable_mul_partitionTerm hpos hinf φ).add
      (summable_partitionTerm hpos hinf φ)).mul_left φ) using 1
    ext k; rw [mul_assoc, mul_lam_partitionTerm_succ hpos φ k]; push_cast; ring
  have hplam : Summable (fun k : ℕ ↦ (lam k - φ) * p k) := by
    have h := (hsum_lam.sub ((summable_partitionTerm hpos hinf φ).mul_left φ)).div_const Z
    convert h using 1; ext k; simp only [p]; ring
  have hpcov : Summable (fun k : ℕ ↦ ((k : ℝ) - R) * (lam k - φ) * p k) := by
    have h := (((hsum_klam.sub ((summable_mul_partitionTerm hpos hinf φ).mul_left φ)).sub
      (hsum_lam.mul_left R)).add
      ((summable_partitionTerm hpos hinf φ).mul_left (R * φ))).div_const Z
    convert h using 1; ext k; simp only [p]; ring
  have hsum_p0 : ∑' m : ℕ, p m = 1 := tsum_div_partitionFunction_eq_one hpos hinf hφ
  have hsum_p1 : ∑' m : ℕ, ((m : ℝ) - R) * p m = 0 :=
    tsum_sub_mean_div_partitionFunction_eq_zero hpos hinf hφ
  have hsum_plam : ∑' m : ℕ, (lam m - φ) * p m = 0 := by
    have heq : (fun m : ℕ ↦ (lam m - φ) * p m) =
        fun m : ℕ ↦ (lam m * partitionTerm lam φ m - φ * partitionTerm lam φ m) / Z := by
      ext m; simp only [p]; ring
    rw [heq, tsum_div_const,
      hsum_lam.tsum_sub ((summable_partitionTerm hpos hinf φ).mul_left φ),
      tsum_mul_left, tsum_lam_mul_partitionTerm h0 hpos hinf φ, ← partitionFunction_apply]
    simp
  have hsum_pcov : ∑' m : ℕ, ((m : ℝ) - R) * (lam m - φ) * p m = φ := by
    have heq : (fun m : ℕ ↦ ((m : ℝ) - R) * (lam m - φ) * p m) =
        fun m : ℕ ↦ (((m : ℝ) - R) * (lam m - φ) * partitionTerm lam φ m) / Z := by
      ext m; simp only [p]; ring
    rw [heq, tsum_div_const]
    exact covariance_jumpRate_eq h0 hpos hinf hφ
  have hinner : ∀ k : ℕ,
      (∑' m : ℕ, ((k : ℝ) - (m : ℝ)) * (lam k - lam m) * p k * p m) =
        ((k : ℝ) - R) * (lam k - φ) * p k + φ * p k := by
    intro k
    have hexp : (fun m : ℕ ↦ ((k : ℝ) - (m : ℝ)) * (lam k - lam m) * p k * p m) =
        fun m : ℕ ↦ ((((k : ℝ) - R) * (lam k - φ) * p k) * p m -
          (((k : ℝ) - R) * p k) * ((lam m - φ) * p m)) -
          ((lam k - φ) * p k) * (((m : ℝ) - R) * p m) +
          p k * (((m : ℝ) - R) * (lam m - φ) * p m) := by
      ext m; ring
    rw [hexp,
      (((hp0.mul_left _).sub (hplam.mul_left _)).sub (hp1.mul_left _)).tsum_add (hpcov.mul_left _),
      ((hp0.mul_left _).sub (hplam.mul_left _)).tsum_sub (hp1.mul_left _),
      (hp0.mul_left _).tsum_sub (hplam.mul_left _),
      tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left,
      hsum_p0, hsum_plam, hsum_p1, hsum_pcov]
    ring
  simp_rw [show ∀ k m : ℕ, ((k : ℝ) - (m : ℝ)) * (lam k - lam m) *
      (partitionTerm lam φ k / Z) * (partitionTerm lam φ m / Z) =
      ((k : ℝ) - (m : ℝ)) * (lam k - lam m) * p k * p m from fun _ _ ↦ rfl]
  simp_rw [hinner]
  rw [hpcov.tsum_add (hp0.mul_left φ), tsum_mul_left, hsum_pcov, hsum_p0]
  ring

private lemma varianceDensity_lower_bound {lam : ℕ → ℝ}
    (h1 : JumpRateSublinear lam) (h2 : JumpRateSpectralGap lam) :
    ∃ c : ℝ, 0 < c ∧ ∀ φ : ℝ, 0 < φ → 1 / c ≤ varianceDensity lam φ / φ := by
  have hpos : ∀ k : ℕ, 0 < k → 0 < lam k := fun _ hk ↦ h1.pos hk
  have hinf : Tendsto lam atTop atTop := h2.tendsto_atTop
  obtain ⟨c, _, hlip⟩ := h1.exists_lipschitz
  have hc_pos : 0 < c := by
    have h01 := hlip 0 1 (Nat.zero_le 1)
    rw [h1.zero] at h01
    simp only [Nat.cast_one, Nat.cast_zero, sub_zero, mul_one] at h01
    have hl1 : 0 < lam 1 := h1.pos Nat.one_pos
    linarith
  refine ⟨c, hc_pos, fun φ hφ ↦ ?_⟩
  set Z := partitionFunction lam φ
  have hZ_pos : 0 < Z := partitionFunction_pos hpos hinf hφ.le
  set p : ℕ → ℝ := fun k ↦ partitionTerm lam φ k / Z
  have hp_nn : ∀ k : ℕ, 0 ≤ p k := fun k ↦
    div_nonneg (partitionTerm_nonneg hpos hφ.le k) hZ_pos.le
  have hptwise : ∀ k m : ℕ,
      ((k : ℝ) - (m : ℝ)) * (lam k - lam m) ≤ c * ((k : ℝ) - (m : ℝ)) ^ 2 := by
    intro k m
    rcases le_total m k with hmk | hkm
    · have hsub : 0 ≤ (k : ℝ) - (m : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hmk)
      have h := mul_le_mul_of_nonneg_left (hlip m k hmk) hsub
      linarith
    · have hsub : 0 ≤ (m : ℝ) - (k : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hkm)
      have h := mul_le_mul_of_nonneg_left (hlip k m hkm) hsub
      linarith
  have hsum_lam : Summable (fun m : ℕ ↦ lam m * partitionTerm lam φ m) := by
    refine (summable_nat_add_iff 1).mp ?_
    convert ((summable_partitionTerm hpos hinf φ).mul_left φ) using 1
    ext m; exact mul_lam_partitionTerm_succ hpos φ m
  have hsum_mlam : Summable (fun m : ℕ ↦ (m : ℝ) * lam m * partitionTerm lam φ m) := by
    refine (summable_nat_add_iff 1).mp ?_
    convert (((summable_mul_partitionTerm hpos hinf φ).add
      (summable_partitionTerm hpos hinf φ)).mul_left φ) using 1
    ext m; rw [mul_assoc, mul_lam_partitionTerm_succ hpos φ m]; push_cast; ring
  have hinner_le : ∀ k : ℕ,
      (∑' m : ℕ, ((k : ℝ) - (m : ℝ)) * (lam k - lam m) * p k * p m) ≤
        ∑' m : ℕ, c * ((k : ℝ) - (m : ℝ)) ^ 2 * p k * p m := by
    intro k
    have hs1 : Summable (fun m : ℕ ↦ ((k : ℝ) - (m : ℝ)) * (lam k - lam m) * p k * p m) := by
      have ha := (summable_partitionTerm hpos hinf φ).div_const Z
      have hb := (summable_mul_partitionTerm hpos hinf φ).div_const Z
      have hc' := hsum_lam.div_const Z
      have hd := hsum_mlam.div_const Z
      have hcomb := (((ha.mul_left ((k : ℝ) * lam k * p k)).sub
        (hc'.mul_left ((k : ℝ) * p k))).sub
        (hb.mul_left (lam k * p k))).add (hd.mul_left (p k))
      convert hcomb using 1
      ext m; simp only [p]; ring
    have hs2 : Summable (fun m : ℕ ↦ c * ((k : ℝ) - (m : ℝ)) ^ 2 * p k * p m) := by
      have h := (summable_sub_sq_mul_partitionTerm hpos hinf φ (k : ℝ)).div_const Z
      convert h.mul_left (c * p k) using 1
      ext m; simp only [p]; ring
    refine hs1.tsum_le_tsum (fun m ↦ ?_) hs2
    have hprod_nn : 0 ≤ p k * p m := mul_nonneg (hp_nn k) (hp_nn m)
    have := mul_le_mul_of_nonneg_right (hptwise k m) hprod_nn
    linarith
  have houter_s1 : Summable (fun k : ℕ ↦
      ∑' m : ℕ, ((k : ℝ) - (m : ℝ)) * (lam k - lam m) * p k * p m) := by
    have hnn : ∀ k : ℕ, 0 ≤ ∑' m : ℕ, ((k : ℝ) - (m : ℝ)) * (lam k - lam m) * p k * p m := by
      intro k
      refine tsum_nonneg fun m ↦ ?_
      have hmono : 0 ≤ ((k : ℝ) - (m : ℝ)) * (lam k - lam m) := by
        rcases le_total m k with hmk | hkm
        · exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hmk))
            (sub_nonneg.mpr (h2.monotone hmk))
        · have h1' : (k : ℝ) - (m : ℝ) ≤ 0 := sub_nonpos.mpr (Nat.cast_le.mpr hkm)
          have h2' : lam k - lam m ≤ 0 := sub_nonpos.mpr (h2.monotone hkm)
          exact mul_nonneg_of_nonpos_of_nonpos h1' h2'
      exact mul_nonneg (mul_nonneg hmono (hp_nn k)) (hp_nn m)
    have houter_s2 : Summable (fun k : ℕ ↦
        ∑' m : ℕ, c * ((k : ℝ) - (m : ℝ)) ^ 2 * p k * p m) := by
      have hbase : Summable (fun k : ℕ ↦ ∑' m : ℕ, ((k : ℝ) - (m : ℝ)) ^ 2 * p k * p m) := by
        have hsum_k : Summable (fun k : ℕ ↦
            ((k : ℝ) - meanDensity lam φ) ^ 2 * p k + varianceDensity lam φ * p k) := by
          have hs_sq :=
            (summable_sub_sq_mul_partitionTerm hpos hinf φ (meanDensity lam φ)).div_const Z
          have hs_p := (summable_partitionTerm hpos hinf φ).div_const Z
          convert hs_sq.add (hs_p.mul_left (varianceDensity lam φ)) using 1
          ext k; simp only [p]; ring
        refine hsum_k.congr fun k ↦ ?_
        have hZ_ne : Z ≠ 0 := hZ_pos.ne'
        set R := meanDensity lam φ
        have hp0 : Summable p := (summable_partitionTerm hpos hinf φ).div_const Z
        have hp1 : Summable (fun m : ℕ ↦ ((m : ℝ) - R) * p m) := by
          have h := ((summable_mul_partitionTerm hpos hinf φ).sub
            ((summable_partitionTerm hpos hinf φ).mul_left R)).div_const Z
          convert h using 1; ext m; simp only [p]; ring
        have hp2 : Summable (fun m : ℕ ↦ ((m : ℝ) - R) ^ 2 * p m) := by
          have h := (summable_sub_sq_mul_partitionTerm hpos hinf φ R).div_const Z
          convert h using 1; ext m; simp only [p]; ring
        have hsum_p0 : ∑' m : ℕ, p m = 1 := tsum_div_partitionFunction_eq_one hpos hinf hφ.le
        have hsum_p1 : ∑' m : ℕ, ((m : ℝ) - R) * p m = 0 :=
          tsum_sub_mean_div_partitionFunction_eq_zero hpos hinf hφ.le
        have hsum_p2 : ∑' m : ℕ, ((m : ℝ) - R) ^ 2 * p m = varianceDensity lam φ := by
          simp only [p, varianceDensity_apply, ← tsum_div_const]
          congr 1; ext m; ring
        have hexp : (fun m : ℕ ↦ ((k : ℝ) - (m : ℝ)) ^ 2 * p k * p m) =
            fun m : ℕ ↦ ((((k : ℝ) - R) ^ 2 * p k) * p m -
              (2 * ((k : ℝ) - R) * p k) * (((m : ℝ) - R) * p m)) +
              p k * (((m : ℝ) - R) ^ 2 * p m) := by
          ext m; ring
        rw [hexp, ((hp0.mul_left _).sub (hp1.mul_left _)).tsum_add (hp2.mul_left _),
          (hp0.mul_left _).tsum_sub (hp1.mul_left _),
          tsum_mul_left, tsum_mul_left, tsum_mul_left, hsum_p0, hsum_p1, hsum_p2]
        ring
      convert hbase.mul_left c using 1
      ext k
      rw [← tsum_mul_left]
      congr 1; ext m; ring
    exact Summable.of_nonneg_of_le hnn hinner_le houter_s2
  have houter_s2 : Summable (fun k : ℕ ↦
      ∑' m : ℕ, c * ((k : ℝ) - (m : ℝ)) ^ 2 * p k * p m) := by
    have hnn : ∀ k : ℕ, 0 ≤ ∑' m : ℕ, ((k : ℝ) - (m : ℝ)) ^ 2 * p k * p m :=
      fun k ↦ tsum_nonneg fun m ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (hp_nn k)) (hp_nn m)
    have heq : (fun k : ℕ ↦ ∑' m : ℕ, c * ((k : ℝ) - (m : ℝ)) ^ 2 * p k * p m) =
        fun k : ℕ ↦ c * ∑' m : ℕ, ((k : ℝ) - (m : ℝ)) ^ 2 * p k * p m := by
      ext k; rw [← tsum_mul_left]; congr 1; ext m; ring
    rw [heq]
    have hbase : Summable (fun k : ℕ ↦ ∑' m : ℕ, ((k : ℝ) - (m : ℝ)) ^ 2 * p k * p m) := by
      have hbound : ∀ k : ℕ,
          (∑' m : ℕ, ((k : ℝ) - (m : ℝ)) ^ 2 * p k * p m) ≤
            (2 * (k : ℝ) ^ 2 + 2 * (∑' m : ℕ, (m : ℝ) ^ 2 * p m)) * p k := by
        intro k
        have hs1 : Summable (fun m : ℕ ↦ ((k : ℝ) - (m : ℝ)) ^ 2 * p k * p m) := by
          have h := (summable_sub_sq_mul_partitionTerm hpos hinf φ (k : ℝ)).div_const Z
          convert h.mul_left (p k) using 1; ext m; simp only [p]; ring
        have hp0 : Summable p := (summable_partitionTerm hpos hinf φ).div_const Z
        have hpm2 : Summable (fun m : ℕ ↦ (m : ℝ) ^ 2 * p m) := by
          have h := (summable_sq_mul_partitionTerm hpos hinf φ).div_const Z
          convert h using 1; ext m; simp only [p]; ring
        have hs2 := (hp0.mul_left (2 * (k : ℝ) ^ 2 * p k)).add (hpm2.mul_left (2 * p k))
        have hle := hs1.tsum_le_tsum (fun m ↦ by
          have hsq : ((k : ℝ) - (m : ℝ)) ^ 2 ≤ 2 * (k : ℝ) ^ 2 + 2 * (m : ℝ) ^ 2 := by
            nlinarith [sq_nonneg ((k : ℝ) + (m : ℝ))]
          have hprod := mul_le_mul_of_nonneg_right hsq (mul_nonneg (hp_nn k) (hp_nn m))
          linarith) hs2
        rw [(hp0.mul_left _).tsum_add (hpm2.mul_left _), tsum_mul_left, tsum_mul_left] at hle
        have hsum_p0 : ∑' m : ℕ, p m = 1 := tsum_div_partitionFunction_eq_one hpos hinf hφ.le
        rw [hsum_p0] at hle
        linarith
      have hdom : Summable (fun k : ℕ ↦
          (2 * (k : ℝ) ^ 2 + 2 * (∑' m : ℕ, (m : ℝ) ^ 2 * p m)) * p k) := by
        have h1' := ((summable_sq_mul_partitionTerm hpos hinf φ).div_const Z).mul_left 2
        have h2' := ((summable_partitionTerm hpos hinf φ).div_const Z).mul_left
          (2 * ∑' m : ℕ, (m : ℝ) ^ 2 * p m)
        convert h1'.add h2' using 1; ext k; simp only [p]; ring
      exact Summable.of_nonneg_of_le hnn hbound hdom
    exact hbase.mul_left c
  have htot := houter_s1.tsum_le_tsum hinner_le houter_s2
  have hlhs : (∑' k : ℕ, ∑' m : ℕ, ((k : ℝ) - (m : ℝ)) * (lam k - lam m) * p k * p m) =
      2 * φ := double_tsum_cov_eq_two_mul_phi h1.zero hpos hinf hφ.le
  have hrhs : (∑' k : ℕ, ∑' m : ℕ, c * ((k : ℝ) - (m : ℝ)) ^ 2 * p k * p m) =
      c * (2 * varianceDensity lam φ) := by
    have heq : (fun k : ℕ ↦ ∑' m : ℕ, c * ((k : ℝ) - (m : ℝ)) ^ 2 * p k * p m) =
        fun k : ℕ ↦ c * ∑' m : ℕ, ((k : ℝ) - (m : ℝ)) ^ 2 * p k * p m := by
      ext k; rw [← tsum_mul_left]; congr 1; ext m; ring
    rw [heq, tsum_mul_left, double_tsum_sq_sub_eq_two_mul_variance hpos hinf hφ.le]
  rw [hlhs, hrhs] at htot
  rw [div_le_div_iff₀ hc_pos hφ]
  linarith

private lemma varianceDensity_upper_bound {lam : ℕ → ℝ}
    (h1 : JumpRateSublinear lam) (h2 : JumpRateSpectralGap lam) :
    ∃ M : ℝ, 0 < M ∧ ∀ φ : ℝ, 0 < φ → varianceDensity lam φ / φ ≤ M := by
  have hpos : ∀ k : ℕ, 0 < k → 0 < lam k := fun _ hk ↦ h1.pos hk
  have hinf : Tendsto lam atTop atTop := h2.tendsto_atTop
  -- Bound on (0, 1]
  let C₁ : ℝ := ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 2 / factorialRate lam (k + 1)
  have hsum_C1 : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ 2 / factorialRate lam (k + 1)) := by
    have h := (summable_nat_add_iff 1).mpr (summable_sq_mul_partitionTerm hpos hinf 1)
    convert h using 1
    ext k; simp [partitionTerm_apply, div_eq_mul_inv]
  have hC1_pos : 0 < C₁ := by
    have h0 : 0 < ((0 + 1 : ℕ) : ℝ) ^ 2 / factorialRate lam (0 + 1) := by
      simp [hpos 1 Nat.one_pos]
    exact lt_of_lt_of_le h0 (hsum_C1.le_tsum 0 fun k _ ↦
      div_nonneg (sq_nonneg _) (factorialRate_pos hpos (k + 1)).le)
  have hsmall : ∀ φ : ℝ, 0 < φ → φ ≤ 1 → varianceDensity lam φ / φ ≤ C₁ := by
    intro φ hφ hφ1
    have hZ_ge : 1 ≤ partitionFunction lam φ := one_le_partitionFunction hpos hinf hφ.le
    have hM2_nn : 0 ≤ ∑' k : ℕ, (k : ℝ) ^ 2 * partitionTerm lam φ k :=
      tsum_nonneg fun k ↦ mul_nonneg (sq_nonneg _) (partitionTerm_nonneg hpos hφ.le k)
    have hvar_le : varianceDensity lam φ ≤ ∑' k : ℕ, (k : ℝ) ^ 2 * partitionTerm lam φ k := by
      rw [varianceDensity_eq_second_moment_sub_sq hpos hinf hφ.le]
      have hdiv : (∑' k : ℕ, (k : ℝ) ^ 2 * partitionTerm lam φ k) / partitionFunction lam φ ≤
          ∑' k : ℕ, (k : ℝ) ^ 2 * partitionTerm lam φ k :=
        div_le_self hM2_nn hZ_ge
      linarith [sq_nonneg (meanDensity lam φ)]
    have hM2_eq : ∑' k : ℕ, (k : ℝ) ^ 2 * partitionTerm lam φ k =
        φ * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 2 * φ ^ k / factorialRate lam (k + 1) := by
      rw [(summable_sq_mul_partitionTerm hpos hinf φ).tsum_eq_zero_add]
      simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_mul, zero_add, ← tsum_mul_left]
      congr 1; ext k
      simp only [partitionTerm_apply, pow_succ]
      ring
    have hM2_le : ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 2 * φ ^ k / factorialRate lam (k + 1) ≤ C₁ := by
      have hs : Summable (fun k : ℕ ↦
          ((k + 1 : ℕ) : ℝ) ^ 2 * φ ^ k / factorialRate lam (k + 1)) := by
        refine Summable.of_nonneg_of_le (fun k ↦ div_nonneg (mul_nonneg (sq_nonneg _)
          (pow_nonneg hφ.le k)) (factorialRate_pos hpos (k + 1)).le) (fun k ↦ ?_) hsum_C1
        exact div_le_div_of_nonneg_right
          (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hφ.le hφ1))
          (factorialRate_pos hpos (k + 1)).le
      exact hs.tsum_le_tsum (fun k ↦ div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hφ.le hφ1))
        (factorialRate_pos hpos (k + 1)).le) hsum_C1
    rw [div_le_iff₀ hφ]
    calc
      varianceDensity lam φ ≤ ∑' k : ℕ, (k : ℝ) ^ 2 * partitionTerm lam φ k := hvar_le
      _ = φ * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 2 * φ ^ k / factorialRate lam (k + 1) := hM2_eq
      _ ≤ φ * C₁ := mul_le_mul_of_nonneg_left hM2_le hφ.le
      _ = C₁ * φ := mul_comm _ _
  -- Bound on [1, ∞)
  obtain ⟨k₀, δ, hk₀_pos, hδ_pos, hstep⟩ := h2.exists_pos_step_gap
  have hk₀_real : (0 : ℝ) < (k₀ : ℝ) := Nat.cast_pos.mpr hk₀_pos
  have hiter : ∀ (n q : ℕ), lam n + (q : ℝ) * δ ≤ lam (n + q * k₀) := by
    intro n q
    induction q with
    | zero => simp
    | succ q ih =>
      have h1' := hstep (n + q * k₀)
      have h2' : n + (q + 1) * k₀ = n + q * k₀ + k₀ := by ring
      rw [h2']
      push_cast
      linarith
  have hptwise_lb : ∀ k m : ℕ,
      (δ / (2 * (k₀ : ℝ))) * ((k : ℝ) - (m : ℝ)) ^ 2 - (δ * (k₀ : ℝ)) / 2 ≤
        ((k : ℝ) - (m : ℝ)) * (lam k - lam m) := by
    have hord : ∀ m k : ℕ, m ≤ k →
        (δ / (2 * (k₀ : ℝ))) * ((k : ℝ) - (m : ℝ)) ^ 2 - (δ * (k₀ : ℝ)) / 2 ≤
          ((k : ℝ) - (m : ℝ)) * (lam k - lam m) := by
      intro m k hmk
      set d : ℕ := k - m
      have hd_cast : (d : ℝ) = (k : ℝ) - (m : ℝ) := Nat.cast_sub hmk
      set q : ℕ := d / k₀
      have hq : q = d / k₀ := rfl
      have hdiv_le : q * k₀ ≤ d := Nat.div_mul_le_self d k₀
      have hlt_rem : d < (q + 1) * k₀ := by
        have hmod := Nat.div_add_mod d k₀
        have hrem := Nat.mod_lt d hk₀_pos
        nlinarith
      have hq_ge : (d : ℝ) / (k₀ : ℝ) - 1 ≤ (q : ℝ) := by
        rw [sub_le_iff_le_add, div_le_iff₀ hk₀_real]
        have hlt_r : (d : ℝ) < ((q + 1 : ℕ) : ℝ) * (k₀ : ℝ) := by
          exact_mod_cast hlt_rem
        push_cast at hlt_r
        linarith
      have hlam_ge : (q : ℝ) * δ ≤ lam k - lam m := by
        have hmk' : m + q * k₀ ≤ k := by omega
        have h1' := hiter m q
        have h2' := h2.monotone hmk'
        linarith
      have hlin : (δ / (k₀ : ℝ)) * (d : ℝ) - δ ≤ lam k - lam m := by
        have h := mul_le_mul_of_nonneg_right hq_ge hδ_pos.le
        have hring : ((d : ℝ) / (k₀ : ℝ) - 1) * δ = (δ / (k₀ : ℝ)) * (d : ℝ) - δ := by ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hlin (Nat.cast_nonneg d)
      have hamgm : (δ / (2 * (k₀ : ℝ))) * (d : ℝ) ^ 2 - (δ * (k₀ : ℝ)) / 2 ≤
          (d : ℝ) * ((δ / (k₀ : ℝ)) * (d : ℝ) - δ) := by
        have hsq : 0 ≤ (δ / (2 * (k₀ : ℝ))) * ((d : ℝ) - (k₀ : ℝ)) ^ 2 := by positivity
        have hid : (d : ℝ) * ((δ / (k₀ : ℝ)) * (d : ℝ) - δ) -
            ((δ / (2 * (k₀ : ℝ))) * (d : ℝ) ^ 2 - (δ * (k₀ : ℝ)) / 2) =
            (δ / (2 * (k₀ : ℝ))) * ((d : ℝ) - (k₀ : ℝ)) ^ 2 := by
          field_simp [hk₀_real.ne']
          ring
        linarith
      rw [← hd_cast]
      exact le_trans hamgm hmul
    intro k m
    rcases le_total m k with hmk | hkm
    · exact hord m k hmk
    · have h := hord k m hkm
      have h1' : ((m : ℝ) - (k : ℝ)) ^ 2 = ((k : ℝ) - (m : ℝ)) ^ 2 := by ring
      have h2' : ((m : ℝ) - (k : ℝ)) * (lam m - lam k) =
          ((k : ℝ) - (m : ℝ)) * (lam k - lam m) := by ring
      linarith
  let C₂ : ℝ := 2 * (k₀ : ℝ) / δ + (k₀ : ℝ) ^ 2 / 2
  have hlarge : ∀ φ : ℝ, 1 ≤ φ → varianceDensity lam φ / φ ≤ C₂ := by
    intro φ hφ1
    have hφ : 0 < φ := lt_of_lt_of_le zero_lt_one hφ1
    set Z := partitionFunction lam φ
    have hZ_pos : 0 < Z := partitionFunction_pos hpos hinf hφ.le
    set p : ℕ → ℝ := fun k ↦ partitionTerm lam φ k / Z
    have hp_nn : ∀ k : ℕ, 0 ≤ p k := fun k ↦
      div_nonneg (partitionTerm_nonneg hpos hφ.le k) hZ_pos.le
    have hp0 : Summable p := (summable_partitionTerm hpos hinf φ).div_const Z
    have hsum_p0 : ∑' m : ℕ, p m = 1 := by
      simp only [p, tsum_div_const, ← partitionFunction_apply]
      exact div_self hZ_pos.ne'
    have hsum_lam : Summable (fun m : ℕ ↦ lam m * partitionTerm lam φ m) := by
      refine (summable_nat_add_iff 1).mp ?_
      convert ((summable_partitionTerm hpos hinf φ).mul_left φ) using 1
      ext m; exact mul_lam_partitionTerm_succ hpos φ m
    have hsum_mlam : Summable (fun m : ℕ ↦ (m : ℝ) * lam m * partitionTerm lam φ m) := by
      refine (summable_nat_add_iff 1).mp ?_
      convert (((summable_mul_partitionTerm hpos hinf φ).add
        (summable_partitionTerm hpos hinf φ)).mul_left φ) using 1
      ext m; rw [mul_assoc, mul_lam_partitionTerm_succ hpos φ m]; push_cast; ring
    have hinner_le : ∀ k : ℕ,
        (∑' m : ℕ, ((δ / (2 * (k₀ : ℝ))) * ((k : ℝ) - (m : ℝ)) ^ 2 - (δ * (k₀ : ℝ)) / 2) *
          p k * p m) ≤
        ∑' m : ℕ, ((k : ℝ) - (m : ℝ)) * (lam k - lam m) * p k * p m := by
      intro k
      have hs1 : Summable (fun m : ℕ ↦
          ((δ / (2 * (k₀ : ℝ))) * ((k : ℝ) - (m : ℝ)) ^ 2 - (δ * (k₀ : ℝ)) / 2) * p k * p m) := by
        have hsq := ((summable_sub_sq_mul_partitionTerm hpos hinf φ (k : ℝ)).div_const Z).mul_left
          ((δ / (2 * (k₀ : ℝ))) * p k)
        have hct := hp0.mul_left (((δ * (k₀ : ℝ)) / 2) * p k)
        convert hsq.sub hct using 1
        ext m; simp only [p]; ring
      have hs2 : Summable (fun m : ℕ ↦ ((k : ℝ) - (m : ℝ)) * (lam k - lam m) * p k * p m) := by
        have ha := (summable_partitionTerm hpos hinf φ).div_const Z
        have hb := (summable_mul_partitionTerm hpos hinf φ).div_const Z
        have hc' := hsum_lam.div_const Z
        have hd := hsum_mlam.div_const Z
        have hcomb := (((ha.mul_left ((k : ℝ) * lam k * p k)).sub
          (hc'.mul_left ((k : ℝ) * p k))).sub
          (hb.mul_left (lam k * p k))).add (hd.mul_left (p k))
        convert hcomb using 1
        ext m; simp only [p]; ring
      refine hs1.tsum_le_tsum (fun m ↦ ?_) hs2
      have := mul_le_mul_of_nonneg_right (hptwise_lb k m) (mul_nonneg (hp_nn k) (hp_nn m))
      linarith
    have hinner_lhs : ∀ k : ℕ,
        (∑' m : ℕ, ((δ / (2 * (k₀ : ℝ))) * ((k : ℝ) - (m : ℝ)) ^ 2 - (δ * (k₀ : ℝ)) / 2) *
          p k * p m) =
        (δ / (2 * (k₀ : ℝ))) * (∑' m : ℕ, ((k : ℝ) - (m : ℝ)) ^ 2 * p k * p m) -
          ((δ * (k₀ : ℝ)) / 2) * p k := by
      intro k
      have hsq : Summable (fun m : ℕ ↦ ((k : ℝ) - (m : ℝ)) ^ 2 * p k * p m) := by
        have h := (summable_sub_sq_mul_partitionTerm hpos hinf φ (k : ℝ)).div_const Z
        convert h.mul_left (p k) using 1; ext m; simp only [p]; ring
      have hexp : (fun m : ℕ ↦
          ((δ / (2 * (k₀ : ℝ))) * ((k : ℝ) - (m : ℝ)) ^ 2 - (δ * (k₀ : ℝ)) / 2) * p k * p m) =
          fun m : ℕ ↦ (δ / (2 * (k₀ : ℝ))) * (((k : ℝ) - (m : ℝ)) ^ 2 * p k * p m) -
            (((δ * (k₀ : ℝ)) / 2) * p k) * p m := by
        ext m; ring
      rw [hexp, (hsq.mul_left _).tsum_sub (hp0.mul_left _), tsum_mul_left, tsum_mul_left, hsum_p0]
      ring
    have hbase : Summable (fun k : ℕ ↦ ∑' m : ℕ, ((k : ℝ) - (m : ℝ)) ^ 2 * p k * p m) := by
      have hnn : ∀ k : ℕ, 0 ≤ ∑' m : ℕ, ((k : ℝ) - (m : ℝ)) ^ 2 * p k * p m :=
        fun k ↦ tsum_nonneg fun m ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (hp_nn k)) (hp_nn m)
      have hbound : ∀ k : ℕ,
          (∑' m : ℕ, ((k : ℝ) - (m : ℝ)) ^ 2 * p k * p m) ≤
            (2 * (k : ℝ) ^ 2 + 2 * (∑' m : ℕ, (m : ℝ) ^ 2 * p m)) * p k := by
        intro k
        have hs1 : Summable (fun m : ℕ ↦ ((k : ℝ) - (m : ℝ)) ^ 2 * p k * p m) := by
          have h := (summable_sub_sq_mul_partitionTerm hpos hinf φ (k : ℝ)).div_const Z
          convert h.mul_left (p k) using 1; ext m; simp only [p]; ring
        have hpm2 : Summable (fun m : ℕ ↦ (m : ℝ) ^ 2 * p m) := by
          have h := (summable_sq_mul_partitionTerm hpos hinf φ).div_const Z
          convert h using 1; ext m; simp only [p]; ring
        have hs2 := (hp0.mul_left (2 * (k : ℝ) ^ 2 * p k)).add (hpm2.mul_left (2 * p k))
        have hle := hs1.tsum_le_tsum (fun m ↦ by
          have hsq : ((k : ℝ) - (m : ℝ)) ^ 2 ≤ 2 * (k : ℝ) ^ 2 + 2 * (m : ℝ) ^ 2 := by
            nlinarith [sq_nonneg ((k : ℝ) + (m : ℝ))]
          have hprod := mul_le_mul_of_nonneg_right hsq (mul_nonneg (hp_nn k) (hp_nn m))
          linarith) hs2
        rw [(hp0.mul_left _).tsum_add (hpm2.mul_left _), tsum_mul_left, tsum_mul_left, hsum_p0]
          at hle
        linarith
      have hdom : Summable (fun k : ℕ ↦
          (2 * (k : ℝ) ^ 2 + 2 * (∑' m : ℕ, (m : ℝ) ^ 2 * p m)) * p k) := by
        have h1' := ((summable_sq_mul_partitionTerm hpos hinf φ).div_const Z).mul_left 2
        have h2' := hp0.mul_left (2 * ∑' m : ℕ, (m : ℝ) ^ 2 * p m)
        convert h1'.add h2' using 1; ext k; simp only [p]; ring
      exact Summable.of_nonneg_of_le hnn hbound hdom
    have houter_s1 : Summable (fun k : ℕ ↦
        ∑' m : ℕ, ((δ / (2 * (k₀ : ℝ))) * ((k : ℝ) - (m : ℝ)) ^ 2 - (δ * (k₀ : ℝ)) / 2) *
          p k * p m) := by
      simp_rw [hinner_lhs]
      exact (hbase.mul_left _).sub (hp0.mul_left _)
    have houter_s2 : Summable (fun k : ℕ ↦
        ∑' m : ℕ, ((k : ℝ) - (m : ℝ)) * (lam k - lam m) * p k * p m) := by
      obtain ⟨c, hc, hlip⟩ := h1.exists_lipschitz
      have hnn : ∀ k : ℕ, 0 ≤ ∑' m : ℕ, ((k : ℝ) - (m : ℝ)) * (lam k - lam m) * p k * p m := by
        intro k
        refine tsum_nonneg fun m ↦ ?_
        have hmono : 0 ≤ ((k : ℝ) - (m : ℝ)) * (lam k - lam m) := by
          rcases le_total m k with hmk | hkm
          · exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hmk))
              (sub_nonneg.mpr (h2.monotone hmk))
          · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hkm))
              (sub_nonpos.mpr (h2.monotone hkm))
        exact mul_nonneg (mul_nonneg hmono (hp_nn k)) (hp_nn m)
      refine Summable.of_nonneg_of_le hnn (fun k ↦ ?_) (hbase.mul_left c)
      rw [← tsum_mul_left]
      have hs1 : Summable (fun m : ℕ ↦ ((k : ℝ) - (m : ℝ)) * (lam k - lam m) * p k * p m) := by
        have ha := hp0
        have hb := (summable_mul_partitionTerm hpos hinf φ).div_const Z
        have hc' := hsum_lam.div_const Z
        have hd := hsum_mlam.div_const Z
        have hcomb := (((ha.mul_left ((k : ℝ) * lam k * p k)).sub
          (hc'.mul_left ((k : ℝ) * p k))).sub
          (hb.mul_left (lam k * p k))).add (hd.mul_left (p k))
        convert hcomb using 1; ext m; simp only [p]; ring
      have hs2 : Summable (fun m : ℕ ↦ c * (((k : ℝ) - (m : ℝ)) ^ 2 * p k * p m)) := by
        have h := (summable_sub_sq_mul_partitionTerm hpos hinf φ (k : ℝ)).div_const Z
        convert h.mul_left (c * p k) using 1; ext m; simp only [p]; ring
      refine hs1.tsum_le_tsum (fun m ↦ ?_) hs2
      have hle_lip : ((k : ℝ) - (m : ℝ)) * (lam k - lam m) ≤ c * ((k : ℝ) - (m : ℝ)) ^ 2 := by
        rcases le_total m k with hmk | hkm
        · have := mul_le_mul_of_nonneg_left (hlip m k hmk) (sub_nonneg.mpr (Nat.cast_le.mpr hmk))
          linarith
        · have := mul_le_mul_of_nonneg_left (hlip k m hkm) (sub_nonneg.mpr (Nat.cast_le.mpr hkm))
          linarith
      have := mul_le_mul_of_nonneg_right hle_lip (mul_nonneg (hp_nn k) (hp_nn m))
      linarith
    have htot := houter_s1.tsum_le_tsum hinner_le houter_s2
    simp_rw [hinner_lhs] at htot
    rw [(hbase.mul_left _).tsum_sub (hp0.mul_left _), tsum_mul_left, tsum_mul_left,
      double_tsum_sq_sub_eq_two_mul_variance hpos hinf hφ.le, hsum_p0,
      double_tsum_cov_eq_two_mul_phi h1.zero hpos hinf hφ.le] at htot
    have hmain : (δ / (k₀ : ℝ)) * varianceDensity lam φ ≤ (2 + (δ * (k₀ : ℝ)) / 2) * φ := by
      have h1' : (δ / (2 * (k₀ : ℝ))) * (2 * varianceDensity lam φ) =
          (δ / (k₀ : ℝ)) * varianceDensity lam φ := by ring
      have h2' : (δ * (k₀ : ℝ)) / 2 ≤ ((δ * (k₀ : ℝ)) / 2) * φ := by
        nlinarith [mul_pos hδ_pos hk₀_real]
      linarith
    rw [div_le_iff₀ hφ]
    have hdk : 0 < δ / (k₀ : ℝ) := div_pos hδ_pos hk₀_real
    have hdiv := (le_div_iff₀' hdk).mpr hmain
    have hC2_eq : (2 + (δ * (k₀ : ℝ)) / 2) * φ / (δ / (k₀ : ℝ)) = C₂ * φ := by
      simp only [C₂]
      field_simp [hδ_pos.ne', hk₀_real.ne']
    linarith
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC1_pos (le_max_left _ _), fun φ hφ ↦ ?_⟩
  rcases le_or_gt φ 1 with hφ1 | hφ1
  · exact le_trans (hsmall φ hφ hφ1) (le_max_left _ _)
  · exact le_trans (hlarge φ hφ1.le) (le_max_right _ _)

/-- Exact derivative formula for the inverse fugacity $\varphi(\rho)$ at every $\rho > 0$. -/
theorem hasDerivAt_fugacity {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop)
    {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fugacity lam)
      (1 / (varianceDensity lam (fugacity lam ρ) / fugacity lam ρ)) ρ := by
  have hφ_pos : 0 < fugacity lam ρ := fugacity_pos_of_pos hpos hinf hρ
  have hmem : Set.Ici (0 : ℝ) ∈ 𝓝 ρ := Ici_mem_nhds hρ
  have hcont : ContinuousAt (fugacity lam) ρ :=
    (continuousOn_fugacity hpos hinf).continuousAt hmem
  have hderiv : HasDerivAt (meanDensity lam)
      (varianceDensity lam (fugacity lam ρ) / fugacity lam ρ) (fugacity lam ρ) :=
    hasDerivAt_meanDensity hpos hinf hφ_pos
  have hne : varianceDensity lam (fugacity lam ρ) / fugacity lam ρ ≠ 0 :=
    (div_pos (varianceDensity_pos hpos hinf hφ_pos) hφ_pos).ne'
  have hinv : ∀ᶠ y in 𝓝 ρ, meanDensity lam (fugacity lam y) = y :=
    Filter.eventually_of_mem hmem fun y hy ↦ meanDensity_fugacity hpos hinf hy
  simpa [one_div] using hderiv.of_local_left_inverse hcont hne hinv

/-- Right-derivative of the inverse fugacity at $0$: $\varphi'_+(0) = \lambda(1)$. -/
theorem hasDerivWithinAt_fugacity_zero {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop) :
    HasDerivWithinAt (fugacity lam) (lam 1) (Set.Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hnhds : 𝓝[Set.Ici (0 : ℝ) \ {0}] (0 : ℝ) = 𝓝[>] (0 : ℝ) := by
    congr 1; ext x; simp [lt_iff_le_and_ne, eq_comm]
  rw [hnhds]
  have hR_slope : Tendsto (slope (meanDensity lam) 0) (𝓝[>] (0 : ℝ)) (𝓝 (1 / lam 1)) := by
    have h := (hasDerivAt_meanDensity_zero hpos hinf).hasDerivWithinAt
      (s := Set.Ici 0)
    rw [hasDerivWithinAt_iff_tendsto_slope, hnhds] at h
    exact h
  have hφ_tend : Tendsto (fugacity lam) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h := (continuousOn_fugacity hpos hinf 0 (Set.mem_Ici.mpr le_rfl)).tendsto
      rw [fugacity_zero hpos hinf] at h
      exact h.mono_left (nhdsWithin_mono 0 fun x hx ↦ le_of_lt hx)
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact fugacity_pos_of_pos hpos hinf hy
  have hcomp : Tendsto (fun y : ℝ ↦ (slope (meanDensity lam) 0 (fugacity lam y))⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 / lam 1)⁻¹)) :=
    (hR_slope.comp hφ_tend).inv₀ (div_ne_zero one_ne_zero (hpos 1 Nat.one_pos).ne')
  rw [one_div, inv_inv] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy_pos : 0 < y := hy
  have hφ_pos : 0 < fugacity lam y := fugacity_pos_of_pos hpos hinf hy_pos
  simp only [slope_def_field, fugacity_zero hpos hinf, meanDensity_zero, sub_zero,
    meanDensity_fugacity hpos hinf hy_pos.le, inv_div]

/-- Uniform ellipticity of the inverse fugacity $\varphi$ under `JumpRateSublinear` and
`JumpRateSpectralGap`: there exist $0 < a \le A$ such that $a \le \varphi'(\xi) \le A$ for all
$\xi > 0$ and $a \xi \le \varphi(\xi) \le A \xi$ for all $\xi \ge 0$. -/
theorem exists_uniformElliptic_fugacity {lam : ℕ → ℝ}
    (h1 : JumpRateSublinear lam) (h2 : JumpRateSpectralGap lam) :
    ∃ a A : ℝ, 0 < a ∧ a ≤ A ∧
      (∀ ξ : ℝ, 0 < ξ →
        DifferentiableAt ℝ (fugacity lam) ξ ∧
          a ≤ deriv (fugacity lam) ξ ∧ deriv (fugacity lam) ξ ≤ A) ∧
      (∀ ξ : ℝ, 0 ≤ ξ → a * ξ ≤ fugacity lam ξ ∧ fugacity lam ξ ≤ A * ξ) := by
  have hpos : ∀ k : ℕ, 0 < k → 0 < lam k := fun _ hk ↦ h1.pos hk
  have hinf : Tendsto lam atTop atTop := h2.tendsto_atTop
  obtain ⟨c, hc_pos, hlb⟩ := varianceDensity_lower_bound h1 h2
  obtain ⟨M, hM_pos, hub⟩ := varianceDensity_upper_bound h1 h2
  have ha_pos : 0 < M⁻¹ := inv_pos.mpr hM_pos
  have ha_le_A : M⁻¹ ≤ c := by
    have h1_lb := hlb 1 zero_lt_one
    have h1_ub := hub 1 zero_lt_one
    have hle : 1 / c ≤ M := le_trans h1_lb h1_ub
    rw [one_div] at hle
    have hinv := inv_anti₀ (inv_pos.mpr hc_pos) hle
    rwa [inv_inv] at hinv
  have hderiv_bounds : ∀ ξ : ℝ, 0 < ξ →
      DifferentiableAt ℝ (fugacity lam) ξ ∧
        M⁻¹ ≤ deriv (fugacity lam) ξ ∧ deriv (fugacity lam) ξ ≤ c := by
    intro ξ hξ
    have hd := hasDerivAt_fugacity hpos hinf hξ
    have hφ_pos : 0 < fugacity lam ξ := fugacity_pos_of_pos hpos hinf hξ
    set q := varianceDensity lam (fugacity lam ξ) / fugacity lam ξ
    have hq_pos : 0 < q := div_pos (varianceDensity_pos hpos hinf hφ_pos) hφ_pos
    refine ⟨hd.differentiableAt, ?_, ?_⟩
    · rw [hd.deriv, one_div]
      exact (inv_le_inv₀ hM_pos hq_pos).mpr (hub _ hφ_pos)
    · rw [hd.deriv, one_div]
      have h := hlb _ hφ_pos
      rw [one_div] at h
      have hinv := inv_anti₀ (inv_pos.mpr hc_pos) h
      rwa [inv_inv] at hinv
  refine ⟨M⁻¹, c, ha_pos, ha_le_A, hderiv_bounds, fun ξ hξ ↦ ?_⟩
  rcases eq_or_lt_of_le hξ with rfl | hξ_pos
  · simp [fugacity_zero hpos hinf]
  · have hcont : ContinuousOn (fugacity lam) (Set.Icc 0 ξ) :=
      (continuousOn_fugacity hpos hinf).mono (fun x hx ↦ hx.1)
    have hdiff : DifferentiableOn ℝ (fugacity lam) (interior (Set.Icc 0 ξ)) := by
      rw [interior_Icc]
      intro x hx
      exact (hderiv_bounds x hx.1).1.differentiableWithinAt
    have hlo := (convex_Icc 0 ξ).mul_sub_le_image_sub_of_le_deriv hcont hdiff
      (fun x hx ↦ by rw [interior_Icc] at hx; exact (hderiv_bounds x hx.1).2.1)
      0 (Set.left_mem_Icc.mpr hξ) ξ (Set.right_mem_Icc.mpr hξ) hξ
    have hhi := (convex_Icc 0 ξ).image_sub_le_mul_sub_of_deriv_le hcont hdiff
      (fun x hx ↦ by rw [interior_Icc] at hx; exact (hderiv_bounds x hx.1).2.2)
      0 (Set.left_mem_Icc.mpr hξ) ξ (Set.right_mem_Icc.mpr hξ) hξ
    rw [fugacity_zero hpos hinf, sub_zero, sub_zero] at hlo hhi
    exact ⟨hlo, hhi⟩

end

end ProbabilityTheory.ZeroRange
