module

public import PaperLib.Geometry.Group.HyperbolicInvariants
public import PaperLib.Topology.MetricSpace.GromovHyperbolic
public import TauCeti.Topology.MetricSpace.Length

import PaperLib.Geometry.Group.HyperbolicCommutatorBound
import PaperLib.Geometry.Group.HyperbolicLengthAction

/-!
# Margulis Acylindricity Lemma for Hyperbolic Length Spaces

This module proves the generalized Margulis acylindricity bound for an isometric action of a group
$\Gamma$ on a $\delta$-hyperbolic length space $X$ ($\delta > 0$):
$$A(\Gamma, X, d) \le \bigl(\nu(\Gamma, X) + 3\bigr) d + A(\Gamma, X, 400\delta) + 24\delta$$
for every $d \ge 0$, together with the global acylindricity bound
$$A(\Gamma, X) \le A(\Gamma, X, 400\delta) + 24\delta.$$

## Main declarations

- `PaperLib.MulAction.acylindricityParam_le_margulis`: scale-$d$ Margulis acylindricity bound.
- `PaperLib.MulAction.globalAcylindricityParam_le_of_isLengthSpace`: global acylindricity bound
  $A(\Gamma, X) \le A(\Gamma, X, 400\delta) + 24\delta$.
- `PaperLib.MulAction.margulis_witness_int_real`,
  `PaperLib.MulAction.globalAcylindricityParam_witness_int_real`,
  `PaperLib.MulAction.not_isGromovHyperbolicWith_one_prod_real`,
  `PaperLib.MulAction.ediam_actionApproxFix_elementary_gt_acylindricityParam`: concrete positive
  and negative witnesses on `Multiplicative ℤ` acting on `ℝ` and on `ℝ × ℝ`.

## Axioms

All results use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter Set Topology
open scoped ENNReal Pointwise

namespace PaperLib

namespace MulAction

open _root_.MulAction

/-! ### 1. Margulis Acylindricity Bounds -/

section MargulisAcylindricity

private lemma dist_smul_le_of_eq_or_inv {Γ X : Type*} [Group Γ] [PseudoMetricSpace X]
    [MulAction Γ X] [IsIsometricSMul Γ X] {g₀ g : Γ} {x : X} {d : ℝ}
    (h : g₀ = g ∨ g₀ = g⁻¹) (hd : dist (g • x) x ≤ d) : dist (g₀ • x) x ≤ d := by
  rcases h with rfl | rfl
  · exact hd
  · have h1 : dist (g⁻¹ • x) x = dist x (g • x) := by
      rw [← dist_smul g (g⁻¹ • x) x, smul_inv_smul]
    rw [h1, dist_comm]
    exact hd

private lemma closure_pair_eq_of_eq_or_inv {Γ : Type*} [Group Γ] {a b₀ b : Γ}
    (h : b₀ = b ∨ b₀ = b⁻¹) :
    Subgroup.closure ({a, b₀} : Set Γ) = Subgroup.closure ({a, b} : Set Γ) := by
  rcases h with rfl | rfl
  · rfl
  · apply le_antisymm
    · refine (Subgroup.closure_le _).mpr ?_
      rintro u (rfl | rfl)
      · exact Subgroup.subset_closure (Or.inl rfl)
      · exact Subgroup.inv_mem _ (Subgroup.subset_closure (Or.inr rfl))
    · refine (Subgroup.closure_le _).mpr ?_
      rintro u (rfl | rfl)
      · exact Subgroup.subset_closure (Or.inl rfl)
      · have hu : u⁻¹ ∈ Subgroup.closure ({a, u⁻¹} : Set Γ) :=
          Subgroup.subset_closure (Or.inr rfl)
        exact SetLike.mem_coe.mpr (by simpa only [inv_inv] using Subgroup.inv_mem _ hu)

private lemma dist_conj_pow_smul {Γ X : Type*} [Group Γ] [PseudoMetricSpace X]
    [MulAction Γ X] [IsIsometricSMul Γ X] (g u : Γ) (k : ℕ) (z : X) :
    dist ((g ^ k * u * g⁻¹ ^ k) • z) z = dist (u • ((g⁻¹ ^ k) • z)) ((g⁻¹ ^ k) • z) := by
  have h1 : (g ^ k * u * g⁻¹ ^ k) • z = (g ^ k) • (u • ((g⁻¹ ^ k) • z)) := by
    simp only [mul_smul]
  have h2 : z = (g ^ k) • ((g⁻¹ ^ k) • z) := by
    rw [← mul_smul, inv_pow, mul_inv_cancel, one_smul]
  rw [h1]
  conv_lhs => rhs; rw [h2]
  rw [dist_smul]

private lemma step_orient_gamma {Γ X : Type*} [Group Γ] [PseudoMetricSpace X]
    [MulAction Γ X] [IsIsometricSMul Γ X] {δ d ε : ℝ}
    (hδ : _root_.Metric.IsGromovHyperbolicWith δ X) (hδ_pos : 0 < δ)
    (hε : 0 < ε) (hε_le : 100 * ε ≤ δ) (hd_le : 400 * δ < d)
    {m k₀ : ℕ} (hk₀m : k₀ ≤ m) {x y p₀ z : X} {τ₀ γ : Γ}
    (hτ₀x : dist (τ₀ • x) x ≤ d) (hτ₀y : dist (τ₀ • y) y ≤ d)
    (hγx : dist (γ • x) x ≤ d) (hγy : dist (γ • y) y ≤ d)
    (hlox_τ₀ : IsLoxodromic X τ₀) (hℓτ : 350 * δ < stableTranslationLength x τ₀)
    (hxp₀ : dist x p₀ = d + 3 * δ) (hp₀y : d + 3 * δ < dist p₀ y)
    (hp₀_gp : _root_.Metric.gromovProduct p₀ x y ≤ ε / 2)
    (hz_gp : _root_.Metric.gromovProduct z x y ≤ ε / 2)
    (hxz : ((m : ℝ) + 2) * d + 21 * δ ≤ dist x z) (hzy : d + 3 * δ ≤ dist z y)
    (hτ_p : dist x p₀ + 150 * δ < dist x (τ₀ • p₀))
    (hτ_z : dist x z + 150 * δ < dist x (τ₀ • z))
    (hmv : 400 * δ < dist (γ • ((τ₀⁻¹ ^ k₀) • z)) ((τ₀⁻¹ ^ k₀) • z)) :
    ∃ γ₀ : Γ, (γ₀ = γ ∨ γ₀ = γ⁻¹) ∧ IsLoxodromic X γ₀ ∧ IsLoxodromic X γ ∧
      327 * δ < stableTranslationLength x γ₀ ∧
      ∃ α₀ : ℝ, 0 ≤ α₀ ∧ α₀ ≤ 16 * δ + 2.5 * ε ∧
      ∃ p : X, _root_.Metric.gromovProduct p x y ≤ α₀ ∧
        d + α₀ + 2 * δ < dist x p ∧ d + α₀ + 2 * δ < dist p y ∧
        dist x p + 310 * δ < dist x (γ₀ • p) := by
  let p : X := (τ₀⁻¹ ^ k₀) • z
  have hd_nn : 0 ≤ d := by linarith
  have hxp : 2 * d + 21 * δ ≤ dist x p := by
    have hpow : ∀ n : ℕ, dist x ((τ₀⁻¹ ^ n) • x) ≤ (n : ℝ) * d := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ihn =>
        have hsucc : (τ₀⁻¹ ^ (n + 1)) • x = τ₀⁻¹ • ((τ₀⁻¹ ^ n) • x) := by
          rw [← mul_smul, ← pow_succ']
        have htri := dist_triangle x (τ₀⁻¹ • x) ((τ₀⁻¹ ^ (n + 1)) • x)
        rw [hsucc, dist_smul] at htri
        have hinv : dist x (τ₀⁻¹ • x) ≤ d := by
          have h1 : dist x (τ₀⁻¹ • x) = dist (τ₀ • x) x := by
            rw [← dist_smul τ₀ x (τ₀⁻¹ • x), smul_inv_smul]
          linarith
        rw [hsucc]
        push_cast
        linarith
    have hpowk := hpow k₀
    have htri := dist_triangle ((τ₀⁻¹ ^ k₀) • x) x p
    rw [dist_smul, dist_comm ((τ₀⁻¹ ^ k₀) • x) x] at htri
    have hk₀_le : (k₀ : ℝ) * d ≤ (m : ℝ) * d :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk₀m) hd_nn
    linarith
  rcases Nat.eq_zero_or_pos k₀ with hk0 | hkpos
  · have hp_eq : p = z := by simp [p, hk0]
    have hp_gp : _root_.Metric.gromovProduct p x y ≤ ε / 2 := by rw [hp_eq]; exact hz_gp
    have hpy : d + ε / 2 + 2 * δ < dist p y := by rw [hp_eq]; linarith
    obtain ⟨γ₀, h1, h2, h3, _, h5⟩ := orient_and_isLoxodromic_of_move
      hδ hγx hγy hp_gp (by linarith) hpy (by rw [dist_comm]; linarith)
    have hlox_γ : IsLoxodromic X γ := by
      rcases h1 with rfl | rfl
      · exact h2
      · simpa only [inv_inv] using h2.inv
    exact ⟨γ₀, h1, h2, hlox_γ, by rw [dist_comm] at hmv; linarith,
      ε / 2, by positivity, by linarith, p, hp_gp, by linarith, hpy,
      by rw [dist_comm] at hmv; linarith⟩
  · have hτ_le_d : stableTranslationLength x τ₀ ≤ d :=
      (stableTranslationLength_le_dist x τ₀).trans (by rw [dist_comm]; exact hτ₀x)
    have hmove_z : 150 * δ < dist z (τ₀ • z) := by
      have htri := dist_triangle x z (τ₀ • z)
      linarith
    have hxz_low : d + ε / 2 + 2 * δ < dist x z := by
      have : (0 : ℝ) ≤ ((m : ℝ) + 1) * d := by positivity
      linarith
    have hopp_z : _root_.Metric.gromovProduct z (τ₀⁻¹ • z) (τ₀ • z) ≤ 3 * δ + ε := by
      have h1 := gromovProduct_inv_smul_self_smul_le hδ hτ₀x hτ₀y hz_gp
        hxz_low (by linarith) hτ_z (by linarith)
      linarith
    have hpz_le : dist p z ≤ (k₀ : ℝ) * d + 10 * δ + 2 * ε := by
      have h1 := dist_inv_pow_le_mul_stableTranslationLength hδ (C := 3 * δ + ε)
        (by linarith) hopp_z x k₀
      rw [dist_comm z p] at h1
      have h2 : (k₀ : ℝ) * stableTranslationLength x τ₀ ≤ (k₀ : ℝ) * d :=
        mul_le_mul_of_nonneg_left hτ_le_d (Nat.cast_nonneg k₀)
      linarith
    have hpz_low : 350 * δ < dist p z := by
      have h1 := mul_stableTranslationLength_le_dist_pow z τ₀⁻¹ k₀
      rw [stableTranslationLength_inv,
        ← stableTranslationLength_indep_basepoint x z τ₀] at h1
      have h2 : (1 : ℝ) * stableTranslationLength x τ₀ ≤
          (k₀ : ℝ) * stableTranslationLength x τ₀ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hkpos) (by linarith)
      rw [dist_comm] at h1
      linarith
    have hmove_p : 150 * δ < dist p₀ (τ₀ • p₀) := by
      have htri := dist_triangle x p₀ (τ₀ • p₀)
      linarith
    have hxp₀_low : d + ε / 2 + 2 * δ < dist x p₀ := by linarith
    have hp₀y_low : d + ε / 2 + 2 * δ < dist p₀ y := by linarith
    have hgp_p : _root_.Metric.gromovProduct (τ₀ • p₀) x y ≤ ε / 2 + 2 * δ :=
      gromovProduct_smul_le hδ hτ₀x hτ₀y hp₀_gp hxp₀_low hp₀y_low
    have hinv_p : dist x (τ₀⁻¹ • p₀) ≤ dist x p₀ := by
      have h1 := dist_inv_smul_endpoint_le hδ hτ₀x hp₀_gp hgp_p
        (by linarith) (by linarith)
      linarith
    have hgp_pinv : _root_.Metric.gromovProduct (τ₀⁻¹ • p₀) x y ≤ 2 * δ + ε / 2 := by
      have h1 := gromovProduct_smul_le hδ (dist_smul_le_of_eq_or_inv (Or.inr rfl) hτ₀x)
        (dist_smul_le_of_eq_or_inv (Or.inr rfl) hτ₀y) hp₀_gp hxp₀_low hp₀y_low
      linarith
    have hopp_p : _root_.Metric.gromovProduct p₀ (τ₀⁻¹ • p₀) (τ₀ • p₀) ≤ 3 * δ + ε := by
      have h1 := gromovProduct_inv_smul_self_smul_le hδ hτ₀x hτ₀y hp₀_gp
        hxp₀_low hp₀y_low hτ_p (by linarith)
      linarith
    have hpa_ord : dist x p₀ ≤ dist x z := by
      have : (0 : ℝ) ≤ ((m : ℝ) + 1) * d := by positivity
      linarith
    have hpa_big : 300 * δ < dist p₀ z := by
      have htri := dist_triangle x p₀ z
      have : (0 : ℝ) ≤ (m : ℝ) * d := by positivity
      linarith
    have hkp₀ : 16 * δ + 2 * ε < dist p₀ p := by
      have htri := dist_triangle x p₀ p
      linarith
    have hkbd : dist p z + 15 * δ + 2 * ε < dist p₀ z := by
      have htri := dist_triangle x p₀ z
      have hk₀_le : (k₀ : ℝ) * d ≤ (m : ℝ) * d :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk₀m) hd_nn
      linarith
    have hstay : _root_.Metric.gromovProduct p p₀ z ≤ 14 * δ + 2 * ε := by
      have h1 := interior_orbit_stay_near hδ hp₀_gp hz_gp hpa_ord
        (C := 3 * δ + ε) (α' := 2 * δ + ε / 2)
        (by linarith) (by rw [max_eq_right (by linarith)]; linarith)
        hinv_p hgp_pinv hopp_p (by linarith) hopp_z hlox_τ₀
        (by rw [max_eq_right (by linarith)]; linarith)
        k₀ (by linarith) (by linarith) (by linarith)
      linarith
    have hp_gp : _root_.Metric.gromovProduct p x y ≤ 16 * δ + 2.5 * ε := by
      have h1 := PaperLib.Metric.gromovProduct_between_transfer hδ hstay hp₀_gp hz_gp
      rw [max_self] at h1
      linarith
    have hxp_le : dist x p ≤ dist x z - dist p z + 30 * δ + 5 * ε := by
      have hp₀z := PaperLib.Metric.dist_le_of_gromovProduct_le_of_le hδ
        hp₀_gp hz_gp hpa_ord (by linarith)
      have hgp1 := hstay
      rw [_root_.Metric.gromovProduct_eq, dist_comm p p₀] at hgp1
      have htri := dist_triangle x p₀ p
      linarith
    have hpy : d + (16 * δ + 2.5 * ε) + 2 * δ < dist p y := by
      have htri := dist_triangle x p y
      have hz_eq := hz_gp
      rw [_root_.Metric.gromovProduct_eq, dist_comm z x] at hz_eq
      linarith
    obtain ⟨γ₀, h1, h2, h3, _, h5⟩ := orient_and_isLoxodromic_of_move
      hδ hγx hγy hp_gp (by linarith) hpy (by rw [dist_comm]; linarith)
    have hlox_γ : IsLoxodromic X γ := by
      rcases h1 with rfl | rfl
      · exact h2
      · simpa only [inv_inv] using h2.inv
    exact ⟨γ₀, h1, h2, hlox_γ, by rw [dist_comm] at hmv; linarith,
      16 * δ + 2.5 * ε, by positivity, le_rfl,
      p, hp_gp, by linarith, hpy, by rw [dist_comm] at hmv; linarith⟩

private lemma commutator_approxFix_contra {Γ X : Type*} [Group Γ] [PseudoMetricSpace X]
    [MulAction Γ X] [IsIsometricSMul Γ X] [TauCeti.IsLengthSpace X]
    [_root_.Metric.IsGromovHyperbolic X] {δ d ε R : ℝ}
    (hδ : _root_.Metric.IsGromovHyperbolicWith δ X) (hδ_pos : 0 < δ)
    (hε : 0 < ε) (hε_le : 100 * ε ≤ δ) (hd_le : 400 * δ < d)
    {m : ℕ} (hm : (m : ℕ∞) = nuInvariant Γ X)
    (hR_nn : 0 ≤ R) (hR_eq : ENNReal.ofReal R = acylindricityParam Γ X (400 * δ))
    {x y p₀ a b : X} {τ₀ γ : Γ}
    (hτ₀x : dist (τ₀ • x) x ≤ d) (hτ₀y : dist (τ₀ • y) y ≤ d)
    (hγx : dist (γ • x) x ≤ d) (hγy : dist (γ • y) y ≤ d)
    (hlox_τ₀ : IsLoxodromic X τ₀) (hℓτ : 350 * δ < stableTranslationLength x τ₀)
    (hγτ₀_non : IsNonElementaryAction (Subgroup.closure ({γ, τ₀} : Set Γ)) X)
    (hxp₀ : dist x p₀ = d + 3 * δ) (hp₀y : d + 3 * δ < dist p₀ y)
    (hp₀_gp : _root_.Metric.gromovProduct p₀ x y ≤ ε / 2)
    (ha_gp : _root_.Metric.gromovProduct a x y ≤ ε / 2)
    (hb_gp : _root_.Metric.gromovProduct b x y ≤ ε / 2)
    (hxa : dist x a = ((m : ℝ) + 2) * d + 21 * δ + 5 * ε)
    (hxa_le_xb : dist x a ≤ dist x b)
    (hay : d + 3 * δ ≤ dist a y) (hby : d + 3 * δ ≤ dist b y)
    (hab_gt : R < dist a b)
    (hτ_p : dist x p₀ + 150 * δ < dist x (τ₀ • p₀))
    (hτ_a : dist x a + 150 * δ < dist x (τ₀ • a))
    (hτ_b : dist x b + 150 * δ < dist x (τ₀ • b))
    {k₀ : ℕ} (hk₀m : k₀ ≤ m)
    (hk₀_move : dist (γ • ((τ₀⁻¹ ^ k₀) • a)) ((τ₀⁻¹ ^ k₀) • a) ≤ 400 * δ →
      400 * δ < dist (γ • ((τ₀⁻¹ ^ k₀) • b)) ((τ₀⁻¹ ^ k₀) • b)) : False := by
  have hγ_orient : ∃ γ₀ : Γ, (γ₀ = γ ∨ γ₀ = γ⁻¹) ∧ IsLoxodromic X γ₀ ∧
      IsLoxodromic X γ ∧ 327 * δ < stableTranslationLength x γ₀ ∧
      ∃ α₀ : ℝ, 0 ≤ α₀ ∧ α₀ ≤ 16 * δ + 2.5 * ε ∧
      ∃ p : X, _root_.Metric.gromovProduct p x y ≤ α₀ ∧
        d + α₀ + 2 * δ < dist x p ∧ d + α₀ + 2 * δ < dist p y ∧
        dist x p + 310 * δ < dist x (γ₀ • p) := by
    by_cases ha_le : dist (γ • ((τ₀⁻¹ ^ k₀) • a)) ((τ₀⁻¹ ^ k₀) • a) ≤ 400 * δ
    · exact step_orient_gamma hδ hδ_pos hε hε_le hd_le hk₀m hτ₀x hτ₀y hγx hγy hlox_τ₀ hℓτ
        hxp₀ hp₀y hp₀_gp hb_gp (by linarith) hby hτ_p hτ_b (hk₀_move ha_le)
    · exact step_orient_gamma hδ hδ_pos hε hε_le hd_le hk₀m hτ₀x hτ₀y hγx hγy hlox_τ₀ hℓτ
        hxp₀ hp₀y hp₀_gp ha_gp (by linarith) hay hτ_p hτ_a (lt_of_not_ge ha_le)
  obtain ⟨γ₀, hγ₀_eq, hlox_γ₀, _, hℓ_γ₀, α₀, hα₀_nn, hα₀_le, p, hp_gp, hxp, hpy,
    hγ₀_fwd⟩ := hγ_orient
  have hγ₀x : dist (γ₀ • x) x ≤ d := dist_smul_le_of_eq_or_inv hγ₀_eq hγx
  have hγ₀y : dist (γ₀ • y) y ≤ d := dist_smul_le_of_eq_or_inv hγ₀_eq hγy
  have hxp₀_gt : d + ε / 2 + 2 * δ < dist x p₀ := by linarith
  have hd_nn : 0 ≤ d := by linarith
  have hxa_gt : d + ε / 2 + 2 * δ < dist x a := by
    have : (0 : ℝ) ≤ ((m : ℝ) + 1) * d := by positivity
    linarith
  have hxb_gt : d + ε / 2 + 2 * δ < dist x b := by linarith
  have hmax_le : max α₀ (ε / 2) ≤ 16 * δ + 2.5 * ε := max_le hα₀_le (by linarith)
  have hγ_p : dist x p₀ + 150 * δ < dist x (γ₀ • p₀) := by
    have h := dist_smul_endpoint_gt_of_shift hδ hγ₀x hγ₀y hp_gp hp₀_gp
      hxp hpy hxp₀_gt (by linarith) hγ₀_fwd (by positivity)
    linarith
  have hγ_a : dist x a + 150 * δ < dist x (γ₀ • a) := by
    have h := dist_smul_endpoint_gt_of_shift hδ hγ₀x hγ₀y hp_gp ha_gp
      hxp hpy hxa_gt (by linarith) hγ₀_fwd (by positivity)
    linarith
  have hγ_b : dist x b + 150 * δ < dist x (γ₀ • b) := by
    have h := dist_smul_endpoint_gt_of_shift hδ hγ₀x hγ₀y hp_gp hb_gp
      hxp hpy hxb_gt (by linarith) hγ₀_fwd (by positivity)
    linarith
  have hγ₀τ₀_non : IsNonElementaryAction (Subgroup.closure ({γ₀, τ₀} : Set Γ)) X := by
    have hcl : Subgroup.closure ({γ₀, τ₀} : Set Γ) = Subgroup.closure ({γ, τ₀} : Set Γ) := by
      rw [pair_comm γ₀ τ₀, pair_comm γ τ₀]
      exact closure_pair_eq_of_eq_or_inv hγ₀_eq
    rw [hcl]
    exact hγτ₀_non
  have hcγ₀_non := isNonElementaryAction_commutator_pair hδ hlox_γ₀ hγ₀τ₀_non
  let c : Γ := τ₀ * γ₀ * τ₀⁻¹ * γ₀⁻¹
  let W : Set Γ := {u : Γ | ∃ j ≤ m, u = γ₀ ^ j * c * γ₀⁻¹ ^ j}
  have hW_non : IsNonElementaryAction (Subgroup.closure W) X := by
    by_contra hW_elem
    have he := (nuInvariant_le_iff (Γ := Γ) (X := X) m).mp (le_of_eq hm.symm)
      c γ₀ hlox_γ₀ ((isElementaryAction_iff).mpr hW_elem)
    exact (isElementaryAction_iff.mp he) hcγ₀_non
  have haW : a ∈ actionApproxFix Γ X W (400 * δ) := by
    refine mem_actionApproxFix.mpr ?_
    rintro _ ⟨j, hj, rfl⟩
    rw [dist_conj_pow_smul]
    have h := commutator_disp_le hδ (α := ε / 2) (s := 150 * δ) (L := 327 * δ)
      (by linarith) (by linarith) (by linarith) hτ₀x hτ₀y hγ₀x hγ₀y
      hp₀_gp ha_gp (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) hτ_p hτ_a hγ_p hγ_a hℓ_γ₀ hj
    linarith
  have hbW : b ∈ actionApproxFix Γ X W (400 * δ) := by
    refine mem_actionApproxFix.mpr ?_
    rintro _ ⟨j, hj, rfl⟩
    rw [dist_conj_pow_smul]
    have h := commutator_disp_le hδ (α := ε / 2) (s := 150 * δ) (L := 327 * δ)
      (by linarith) (by linarith) (by linarith) hτ₀x hτ₀y hγ₀x hγ₀y
      hp₀_gp hb_gp (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) hτ_p hτ_b hγ_p hγ_b hℓ_γ₀ hj
    linarith
  have hed := (_root_.Metric.edist_le_ediam_of_mem haW hbW).trans
    (ediam_actionApproxFix_le_acylindricityParam hW_non (400 * δ))
  rw [← hR_eq, edist_dist, ENNReal.ofReal_le_ofReal_iff hR_nn] at hed
  linarith

/-- Generalized Margulis acylindricity bound for an isometric action of $\Gamma$ on a
$\delta$-hyperbolic length space $X$ ($\delta > 0$): for every $d \ge 0$,
$$A(\Gamma, X, d) \le \bigl(\nu(\Gamma, X) + 3\bigr) d + A(\Gamma, X, 400\delta) + 24\delta.$$ -/
theorem acylindricityParam_le_margulis {Γ X : Type*} [Group Γ] [PseudoMetricSpace X]
    [MulAction Γ X] [IsIsometricSMul Γ X] [TauCeti.IsLengthSpace X]
    [_root_.Metric.IsGromovHyperbolic X] {δ : ℝ} (hδ : _root_.Metric.IsGromovHyperbolicWith δ X)
    (hδ_pos : 0 < δ) {d : ℝ} (hd : 0 ≤ d) :
    acylindricityParam Γ X d ≤
      ((nuInvariant Γ X).toENNReal + 3) * ENNReal.ofReal d +
        acylindricityParam Γ X (400 * δ) + ENNReal.ofReal (24 * δ) := by
  by_cases hd_le : d ≤ 400 * δ
  · calc acylindricityParam Γ X d
        ≤ acylindricityParam Γ X (400 * δ) := acylindricityParam_mono hd_le
      _ ≤ ((nuInvariant Γ X).toENNReal + 3) * ENNReal.ofReal d +
            acylindricityParam Γ X (400 * δ) + ENNReal.ofReal (24 * δ) := by
          rw [add_assoc]; exact le_add_of_nonneg_of_le bot_le le_self_add
  · push Not at hd_le
    have hd_pos : 0 < d := (by positivity : 0 < 400 * δ).trans hd_le
    by_cases hnu : nuInvariant Γ X = ⊤
    · rw [hnu, ENat.toENNReal_top, top_add, ENNReal.top_mul (ENNReal.ofReal_pos.mpr hd_pos).ne',
        top_add, top_add]
      exact le_top
    · by_cases hA : acylindricityParam Γ X (400 * δ) = ⊤
      · rw [hA, add_top, top_add]; exact le_top
      · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hnu
        let R : ℝ := (acylindricityParam Γ X (400 * δ)).toReal
        have hR_nn : 0 ≤ R := ENNReal.toReal_nonneg
        have hR_eq : ENNReal.ofReal R = acylindricityParam Γ X (400 * δ) :=
          ENNReal.ofReal_toReal hA
        have hrhs : ((nuInvariant Γ X).toENNReal + 3) * ENNReal.ofReal d +
            acylindricityParam Γ X (400 * δ) + ENNReal.ofReal (24 * δ) =
            ENNReal.ofReal (((m : ℝ) + 3) * d + R + 24 * δ) := by
          rw [← hm, ENat.toENNReal_coe, ← hR_eq]
          have h3 : ((m : ℝ≥0∞) + 3) = ENNReal.ofReal ((m : ℝ) + 3) := by
            rw [ENNReal.ofReal_add (Nat.cast_nonneg m) (by norm_num),
              ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
          rw [h3, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) hR_nn,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
        rw [hrhs, acylindricityParam_def]
        refine iSup_le fun U ↦ iSup_le fun hU ↦ _root_.Metric.ediam_le_iff.mpr fun x hx y hy ↦ ?_
        rw [edist_dist]
        refine ENNReal.ofReal_le_ofReal ?_
        by_contra! hgt
        let gap : ℝ := dist x y - (((m : ℝ) + 3) * d + R + 24 * δ)
        have hgap : 0 < gap := sub_pos.mpr hgt
        let ε : ℝ := min (δ / 100) (gap / 20)
        have hε : 0 < ε := lt_min (by positivity) (by positivity)
        have hε_le : 100 * ε ≤ δ := by have := min_le_left (δ / 100) (gap / 20); linarith
        have hε_gap : 20 * ε ≤ gap := by have := min_le_right (δ / 100) (gap / 20); linarith
        have hm2_nn : (0 : ℝ) ≤ (m + 2 : ℝ) * d := mul_nonneg (by positivity) hd
        obtain ⟨p₀, p₀', hxp₀, hxp₀', hp₀_sum⟩ := exists_two_points_on_eps_geodesic x y
          (sa := d + 3 * δ) (sb := d + 3 * δ) (by positivity) le_rfl (by linarith) hε
        obtain ⟨a, b, hxa, hxb, hab_sum⟩ := exists_two_points_on_eps_geodesic x y
          (sa := ((m : ℝ) + 2) * d + 21 * δ + 5 * ε) (sb := dist x y - (d + 3 * δ))
          (by positivity) (by linarith) (by linarith) hε
        have hp₀_gp : _root_.Metric.gromovProduct p₀ x y ≤ ε / 2 := by
          rw [_root_.Metric.gromovProduct_eq, dist_comm p₀ x]
          linarith [dist_triangle p₀ p₀' y, hxp₀, hxp₀']
        have ha_gp : _root_.Metric.gromovProduct a x y ≤ ε / 2 := by
          rw [_root_.Metric.gromovProduct_eq, dist_comm a x]; linarith [dist_triangle a b y]
        have hb_gp : _root_.Metric.gromovProduct b x y ≤ ε / 2 := by
          rw [_root_.Metric.gromovProduct_eq, dist_comm b x]; linarith [dist_triangle x a b]
        have hp₀y : d + 3 * δ < dist p₀ y := by
          have : (0 : ℝ) ≤ (m + 1 : ℝ) * d := by positivity
          have := dist_triangle x p₀ y; linarith
        have hay : d + 3 * δ ≤ dist a y := by
          have := dist_triangle x a y; linarith
        have hby : d + 3 * δ ≤ dist b y := by
          have := dist_triangle x b y; linarith
        have hxa_le_xb : dist x a ≤ dist x b := by linarith
        have hab_gt : R < dist a b := by
          have := dist_triangle x a b; linarith
        by_cases hall : ∀ u ∈ U, dist (u • a) a ≤ 400 * δ ∧ dist (u • b) b ≤ 400 * δ
        · have ha_mem : a ∈ actionApproxFix Γ X U (400 * δ) :=
            mem_actionApproxFix.mpr fun u hu ↦ (hall u hu).1
          have hb_mem : b ∈ actionApproxFix Γ X U (400 * δ) :=
            mem_actionApproxFix.mpr fun u hu ↦ (hall u hu).2
          have hed := (_root_.Metric.edist_le_ediam_of_mem ha_mem hb_mem).trans
            (ediam_actionApproxFix_le_acylindricityParam hU (400 * δ))
          rw [← hR_eq, edist_dist, ENNReal.ofReal_le_ofReal_iff hR_nn] at hed
          linarith
        · push Not at hall
          obtain ⟨τ, hτU, hτ_move⟩ := hall
          have hτx : dist (τ • x) x ≤ d := (mem_actionApproxFix.mp hx) τ hτU
          have hτy : dist (τ • y) y ≤ d := (mem_actionApproxFix.mp hy) τ hτU
          have hxa_gt : d + ε / 2 + 2 * δ < dist x a := by
            have : (0 : ℝ) ≤ (m + 1 : ℝ) * d := by positivity
            linarith
          have hxb_gt : d + ε / 2 + 2 * δ < dist x b := by linarith
          have hτ_orient : ∃ τ₀ : Γ, (τ₀ = τ ∨ τ₀ = τ⁻¹) ∧ IsLoxodromic X τ₀ ∧
              IsLoxodromic X τ ∧ ∃ zτ ∈ ({a, b} : Set X),
              _root_.Metric.gromovProduct zτ x y ≤ ε / 2 ∧
              d + ε / 2 + 2 * δ < dist x zτ ∧ d + ε / 2 + 2 * δ < dist zτ y ∧
              dist x zτ + 310 * δ < dist x (τ₀ • zτ) ∧
              350 * δ < stableTranslationLength x τ₀ := by
            by_cases ha_le : dist (τ • a) a ≤ 400 * δ
            · have hb_mv : 400 * δ < dist b (τ • b) := by
                rw [dist_comm]; exact hτ_move ha_le
              obtain ⟨τ₀, h1, h2, h3, _, h5⟩ :=
                orient_and_isLoxodromic_of_move hδ hτx hτy hb_gp (by linarith) (by linarith)
                  (by linarith)
              have hτ_lox : IsLoxodromic X τ := by
                rcases h1 with rfl | rfl
                · exact h2
                · simpa only [inv_inv] using h2.inv
              exact ⟨τ₀, h1, h2, hτ_lox, b, Or.inr rfl, hb_gp, by linarith, by linarith,
                by linarith, by linarith⟩
            · have ha_mv : 400 * δ < dist a (τ • a) := by
                rw [dist_comm]; exact lt_of_not_ge ha_le
              obtain ⟨τ₀, h1, h2, h3, _, h5⟩ :=
                orient_and_isLoxodromic_of_move hδ hτx hτy ha_gp (by linarith) (by linarith)
                  (by linarith)
              have hτ_lox : IsLoxodromic X τ := by
                rcases h1 with rfl | rfl
                · exact h2
                · simpa only [inv_inv] using h2.inv
              exact ⟨τ₀, h1, h2, hτ_lox, a, Or.inl rfl, ha_gp, by linarith, by linarith,
                by linarith, by linarith⟩
          obtain ⟨τ₀, hτ₀_eq, hlox_τ₀, hlox_τ, zτ, _, hzτ_gp, hxzτ, hzτy, hτ₀_fwd, hℓτ⟩ :=
            hτ_orient
          have hτ₀x : dist (τ₀ • x) x ≤ d := dist_smul_le_of_eq_or_inv hτ₀_eq hτx
          have hτ₀y : dist (τ₀ • y) y ≤ d := dist_smul_le_of_eq_or_inv hτ₀_eq hτy
          have hτ_p : dist x p₀ + 150 * δ < dist x (τ₀ • p₀) := by
            have h := dist_smul_endpoint_gt_of_shift hδ hτ₀x hτ₀y hzτ_gp hp₀_gp
              hxzτ hzτy (by linarith) (by linarith) hτ₀_fwd (by positivity)
            rw [max_self] at h
            linarith
          have hτ_a : dist x a + 150 * δ < dist x (τ₀ • a) := by
            have h := dist_smul_endpoint_gt_of_shift hδ hτ₀x hτ₀y hzτ_gp ha_gp
              hxzτ hzτy hxa_gt (by linarith) hτ₀_fwd (by positivity)
            rw [max_self] at h
            linarith
          have hτ_b : dist x b + 150 * δ < dist x (τ₀ • b) := by
            have h := dist_smul_endpoint_gt_of_shift hδ hτ₀x hτ₀y hzτ_gp hb_gp
              hxzτ hzτy hxb_gt (by linarith) hτ₀_fwd (by positivity)
            rw [max_self] at h
            linarith
          obtain ⟨γ, hγU, hγτ_non⟩ := isNonElementaryAction_closure_imp_exists_pair hδ hU hlox_τ
          have hγτ₀_non : IsNonElementaryAction (Subgroup.closure ({γ, τ₀} : Set Γ)) X := by
            rw [closure_pair_eq_of_eq_or_inv hτ₀_eq]
            exact hγτ_non
          by_cases hγ_small : ∀ k ≤ m,
              dist (γ • ((τ₀⁻¹ ^ k) • a)) ((τ₀⁻¹ ^ k) • a) ≤ 400 * δ ∧
              dist (γ • ((τ₀⁻¹ ^ k) • b)) ((τ₀⁻¹ ^ k) • b) ≤ 400 * δ
          · let V : Set Γ := {u : Γ | ∃ k ≤ m, u = τ₀ ^ k * γ * τ₀⁻¹ ^ k}
            have hV_non : IsNonElementaryAction (Subgroup.closure V) X := by
              by_contra hV_elem
              have he := (nuInvariant_le_iff (Γ := Γ) (X := X) m).mp (le_of_eq hm.symm)
                γ τ₀ hlox_τ₀ ((isElementaryAction_iff).mpr hV_elem)
              exact (isElementaryAction_iff.mp he) hγτ₀_non
            have haV : a ∈ actionApproxFix Γ X V (400 * δ) := by
              refine mem_actionApproxFix.mpr ?_
              rintro _ ⟨k, hk, rfl⟩
              rw [dist_conj_pow_smul]
              exact (hγ_small k hk).1
            have hbV : b ∈ actionApproxFix Γ X V (400 * δ) := by
              refine mem_actionApproxFix.mpr ?_
              rintro _ ⟨k, hk, rfl⟩
              rw [dist_conj_pow_smul]
              exact (hγ_small k hk).2
            have hed := (_root_.Metric.edist_le_ediam_of_mem haV hbV).trans
              (ediam_actionApproxFix_le_acylindricityParam hV_non (400 * δ))
            rw [← hR_eq, edist_dist, ENNReal.ofReal_le_ofReal_iff hR_nn] at hed
            linarith
          · push Not at hγ_small
            obtain ⟨k₀, hk₀m, hk₀_move⟩ := hγ_small
            have hγx : dist (γ • x) x ≤ d := (mem_actionApproxFix.mp hx) γ hγU
            have hγy : dist (γ • y) y ≤ d := (mem_actionApproxFix.mp hy) γ hγU
            exact commutator_approxFix_contra hδ hδ_pos hε hε_le hd_le hm hR_nn hR_eq
              hτ₀x hτ₀y hγx hγy hlox_τ₀ hℓτ hγτ₀_non hxp₀ hp₀y hp₀_gp ha_gp hb_gp hxa
              hxa_le_xb hay hby hab_gt hτ_p hτ_a hτ_b hk₀m hk₀_move

/-- Global acylindricity bound: $A(\Gamma, X) \le A(\Gamma, X, 400\delta) + 24\delta$ for every
isometric action of $\Gamma$ on a $\delta$-hyperbolic length space $X$ ($\delta > 0$). -/
theorem globalAcylindricityParam_le_of_isLengthSpace {Γ X : Type*} [Group Γ] [PseudoMetricSpace X]
    [MulAction Γ X] [IsIsometricSMul Γ X] [TauCeti.IsLengthSpace X]
    [_root_.Metric.IsGromovHyperbolic X] {δ : ℝ} (hδ : _root_.Metric.IsGromovHyperbolicWith δ X)
    (hδ_pos : 0 < δ) :
    globalAcylindricityParam Γ X ≤
      acylindricityParam Γ X (400 * δ) + ENNReal.ofReal (24 * δ) :=
  globalAcylindricityParam_le_of_margulis fun _ hd ↦ acylindricityParam_le_margulis hδ hδ_pos hd

end MargulisAcylindricity

/-! ### 2. Concrete Positive and Negative Witnesses -/

section Witnesses

open _root_.MulAction.IntTranslationReal

/-- Positive witness: `Multiplicative ℤ` acting by translations on `ℝ` satisfies all hypotheses
of `PaperLib.MulAction.acylindricityParam_le_margulis` (with $\delta = 1$) and realizes the bound
as $0 \le 3 d + 24$. -/
theorem margulis_witness_int_real {d : ℝ} (hd : 0 ≤ d) :
    acylindricityParam (Multiplicative ℤ) ℝ d ≤
      ((nuInvariant (Multiplicative ℤ) ℝ).toENNReal + 3) * ENNReal.ofReal d +
        acylindricityParam (Multiplicative ℤ) ℝ (400 * 1) + ENNReal.ofReal (24 * 1) := by
  have hδ : _root_.Metric.IsGromovHyperbolicWith (1 : ℝ) ℝ :=
    _root_.Metric.isGromovHyperbolicWith_zero_real.mono zero_le_one
  exact acylindricityParam_le_margulis hδ one_pos hd

/-- Positive witness for `PaperLib.MulAction.globalAcylindricityParam_le_of_isLengthSpace` on
`Multiplicative ℤ` acting on `ℝ`. -/
theorem globalAcylindricityParam_witness_int_real :
    globalAcylindricityParam (Multiplicative ℤ) ℝ ≤
      acylindricityParam (Multiplicative ℤ) ℝ (400 * 1) + ENNReal.ofReal (24 * 1) := by
  have hδ : _root_.Metric.IsGromovHyperbolicWith (1 : ℝ) ℝ :=
    _root_.Metric.isGromovHyperbolicWith_zero_real.mono zero_le_one
  exact globalAcylindricityParam_le_of_isLengthSpace hδ one_pos

/-- Negative witness: `ℝ × ℝ` fails `Metric.IsGromovHyperbolicWith 1`, so the hyperbolicity
hypothesis of `PaperLib.MulAction.acylindricityParam_le_margulis` is nontrivial. -/
theorem not_isGromovHyperbolicWith_one_prod_real :
    ¬ _root_.Metric.IsGromovHyperbolicWith (1 : ℝ) (ℝ × ℝ) :=
  _root_.Metric.not_isGromovHyperbolicWith_prod_real 1

/-- Negative witness for the non-elementary hypothesis in `MulAction.acylindricityParam`:
the elementary subset `{Multiplicative.ofAdd (1 : ℤ)}` has `actionApproxFix` of extended
diameter `⊤` at scale `1`, whereas `acylindricityParam (Multiplicative ℤ) ℝ 1 = 0`. -/
theorem ediam_actionApproxFix_elementary_gt_acylindricityParam :
    acylindricityParam (Multiplicative ℤ) ℝ 1 <
      _root_.Metric.ediam
        (actionApproxFix (Multiplicative ℤ) ℝ {Multiplicative.ofAdd (1 : ℤ)} 1) := by
  rw [acylindricityParam_int_real, actionApproxFix_int_real_one,
    _root_.Metric.ediam_univ_of_noncompact]
  exact ENNReal.zero_lt_top

end Witnesses

end MulAction

end PaperLib
