/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.DirichletBarrier
public import TauCeti.Analysis.Convex.MongeAmpere.Engulfing

import TauCeti.Analysis.Convex.MongeAmpere.Affine

/-!
# Minkowski Gauges, Uniform Boundary Modulus, and Extreme-Point Non-Contact

This module provides the geometric and analytic preliminaries for quantitative interior strict
convexity on normalized Aleksandrov Monge–Ampère sections `S ⊆ ℝⁿ` (`ball 0 r₁ ⊆ S ⊆ ball 0 r₂`):

* `TauCeti.PDE.minkowskiGauge`: sublinear, positively homogeneous, `(1 / r₁)`-Lipschitz Minkowski
  gauge characterizing `S`, `closure S`, and `frontier S`.
* `TauCeti.PDE.exists_subseq_tendstoUniformlyOn_closedBall`: Arzelà–Ascoli uniform subsequence
  extraction on closed balls.
* `TauCeti.PDE.normalizedSection_boundary_modulus`: uniform `C^{1/n}` boundary modulus
  `1 - u x ≤ C_b * (1 - minkowskiGauge S x) ^ (1 / n)`.
* `TauCeti.PDE.caffarelli_no_interior_contact_to_frontier`: Caffarelli's extreme-point
  contradiction ruling out interior supporting planes touching the constant boundary `u = 1`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Section 1: Minkowski gauge for normalized convex sections -/

/-- Minkowski gauge of a set `S` containing `0`: `inf {t > 0 | t⁻¹ • x ∈ S}`. -/
def minkowskiGauge {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ t⁻¹ • x ∈ S}

private lemma minkowskiGauge_set_nonempty {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {r₁ : ℝ} (hr₁ : 0 < r₁) (hball : ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ S)
    (x : EuclideanSpace ℝ (Fin n)) :
    {t : ℝ | 0 < t ∧ t⁻¹ • x ∈ S}.Nonempty := by
  refine ⟨‖x‖ / r₁ + 1, by positivity, hball ?_⟩
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
  have hden : 0 < ‖x‖ / r₁ + 1 := by positivity
  rw [inv_mul_eq_div, div_lt_iff₀ hden]
  have : ‖x‖ = (‖x‖ / r₁) * r₁ := (div_mul_cancel₀ ‖x‖ hr₁.ne').symm
  linarith

private lemma minkowskiGauge_set_bddBelow {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    BddBelow {t : ℝ | 0 < t ∧ t⁻¹ • x ∈ S} :=
  ⟨0, fun _ ht ↦ ht.1.le⟩

theorem minkowskiGauge_nonneg {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ minkowskiGauge S x :=
  Real.sInf_nonneg fun _ ht ↦ ht.1.le

theorem minkowskiGauge_le_div {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {r₁ : ℝ} (hr₁ : 0 < r₁) (hball : ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ S)
    (x : EuclideanSpace ℝ (Fin n)) :
    minkowskiGauge S x ≤ ‖x‖ / r₁ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  refine csInf_le (minkowskiGauge_set_bddBelow S x) ⟨by positivity, hball ?_⟩
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
  have hden : 0 < ‖x‖ / r₁ + ε := by positivity
  rw [inv_mul_eq_div, div_lt_iff₀ hden]
  have : ‖x‖ = (‖x‖ / r₁) * r₁ := (div_mul_cancel₀ ‖x‖ hr₁.ne').symm
  nlinarith

theorem div_le_minkowskiGauge {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hball₁ : ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ S)
    (hball₂ : S ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ / r₂ ≤ minkowskiGauge S x := by
  refine le_csInf (minkowskiGauge_set_nonempty hr₁ hball₁ x) fun t ht ↦ ?_
  have hlt : ‖t⁻¹ • x‖ < r₂ := mem_ball_zero_iff.mp (hball₂ ht.2)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.1.le), inv_mul_eq_div,
    div_lt_iff₀ ht.1] at hlt
  rw [div_le_iff₀ hr₂]
  linarith

private lemma smul_inv_mem_of_lt {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hSc : Convex ℝ S) (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ S)
    {x : EuclideanSpace ℝ (Fin n)} {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hmem : s⁻¹ • x ∈ S) : t⁻¹ • x ∈ S := by
  have ht : 0 < t := hs.trans_le hst
  have hcomb : t⁻¹ • x = (s / t) • (s⁻¹ • x) + (1 - s / t) • (0 : EuclideanSpace ℝ (Fin n)) := by
    rw [smul_zero, add_zero, smul_smul, div_mul_eq_mul_div, mul_inv_cancel₀ hs.ne', one_div]
  rw [hcomb]
  exact hSc hmem h0 (by positivity) (sub_nonneg.mpr ((div_le_one ht).mpr hst)) (by ring)

theorem minkowskiGauge_smul {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {r₁ : ℝ} (hr₁ : 0 < r₁) (hball : ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ S)
    {c : ℝ} (hc : 0 ≤ c) (x : EuclideanSpace ℝ (Fin n)) :
    minkowskiGauge S (c • x) = c * minkowskiGauge S x := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp only [zero_smul, zero_mul]
    refine le_antisymm ?_ (minkowskiGauge_nonneg S 0)
    simpa using minkowskiGauge_le_div hr₁ hball 0
  · refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hlt : minkowskiGauge S x < minkowskiGauge S x + ε / c := by
        linarith [div_pos hε hc_pos]
      obtain ⟨t, ht, htle⟩ := exists_lt_of_csInf_lt (minkowskiGauge_set_nonempty hr₁ hball x) hlt
      have hmem : (c * t)⁻¹ • (c • x) ∈ S := by
        have hct : (c * t)⁻¹ * c = t⁻¹ := by field_simp [hc_pos.ne']
        rw [smul_smul, hct]
        exact ht.2
      have hle : minkowskiGauge S (c • x) ≤ c * t :=
        csInf_le (minkowskiGauge_set_bddBelow S (c • x)) ⟨mul_pos hc_pos ht.1, hmem⟩
      have : c * t ≤ c * (minkowskiGauge S x + ε / c) :=
        mul_le_mul_of_nonneg_left htle.le hc_pos.le
      have hmul : c * (minkowskiGauge S x + ε / c) = c * minkowskiGauge S x + ε := by
        field_simp [hc_pos.ne']
      linarith
    · refine le_csInf (minkowskiGauge_set_nonempty hr₁ hball (c • x)) fun t ht ↦ ?_
      have hmem : (c⁻¹ * t)⁻¹ • x ∈ S := by
        have heq : (c⁻¹ * t)⁻¹ • x = t⁻¹ • (c • x) := by
          rw [mul_inv, inv_inv, mul_comm, smul_smul]
        rw [heq]; exact ht.2
      have hle : minkowskiGauge S x ≤ c⁻¹ * t :=
        csInf_le (minkowskiGauge_set_bddBelow S x) ⟨mul_pos (inv_pos.mpr hc_pos) ht.1, hmem⟩
      have hmul : c * minkowskiGauge S x ≤ c * (c⁻¹ * t) :=
        mul_le_mul_of_nonneg_left hle hc_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at hmul

theorem minkowskiGauge_add_le {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hSc : Convex ℝ S) {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hball : ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ S)
    (x y : EuclideanSpace ℝ (Fin n)) :
    minkowskiGauge S (x + y) ≤ minkowskiGauge S x + minkowskiGauge S y := by
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ S := hball (mem_ball_self hr₁)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set a : ℝ := minkowskiGauge S x + ε / 2
  set b : ℝ := minkowskiGauge S y + ε / 2
  have ha_pos : 0 < a := by simp only [a]; linarith [minkowskiGauge_nonneg S x]
  have hb_pos : 0 < b := by simp only [b]; linarith [minkowskiGauge_nonneg S y]
  obtain ⟨t₁, ht₁, ht₁_lt⟩ := exists_lt_of_csInf_lt
    (minkowskiGauge_set_nonempty hr₁ hball x) (show minkowskiGauge S x < a by simp [a]; linarith)
  obtain ⟨t₂, ht₂, ht₂_lt⟩ := exists_lt_of_csInf_lt
    (minkowskiGauge_set_nonempty hr₁ hball y) (show minkowskiGauge S y < b by simp [b]; linarith)
  have hax : a⁻¹ • x ∈ S := smul_inv_mem_of_lt hSc h0 ht₁.1 ht₁_lt.le ht₁.2
  have hby : b⁻¹ • y ∈ S := smul_inv_mem_of_lt hSc h0 ht₂.1 ht₂_lt.le ht₂.2
  have hab : (a + b)⁻¹ • (x + y) ∈ S := by
    have hcomb : (a + b)⁻¹ • (x + y) = (a / (a + b)) • (a⁻¹ • x) + (b / (a + b)) • (b⁻¹ • y) := by
      rw [smul_smul, smul_smul, div_mul_eq_mul_div, mul_inv_cancel₀ ha_pos.ne',
        div_mul_eq_mul_div, mul_inv_cancel₀ hb_pos.ne', one_div, smul_add]
    rw [hcomb]
    refine hSc hax hby (by positivity) (by positivity) ?_
    have hpos : 0 < a + b := by linarith
    field_simp [hpos.ne']
  have hle : minkowskiGauge S (x + y) ≤ a + b :=
    csInf_le (minkowskiGauge_set_bddBelow S (x + y)) ⟨by linarith, hab⟩
  have heq : a + b = minkowskiGauge S x + minkowskiGauge S y + ε := by simp only [a, b]; ring
  linarith

theorem abs_minkowskiGauge_sub_le {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hSc : Convex ℝ S) {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hball : ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ S)
    (x y : EuclideanSpace ℝ (Fin n)) :
    |minkowskiGauge S x - minkowskiGauge S y| ≤ (1 / r₁) * ‖x - y‖ := by
  have h1 : minkowskiGauge S x - minkowskiGauge S y ≤ (1 / r₁) * ‖x - y‖ := by
    have hadd := minkowskiGauge_add_le hSc hr₁ hball y (x - y)
    rw [add_sub_cancel] at hadd
    have hbd := minkowskiGauge_le_div hr₁ hball (x - y)
    rw [one_div_mul_eq_div]; linarith
  have h2 : minkowskiGauge S y - minkowskiGauge S x ≤ (1 / r₁) * ‖x - y‖ := by
    have hadd := minkowskiGauge_add_le hSc hr₁ hball x (y - x)
    rw [add_sub_cancel] at hadd
    have hbd := minkowskiGauge_le_div hr₁ hball (y - x)
    rw [norm_sub_rev] at hbd
    rw [one_div_mul_eq_div]; linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

theorem mem_iff_minkowskiGauge_lt_one {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hSo : IsOpen S) (hSc : Convex ℝ S) {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hball : ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ S)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ S ↔ minkowskiGauge S x < 1 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ S := hball (mem_ball_self hr₁)
  constructor
  · intro hx
    obtain ⟨δ, hδ, hbx⟩ := Metric.isOpen_iff.mp hSo x hx
    set c : ℝ := 1 + δ / (2 * (‖x‖ + 1))
    have hc_gt1 : 1 < c := by
      simp only [c]; linarith [div_pos hδ (by positivity : 0 < 2 * (‖x‖ + 1))]
    have hc_pos : 0 < c := zero_lt_one.trans hc_gt1
    have hcx : c • x ∈ S := by
      apply hbx
      rw [mem_ball, dist_eq_norm, show c • x - x = (c - 1) • x by module, norm_smul,
        Real.norm_of_nonneg (by linarith)]
      have h1 : (c - 1) * ‖x‖ = (δ / 2) * (‖x‖ / (‖x‖ + 1)) := by
        simp only [c]; field_simp; ring
      have h2 : ‖x‖ / (‖x‖ + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      nlinarith
    have hle : minkowskiGauge S x ≤ c⁻¹ := by
      refine csInf_le (minkowskiGauge_set_bddBelow S x) ⟨inv_pos.mpr hc_pos, ?_⟩
      simpa [inv_inv] using hcx
    exact lt_of_le_of_lt hle (inv_lt_one_of_one_lt₀ hc_gt1)
  · intro hlt
    obtain ⟨t, ht, ht1⟩ := exists_lt_of_csInf_lt (minkowskiGauge_set_nonempty hr₁ hball x) hlt
    have hcomb : x = t • (t⁻¹ • x) + (1 - t) • (0 : EuclideanSpace ℝ (Fin n)) := by
      rw [smul_zero, add_zero, smul_smul, mul_inv_cancel₀ ht.1.ne', one_smul]
    rw [hcomb]
    exact hSc ht.2 h0 ht.1.le (by linarith) (by ring)

theorem mem_closure_iff_minkowskiGauge_le_one {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hSo : IsOpen S) (hSc : Convex ℝ S) {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hball : ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ S)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ closure S ↔ minkowskiGauge S x ≤ 1 := by
  have hcont : Continuous (minkowskiGauge S) := by
    rw [Metric.continuous_iff]
    intro y ε hε
    refine ⟨ε * r₁, by positivity, fun z hz ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 := abs_minkowskiGauge_sub_le hSc hr₁ hball z y
    rw [dist_eq_norm] at hz
    have h2 : (1 / r₁) * ‖z - y‖ < (1 / r₁) * (ε * r₁) :=
      mul_lt_mul_of_pos_left hz (by positivity)
    have h3 : (1 / r₁) * (ε * r₁) = ε := by field_simp [hr₁.ne']
    linarith
  constructor
  · intro hx
    have hcl : IsClosed {z | minkowskiGauge S z ≤ 1} := isClosed_le hcont continuous_const
    have hsub : S ⊆ {z | minkowskiGauge S z ≤ 1} := fun z hz ↦
      ((mem_iff_minkowskiGauge_lt_one hSo hSc hr₁ hball).mp hz).le
    exact closure_minimal hsub hcl hx
  · intro hle
    rw [Metric.mem_closure_iff]
    intro ε hε
    set t : ℝ := max (1 / 2) (1 - ε / (2 * (‖x‖ + 1)))
    have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have ht_lt1 : t < 1 := max_lt (by norm_num) (by
      have : 0 < ε / (2 * (‖x‖ + 1)) := by positivity
      linarith)
    refine ⟨t • x, (mem_iff_minkowskiGauge_lt_one hSo hSc hr₁ hball).mpr ?_, ?_⟩
    · rw [minkowskiGauge_smul hr₁ hball ht_pos.le x]; nlinarith
    · rw [dist_eq_norm, show x - t • x = (1 - t) • x by module, norm_smul,
        Real.norm_of_nonneg (by linarith)]
      have h1 : 1 - t ≤ ε / (2 * (‖x‖ + 1)) := by
        have := le_max_right (1 / 2) (1 - ε / (2 * (‖x‖ + 1))); linarith
      have h2 : (1 - t) * ‖x‖ ≤ (ε / 2) * (‖x‖ / (‖x‖ + 1)) := by
        calc (1 - t) * ‖x‖ ≤ (ε / (2 * (‖x‖ + 1))) * ‖x‖ :=
              mul_le_mul_of_nonneg_right h1 (norm_nonneg x)
          _ = (ε / 2) * (‖x‖ / (‖x‖ + 1)) := by field_simp
      have h3 : ‖x‖ / (‖x‖ + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      nlinarith

theorem mem_frontier_iff_minkowskiGauge_eq_one {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hSo : IsOpen S) (hSc : Convex ℝ S) {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hball : ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ S)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ frontier S ↔ minkowskiGauge S x = 1 := by
  rw [hSo.frontier_eq, Set.mem_sdiff, mem_closure_iff_minkowskiGauge_le_one hSo hSc hr₁ hball,
    mem_iff_minkowskiGauge_lt_one hSo hSc hr₁ hball, not_lt]
  exact le_antisymm_iff.symm

/-! ### Section 2: Arzelà–Ascoli subsequence extraction on closed balls -/

/-- Extract a uniformly convergent subsequence on a closed ball from a uniformly bounded and
uniformly equicontinuous sequence of real-valued functions. -/
theorem exists_subseq_tendstoUniformlyOn_closedBall {n : ℕ} {R M : ℝ}
    (hR : 0 < R) (_hM : 0 ≤ M) {F : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hbd : ∀ k, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R, |F k x| ≤ M)
    (heq : ∀ ε > 0, ∃ δ > 0, ∀ k,
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      ‖x - y‖ < δ → |F k x - F k y| < ε) :
    ∃ (f : EuclideanSpace ℝ (Fin n) → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      ContinuousOn f (closedBall 0 R) ∧
      TendstoUniformlyOn (fun m ↦ F (φ m)) f atTop (closedBall 0 R) := by
  set K : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 R
  have hK_ne : K.Nonempty := ⟨0, mem_closedBall_self hR.le⟩
  have _ : Nonempty K := hK_ne.to_subtype
  let d : ℕ → EuclideanSpace ℝ (Fin n) := fun j ↦ (TopologicalSpace.denseSeq K j : _)
  have hd_mem : ∀ j, d j ∈ K := fun j ↦ (TopologicalSpace.denseSeq K j).2
  have hd_dense : ∀ x ∈ K, ∀ δ > 0, ∃ j, ‖d j - x‖ < δ := fun x hx δ hδ ↦ by
    let U : Set K := {z : K | dist (z : EuclideanSpace ℝ (Fin n)) x < δ}
    have hU_open : IsOpen U :=
      isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const
    obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq K).exists_mem_open hU_open
      ⟨⟨x, hx⟩, by simpa [U] using hδ⟩
    exact ⟨j, by simpa [U, dist_eq_norm] using hj⟩
  have hpi_comp : IsCompact (Set.pi Set.univ fun _ : ℕ ↦ Icc (-M) M) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨L, -, φ, hφ_mono, hφ_tend⟩ := hpi_comp.isSeqCompact
    (x := fun k j ↦ F k (d j))
    (fun k j _ ↦ abs_le.mp (hbd k (d j) (hd_mem j)))
  have hφ_pt_d : ∀ j, Tendsto (fun m ↦ F (φ m) (d j)) atTop (𝓝 (L j)) :=
    fun j ↦ (tendsto_pi_nhds.mp hφ_tend) j
  have h_unif_cauchy : ∀ ε > 0, ∃ N, ∀ m₁ ≥ N, ∀ m₂ ≥ N, ∀ x ∈ K,
      |F (φ m₁) x - F (φ m₂) x| < ε := by
    intro ε hε
    obtain ⟨δ, hδ, hδ_eq⟩ := heq (ε / 3) (by positivity)
    have hcov : K ⊆ ⋃ j : ℕ, ball (d j) δ := fun x hx ↦ by
      obtain ⟨j, hj⟩ := hd_dense x hx δ hδ
      exact mem_iUnion.mpr ⟨j, by rw [mem_ball, dist_eq_norm, norm_sub_rev]; exact hj⟩
    obtain ⟨s, hs⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).elim_finite_subcover
      (fun j ↦ ball (d j) δ) (fun _ ↦ isOpen_ball) hcov
    have hN_each : ∀ j ∈ s, ∃ N, ∀ m₁ ≥ N, ∀ m₂ ≥ N,
        |F (φ m₁) (d j) - F (φ m₂) (d j)| < ε / 3 := fun j _ ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hφ_pt_d j).cauchySeq (ε / 3) (by positivity)
      exact ⟨N, fun m₁ hm₁ m₂ hm₂ ↦ by simpa [Real.dist_eq] using hN m₁ hm₁ m₂ hm₂⟩
    classical
    choose N_fn hN_fn using hN_each
    let N : ℕ := s.sup fun j ↦ if hj : j ∈ s then N_fn j hj else 0
    refine ⟨N, fun m₁ hm₁ m₂ hm₂ x hx ↦ ?_⟩
    obtain ⟨j, hjs, hjx⟩ := mem_iUnion₂.mp (hs hx)
    have hdist : ‖x - d j‖ < δ := by rwa [mem_ball, dist_eq_norm] at hjx
    have h1 : |F (φ m₁) x - F (φ m₁) (d j)| < ε / 3 := hδ_eq (φ m₁) x hx (d j) (hd_mem j) hdist
    have h2 : |F (φ m₂) (d j) - F (φ m₂) x| < ε / 3 :=
      hδ_eq (φ m₂) (d j) (hd_mem j) x hx (by rwa [norm_sub_rev])
    have hjN : N_fn j hjs ≤ N := by
      have hle := Finset.le_sup (f := fun i ↦ if hi : i ∈ s then N_fn i hi else 0) hjs
      simpa [hjs] using hle
    have h3 : |F (φ m₁) (d j) - F (φ m₂) (d j)| < ε / 3 :=
      hN_fn j hjs m₁ (hjN.trans hm₁) m₂ (hjN.trans hm₂)
    have htri1 := abs_sub_le (F (φ m₁) x) (F (φ m₁) (d j)) (F (φ m₂) x)
    have htri2 := abs_sub_le (F (φ m₁) (d j)) (F (φ m₂) (d j)) (F (φ m₂) x)
    linarith
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ limUnder atTop (fun m ↦ F (φ m) x)
  have hf_pt : ∀ x ∈ K, Tendsto (fun m ↦ F (φ m) x) atTop (𝓝 (f x)) := fun x hx ↦ by
    have hc : CauchySeq (fun m ↦ F (φ m) x) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := h_unif_cauchy ε hε
      exact ⟨N, fun m₁ hm₁ m₂ hm₂ ↦ by simpa [Real.dist_eq] using hN m₁ hm₁ m₂ hm₂ x hx⟩
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
    exact tendsto_nhds_limUnder ⟨y, hy⟩
  have hf_unif : TendstoUniformlyOn (fun m ↦ F (φ m)) f atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := h_unif_cauchy (ε / 2) (by positivity)
    filter_upwards [Filter.eventually_ge_atTop N] with m hm x hx
    rw [Real.dist_eq, abs_sub_comm]
    have hle : |F (φ m) x - f x| ≤ ε / 2 := by
      refine le_of_tendsto (continuous_abs.continuousAt.tendsto.comp
        (tendsto_const_nhds.sub (hf_pt x hx))) ?_
      filter_upwards [Filter.eventually_ge_atTop N] with k hk
      exact (hN m hm k hk x hx).le
    linarith
  have hf_cont : ContinuousOn f K := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    obtain ⟨δ, hδ, hδ_eq⟩ := heq (ε / 2) (by positivity)
    refine ⟨δ, hδ, fun y hy hxy ↦ ?_⟩
    rw [dist_eq_norm] at hxy
    rw [Real.dist_eq]
    have hle : |f y - f x| ≤ ε / 2 := by
      refine le_of_tendsto (continuous_abs.continuousAt.tendsto.comp
        ((hf_pt y hy).sub (hf_pt x hx))) ?_
      exact Eventually.of_forall fun m ↦ (hδ_eq (φ m) y hy x hx hxy).le
    linarith
  exact ⟨f, φ, hφ_mono, hf_cont, hf_unif⟩

/-! ### Section 3: Uniform boundary modulus on normalized sections -/

/-- **Uniform `C^{1/n}` boundary modulus on normalized sections.**
For `n ≥ 1`, `r₂ > 0`, `Lam ≥ 0`, there is a constant `C_b > 0` such that on every normalized
section `S` (`ball 0 r₁ ⊆ S ⊆ ball 0 r₂`) and convex `u ∈ C(closure S)` with `u = 1` on
`frontier S` and `MA_u ≤ Lam • volume.restrict S`, every `x ∈ S` with `1 / 2 ≤ minkowskiGauge S x`
satisfies `1 - u x ≤ C_b * (1 - minkowskiGauge S x) ^ (1 / n)`. -/
theorem normalizedSection_boundary_modulus {n : ℕ} (hn : 1 ≤ n)
    {r₂ Lam : ℝ} (hLam : 0 ≤ Lam) :
    ∃ C_b : ℝ, 0 < C_b ∧
      ∀ {S : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ S)] {r₁ : ℝ}
        (_hr₁ : 0 < r₁) (_hSo : IsOpen S) (_hSc : Convex ℝ S)
        (_hball₁ : ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ S)
        (_hball₂ : S ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂)
        {u : EuclideanSpace ℝ (Fin n) → ℝ}
        (_hu_conv : ConvexOn ℝ S u) (_hu_cont : ContinuousOn u (closure S))
        (_hu_fr : ∀ z ∈ frontier S, u z = 1)
        (_hMA_hi : TauCeti.mongeAmpereMeasure volume
            (fun x ↦ if x ∈ S then (u x : EReal) else ⊤) ≤
          (ENNReal.ofReal Lam) • volume.restrict S),
        ∀ x ∈ S, 1 / 2 ≤ minkowskiGauge S x →
          1 - u x ≤ C_b * (1 - minkowskiGauge S x) ^ ((n : ℝ)⁻¹) := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨C₁, hC₁⟩ :=
    TauCeti.exists_ofReal_neg_pow_le_mul_ofReal_mul_measure_mul_mongeAmpereMeasure
      (E := EuclideanSpace ℝ (Fin n)) volume
  set B : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) r₂)).toReal
  have hB_nn : 0 ≤ B := ENNReal.toReal_nonneg
  set K₀ : ℝ := 4 * (C₁ : ℝ) * Lam * B ^ 2
  have hK₀_nn : 0 ≤ K₀ := by positivity
  refine ⟨max (K₀ ^ ((n : ℝ)⁻¹)) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro S _ r₁ hr₁ hSo hSc hball₁ hball₂ u hu_conv hu_cont hu_fr hMA_hi x hx hμ_ge
  have hSb : Bornology.IsBounded S := isBounded_ball.subset hball₂
  have hμ_lt : minkowskiGauge S x < 1 := (mem_iff_minkowskiGauge_lt_one hSo hSc hr₁ hball₁).mp hx
  have hμ_pos : 0 < minkowskiGauge S x := by linarith
  set t : ℝ := (1 - minkowskiGauge S x) / minkowskiGauge S x
  have ht_pos : 0 < t := div_pos (sub_pos.mpr hμ_lt) hμ_pos
  have ht_le : t ≤ 2 * (1 - minkowskiGauge S x) := by
    rw [show t = (1 - minkowskiGauge S x) / minkowskiGauge S x from rfl, div_le_iff₀ hμ_pos]
    nlinarith
  have hw_notS : x + t • (x - 0) ∉ S := by
    have heq : x + t • (x - 0) = (minkowskiGauge S x)⁻¹ • x := by
      rw [sub_zero, show x + t • x = (1 + t) • x by module]
      congr 1; simp only [t]; field_simp [hμ_pos.ne']; ring
    rw [heq, mem_iff_minkowskiGauge_lt_one hSo hSc hr₁ hball₁,
      minkowskiGauge_smul hr₁ hball₁ (inv_nonneg.mpr hμ_pos.le) x, inv_mul_cancel₀ hμ_pos.ne']
    exact lt_irrefl 1
  have h0S : (0 : EuclideanSpace ℝ (Fin n)) ∈ S := hball₁ (mem_ball_self hr₁)
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ u z - 1
  have hv_conv : ConvexOn ℝ S v := hu_conv.sub (concaveOn_const 1 hSc)
  have hv_cont : ContinuousOn v (closure S) := hu_cont.sub continuousOn_const
  have hv_fr : ∀ z ∈ frontier S, 0 ≤ v z := fun z hz ↦ by simp [v, hu_fr z hz]
  have hdist : ∀ T : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
      T '' S ⊆ ball 0 1 → infDist (T x) (T '' S)ᶜ ≤ 4 * (1 - minkowskiGauge S x) := fun T hT ↦ by
    have h1 := TauCeti.infDist_image_compl_le_of_add_smul_sub_notMem T hT h0S ht_pos.le hw_notS
    linarith
  have hdepth := hC₁ S v (4 * (1 - minkowskiGauge S x)) hSo hSb hv_conv hv_cont hv_fr x hx hdist
  rw [finrank_euclideanSpace_fin] at hdepth
  have hMAv : TauCeti.mongeAmpereMeasure volume
      (fun z ↦ if z ∈ S then (v z : EReal) else ⊤) S ≤
      ENNReal.ofReal Lam * volume S := by
    have heq : (fun z ↦ if z ∈ S then (v z : EReal) else ⊤) =
        fun z ↦ if z ∈ S then
            ((u z + (0 : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) z + (-1) : ℝ) : EReal)
          else ⊤ := by
      ext z; split_ifs <;> simp [v, sub_eq_add_neg]
    rw [heq, TauCeti.mongeAmpereMeasure_ite_add_linearMap volume u 0 (-1)]
    have hle := Measure.le_iff'.mp hMA_hi S
    simpa [Measure.restrict_apply_self] using hle
  have hvol_le : volume S ≤ volume (ball (0 : EuclideanSpace ℝ (Fin n)) r₂) := measure_mono hball₂
  have hB_fin : volume (ball (0 : EuclideanSpace ℝ (Fin n)) r₂) ≠ ⊤ := measure_ball_lt_top.ne
  have h1mu_nn : 0 ≤ 1 - minkowskiGauge S x := sub_nonneg.mpr hμ_lt.le
  have hpow_enn : ENNReal.ofReal (1 - u x) ^ n ≤
      ENNReal.ofReal (K₀ * (1 - minkowskiGauge S x)) := by
    have hvx : -v x = 1 - u x := by simp [v]
    rw [hvx] at hdepth
    calc ENNReal.ofReal (1 - u x) ^ n
        ≤ (C₁ : ℝ≥0∞) * ENNReal.ofReal (4 * (1 - minkowskiGauge S x)) *
            volume S * (ENNReal.ofReal Lam * volume S) :=
          hdepth.trans (mul_le_mul_right hMAv _)
      _ ≤ (C₁ : ℝ≥0∞) * ENNReal.ofReal (4 * (1 - minkowskiGauge S x)) *
            volume (ball (0 : EuclideanSpace ℝ (Fin n)) r₂) *
            (ENNReal.ofReal Lam * volume (ball (0 : EuclideanSpace ℝ (Fin n)) r₂)) := by gcongr
      _ = ENNReal.ofReal (C₁ : ℝ) * ENNReal.ofReal (4 * (1 - minkowskiGauge S x)) *
            ENNReal.ofReal B * (ENNReal.ofReal Lam * ENNReal.ofReal B) := by
          rw [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal hB_fin]
      _ = ENNReal.ofReal (K₀ * (1 - minkowskiGauge S x)) := by
          rw [← ENNReal.ofReal_mul hLam, ← ENNReal.ofReal_mul C₁.coe_nonneg,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; simp only [K₀]; ring
  rcases le_or_gt (1 - u x) 0 with hle0 | hpos
  · exact hle0.trans (by positivity)
  · have hreal : (1 - u x) ^ n ≤ K₀ * (1 - minkowskiGauge S x) := by
      rw [← ENNReal.ofReal_pow hpos.le] at hpow_enn
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hpow_enn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h1 := Real.rpow_le_rpow (pow_nonneg hpos.le n) hreal (inv_nonneg.mpr hn_pos.le)
    rw [← Real.rpow_natCast (1 - u x) n, ← Real.rpow_mul hpos.le, mul_inv_cancel₀ hn_pos.ne',
      Real.rpow_one, Real.mul_rpow hK₀_nn h1mu_nn] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

/-! ### Section 4: Caffarelli extreme-point contradiction on the limit section -/

/-- **No interior supporting plane can touch the constant boundary.**
On a normalized Aleksandrov Monge–Ampère section `S` (`ball 0 r₁ ⊆ S ⊆ ball 0 r₂`) with
`lam • volume ≤ MA_u ≤ Lam • volume`, `u ∈ C(closure S)` convex on `S`, and `u = 1` on
`frontier S`, no supporting plane at an interior point `z₀ ∈ S` with `u z₀ < 1` can reach `1`
at any boundary point `p₀ ∈ frontier S`. -/
theorem caffarelli_no_interior_contact_to_frontier {n : ℕ} (hn : 1 ≤ n)
    {S : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ S)]
    {r₁ r₂ lam Lam : ℝ} (hr₁ : 0 < r₁) (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hSo : IsOpen S) (hSc : Convex ℝ S)
    (hball₁ : ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ S)
    (hball₂ : S ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_conv : ConvexOn ℝ S u) (hu_cont : ContinuousOn u (closure S))
    (hu_fr : ∀ z ∈ frontier S, u z = 1)
    (hMA_lo : (ENNReal.ofReal lam) • volume.restrict S ≤
      TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ S then (u x : EReal) else ⊤))
    (hMA_hi : TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ S then (u x : EReal) else ⊤) ≤
      (ENNReal.ofReal Lam) • volume.restrict S)
    {z₀ p₀ : EuclideanSpace ℝ (Fin n)} (hz₀ : z₀ ∈ S) (hu_z₀ : u z₀ < 1)
    (hp₀ : p₀ ∈ frontier S)
    {ℓ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ}
    (hℓ : ∀ x ∈ S, u z₀ + ℓ (x - z₀) ≤ u x) :
    u z₀ + ℓ (p₀ - z₀) < 1 := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hSb : Bornology.IsBounded S := isBounded_ball.subset hball₂
  have hr₂ : 0 < r₂ := by
    have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ ball 0 r₂ := hball₂ (hball₁ (mem_ball_self hr₁))
    simpa using h0
  let L : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u z₀ + ℓ (x - z₀)
  have hℓ_cont : Continuous ℓ := ℓ.continuous_of_finiteDimensional
  have hL_cont : Continuous L :=
    continuous_const.add (hℓ_cont.comp (continuous_id.sub continuous_const))
  have hL_le : ∀ x ∈ closure S, L x ≤ u x := fun x hx ↦
    le_on_closure hℓ hL_cont.continuousOn hu_cont hx
  have hL_p₀_le : L p₀ ≤ 1 := by
    have := hL_le p₀ (frontier_subset_closure hp₀)
    rwa [hu_fr p₀ hp₀] at this
  refine lt_of_le_of_ne hL_p₀_le fun hL_p₀_eq ↦ ?_
  -- Consider the compact convex contact set `contactSet = {x ∈ closure S | u x = L x}`.
  let w₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u x - L x
  have hw₀_cont : ContinuousOn w₀ (closure S) := hu_cont.sub hL_cont.continuousOn
  have hw₀_nn : ∀ x ∈ closure S, 0 ≤ w₀ x := fun x hx ↦ sub_nonneg.mpr (hL_le x hx)
  let contactSet : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ closure S | w₀ x = 0}
  have hC_closed : IsClosed contactSet := by
    have heq : contactSet = closure S ∩ w₀ ⁻¹' {0} := rfl
    rw [heq]
    exact hw₀_cont.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton
  have hC_comp : IsCompact contactSet :=
    hSb.isCompact_closure.of_isClosed_subset hC_closed fun _ hx ↦ hx.1
  have hz₀_C : z₀ ∈ contactSet := ⟨subset_closure hz₀, by simp [w₀, L]⟩
  have hp₀_C : p₀ ∈ contactSet :=
    ⟨frontier_subset_closure hp₀, by
      change u p₀ - (u z₀ + ℓ (p₀ - z₀)) = 0; rw [hu_fr p₀ hp₀, hL_p₀_eq, sub_self]⟩
  -- Minimize `L x - α ‖x‖²` over compact `contactSet` to get an interior exposed point `e₀`.
  set α : ℝ := (1 - u z₀) / (2 * (r₂ ^ 2 + 1))
  have hα_pos : 0 < α := div_pos (sub_pos.mpr hu_z₀) (by positivity)
  let Φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ L x - α * ‖x‖ ^ 2
  have hΦ_cont : Continuous Φ :=
    hL_cont.sub (continuous_const.mul (continuous_norm.pow 2))
  obtain ⟨e₀, he₀_C, he₀_min⟩ := hC_comp.exists_isMinOn ⟨z₀, hz₀_C⟩ hΦ_cont.continuousOn
  have he₀_norm_le : ‖e₀‖ ≤ r₂ := by
    have hcb : closure S ⊆ closedBall 0 r₂ :=
      closure_minimal (hball₂.trans ball_subset_closedBall) isClosed_closedBall
    simpa [mem_closedBall_zero_iff] using hcb he₀_C.1
  have hL_e₀_lt1 : L e₀ < 1 := by
    have hmin : Φ e₀ ≤ Φ z₀ := he₀_min hz₀_C
    have hLz₀ : L z₀ = u z₀ := by simp [L]
    have h1 : L e₀ ≤ u z₀ + α * ‖e₀‖ ^ 2 := by
      have : 0 ≤ α * ‖z₀‖ ^ 2 := by positivity
      simp only [Φ, hLz₀] at hmin
      linarith
    have h2 : α * ‖e₀‖ ^ 2 ≤ α * r₂ ^ 2 := by gcongr
    have h3 : α * r₂ ^ 2 < (1 - u z₀) / 2 := by
      simp only [α]
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hsub : 0 < 1 - u z₀ := sub_pos.mpr hu_z₀
      have hr : r₂ ^ 2 < r₂ ^ 2 + 1 := by linarith
      have hmul := mul_lt_mul_of_pos_left hr hsub
      linarith
    linarith
  have he₀_S : e₀ ∈ S := by
    by_contra hnot
    have he₀_fr : e₀ ∈ frontier S := hSo.frontier_eq.symm ▸ ⟨he₀_C.1, hnot⟩
    have hwe : u e₀ = L e₀ := sub_eq_zero.mp he₀_C.2
    rw [hu_fr e₀ he₀_fr] at hwe
    linarith
  -- Construct the strict supporting direction `v₀` of `contactSet` at `e₀`.
  let ℓ_vec : EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ.toContinuousLinearMap
  have hℓ_inner : ∀ y, ℓ y = ⟪ℓ_vec, y⟫_ℝ := fun y ↦ by
    rw [InnerProductSpace.toDual_symm_apply, LinearMap.coe_toContinuousLinearMap']
  let v₀ : EuclideanSpace ℝ (Fin n) := ℓ_vec - (2 * α) • e₀
  have hC_quad : ∀ x ∈ contactSet, α * ‖x - e₀‖ ^ 2 ≤ ⟪v₀, x - e₀⟫_ℝ := fun x hx ↦ by
    have hmin : Φ e₀ ≤ Φ x := he₀_min hx
    simp only [Φ, L] at hmin
    have hLdiff : ℓ (x - z₀) - ℓ (e₀ - z₀) = ⟪ℓ_vec, x - e₀⟫_ℝ := by
      rw [← map_sub, show x - z₀ - (e₀ - z₀) = x - e₀ by abel, hℓ_inner]
    have hnsq : ‖x‖ ^ 2 = ‖e₀‖ ^ 2 + 2 * ⟪e₀, x - e₀⟫_ℝ + ‖x - e₀‖ ^ 2 := by
      have : x = e₀ + (x - e₀) := by abel
      conv_lhs => rw [this, norm_add_sq_real]
    have hv_in : ⟪v₀, x - e₀⟫_ℝ = ⟪ℓ_vec, x - e₀⟫_ℝ - 2 * α * ⟪e₀, x - e₀⟫_ℝ := by
      simp only [v₀, inner_sub_left, real_inner_smul_left]
    have hmul : α * ‖x‖ ^ 2 =
        α * ‖e₀‖ ^ 2 + 2 * α * ⟪e₀, x - e₀⟫_ℝ + α * ‖x - e₀‖ ^ 2 := by
      rw [hnsq]; ring
    linarith
  -- Separate `e₀ ∈ S` from `frontier S` by `r_e > 0`.
  obtain ⟨r_e, hr_e, hball_e⟩ := Metric.isOpen_iff.mp hSo e₀ he₀_S
  have hfr_dist : ∀ x ∈ frontier S, r_e ≤ ‖x - e₀‖ := fun x hx ↦ by
    by_contra hlt
    push Not at hlt
    have hxS : x ∈ S := hball_e (by rwa [mem_ball, dist_eq_norm])
    exact (hSo.frontier_eq ▸ hx).2 hxS
  set η₀ : ℝ := (1 / 2) * α * r_e ^ 2
  have hη₀_pos : 0 < η₀ := by positivity
  set η : ℝ := η₀ / 2
  have hη_pos : 0 < η := half_pos hη₀_pos
  set a : ℝ := ⟪v₀, p₀ - e₀⟫_ℝ
  have ha_ge : 4 * η ≤ a := by
    have h1 := hC_quad p₀ hp₀_C
    have h2 := hfr_dist p₀ hp₀
    have h3 : r_e ^ 2 ≤ ‖p₀ - e₀‖ ^ 2 := by gcongr
    have h4 : α * r_e ^ 2 ≤ a := le_trans (mul_le_mul_of_nonneg_left h3 hα_pos.le) h1
    have h5 : 4 * η = α * r_e ^ 2 := by simp only [η, η₀]; ring
    linarith
  have ha_pos : 0 < a := by linarith
  -- Choose the engulfing chord parameter `t₀` and negative-side barrier `c`.
  obtain ⟨C_eng, hC_eng⟩ := TauCeti.exists_add_smul_sub_mem_of_mongeAmpereMeasure_le
    (E := EuclideanSpace ℝ (Fin n)) volume
  have hLam_pos : 0 < Lam := hlam.trans_le hlamLam
  set t₀ : ℝ := lam / (2 * ((C_eng : ℝ) + 1) * Lam * (2 : ℝ) ^ n)
  have ht₀_pos : 0 < t₀ := by positivity
  set c : ℝ := min (1 / 2) (t₀ / 4)
  have hc_pos : 0 < c := lt_min (by norm_num) (by positivity)
  have hc_le_half : c ≤ 1 / 2 := min_le_left _ _
  have hc_lt_t₀ : c < t₀ / 2 := (min_le_right _ _).trans_lt (by linarith)
  -- Positive lower bounds on `w₀` on compact `F₀ ⊆ frontier S` and `K_neg ⊆ closure S`.
  let F₀ : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ frontier S | ⟪v₀, x - e₀⟫_ℝ ≤ η₀}
  let K_neg : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ closure S | ⟪v₀, x - e₀⟫_ℝ ≤ -c * η}
  have hinner_cont : Continuous fun x ↦ ⟪v₀, x - e₀⟫_ℝ :=
    continuous_const.inner (continuous_id.sub continuous_const)
  have hF₀_comp : IsCompact F₀ :=
    (hSb.isCompact_closure.of_isClosed_subset isClosed_frontier
      frontier_subset_closure).of_isClosed_subset
      (isClosed_frontier.inter (isClosed_le hinner_cont continuous_const)) fun _ hx ↦ hx.1
  have hKneg_comp : IsCompact K_neg :=
    hSb.isCompact_closure.of_isClosed_subset
      (isClosed_closure.inter (isClosed_le hinner_cont continuous_const)) fun _ hx ↦ hx.1
  have hmF_ex : ∃ m_F > 0, ∀ x ∈ F₀, m_F ≤ w₀ x := by
    rcases F₀.eq_empty_or_nonempty with hempty | hne
    · exact ⟨1, one_pos, fun x hx ↦ (hempty ▸ hx).elim⟩
    · obtain ⟨x, hx, hmin⟩ := hF₀_comp.exists_isMinOn hne
        (hw₀_cont.mono fun _ hy ↦ frontier_subset_closure hy.1)
      have hw_pos : 0 < w₀ x := lt_of_le_of_ne (hw₀_nn x (frontier_subset_closure hx.1)) fun h0 ↦ by
        have hxC : x ∈ contactSet := ⟨frontier_subset_closure hx.1, h0.symm⟩
        have hq := hC_quad x hxC
        have hd := hfr_dist x hx.1
        have hsq : r_e ^ 2 ≤ ‖x - e₀‖ ^ 2 := by gcongr
        have h2 : α * r_e ^ 2 ≤ η₀ :=
          le_trans (mul_le_mul_of_nonneg_left hsq hα_pos.le) (hq.trans hx.2)
        have h3 : η₀ = (1 / 2) * (α * r_e ^ 2) := by simp only [η₀]; ring
        have h4 : 0 < α * r_e ^ 2 := mul_pos hα_pos (pow_pos hr_e 2)
        linarith
      exact ⟨w₀ x, hw_pos, fun y hy ↦ hmin hy⟩
  have hmneg_ex : ∃ m_neg > 0, ∀ x ∈ K_neg, m_neg ≤ w₀ x := by
    rcases K_neg.eq_empty_or_nonempty with hempty | hne
    · exact ⟨1, one_pos, fun x hx ↦ (hempty ▸ hx).elim⟩
    · obtain ⟨x, hx, hmin⟩ := hKneg_comp.exists_isMinOn hne (hw₀_cont.mono fun _ hy ↦ hy.1)
      have hw_pos : 0 < w₀ x := lt_of_le_of_ne (hw₀_nn x hx.1) fun h0 ↦ by
        have hxC : x ∈ contactSet := ⟨hx.1, h0.symm⟩
        have hq := hC_quad x hxC
        have hnn : 0 ≤ α * ‖x - e₀‖ ^ 2 := by positivity
        have hpos : 0 < c * η := mul_pos hc_pos hη_pos
        linarith [hx.2]
      exact ⟨w₀ x, hw_pos, fun y hy ↦ hmin hy⟩
  obtain ⟨m_F, hmF_pos, hmF⟩ := hmF_ex
  obtain ⟨m_neg, hmneg_pos, hmneg⟩ := hmneg_ex
  -- Choose `δ > 0` small enough to keep `G` strictly inside `S` and above `-c η`.
  set B_in : ℝ := η + ‖v₀‖ * (2 * r₂) + 1
  have hB_in_pos : 0 < B_in := by positivity
  set δ : ℝ := min m_F m_neg / (2 * B_in)
  have hδ_pos : 0 < δ := div_pos (lt_min hmF_pos hmneg_pos) (by positivity)
  have hδ_lt_mF : δ * (η + ‖v₀‖ * (2 * r₂)) < m_F := by
    have h1 : δ * B_in = min m_F m_neg / 2 := by simp only [δ]; field_simp [hB_in_pos.ne']
    have h2 : η + ‖v₀‖ * (2 * r₂) < B_in := by simp only [B_in]; linarith
    have h3 : min m_F m_neg / 2 < m_F := by linarith [min_le_left m_F m_neg]
    exact (mul_lt_mul_of_pos_left h2 hδ_pos).trans (h1.trans_lt h3)
  have hδ_lt_mneg : δ * (η + ‖v₀‖ * (2 * r₂)) < m_neg := by
    have h1 : δ * B_in = min m_F m_neg / 2 := by simp only [δ]; field_simp [hB_in_pos.ne']
    have h2 : η + ‖v₀‖ * (2 * r₂) < B_in := by simp only [B_in]; linarith
    have h3 : min m_F m_neg / 2 < m_neg := by linarith [min_le_right m_F m_neg]
    exact (mul_lt_mul_of_pos_left h2 hδ_pos).trans (h1.trans_lt h3)
  -- Define `v x = u x - L x - δ (η - ⟪v₀, x - e₀⟫)` and `G = {x ∈ S | v x < 0}`.
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ w₀ x - δ * (η - ⟪v₀, x - e₀⟫_ℝ)
  let G : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ S | v x < 0}
  have hv_cont_cl : ContinuousOn v (closure S) :=
    hw₀_cont.sub (continuousOn_const.mul (continuousOn_const.sub hinner_cont.continuousOn))
  have hv_affine_form : ∃ (ℓ_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) (c_v : ℝ),
      ∀ x, v x = u x + ℓ_v x + c_v := by
    refine ⟨-ℓ + δ • (innerₗ (EuclideanSpace ℝ (Fin n)) v₀),
      -u z₀ + ℓ z₀ - δ * η - δ * ⟪v₀, e₀⟫_ℝ, fun x ↦ ?_⟩
    simp only [v, w₀, L, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply,
      innerₗ_apply_apply, map_sub, inner_sub_right, smul_eq_mul, real_inner_comm]
    ring
  obtain ⟨ℓ_v, c_v, hv_eq⟩ := hv_affine_form
  have hv_conv_S : ConvexOn ℝ S v := by
    have hconv : ConvexOn ℝ S (fun x ↦ u x + ℓ_v x + c_v) :=
      (hu_conv.add (ℓ_v.convexOn hSc)).add (convexOn_const c_v hSc)
    have hfun : v = fun x ↦ u x + ℓ_v x + c_v := funext hv_eq
    rwa [hfun]
  have hGo : IsOpen G := by
    have heq : G = S ∩ v ⁻¹' Iio 0 := rfl
    rw [heq]
    exact (hv_cont_cl.mono subset_closure).isOpen_inter_preimage hSo isOpen_Iio
  have hGc : Convex ℝ G := by
    intro x hx y hy s t hs ht hst
    refine ⟨hSc hx.1 hy.1 hs ht hst, ?_⟩
    have hconv := hv_conv_S.2 hx.1 hy.1 hs ht hst
    rcases hs.eq_or_lt with rfl | hs_pos
    · have ht1 : t = 1 := by linarith
      subst ht1; simpa using hy.2
    · have h1 : s * v x < 0 := mul_neg_of_pos_of_neg hs_pos hx.2
      have h2 : t * v y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht hy.2.le
      simp only [smul_eq_mul] at hconv
      linarith
  have hG_sub_S : G ⊆ S := fun _ hx ↦ hx.1
  have hGb : Bornology.IsBounded G := hSb.subset hG_sub_S
  have hinner_bd : ∀ x ∈ closure S, -⟪v₀, x - e₀⟫_ℝ ≤ ‖v₀‖ * (2 * r₂) := fun x hx ↦ by
    have hx_le : ‖x‖ ≤ r₂ := by
      have hcb : closure S ⊆ closedBall 0 r₂ :=
        closure_minimal (hball₂.trans ball_subset_closedBall) isClosed_closedBall
      simpa [mem_closedBall_zero_iff] using hcb hx
    have hdiff : ‖x - e₀‖ ≤ 2 * r₂ := by linarith [norm_sub_le x e₀]
    have h1 : |⟪v₀, x - e₀⟫_ℝ| ≤ ‖v₀‖ * ‖x - e₀‖ := by
      rw [← Real.norm_eq_abs]; exact norm_inner_le_norm v₀ (x - e₀)
    have h2 : -⟪v₀, x - e₀⟫_ℝ ≤ |⟪v₀, x - e₀⟫_ℝ| := neg_le_abs _
    exact (h2.trans h1).trans (mul_le_mul_of_nonneg_left hdiff (norm_nonneg v₀))
  -- Show `0 < v x` on `frontier S`, hence `closure G ⊆ S` and `v = 0` on `frontier G`.
  have hv_pos_fr : ∀ x ∈ frontier S, 0 < v x := fun x hx ↦ by
    by_cases hle : ⟪v₀, x - e₀⟫_ℝ ≤ η₀
    · have hm : m_F ≤ w₀ x := hmF x ⟨hx, hle⟩
      have hin := hinner_bd x (frontier_subset_closure hx)
      have h1 : δ * (η - ⟪v₀, x - e₀⟫_ℝ) ≤ δ * (η + ‖v₀‖ * (2 * r₂)) :=
        mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
      simp only [v]; linarith
    · push Not at hle
      have hwn : 0 ≤ w₀ x := hw₀_nn x (frontier_subset_closure hx)
      have hneg : η - ⟪v₀, x - e₀⟫_ℝ < 0 := by simp only [η]; linarith
      have hmul : δ * (η - ⟪v₀, x - e₀⟫_ℝ) < 0 := mul_neg_of_pos_of_neg hδ_pos hneg
      simp only [v]; linarith
  have hG_cl_S : closure G ⊆ S := by
    intro x hx
    have hx_clS : x ∈ closure S := closure_mono hG_sub_S hx
    by_contra hx_notS
    have hx_fr : x ∈ frontier S := hSo.frontier_eq.symm ▸ ⟨hx_clS, hx_notS⟩
    have hv_le0 : v x ≤ 0 := by
      have hcl : IsClosed {z ∈ closure S | v z ≤ 0} := by
        have heq : {z ∈ closure S | v z ≤ 0} = closure S ∩ v ⁻¹' Iic 0 := rfl
        rw [heq]; exact hv_cont_cl.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic
      have hsub : G ⊆ {z ∈ closure S | v z ≤ 0} := fun z hz ↦ ⟨subset_closure hz.1, hz.2.le⟩
      exact (closure_minimal hsub hcl hx).2
    linarith [hv_pos_fr x hx_fr]
  have hv_fr_G : ∀ x ∈ frontier G, v x = 0 := fun x hx ↦ by
    have hx_clG : x ∈ closure G := frontier_subset_closure hx
    have hx_S : x ∈ S := hG_cl_S hx_clG
    have hx_notG : x ∉ G := (hGo.frontier_eq ▸ hx).2
    have hge : 0 ≤ v x := by
      by_contra hlt; push Not at hlt; exact hx_notG ⟨hx_S, hlt⟩
    have hle : v x ≤ 0 := by
      have hcl : IsClosed {z ∈ closure S | v z ≤ 0} := by
        have heq : {z ∈ closure S | v z ≤ 0} = closure S ∩ v ⁻¹' Iic 0 := rfl
        rw [heq]; exact hv_cont_cl.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic
      have hsub : G ⊆ {z ∈ closure S | v z ≤ 0} := fun z hz ↦ ⟨subset_closure hz.1, hz.2.le⟩
      exact (closure_minimal hsub hcl hx_clG).2
    linarith
  -- Show `∀ x ∈ G, -c * η < ⟪v₀, x - e₀⟫_ℝ`, hence `-2 δ η ≤ v x` on `G`.
  have hG_gt_neg : ∀ x ∈ G, -c * η < ⟪v₀, x - e₀⟫_ℝ := fun x hx ↦ by
    by_contra hle
    push Not at hle
    have hm : m_neg ≤ w₀ x := hmneg x ⟨subset_closure hx.1, hle⟩
    have hin := hinner_bd x (subset_closure hx.1)
    have h1 : δ * (η - ⟪v₀, x - e₀⟫_ℝ) ≤ δ * (η + ‖v₀‖ * (2 * r₂)) :=
      mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
    have h2 : v x < 0 := hx.2
    simp only [v] at h2
    linarith
  have hv_low : ∀ x ∈ G, -(2 * δ * η) ≤ v x := fun x hx ↦ by
    have hwn : 0 ≤ w₀ x := hw₀_nn x (subset_closure hx.1)
    have hin := hG_gt_neg x hx
    have h1 : η - ⟪v₀, x - e₀⟫_ℝ ≤ (1 + c) * η := by linarith
    have h2 : (1 + c) * η ≤ 2 * η := mul_le_mul_of_nonneg_right (by linarith) hη_pos.le
    have h3 : δ * (η - ⟪v₀, x - e₀⟫_ℝ) ≤ δ * (2 * η) :=
      mul_le_mul_of_nonneg_left (h1.trans h2) hδ_pos.le
    have h4 : δ * (2 * η) = 2 * δ * η := by ring
    simp only [v]; linarith
  -- Construct `e₀ ∈ G` (`v e₀ = -δ η`) and `q ∈ G` (`⟪v₀, q - e₀⟫ = η / 2`).
  have he₀_G : e₀ ∈ G := by
    refine ⟨he₀_S, ?_⟩
    have hwe : w₀ e₀ = 0 := he₀_C.2
    simp only [v, hwe, sub_self, inner_zero_right, sub_zero, zero_sub, Left.neg_neg_iff]
    exact mul_pos hδ_pos hη_pos
  have hv_e₀ : v e₀ ≤ -(δ * η) := by
    have hwe : w₀ e₀ = 0 := he₀_C.2
    simp only [v, hwe, sub_self, inner_zero_right, sub_zero, zero_sub, le_refl]
  set s_q : ℝ := η / (2 * a)
  have hsq_pos : 0 < s_q := div_pos hη_pos (by positivity)
  have hsq_lt1 : s_q < 1 := by
    rw [show s_q = η / (2 * a) from rfl, div_lt_one (by positivity)]
    linarith
  let q : EuclideanSpace ℝ (Fin n) := (1 - s_q) • e₀ + s_q • p₀
  have hq_S : q ∈ S := by
    rw [mem_iff_minkowskiGauge_lt_one hSo hSc hr₁ hball₁]
    have hμe : minkowskiGauge S e₀ < 1 :=
      (mem_iff_minkowskiGauge_lt_one hSo hSc hr₁ hball₁).mp he₀_S
    have hμp : minkowskiGauge S p₀ = 1 :=
      (mem_frontier_iff_minkowskiGauge_eq_one hSo hSc hr₁ hball₁).mp hp₀
    calc minkowskiGauge S q
        ≤ minkowskiGauge S ((1 - s_q) • e₀) + minkowskiGauge S (s_q • p₀) :=
          minkowskiGauge_add_le hSc hr₁ hball₁ _ _
      _ = (1 - s_q) * minkowskiGauge S e₀ + s_q * minkowskiGauge S p₀ := by
          rw [minkowskiGauge_smul hr₁ hball₁ (by linarith),
            minkowskiGauge_smul hr₁ hball₁ hsq_pos.le]
      _ < (1 - s_q) * 1 + s_q * 1 := by
          rw [hμp]
          have h1 : (1 - s_q) * minkowskiGauge S e₀ < (1 - s_q) * 1 :=
            mul_lt_mul_of_pos_left hμe (sub_pos.mpr hsq_lt1)
          linarith
      _ = 1 := by ring
  have hq_w₀ : w₀ q = 0 := by
    have hge := hw₀_nn q (subset_closure hq_S)
    obtain ⟨seq, hseq_S, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hp₀.1
    have hq_lim : Tendsto (fun k ↦ (1 - s_q) • e₀ + s_q • seq k) atTop (𝓝 q) := by
      simpa [q] using (tendsto_const_nhds.const_smul (1 - s_q)).add (hseq_lim.const_smul s_q)
    have hq_mem : ∀ k, (1 - s_q) • e₀ + s_q • seq k ∈ S := fun k ↦
      hSc he₀_S (hseq_S k) (sub_nonneg.mpr hsq_lt1.le) hsq_pos.le (sub_add_cancel 1 s_q)
    have hu_lim : Tendsto (fun k ↦ u ((1 - s_q) • e₀ + s_q • seq k)) atTop (𝓝 (u q)) :=
      (hu_cont q (subset_closure hq_S)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_lim
          (Eventually.of_forall fun k ↦ subset_closure (hq_mem k)))
    have hrhs_lim : Tendsto (fun k ↦ (1 - s_q) * u e₀ + s_q * u (seq k)) atTop
        (𝓝 ((1 - s_q) * u e₀ + s_q * u p₀)) := by
      have huseq : Tendsto (fun k ↦ u (seq k)) atTop (𝓝 (u p₀)) :=
        (hu_cont p₀ hp₀.1).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
            (Eventually.of_forall fun k ↦ subset_closure (hseq_S k)))
      exact tendsto_const_nhds.add (huseq.const_mul s_q)
    have hu_le : u q ≤ (1 - s_q) * u e₀ + s_q * u p₀ :=
      le_of_tendsto_of_tendsto hu_lim hrhs_lim (Eventually.of_forall fun k ↦ by
        simpa [smul_eq_mul] using
          hu_conv.2 he₀_S (hseq_S k) (sub_nonneg.mpr hsq_lt1.le) hsq_pos.le (sub_add_cancel 1 s_q))
    have hL_q : L q = (1 - s_q) * L e₀ + s_q * L p₀ := by
      have hsub : q - z₀ = (1 - s_q) • (e₀ - z₀) + s_q • (p₀ - z₀) := by
        simp only [q]; module
      simp only [L, hsub, map_add, map_smul, smul_eq_mul]
      ring
    have hle : w₀ q ≤ 0 := by
      have h1 : u e₀ = L e₀ := sub_eq_zero.mp he₀_C.2
      have h2 : u p₀ = L p₀ := sub_eq_zero.mp hp₀_C.2
      simp only [w₀]
      rw [h1, h2] at hu_le
      linarith
    exact le_antisymm hle hge
  have hq_inner : ⟪v₀, q - e₀⟫_ℝ = η / 2 := by
    have hdiff : q - e₀ = s_q • (p₀ - e₀) := by simp only [q]; module
    rw [hdiff, real_inner_smul_right]
    change s_q * a = η / 2
    simp only [s_q]
    field_simp [ha_pos.ne']
  have hq_G : q ∈ G := by
    refine ⟨hq_S, ?_⟩
    simp only [v, hq_w₀, hq_inner, zero_sub, Left.neg_neg_iff]
    exact mul_pos hδ_pos (by linarith)
  -- Apply Caffarelli's chord extension theorem on `G` to push `e₀ + t₀ (e₀ - q)` into `G`.
  classical
  have hMAv_eq : TauCeti.mongeAmpereMeasure volume
      (fun x ↦ if x ∈ G then (v x : EReal) else ⊤) =
      (TauCeti.mongeAmpereMeasure volume
        (fun x ↦ if x ∈ S then (u x : EReal) else ⊤)).restrict G := by
    have hfun : (fun x ↦ if x ∈ G then (v x : EReal) else ⊤) =
        fun x ↦ if x ∈ G then ((u x + ℓ_v x + c_v : ℝ) : EReal) else ⊤ := by
      ext x; split_ifs <;> simp [hv_eq x]
    rw [hfun, TauCeti.mongeAmpereMeasure_ite_add_linearMap volume u ℓ_v c_v,
      TauCeti.mongeAmpereMeasure_ite_eq_restrict volume hGo hGc hG_sub_S hu_conv]
  let lam_nn : ℝ≥0 := ⟨lam, hlam.le⟩
  let Lam_nn : ℝ≥0 := ⟨Lam, hLam_pos.le⟩
  have hlam_enn : (lam_nn : ℝ≥0∞) = ENNReal.ofReal lam :=
    (ENNReal.ofReal_eq_coe_nnreal hlam.le).symm
  have hLam_enn : (Lam_nn : ℝ≥0∞) = ENNReal.ofReal Lam :=
    (ENNReal.ofReal_eq_coe_nnreal hLam_pos.le).symm
  have hMA_v_lo : (lam_nn : ℝ≥0∞) • volume.restrict G ≤
      TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ G then (v x : EReal) else ⊤) := by
    rw [hMAv_eq, hlam_enn]
    have h1 := Measure.restrict_mono (s := G) Subset.rfl hMA_lo
    rwa [Measure.restrict_smul, Measure.restrict_restrict_of_subset hG_sub_S] at h1
  have hMA_v_hi : TauCeti.mongeAmpereMeasure volume
      (fun x ↦ if x ∈ G then (v x : EReal) else ⊤) G ≤ (Lam_nn : ℝ≥0∞) * volume G := by
    rw [hMAv_eq, Measure.restrict_apply_self, hLam_enn]
    have h1 := Measure.le_iff'.mp hMA_hi G
    simpa [Measure.restrict_apply hGo.measurableSet, inter_eq_left.mpr hG_sub_S] using h1
  have hstep : (C_eng : ℝ) * (Lam_nn : ℝ) * (2 * δ * η) ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) *
      t₀ < (lam_nn : ℝ) * (δ * η) ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]
    have hpow : (2 * δ * η) ^ n = (2 : ℝ) ^ n * (δ * η) ^ n := by rw [mul_assoc, mul_pow]
    rw [hpow]
    have hdη_pos : 0 < (δ * η) ^ n := pow_pos (mul_pos hδ_pos hη_pos) n
    have hC1_pos : (0 : ℝ) < (C_eng : ℝ) + 1 := by positivity
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hlam_r : (lam_nn : ℝ) = lam := rfl
    have hLam_r : (Lam_nn : ℝ) = Lam := rfl
    rw [hlam_r, hLam_r]
    have hLHS : (C_eng : ℝ) * Lam * ((2 : ℝ) ^ n * (δ * η) ^ n) * t₀ =
        ((C_eng : ℝ) / (2 * ((C_eng : ℝ) + 1))) * (lam * (δ * η) ^ n) := by
      simp only [t₀]
      field_simp [hC1_pos.ne', hLam_pos.ne', h2n_pos.ne']
    rw [hLHS]
    have hfrac : (C_eng : ℝ) / (2 * ((C_eng : ℝ) + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [C_eng.coe_nonneg]
    exact mul_lt_of_lt_one_left (mul_pos hlam hdη_pos) hfrac
  have hw_mem : e₀ + t₀ • (e₀ - q) ∈ G :=
    hC_eng G v lam_nn Lam_nn (δ * η) (2 * δ * η) hGo hGb (hv_conv_S.subset hG_sub_S hGc)
      (hv_cont_cl.mono (hG_cl_S.trans subset_closure)) hv_fr_G hv_low hMA_v_lo hMA_v_hi
      e₀ he₀_G (mul_pos hδ_pos hη_pos).le hv_e₀ q hq_G t₀ ht₀_pos.le hstep
  have hw_gt := hG_gt_neg (e₀ + t₀ • (e₀ - q)) hw_mem
  have hw_in : ⟪v₀, (e₀ + t₀ • (e₀ - q)) - e₀⟫_ℝ = -(t₀ / 2) * η := by
    rw [add_sub_cancel_left, real_inner_smul_right, show e₀ - q = -(q - e₀) by abel,
      inner_neg_right, hq_inner]
    ring
  rw [hw_in] at hw_gt
  have hcontra : -(t₀ / 2) * η < -c * η :=
    mul_lt_mul_of_pos_right (neg_lt_neg hc_lt_t₀) hη_pos
  linarith


end TauCeti.PDE
