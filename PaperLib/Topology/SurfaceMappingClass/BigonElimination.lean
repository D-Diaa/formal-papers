module

public import PaperLib.Topology.SurfaceMappingClass.AnnulusTheorem
public import PaperLib.Topology.SurfaceMappingClass.BigonPush

import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Topology.Homotopy.AmbientIsotopyConj

/-!
# Controlled Bigon Elimination, Nested-Jordan Annular Isotopy, and Taming Collar

Builds three reusable planar ambient-isotopy tools on top of `BigonPush` and `AnnulusTheorem`:

1. `TopologicalSpace.exists_ambientIsotopy_complex_bigon_eliminate`:
   pushes an innermost bigon arc `α ⊆ C` onto a disjoint arc `β` via a compactly supported
   ambient isotopy `Φ` of `ℂ` inside any open neighborhood `U` of `filledHull (α ∪ β)` such that
   `(Φ.finalHomeomorph '' C) ∩ L = (C \ α) ∩ L` (eliminating `α ∩ L` while keeping every other
   intersection point of `C ∩ L` fixed and creating zero new intersections).
2. `TopologicalSpace.exists_ambientIsotopy_complex_nested_jordan`:
   given nested Jordan curves `C₁, C₂ ⊆ ℂ` (`JordanStrictlyEncloses C₁ C₂`) and any open
   neighborhood `U` of `closure (jordanAnnulus C₁ C₂)`, produces a compactly supported ambient
   isotopy inside `U` taking `C₁` to `C₂`.
3. `TopologicalSpace.exists_thickening_ambientIsotopy_complex_of_jordan`:
   given a Jordan curve `Γ ⊆ U` enclosing `0`, yields `δ > 0` such that any Jordan curve
   `Γ' ⊆ thickening δ Γ` enclosing `0` is carried from `Γ` by an ambient isotopy compactly
   supported inside `U`.
-/

@[expose] public section

noncomputable section

open Complex Metric Set TauCeti Topology
open scoped unitInterval

namespace TopologicalSpace

private lemma norm_sq_eq_re_sq_add_im_sq' (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

private lemma closedBall_sub_thickening_unit {r ε : ℝ} (hε : 0 < ε) (hr : r - 1 < ε) :
    closedBall (0 : ℂ) r ⊆ Metric.thickening ε (closedBall (0 : ℂ) 1) := by
  intro z hz; rw [Metric.mem_thickening_iff]
  by_cases h1 : ‖z‖ ≤ 1
  · exact ⟨z, mem_closedBall_zero_iff.mpr h1, by simpa using hε⟩
  · push Not at h1
    let w : ℂ := ((‖z‖⁻¹ : ℝ) : ℂ) * z
    have hw : w ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (by linarith)]
    refine ⟨w, hw, ?_⟩
    have hsub : z - w = ((1 - ‖z‖⁻¹ : ℝ) : ℂ) * z := by dsimp only [w]; push_cast; ring
    rw [dist_eq_norm, hsub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [inv_le_one_of_one_le₀ h1.le]),
      sub_mul, one_mul, inv_mul_cancel₀ (by linarith)]
    have hzr : ‖z‖ ≤ r := mem_closedBall_zero_iff.mp hz
    linarith

/-! ### Section 1: Controlled Bigon Elimination in `ℂ` -/

/-- **Bigon-elimination ambient isotopy (`ℂ`)**: pushes the arc `α ⊆ C` onto the disjoint arc `β`
while eliminating `α ∩ L` and keeping `(C \ α) ∩ L` strictly unchanged with no new crossings. -/
theorem exists_ambientIsotopy_complex_bigon_eliminate {U α β C L : Set ℂ} {p q : ℂ}
    (hU : IsOpen U) (hJ : IsJordanCurve (α ∪ β)) (hfill : filledHull (α ∪ β) ⊆ U)
    (hpq : p ≠ q) (hinter : α ∩ β = {p, q})
    (hα_cl : IsClosed α) (hβ_cl : IsClosed β)
    (hα_conn : IsConnected α) (hβ_conn : IsConnected β)
    (hC_cl_sdiff : closure (C \ α) ∩ filledHull (α ∪ β) ⊆ {p, q})
    (hL_cl : IsClosed L) (hL_disj : Disjoint L β) :
    ∃ (K : Set ℂ) (Φ : AmbientIsotopy ℂ),
      IsCompact K ∧ K ⊆ U ∧
      (∀ (t : I) (z : ℂ), z ∉ K → Φ.toContinuousMap (t, z) = z) ∧
      (∀ t : I, Φ.toContinuousMap (t, p) = p ∧ Φ.toContinuousMap (t, q) = q) ∧
      Φ.finalHomeomorph '' α = β ∧
      (Φ.finalHomeomorph '' C) ∩ L = (C \ α) ∩ L := by
  obtain ⟨e, he_ball, he_1, he_m1, he_upper, he_lower⟩ :=
    exists_homeomorph_complex_bigon_semicircles hJ hpq hinter hα_cl hβ_cl hα_conn hβ_conn
  let L₀ : Set ℂ := e.symm '' L
  let S₀ : Set ℂ := e.symm '' (C \ α)
  have hL₀_cl : IsClosed L₀ := e.symm.isClosed_image.mpr hL_cl
  have hpβ : p ∈ β := (hinter ▸ mem_insert p {q} : p ∈ α ∩ β).2
  have hqβ : q ∈ β := (hinter ▸ mem_insert_of_mem p rfl : q ∈ α ∩ β).2
  have h1_notL₀ : (1 : ℂ) ∉ L₀ := by
    rintro ⟨y, hyL, hy1⟩
    have : y = p := by rw [← e.apply_symm_apply y, hy1, he_1]
    exact Set.disjoint_left.mp hL_disj (this ▸ hyL) hpβ
  have hm1_notL₀ : (-1 : ℂ) ∉ L₀ := by
    rintro ⟨y, hyL, hym1⟩
    have : y = q := by rw [← e.apply_symm_apply y, hym1, he_m1]
    exact Set.disjoint_left.mp hL_disj (this ▸ hyL) hqβ
  obtain ⟨η₁, hη₁, hB1⟩ := Metric.isOpen_iff.mp hL₀_cl.isOpen_compl (1 : ℂ) h1_notL₀
  obtain ⟨η₂, hη₂, hBm1⟩ := Metric.isOpen_iff.mp hL₀_cl.isOpen_compl (-1 : ℂ) hm1_notL₀
  set η : ℝ := min (min η₁ η₂) (1 / 4)
  have hη_pos : 0 < η := lt_min (lt_min hη₁ hη₂) (by norm_num)
  have hη_lt : η < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hB1_disj : ball (1 : ℂ) η ⊆ L₀ᶜ :=
    (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hB1
  have hBm1_disj : ball (-1 : ℂ) η ⊆ L₀ᶜ :=
    (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans hBm1
  set δ : ℝ := min (η ^ 2 / 4) (η / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le_sq : δ ≤ η ^ 2 / 4 := min_le_left _ _
  have hδ_le_lin : δ ≤ η / 4 := min_le_right _ _
  let M : Set ℂ := closedBall (0 : ℂ) 1 \ (ball (1 : ℂ) (δ / 2) ∪ ball (-1 : ℂ) (δ / 2))
  have hM_comp : IsCompact M :=
    (isCompact_closedBall (0 : ℂ) 1).diff (isOpen_ball.union isOpen_ball)
  have hM_sub : M ⊆ (closure S₀)ᶜ := by
    intro z hzM hzCl
    have hcl_eq : closure S₀ = e.symm '' closure (C \ α) := (e.symm.image_closure (C \ α)).symm
    rw [hcl_eq] at hzCl
    obtain ⟨y, hyCl, hyz⟩ := hzCl
    have hy_fill : y ∈ filledHull (α ∪ β) :=
      he_ball ▸ ⟨z, hzM.1, by rw [← hyz, e.apply_symm_apply]⟩
    rcases hC_cl_sdiff ⟨hyCl, hy_fill⟩ with rfl | rfl
    · have hz1 : z = 1 := by rw [← hyz, e.symm_apply_eq.mpr he_1.symm]
      exact hzM.2 (Or.inl (hz1 ▸ Metric.mem_ball_self (by positivity)))
    · have hzm1 : z = -1 := by rw [← hyz, e.symm_apply_eq.mpr he_m1.symm]
      exact hzM.2 (Or.inr (hzm1 ▸ Metric.mem_ball_self (by positivity)))
  obtain ⟨ε₁, hε₁, hthick₁⟩ :=
    hM_comp.exists_thickening_subset_open isClosed_closure.isOpen_compl hM_sub
  obtain ⟨ε₂, hε₂, hthick₂⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open (hU.preimage e.continuous)
      fun z hz ↦ hfill (he_ball ▸ ⟨z, hz, rfl⟩)
  set ρ : ℝ := min (min (ε₁ / 2) (ε₂ / 2)) (min (δ / 4) (η ^ 2 / 16))
  have hρ_pos : 0 < ρ := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (by positivity))
  set r : ℝ := 1 + ρ
  have hr : 1 < r := by dsimp [r]; linarith
  have hball_sub : closedBall (0 : ℂ) r ⊆ e ⁻¹' U :=
    (closedBall_sub_thickening_unit hε₂ (by
      have : ρ ≤ ε₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
      dsimp [r]; linarith)).trans hthick₂
  have hS₀_in_balls : ∀ z ∈ S₀, z ∈ closedBall (0 : ℂ) r →
      z ∈ ball (1 : ℂ) δ ∪ ball (-1 : ℂ) δ := by
    intro z hzS hzr
    by_contra hnot
    have hd1 : δ ≤ dist z 1 := not_lt.mp fun h ↦ hnot (Or.inl (Metric.mem_ball.mpr h))
    have hdm1 : δ ≤ dist z (-1) := not_lt.mp fun h ↦ hnot (Or.inr (Metric.mem_ball.mpr h))
    have hρ_lt1 : ρ < ε₁ := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
    have hρ_ltd : ρ < δ / 2 := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
    have hzw : ∃ w ∈ closedBall (0 : ℂ) 1, dist z w ≤ ρ := by
      by_cases h1 : ‖z‖ ≤ 1
      · exact ⟨z, mem_closedBall_zero_iff.mpr h1, by simpa using hρ_pos.le⟩
      · push Not at h1
        let w : ℂ := ((‖z‖⁻¹ : ℝ) : ℂ) * z
        refine ⟨w, by rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (by linarith)], ?_⟩
        have hsub : z - w = ((1 - ‖z‖⁻¹ : ℝ) : ℂ) * z := by dsimp only [w]; push_cast; ring
        rw [dist_eq_norm, hsub, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [inv_le_one_of_one_le₀ h1.le]),
          sub_mul, one_mul, inv_mul_cancel₀ (by linarith)]
        have hzr' : ‖z‖ ≤ 1 + ρ := mem_closedBall_zero_iff.mp hzr
        linarith
    obtain ⟨w, hw1, hdist_zw⟩ := hzw
    have hwM : w ∈ M := by
      refine ⟨hw1, ?_⟩
      rintro (h1 | hm1)
      · have := dist_triangle z w 1; rw [Metric.mem_ball] at h1; linarith
      · have := dist_triangle z w (-1); rw [Metric.mem_ball] at hm1; linarith
    exact hthick₁ (Metric.mem_thickening_iff.mpr ⟨w, hwM, hdist_zw.trans_lt hρ_lt1⟩)
      (subset_closure hzS)
  obtain ⟨Φ₀, hΦ₀_out, hΦ₀_1m1, hΦ₀_semi, hΦ₀_re⟩ := exists_ambientIsotopy_complex_semicircle hr
  have hΦ₀_norm_le : ∀ z ∈ closedBall (0 : ℂ) r, ‖Φ₀.finalHomeomorph z‖ ≤ r := by
    intro z hzr; by_contra hgt; push Not at hgt
    have hfix : Φ₀.finalHomeomorph (Φ₀.finalHomeomorph z) = Φ₀.finalHomeomorph z := by
      rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
      exact hΦ₀_out 1 (Φ₀.finalHomeomorph z) hgt.le
    have hzz := Φ₀.finalHomeomorph.injective hfix
    linarith [mem_closedBall_zero_iff.mp hzr, hzz ▸ hgt]
  have hr2_bound : (r ^ 2 - 1) + 2 * δ < η ^ 2 := by
    have hρ_sq : ρ ≤ η ^ 2 / 16 := (min_le_right _ _).trans (min_le_right _ _)
    have hρ_small : ρ ≤ 1 / 64 := hρ_sq.trans (by nlinarith)
    have hr_sq : r ^ 2 - 1 = ρ * (2 + ρ) := by dsimp [r]; ring
    nlinarith
  have hΦ₀_S₀_notL₀ : ∀ z ∈ S₀, z ∈ closedBall (0 : ℂ) r → Φ₀.finalHomeomorph z ∉ L₀ := by
    intro z hzS hzr
    have hw_le : ‖Φ₀.finalHomeomorph z‖ ≤ r := hΦ₀_norm_le z hzr
    have hw_re : (Φ₀.finalHomeomorph z).re = z.re := by
      rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]; exact hΦ₀_re 1 z
    rcases hS₀_in_balls z hzS hzr with h1 | hm1
    · apply hB1_disj; rw [Metric.mem_ball, dist_eq_norm]
      have hre : 1 - δ < z.re := by
        have h1' : ‖z - 1‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at h1
        have := (Complex.abs_re_le_norm (z - 1)).trans_lt h1'
        rw [Complex.sub_re, Complex.one_re, abs_lt] at this; linarith
      have hsq : ‖Φ₀.finalHomeomorph z - 1‖ ^ 2 < η ^ 2 := by
        have h1' := norm_sq_eq_re_sq_add_im_sq' (Φ₀.finalHomeomorph z - 1)
        have h2' := norm_sq_eq_re_sq_add_im_sq' (Φ₀.finalHomeomorph z)
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
          sub_zero, hw_re] at h1'
        nlinarith [norm_nonneg (Φ₀.finalHomeomorph z)]
      nlinarith [norm_nonneg (Φ₀.finalHomeomorph z - 1)]
    · apply hBm1_disj; rw [Metric.mem_ball, dist_eq_norm]
      have hre : z.re < -1 + δ := by
        have hm1' : ‖z - (-1)‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hm1
        have := (Complex.abs_re_le_norm (z - (-1))).trans_lt hm1'
        rw [sub_neg_eq_add, Complex.add_re, Complex.one_re, abs_lt] at this; linarith
      have hsq : ‖Φ₀.finalHomeomorph z - (-1)‖ ^ 2 < η ^ 2 := by
        rw [sub_neg_eq_add]
        have h1' := norm_sq_eq_re_sq_add_im_sq' (Φ₀.finalHomeomorph z + 1)
        have h2' := norm_sq_eq_re_sq_add_im_sq' (Φ₀.finalHomeomorph z)
        simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
          add_zero, hw_re] at h1'
        nlinarith [norm_nonneg (Φ₀.finalHomeomorph z)]
      nlinarith [norm_nonneg (Φ₀.finalHomeomorph z - (-1))]
  let K : Set ℂ := e '' closedBall (0 : ℂ) r
  let Φ : AmbientIsotopy ℂ := Φ₀.conj e
  have hΦ_out : ∀ (t : I) (z : ℂ), z ∉ K → Φ.toContinuousMap (t, z) = z := by
    intro t z hz
    have hnot : r < ‖e.symm z‖ := by
      rw [← not_le, ← mem_closedBall_zero_iff]
      exact fun h ↦ hz ⟨e.symm z, h, e.apply_symm_apply z⟩
    rw [AmbientIsotopy.conj_apply, hΦ₀_out t (e.symm z) hnot.le, e.apply_symm_apply]
  have hΦ_alpha : Φ.finalHomeomorph '' α = β := by
    rw [AmbientIsotopy.finalHomeomorph_conj, ← he_upper, ← he_lower]
    ext y; simp only [mem_image, Homeomorph.mul_apply, Homeomorph.inv_apply]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨Φ₀.finalHomeomorph z, hΦ₀_semi ▸ ⟨z, hz, rfl⟩, by simp⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hΦ₀_semi ▸ hw
      exact ⟨e z, ⟨z, hz, rfl⟩, by simp⟩
  refine ⟨K, Φ, (isCompact_closedBall (0 : ℂ) r).image e.continuous,
    Set.image_subset_iff.mpr hball_sub, hΦ_out, fun t ↦ ⟨?_, ?_⟩, hΦ_alpha, ?_⟩
  · rw [AmbientIsotopy.conj_apply, e.symm_apply_eq.mpr he_1.symm, (hΦ₀_1m1 t).1, he_1]
  · rw [AmbientIsotopy.conj_apply, e.symm_apply_eq.mpr he_m1.symm, (hΦ₀_1m1 t).2, he_m1]
  · ext y; constructor
    · rintro ⟨⟨x, hxC, rfl⟩, hyL⟩
      by_cases hxα : x ∈ α
      · exfalso; exact Set.disjoint_left.mp hL_disj hyL (hΦ_alpha ▸ ⟨x, hxα, rfl⟩)
      · have hxS : e.symm x ∈ S₀ := ⟨x, ⟨hxC, hxα⟩, rfl⟩
        by_cases hxK : x ∈ K
        · exfalso
          obtain ⟨z, hzr, hzx⟩ := hxK
          have hzeq : e.symm x = z := e.symm_apply_eq.mpr hzx.symm
          have hyL₀ : Φ₀.finalHomeomorph z ∈ L₀ := by
            refine ⟨Φ.finalHomeomorph x, hyL, ?_⟩
            rw [AmbientIsotopy.finalHomeomorph_conj]; simp [hzeq]
          exact hΦ₀_S₀_notL₀ z (hzeq ▸ hxS) hzr hyL₀
        · have hfix : Φ.finalHomeomorph x = x := by
            rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
            exact hΦ_out 1 x hxK
          rw [hfix] at hyL ⊢; exact ⟨⟨hxC, hxα⟩, hyL⟩
    · rintro ⟨⟨hyC, hyα⟩, hyL⟩
      have hyK : y ∉ K := by
        rintro ⟨z, hzr, hzy⟩
        have hzeq : e.symm y = z := e.symm_apply_eq.mpr hzy.symm
        have hzL₀ : z ∈ L₀ := hzeq ▸ ⟨y, hyL, rfl⟩
        rcases hS₀_in_balls z (hzeq ▸ ⟨y, ⟨hyC, hyα⟩, rfl⟩) hzr with h1 | hm1
        · exact hB1_disj (Metric.ball_subset_ball (hδ_le_lin.trans (by linarith)) h1) hzL₀
        · exact hBm1_disj (Metric.ball_subset_ball (hδ_le_lin.trans (by linarith)) hm1) hzL₀
      have hfix : Φ.finalHomeomorph y = y := by
        rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
        exact hΦ_out 1 y hyK
      exact ⟨⟨y, hyC, hfix⟩, hyL⟩

/-! ### Section 2: Nested-Jordan Annular Isotopy and Taming Collar -/

private lemma closedAnnulus_sub_thickening {a b ε δ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hε : 0 < ε) (hδa : δ < a) (hδε : δ < ε) :
    closedAnnulus (a - δ) (b + δ) ⊆ Metric.thickening ε (closedAnnulus a b) := by
  intro z hz; rw [Metric.mem_thickening_iff]
  have hz1 : a - δ ≤ ‖z‖ := (mem_closedAnnulus.mp hz).1
  have hz2 : ‖z‖ ≤ b + δ := (mem_closedAnnulus.mp hz).2
  have hzn : 0 < ‖z‖ := by linarith
  by_cases hlow : ‖z‖ < a
  · let w : ℂ := ((a / ‖z‖ : ℝ) : ℂ) * z
    refine ⟨w, mem_closedAnnulus.mpr ?_, ?_⟩
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg ha.le hzn.le),
        div_mul_cancel₀ _ hzn.ne']
      exact ⟨le_rfl, hab⟩
    · have hsub : z - w = ((1 - a / ‖z‖ : ℝ) : ℂ) * z := by dsimp [w]; push_cast; ring
      rw [dist_eq_norm, hsub, norm_mul, Complex.norm_real,
        Real.norm_of_nonpos (by rw [sub_nonpos, one_le_div hzn]; exact hlow.le),
        neg_sub, sub_mul, div_mul_cancel₀ _ hzn.ne', one_mul]
      linarith
  · push Not at hlow
    by_cases hhi : b < ‖z‖
    · let w : ℂ := ((b / ‖z‖ : ℝ) : ℂ) * z
      refine ⟨w, mem_closedAnnulus.mpr ?_, ?_⟩
      · rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg (ha.trans_le hab).le hzn.le),
          div_mul_cancel₀ _ hzn.ne']
        exact ⟨hab, le_rfl⟩
      · have hsub : z - w = ((1 - b / ‖z‖ : ℝ) : ℂ) * z := by dsimp [w]; push_cast; ring
        rw [dist_eq_norm, hsub, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by rw [sub_nonneg, div_le_one hzn]; exact hhi.le),
          sub_mul, div_mul_cancel₀ _ hzn.ne', one_mul]
        linarith
    · push Not at hhi
      exact ⟨z, mem_closedAnnulus.mpr ⟨hlow, hhi⟩, by simpa using hε⟩

/-- **Nested-Jordan ambient isotopy (`ℂ`)**: given `JordanStrictlyEncloses C₁ C₂` and any open
neighborhood `U` of `closure (jordanAnnulus C₁ C₂)`, there exist compact `K ⊆ U` and an ambient
isotopy `Φ : AmbientIsotopy ℂ` supported in `K` such that `Φ.finalHomeomorph '' C₁ = C₂`. -/
theorem exists_ambientIsotopy_complex_nested_jordan {U C₁ C₂ : Set ℂ}
    (hU : IsOpen U) (hC₁ : IsJordanCurve C₁) (hC₂ : IsJordanCurve C₂)
    (hEnc : JordanStrictlyEncloses C₁ C₂)
    (hsub : closure (jordanAnnulus C₁ C₂) ⊆ U) :
    ∃ (K : Set ℂ) (Φ : AmbientIsotopy ℂ),
      IsCompact K ∧ K ⊆ U ∧
      (∀ (t : I) (z : ℂ), z ∉ K → Φ.toContinuousMap (t, z) = z) ∧
      Φ.finalHomeomorph '' C₁ = C₂ := by
  obtain ⟨e, heS1, heS2, -, heCl⟩ :=
    exists_homeomorph_annulus_of_jordanStrictlyEncloses hC₁ hC₂ hEnc zero_lt_one one_lt_two
  have hcl_eq : closedAnnulus 1 2 = {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} := by
    ext z; exact mem_closedAnnulus
  have hcomp : IsCompact (closedAnnulus 1 2) := by
    have : closedAnnulus 1 2 = closedBall (0 : ℂ) 2 \ ball (0 : ℂ) 1 := by
      ext z; simp [and_comm]
    rw [this]; exact (isCompact_closedBall 0 2).diff isOpen_ball
  obtain ⟨ε, hε, hthick⟩ :=
    hcomp.exists_thickening_subset_open (hU.preimage e.continuous) fun z hz ↦
      hsub (heCl ▸ ⟨z, hcl_eq ▸ hz, rfl⟩)
  set δ : ℝ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_lt1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ_ltε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  have hAnn_sub : closedAnnulus (1 - δ) (2 + δ) ⊆ e ⁻¹' U :=
    (closedAnnulus_sub_thickening zero_lt_one one_le_two hε hδ_lt1 hδ_ltε).trans hthick
  have hAnn_comp : IsCompact (closedAnnulus (1 - δ) (2 + δ)) := by
    have : closedAnnulus (1 - δ) (2 + δ) = closedBall (0 : ℂ) (2 + δ) \ ball (0 : ℂ) (1 - δ) := by
      ext z; simp [and_comm]
    rw [this]; exact (isCompact_closedBall 0 (2 + δ)).diff isOpen_ball
  have hr1 : 0 < 1 - δ := by linarith
  have h1a : 1 - δ < 1 := by linarith
  have ha2 : (1 : ℝ) < 2 + δ := by linarith
  have h1b : 1 - δ < 2 := by linarith
  have hb2 : (2 : ℝ) < 2 + δ := by linarith
  set R : AmbientIsotopy ℂ := radialBumpIsotopy hr1 h1a ha2 h1b hb2
  have hR : R.finalHomeomorph '' sphere 0 1 = sphere 0 2 :=
    radialBumpIsotopy_final_sphere hr1 h1a ha2 h1b hb2
  refine ⟨e '' closedAnnulus (1 - δ) (2 + δ), R.conj e, hAnn_comp.image e.continuous,
    Set.image_subset_iff.mpr hAnn_sub, ?_, ?_⟩
  · intro t z hz
    have hnot : ‖e.symm z‖ ≤ 1 - δ ∨ 2 + δ ≤ ‖e.symm z‖ := by
      by_contra h; push Not at h
      exact hz ⟨e.symm z, mem_closedAnnulus.mpr ⟨h.1.le, h.2.le⟩, e.apply_symm_apply z⟩
    rw [AmbientIsotopy.conj_apply, radialBumpIsotopy_fix hr1 h1a ha2 h1b hb2 t hnot,
      e.apply_symm_apply]
  · rw [AmbientIsotopy.finalHomeomorph_conj, ← heS1, ← heS2]
    ext y; simp only [mem_image, Homeomorph.mul_apply, Homeomorph.inv_apply]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨R.finalHomeomorph z, hR ▸ ⟨z, hz, rfl⟩, by simp⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hR ▸ hw
      exact ⟨e z, ⟨z, hz, rfl⟩, by simp⟩

/-- **Taming collar (`ℂ`)**: given any Jordan curve `Γ ⊆ U` enclosing `0` inside open `U ⊆ ℂ`,
there exists `δ > 0` such that every Jordan curve `Γ' ⊆ thickening δ Γ` enclosing `0` is carried
from `Γ` by an ambient isotopy compactly supported inside `U`. -/
theorem exists_thickening_ambientIsotopy_complex_of_jordan {U Γ : Set ℂ}
    (hU : IsOpen U) (hΓ : IsJordanCurve Γ) (hΓU : Γ ⊆ U) (h0 : (0 : ℂ) ∈ jordanInside Γ) :
    ∃ δ > 0, ∀ Γ' : Set ℂ, IsJordanCurve Γ' → Γ' ⊆ Metric.thickening δ Γ →
      (0 : ℂ) ∈ jordanInside Γ' →
      ∃ (K : Set ℂ) (Φ : AmbientIsotopy ℂ),
        IsCompact K ∧ K ⊆ U ∧
        (∀ (t : I) (z : ℂ), z ∉ K → Φ.toContinuousMap (t, z) = z) ∧
        Φ.finalHomeomorph '' Γ = Γ' := by
  obtain ⟨e, he0, he_sph, -, -⟩ :=
    hΓ.exists_homeomorph_image_sphere_of_mem (mem_jordanInside_iff.mp h0)
  have hS1_comp : IsCompact (closedAnnulus 1 1) := by
    have : closedAnnulus 1 1 = Metric.sphere (0 : ℂ) 1 := by
      ext z; simp [le_antisymm_iff, and_comm]
    rw [this]; exact isCompact_sphere 0 1
  obtain ⟨ε, hε, hthick⟩ :=
    hS1_comp.exists_thickening_subset_open (hU.preimage e.continuous) fun z hz ↦ by
      have hz1 : z ∈ sphere (0 : ℂ) 1 := by
        have := mem_closedAnnulus.mp hz; rw [mem_sphere_zero_iff_norm]; linarith
      exact hΓU (he_sph ▸ ⟨z, hz1, rfl⟩)
  set ρ : ℝ := min (ε / 2) (1 / 2)
  have hρ : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρ_lt1 : ρ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hρ_ltε : ρ < ε := (min_le_left _ _).trans_lt (by linarith)
  have hAnn_sub : closedAnnulus (1 - ρ) (1 + ρ) ⊆ e ⁻¹' U :=
    (closedAnnulus_sub_thickening zero_lt_one le_rfl hε hρ_lt1 hρ_ltε).trans hthick
  have hAnn_comp : IsCompact (closedAnnulus (1 - ρ) (1 + ρ)) := by
    have : closedAnnulus (1 - ρ) (1 + ρ) = closedBall (0 : ℂ) (1 + ρ) \ ball (0 : ℂ) (1 - ρ) := by
      ext z; simp [and_comm]
    rw [this]; exact (isCompact_closedBall 0 (1 + ρ)).diff isOpen_ball
  let V : Set ℂ := e '' {z : ℂ | 1 - ρ < ‖z‖ ∧ ‖z‖ < 1 + ρ}
  have hV_open : IsOpen V := by
    have ho : IsOpen {z : ℂ | 1 - ρ < ‖z‖ ∧ ‖z‖ < 1 + ρ} :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    exact e.isOpenMap _ ho
  have hΓV : Γ ⊆ V := by
    rw [← he_sph]; rintro _ ⟨z, hz, rfl⟩
    have hzn := mem_sphere_zero_iff_norm.mp hz
    exact ⟨z, ⟨by linarith, by linarith⟩, rfl⟩
  obtain ⟨δ, hδ, hδV⟩ := hΓ.isCompact.exists_thickening_subset_open hV_open hΓV
  refine ⟨δ, hδ, fun Γ' hΓ' hΓ'_sub h0' ↦ ?_⟩
  have hC_sub : e.symm '' Γ' ⊆ {z : ℂ | 1 - ρ < ‖z‖ ∧ ‖z‖ < 1 + ρ} := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨z, hz, hzw⟩ := hδV (hΓ'_sub hw)
    rwa [← hzw, e.symm_apply_apply]
  have h0_in : (0 : ℂ) ∈ jordanInside (e.symm '' Γ') := by
    rw [← image_jordanInside_homeomorph]
    exact ⟨0, h0', e.symm_apply_eq.mpr he0.symm⟩
  obtain ⟨H, hH_fix, hH_img⟩ := exists_ambientIsotopy_complex_sphere_eq_of_subset_openAnnulus
    (r₁ := 1 - ρ) (r₂ := 1 + ρ) (r₀ := 1) (by linarith) (by linarith) (by linarith)
    (hΓ'.image e.symm.continuous.continuousOn e.symm.injective.injOn) hC_sub h0_in
  refine ⟨e '' closedAnnulus (1 - ρ) (1 + ρ), H.conj e, hAnn_comp.image e.continuous,
    Set.image_subset_iff.mpr hAnn_sub, ?_, ?_⟩
  · intro t z hz
    have hnot : ‖e.symm z‖ ≤ 1 - ρ ∨ 1 + ρ ≤ ‖e.symm z‖ := by
      by_contra h; push Not at h
      exact hz ⟨e.symm z, mem_closedAnnulus.mpr ⟨h.1.le, h.2.le⟩, e.apply_symm_apply z⟩
    rw [AmbientIsotopy.conj_apply, hH_fix t (e.symm z) hnot, e.apply_symm_apply]
  · rw [AmbientIsotopy.finalHomeomorph_conj, ← he_sph]
    ext y; simp only [mem_image, Homeomorph.mul_apply, Homeomorph.inv_apply]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have hmem : H.finalHomeomorph z ∈ e.symm '' Γ' := hH_img ▸ ⟨z, hz, rfl⟩
      obtain ⟨w, hw, hweq⟩ := hmem
      have : e (H.finalHomeomorph z) = w := by rw [← hweq, e.apply_symm_apply]
      rw [e.symm_apply_apply, this]
      exact hw
    · intro hy
      have hmem : e.symm y ∈ H.finalHomeomorph '' sphere 0 1 := hH_img.symm ▸ ⟨y, hy, rfl⟩
      obtain ⟨z, hz, hzeq⟩ := hmem
      refine ⟨e z, ⟨z, hz, rfl⟩, ?_⟩
      simp [hzeq]

/-! ### Section 3: Pushing Compactly Supported Ambient Isotopies Along Partial Open Embeddings -/

section PushAmbientIsotopyOn

/-- A local homeomorphism restricted to an open set on which it is injective is an open
embedding. -/
theorem isOpenEmbedding_restrict_of_isLocalHomeomorph_injOn
    {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {p : Y → X} (hp : IsLocalHomeomorph p) {U : Set Y} (hU : IsOpen U) (hinj : Set.InjOn p U) :
    Topology.IsOpenEmbedding (U.domRestrict p) := by
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hp.continuous.comp continuous_subtype_val)
    (fun a b hab ↦ Subtype.ext (hinj a.2 b.2 hab)) ?_
  intro V hV
  have hVU : IsOpen ((Subtype.val : U → Y) '' V) := hU.isOpenEmbedding_subtypeVal.isOpenMap V hV
  have himg : U.domRestrict p '' V = p '' ((Subtype.val : U → Y) '' V) := by
    ext x; simp only [Set.mem_image, Subtype.exists]
    exact ⟨fun ⟨a, ha, hmem, hax⟩ ↦ ⟨a, ⟨a, ha, hmem, rfl⟩, hax⟩,
      fun ⟨_, ⟨a, ha, hmem, rfl⟩, hax⟩ ↦ ⟨a, ha, hmem, hax⟩⟩
  rw [himg]
  exact hp.isOpenMap _ hVU

/-- Push an ambient isotopy of `Y` supported inside a compact closed subset `K ⊆ U` (where `U ⊆ Y`
is open) along a map `p : Y → X` whose restriction to `U` is an open embedding into a `T2Space X`.
The resulting ambient isotopy of `X` fixes `(p '' K)ᶜ` pointwise and conjugates `Φ` on `U`. -/
def pushAmbientIsotopyOn {Y X : Type*} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace X]
    [T2Space X] {U : Set Y} (hU : IsOpen U) {p : Y → X}
    (hp : Topology.IsOpenEmbedding (U.domRestrict p))
    {K : Set Y} (hK_comp : IsCompact K) (hKU : K ⊆ U)
    (Φ : AmbientIsotopy Y)
    (hsupp : ∀ (t : I) (y : Y), y ∉ K → Φ.toContinuousMap (t, y) = y) :
    AmbientIsotopy X := by
  let KU : Set U := Subtype.val ⁻¹' K
  have hKU_img : U.domRestrict p '' KU = p '' K := by
    ext x; simp only [Set.mem_image, Set.mem_preimage, KU, Subtype.exists]
    exact ⟨fun ⟨y, _, hyK, hyx⟩ ↦ ⟨y, hyK, hyx⟩, fun ⟨y, hyK, hyx⟩ ↦ ⟨y, hKU hyK, hyK, hyx⟩⟩
  have hKU_comp : IsCompact KU := by
    have hbij : (Subtype.val : U → Y) '' KU = K := by
      ext y; simp only [Set.mem_image, Set.mem_preimage, KU, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨hKU hy, hy⟩⟩
    exact (Topology.IsInducing.subtypeVal.isCompact_iff (s := KU)).mpr (hbij ▸ hK_comp)
  have hK_closed : IsClosed (p '' K) := by
    rw [← hKU_img]; exact (hKU_comp.image hp.continuous).isClosed
  have hinv_K : ∀ (t : I) (y : Y), y ∈ K → Φ.toContinuousMap (t, y) ∈ K := by
    intro t y hy
    by_contra hnot
    have h1 := hsupp t (Φ.toContinuousMap (t, y)) hnot
    have h2 : Φ.homeomorph t (Φ.toContinuousMap (t, y)) = Φ.homeomorph t y := by
      simp only [AmbientIsotopy.homeomorph_apply, h1]
    exact hnot (((Φ.homeomorph t).injective h2).symm ▸ hy)
  have hΦsymm_K : ∀ (t : I) (y : Y), y ∈ K → (Φ.symm).toContinuousMap (t, y) ∈ K := by
    intro t y hy
    by_contra hnot
    have h1 := hsupp t ((Φ.symm).toContinuousMap (t, y)) hnot
    have h2 := Φ.apply_symm_apply_slice t y
    rw [h1] at h2
    exact hnot (h2.symm ▸ hy)
  let e1 : K ≃ₜ KU :=
    { toFun := fun y ↦ ⟨⟨y.1, hKU y.2⟩, y.2⟩
      invFun := fun y ↦ ⟨y.1.1, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _)
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let eK : K ≃ₜ (p '' K) :=
    (e1.trans (hp.isEmbedding.homeomorphImage KU)).trans (Homeomorph.setCongr hKU_img)
  let ΦK : AmbientIsotopy K :=
    { toContinuousMap := ⟨fun q ↦ ⟨Φ.toContinuousMap (q.1, q.2.1), hinv_K q.1 q.2.1 q.2.2⟩,
        (Φ.toContinuousMap.continuous.comp
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
      isHomeomorph_total' := by
        let H : (I × K) ≃ₜ (I × K) :=
          { toFun := fun q ↦ (q.1, ⟨Φ.toContinuousMap (q.1, q.2.1), hinv_K q.1 q.2.1 q.2.2⟩)
            invFun := fun q ↦ (q.1, ⟨(Φ.symm).toContinuousMap (q.1, q.2.1),
              hΦsymm_K q.1 q.2.1 q.2.2⟩)
            left_inv := fun ⟨t, y, _⟩ ↦
              Prod.ext rfl (Subtype.ext (Φ.symm_apply_apply_slice t y))
            right_inv := fun ⟨t, y, _⟩ ↦
              Prod.ext rfl (Subtype.ext (Φ.apply_symm_apply_slice t y))
            continuous_toFun := continuous_fst.prodMk <|
              (Φ.toContinuousMap.continuous.comp
                (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
            continuous_invFun := continuous_fst.prodMk <|
              ((Φ.symm).toContinuousMap.continuous.comp
                (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _ }
        exact H.isHomeomorph
      map_zero_left' := fun ⟨y, _⟩ ↦ Subtype.ext (Φ.map_zero_left y) }
  let ΦeK : AmbientIsotopy (p '' K) := ΦK.transport eK
  refine extendAmbientIsotopy hK_closed ΦeK ?_
  intro t ⟨x, hx⟩ hfr
  rcases hx with ⟨y, hyK, rfl⟩
  have hy_fr : y ∈ frontier K := by
    rw [frontier_eq_closure_inter_closure] at hfr ⊢
    refine ⟨subset_closure hyK, _root_.mem_closure_iff.mpr fun W hW hyW ↦ ?_⟩
    let WU : Set U := Subtype.val ⁻¹' (W ∩ U)
    have hWU_open : IsOpen WU := (hW.inter hU).preimage continuous_subtype_val
    have hopen_img : IsOpen (U.domRestrict p '' WU) := hp.isOpenMap _ hWU_open
    have hmem_img : p y ∈ U.domRestrict p '' WU :=
      ⟨⟨y, hKU hyK⟩, ⟨hyW, hKU hyK⟩, rfl⟩
    obtain ⟨z, ⟨⟨w, hwU⟩, ⟨hwW, _⟩, rfl⟩, hz_not⟩ :=
      _root_.mem_closure_iff.mp hfr.2 (U.domRestrict p '' WU) hopen_img hmem_img
    exact ⟨w, hwW, fun hwK ↦ hz_not ⟨w, hwK, rfl⟩⟩
  have hΦy : Φ.toContinuousMap (t, y) = y := by
    have hcl : y ∈ closure Kᶜ := by
      rw [frontier_eq_closure_inter_closure] at hy_fr; exact hy_fr.2
    have hEq : Set.EqOn (fun w ↦ Φ.toContinuousMap (t, w)) id Kᶜ := fun w hw ↦ hsupp t w hw
    have hcont1 : Continuous (fun w ↦ Φ.toContinuousMap (t, w)) :=
      Φ.toContinuousMap.continuous.comp (continuous_const.prodMk continuous_id)
    exact hEq.closure hcont1 continuous_id hcl
  have hpre : eK.symm ⟨p y, ⟨y, hyK, rfl⟩⟩ = ⟨y, hyK⟩ := by
    apply eK.injective; rw [eK.apply_symm_apply]; rfl
  simp only [ΦeK, AmbientIsotopy.transport_apply, hpre]
  change p (Φ.toContinuousMap (t, y)) = p y
  rw [hΦy]

/-- On `y ∈ U`, `pushAmbientIsotopyOn` agrees with `p (Φ (t, y))`. -/
@[simp]
theorem pushAmbientIsotopyOn_apply_of_mem {Y X : Type*} [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace X] [T2Space X] {U : Set Y} (hU : IsOpen U) {p : Y → X}
    (hp : Topology.IsOpenEmbedding (U.domRestrict p))
    {K : Set Y} (hK_comp : IsCompact K) (hKU : K ⊆ U)
    (Φ : AmbientIsotopy Y)
    (hsupp : ∀ (t : I) (y : Y), y ∉ K → Φ.toContinuousMap (t, y) = y)
    (t : I) {y : Y} (hy : y ∈ U) :
    (pushAmbientIsotopyOn hU hp hK_comp hKU Φ hsupp).toContinuousMap (t, p y) =
      p (Φ.toContinuousMap (t, y)) := by
  by_cases hyK : y ∈ K
  · unfold pushAmbientIsotopyOn
    have hmem : p y ∈ p '' K := ⟨y, hyK, rfl⟩
    rw [extendAmbientIsotopy_apply_of_mem _ _ _ t hmem]
    let eK : K ≃ₜ (p '' K) :=
      (Homeomorph.trans
        ({ toFun := fun z : K ↦ (⟨⟨z.1, hKU z.2⟩, z.2⟩ : (Subtype.val ⁻¹' K : Set U))
           invFun := fun z ↦ ⟨z.1.1, z.2⟩
           left_inv := fun _ ↦ rfl
           right_inv := fun _ ↦ rfl
           continuous_toFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _)
           continuous_invFun :=
             (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ } :
            K ≃ₜ (Subtype.val ⁻¹' K : Set U))
        (hp.isEmbedding.homeomorphImage (Subtype.val ⁻¹' K))).trans
      (Homeomorph.setCongr (show U.domRestrict p '' (Subtype.val ⁻¹' K) = p '' K by
        ext x; simp only [Set.mem_image, Set.mem_preimage, Subtype.exists]
        exact ⟨fun ⟨z, _, hzK, hzx⟩ ↦ ⟨z, hzK, hzx⟩,
          fun ⟨z, hzK, hzx⟩ ↦ ⟨z, hKU hzK, hzK, hzx⟩⟩))
    have hpre : eK.symm ⟨p y, hmem⟩ = ⟨y, hyK⟩ := by
      apply eK.injective
      rw [eK.apply_symm_apply]; rfl
    simp only [AmbientIsotopy.transport_apply]
    change (eK ⟨Φ.toContinuousMap (t, (eK.symm ⟨p y, hmem⟩).1), _⟩ : X) = _
    rw [hpre]; rfl
  · have hnot : p y ∉ p '' K := by
      rintro ⟨w, hwK, hwy⟩
      have heq : (⟨w, hKU hwK⟩ : U) = ⟨y, hy⟩ := hp.injective hwy
      have hw : w = y := congrArg Subtype.val heq
      exact hyK (hw ▸ hwK)
    unfold pushAmbientIsotopyOn
    rw [extendAmbientIsotopy_apply_of_notMem _ _ _ t hnot, hsupp t y hyK]

/-- Outside `p '' K`, `pushAmbientIsotopyOn` fixes every point of `X`. -/
@[simp]
theorem pushAmbientIsotopyOn_apply_of_notMem {Y X : Type*} [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace X] [T2Space X] {U : Set Y} (hU : IsOpen U) {p : Y → X}
    (hp : Topology.IsOpenEmbedding (U.domRestrict p))
    {K : Set Y} (hK_comp : IsCompact K) (hKU : K ⊆ U)
    (Φ : AmbientIsotopy Y)
    (hsupp : ∀ (t : I) (y : Y), y ∉ K → Φ.toContinuousMap (t, y) = y)
    (t : I) {x : X} (hx : x ∉ p '' K) :
    (pushAmbientIsotopyOn hU hp hK_comp hKU Φ hsupp).toContinuousMap (t, x) = x := by
  unfold pushAmbientIsotopyOn
  rw [extendAmbientIsotopy_apply_of_notMem _ _ _ t hx]

end PushAmbientIsotopyOn

end TopologicalSpace
