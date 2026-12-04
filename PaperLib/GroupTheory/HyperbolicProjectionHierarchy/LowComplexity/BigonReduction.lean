module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.LowComplexity.BigonTopology
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.LowComplexity.TorusCover
public import TauCeti.Topology.Homotopy.Isotopy.Basic

import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.LowComplexity.BigonShear
import Mathlib.Data.Set.Card

/-!
# Periodic Horizontal Bigon Reduction on the Universal Cover of the Torus

This module implements Stage A1 (`exists_z2Equiv_disjoint_horiz_of_transverse`) of the bigon
reduction pipeline for a `ℤ²`-equivariant self-homeomorphism `H : ℂ ≃ₜ ℂ`, together with shared
crossing and periodicity helpers used by `StripReduction`:

- **Stage A1 (`exists_z2Equiv_disjoint_horiz_of_transverse`)**: eliminates all transverse
  crossings of `t ↦ H (t : ℂ)` with `ℝ × (y₀ + ℤ)` by inductively pushing innermost upper bigons
  below their base level.

## Main declarations

- `LowComplexityTorus.exists_z2Equiv_disjoint_horiz_of_transverse`
-/

public section

noncomputable section

open Set Metric Topology Filter Function Complex
open scoped unitInterval

namespace LowComplexityTorus

open PaperLib.LowComplexityTorus

/-! ### 1. Shared Geometric and Crossing Helpers -/

private lemma isClosedEmbedding_horiz_curve (H : ℂ ≃ₜ ℂ) :
    IsClosedEmbedding (fun t : ℝ => H (t : ℂ)) :=
  H.isClosedEmbedding.comp Complex.isometry_ofReal.isClosedEmbedding

/-- The vertical coordinate curve `s ↦ H (s * I)` is a closed embedding. -/
theorem isClosedEmbedding_vert_curve (H : ℂ ≃ₜ ℂ) :
    IsClosedEmbedding (fun s : ℝ => H ((s : ℂ) * Complex.I)) := by
  have hmul : Isometry (fun s : ℝ => (s : ℂ) * Complex.I) :=
    Isometry.of_dist_eq fun s₁ s₂ => by
      rw [dist_eq_norm, dist_eq_norm, ← sub_mul, norm_mul, Complex.norm_I, mul_one,
        ← Complex.ofReal_sub, Complex.norm_real]
  exact H.isClosedEmbedding.comp hmul.isClosedEmbedding

/-- Periodicity of `t ↦ H (t : ℂ)` under integer shifts. -/
theorem horiz_curve_add_int {H : ℂ ≃ₜ ℂ} (hH : IsZ2Equiv H) (t : ℝ) (m : ℤ) :
    H (((t + (m : ℝ) : ℝ) : ℂ)) = H (t : ℂ) + latticeVec m 0 := by
  have heq : ((t + (m : ℝ) : ℝ) : ℂ) = (t : ℂ) + latticeVec m 0 := by
    simp [latticeVec_apply]
  rw [heq, hH m 0 (t : ℂ)]

/-- Periodicity of `s ↦ H (s * I)` under integer shifts. -/
theorem vert_curve_add_int {H : ℂ ≃ₜ ℂ} (hH : IsZ2Equiv H) (s : ℝ) (n : ℤ) :
    H (((s + (n : ℝ) : ℝ) : ℂ) * Complex.I) = H ((s : ℂ) * Complex.I) + latticeVec 0 n := by
  have heq : ((s + (n : ℝ) : ℝ) : ℂ) * Complex.I = (s : ℂ) * Complex.I + latticeVec 0 n := by
    simp [latticeVec_apply, add_mul]
  rw [heq, hH 0 n ((s : ℂ) * Complex.I)]

/-- Adding a constant preserves `HasLocalStrictCrossing`. -/
theorem hasLocalStrictCrossing_add_const {f : ℝ → ℝ} {t₀ c d : ℝ}
    (hf : HasLocalStrictCrossing f t₀ c) :
    HasLocalStrictCrossing (fun t => f t + d) t₀ (c + d) := by
  obtain ⟨hf0, δ, hδ, hcases⟩ := hf
  refine ⟨by dsimp only; rw [hf0], δ, hδ, ?_⟩
  rcases hcases with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · left
    exact ⟨fun t ht => by linarith [hl t ht], fun t ht => by linarith [hr t ht]⟩
  · right
    exact ⟨fun t ht => by linarith [hl t ht], fun t ht => by linarith [hr t ht]⟩

/-- An interior local maximum cannot be a local strict crossing. -/
theorem not_hasLocalStrictCrossing_of_isMax {f : ℝ → ℝ} {t₀ c : ℝ}
    {a b : ℝ} (ht₀ : t₀ ∈ Ioo a b) (hmax : ∀ t ∈ Icc a b, f t ≤ c) :
    ¬ HasLocalStrictCrossing f t₀ c := by
  intro ⟨_, δ, hδ, hcases⟩
  let ε : ℝ := min (δ / 2) (min ((t₀ - a) / 2) ((b - t₀) / 2))
  have hε : 0 < ε :=
    lt_min (half_pos hδ) (lt_min (half_pos (by linarith [ht₀.1])) (half_pos (by linarith [ht₀.2])))
  have hε1 : ε ≤ δ / 2 := min_le_left _ _
  have hεL : ε ≤ (t₀ - a) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hεR : ε ≤ (b - t₀) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  rcases hcases with ⟨-, hr⟩ | ⟨hl, -⟩
  · have hgt := hr (t₀ + ε) ⟨by linarith, by linarith⟩
    have hle := hmax (t₀ + ε) ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
    linarith
  · have hgt := hl (t₀ - ε) ⟨by linarith, by linarith⟩
    have hle := hmax (t₀ - ε) ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
    linarith

/-- An interior local minimum cannot be a local strict crossing. -/
theorem not_hasLocalStrictCrossing_of_isMin {f : ℝ → ℝ} {t₀ c : ℝ}
    {a b : ℝ} (ht₀ : t₀ ∈ Ioo a b) (hmin : ∀ t ∈ Icc a b, c ≤ f t) :
    ¬ HasLocalStrictCrossing f t₀ c := by
  intro ⟨_, δ, hδ, hcases⟩
  let ε : ℝ := min (δ / 2) (min ((t₀ - a) / 2) ((b - t₀) / 2))
  have hε : 0 < ε :=
    lt_min (half_pos hδ) (lt_min (half_pos (by linarith [ht₀.1])) (half_pos (by linarith [ht₀.2])))
  have hε1 : ε ≤ δ / 2 := min_le_left _ _
  have hεL : ε ≤ (t₀ - a) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hεR : ε ≤ (b - t₀) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  rcases hcases with ⟨hl, -⟩ | ⟨-, hr⟩
  · have hlt := hl (t₀ - ε) ⟨by linarith, by linarith⟩
    have hge := hmin (t₀ - ε) ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
    linarith
  · have hlt := hr (t₀ + ε) ⟨by linarith, by linarith⟩
    have hge := hmin (t₀ + ε) ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
    linarith

private lemma sub_lt_one_of_periodic_gt_Ioo {f : ℝ → ℝ} {s₁ s₂ c : ℝ}
    (hper : ∀ (t : ℝ) (m : ℤ), f (t + (m : ℝ)) = f t)
    (hs₁ : f s₁ = c) (hgt : ∀ s ∈ Ioo s₁ s₂, c < f s)
    (hcross : HasLocalStrictCrossing f s₁ c) :
    s₂ - s₁ < 1 := by
  by_contra hge
  push Not at hge
  by_cases hlt : s₁ + 1 < s₂
  · have h1 := hgt (s₁ + 1) ⟨by linarith, hlt⟩
    have h2 : f (s₁ + 1) = f s₁ := by simpa using hper s₁ 1
    linarith
  · have heq : s₂ = s₁ + 1 := by linarith
    subst heq
    obtain ⟨_, δ, hδ, hcases⟩ := hcross
    let ε : ℝ := min (δ / 2) (1 / 2)
    have hε : 0 < ε := lt_min (half_pos hδ) (by norm_num)
    have hε1 : ε ≤ δ / 2 := min_le_left _ _
    have hε2 : ε ≤ 1 / 2 := min_le_right _ _
    rcases hcases with ⟨hl, -⟩ | ⟨-, hr⟩
    · have hlt_l : f (s₁ - ε) < c := hl (s₁ - ε) ⟨by linarith, by linarith⟩
      have hgt_r : c < f (s₁ - ε + 1) := hgt (s₁ - ε + 1) ⟨by linarith, by linarith⟩
      have hper1 : f (s₁ - ε + 1) = f (s₁ - ε) := by simpa using hper (s₁ - ε) 1
      linarith
    · have hlt_r : f (s₁ + ε) < c := hr (s₁ + ε) ⟨by linarith, by linarith⟩
      have hgt_r : c < f (s₁ + ε) := hgt (s₁ + ε) ⟨by linarith, by linarith⟩
      linarith

/-- A horizontally periodic curve escapes any bounded set on both sides. -/
theorem exists_out_left_right_of_horiz_curve {Γ : ℝ → ℂ} (hΓ_cont : Continuous Γ)
    (hΓ_per : ∀ (t : ℝ) (m : ℤ), Γ (t + (m : ℝ)) = Γ t + latticeVec m 0)
    {K : Set ℂ} (hK_bdd : Bornology.IsBounded K) (tL tR : ℝ) :
    ∃ sL sR : ℝ, sL < tL ∧ tR < sR ∧ Γ sL ∉ K ∧ Γ sR ∉ K := by
  obtain ⟨R, hR⟩ := hK_bdd.subset_ball 0
  have hcomp : IsCompact (Γ '' Icc (0 : ℝ) 1) := isCompact_Icc.image hΓ_cont
  obtain ⟨M, hM⟩ := hcomp.isBounded.subset_ball 0
  let R' : ℝ := max R 0
  let M' : ℝ := max M 0
  have hΓ_re_bound : ∀ t ∈ Icc (0 : ℝ) 1, |(Γ t).re| ≤ M' := fun t ht => by
    have hm : ‖Γ t‖ < M := mem_ball_zero_iff.mp (hM ⟨t, ht, rfl⟩)
    exact le_trans (Complex.abs_re_le_norm (Γ t)) (le_trans hm.le (le_max_left M 0))
  let mL : ℤ := min (⌊tL⌋ - 1) (-(⌈R' + M' + 2⌉))
  let mR : ℤ := max (⌈tR⌉ + 1) (⌈R' + M' + 2⌉)
  refine ⟨(mL : ℝ), (mR : ℝ), ?_, ?_, ?_, ?_⟩
  · have hm1 : mL ≤ ⌊tL⌋ - 1 := min_le_left _ _
    have hm1r : (mL : ℝ) ≤ (⌊tL⌋ : ℝ) - 1 := by exact_mod_cast hm1
    linarith [Int.floor_le tL]
  · have hm1 : ⌈tR⌉ + 1 ≤ mR := le_max_left _ _
    have hm1r : (⌈tR⌉ : ℝ) + 1 ≤ (mR : ℝ) := by exact_mod_cast hm1
    linarith [Int.le_ceil tR]
  · intro hmem
    have h1 : ‖Γ (mL : ℝ)‖ < R := mem_ball_zero_iff.mp (hR hmem)
    have h2 : Γ (mL : ℝ) = Γ 0 + latticeVec mL 0 := by
      have := hΓ_per 0 mL; simpa using this
    have hre : (Γ (mL : ℝ)).re = (Γ 0).re + (mL : ℝ) := by
      rw [h2]; simp [latticeVec_apply]
    have h0 : |(Γ 0).re| ≤ M' := hΓ_re_bound 0 ⟨le_rfl, zero_le_one⟩
    have hm2 : mL ≤ -(⌈R' + M' + 2⌉) := min_le_right _ _
    have hm2r : (mL : ℝ) ≤ -(⌈R' + M' + 2⌉ : ℝ) := by exact_mod_cast hm2
    have hceil : R' + M' + 2 ≤ (⌈R' + M' + 2⌉ : ℝ) := Int.le_ceil _
    have habs : |(Γ (mL : ℝ)).re| ≤ ‖Γ (mL : ℝ)‖ := Complex.abs_re_le_norm _
    have hRle : R ≤ R' := le_max_left R 0
    have h0' := abs_le.mp h0
    have habs' := abs_le.mp habs
    linarith
  · intro hmem
    have h1 : ‖Γ (mR : ℝ)‖ < R := mem_ball_zero_iff.mp (hR hmem)
    have h2 : Γ (mR : ℝ) = Γ 0 + latticeVec mR 0 := by
      have := hΓ_per 0 mR; simpa using this
    have hre : (Γ (mR : ℝ)).re = (Γ 0).re + (mR : ℝ) := by
      rw [h2]; simp [latticeVec_apply]
    have h0 : |(Γ 0).re| ≤ M' := hΓ_re_bound 0 ⟨le_rfl, zero_le_one⟩
    have hm2 : ⌈R' + M' + 2⌉ ≤ mR := le_max_right _ _
    have hm2r : (⌈R' + M' + 2⌉ : ℝ) ≤ (mR : ℝ) := by exact_mod_cast hm2
    have hceil : R' + M' + 2 ≤ (⌈R' + M' + 2⌉ : ℝ) := Int.le_ceil _
    have habs : |(Γ (mR : ℝ)).re| ≤ ‖Γ (mR : ℝ)‖ := Complex.abs_re_le_norm _
    have hRle : R ≤ R' := le_max_left R 0
    have h0' := abs_le.mp h0
    have habs' := abs_le.mp habs
    linarith

private lemma disjoint_filledHull_translate_of_disjoint {B : Set ℂ}
    (hB : TauCeti.IsJordanCurve B) {m n : ℤ} (hmn : m ≠ 0 ∨ n ≠ 0)
    (hdisj : Disjoint B ((fun z : ℂ => z + latticeVec m n) '' B)) :
    Disjoint (TauCeti.filledHull B)
      ((fun z : ℂ => z + latticeVec m n) '' TauCeti.filledHull B) := by
  let T : ℂ ≃ₜ ℂ :=
    { toFun := fun z => z + latticeVec m n
      invFun := fun z => z - latticeVec m n
      left_inv := fun z => add_sub_cancel_right z _
      right_inv := fun z => sub_add_cancel z _
      continuous_toFun := continuous_id.add continuous_const
      continuous_invFun := continuous_id.sub continuous_const }
  have hT_eq : (fun z : ℂ => z + latticeVec m n) '' TauCeti.filledHull B =
      TauCeti.filledHull (T '' B) := TauCeti.image_filledHull_homeomorph T B
  rw [hT_eq]
  have hTB : TauCeti.IsJordanCurve (T '' B) := hB.image_homeomorph T
  rcases hB.disjoint_trichotomy hTB hdisj with h12 | h21 | hd
  · exfalso
    rcases hmn with hm | hn
    · rcases lt_or_gt_of_ne hm with hm_neg | hm_pos
      · obtain ⟨w, hwB, hwmax⟩ :=
          hB.isCompact.exists_isMaxOn hB.nonempty Complex.continuous_re.continuousOn
        have hTB_le : ∀ z ∈ T '' B, z.re ≤ w.re + (m : ℝ) := by
          rintro _ ⟨u, huB, rfl⟩
          have hle : u.re ≤ w.re := hwmax huB
          change (u + latticeVec m n).re ≤ w.re + (m : ℝ)
          simp only [Complex.add_re, latticeVec_apply, Complex.intCast_re, Complex.mul_re,
            Complex.I_re, mul_zero, Complex.intCast_im, Complex.I_im, mul_one, sub_self, add_zero]
          linarith
        have hwm : w.re ≤ w.re + (m : ℝ) :=
          filledHull_subset_le_re hTB_le w
            (TauCeti.jordanInside_subset_filledHull _
              (TauCeti.jordanStrictlyEncloses_iff.mp h12 hwB))
        have hm_r : (m : ℝ) < 0 := by exact_mod_cast hm_neg
        linarith
      · obtain ⟨w, hwB, hwmin⟩ :=
          hB.isCompact.exists_isMinOn hB.nonempty Complex.continuous_re.continuousOn
        have hTB_ge : ∀ z ∈ T '' B, w.re + (m : ℝ) ≤ z.re := by
          rintro _ ⟨u, huB, rfl⟩
          have hge : w.re ≤ u.re := hwmin huB
          change w.re + (m : ℝ) ≤ (u + latticeVec m n).re
          simp only [Complex.add_re, latticeVec_apply, Complex.intCast_re, Complex.mul_re,
            Complex.I_re, mul_zero, Complex.intCast_im, Complex.I_im, mul_one, sub_self, add_zero]
          linarith
        have hwm : w.re + (m : ℝ) ≤ w.re :=
          filledHull_subset_ge_re hTB_ge w
            (TauCeti.jordanInside_subset_filledHull _
              (TauCeti.jordanStrictlyEncloses_iff.mp h12 hwB))
        have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
        linarith
    · rcases lt_or_gt_of_ne hn with hn_neg | hn_pos
      · obtain ⟨w, hwB, hwmax⟩ :=
          hB.isCompact.exists_isMaxOn hB.nonempty Complex.continuous_im.continuousOn
        have hTB_le : ∀ z ∈ T '' B, z.im ≤ w.im + (n : ℝ) := by
          rintro _ ⟨u, huB, rfl⟩
          have hle : u.im ≤ w.im := hwmax huB
          change (u + latticeVec m n).im ≤ w.im + (n : ℝ)
          simp only [Complex.add_im, latticeVec_apply, Complex.intCast_im, Complex.mul_im,
            Complex.intCast_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
          linarith
        have hwn : w.im ≤ w.im + (n : ℝ) :=
          filledHull_subset_le_im hTB_le w
            (TauCeti.jordanInside_subset_filledHull _
              (TauCeti.jordanStrictlyEncloses_iff.mp h12 hwB))
        have hn_r : (n : ℝ) < 0 := by exact_mod_cast hn_neg
        linarith
      · obtain ⟨w, hwB, hwmin⟩ :=
          hB.isCompact.exists_isMinOn hB.nonempty Complex.continuous_im.continuousOn
        have hTB_ge : ∀ z ∈ T '' B, w.im + (n : ℝ) ≤ z.im := by
          rintro _ ⟨u, huB, rfl⟩
          have hge : w.im ≤ u.im := hwmin huB
          change w.im + (n : ℝ) ≤ (u + latticeVec m n).im
          simp only [Complex.add_im, latticeVec_apply, Complex.intCast_im, Complex.mul_im,
            Complex.intCast_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
          linarith
        have hwn : w.im + (n : ℝ) ≤ w.im :=
          filledHull_subset_ge_im hTB_ge w
            (TauCeti.jordanInside_subset_filledHull _
              (TauCeti.jordanStrictlyEncloses_iff.mp h12 hwB))
        have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
        linarith
  · exfalso
    rcases hmn with hm | hn
    · rcases lt_or_gt_of_ne hm with hm_neg | hm_pos
      · obtain ⟨w, hwB, hwmin⟩ :=
          hB.isCompact.exists_isMinOn hB.nonempty Complex.continuous_re.continuousOn
        have hwm : w.re ≤ (T w).re :=
          filledHull_subset_ge_re (fun u hu => hwmin hu) (T w)
            (TauCeti.jordanInside_subset_filledHull _
              (TauCeti.jordanStrictlyEncloses_iff.mp h21 (mem_image_of_mem T hwB)))
        change w.re ≤ (w + latticeVec m n).re at hwm
        simp only [Complex.add_re, latticeVec_apply, Complex.intCast_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.intCast_im, Complex.I_im, mul_one, sub_self,
          add_zero] at hwm
        have hm_r : (m : ℝ) < 0 := by exact_mod_cast hm_neg
        linarith
      · obtain ⟨w, hwB, hwmax⟩ :=
          hB.isCompact.exists_isMaxOn hB.nonempty Complex.continuous_re.continuousOn
        have hwm : (T w).re ≤ w.re :=
          filledHull_subset_le_re (fun u hu => hwmax hu) (T w)
            (TauCeti.jordanInside_subset_filledHull _
              (TauCeti.jordanStrictlyEncloses_iff.mp h21 (mem_image_of_mem T hwB)))
        change (w + latticeVec m n).re ≤ w.re at hwm
        simp only [Complex.add_re, latticeVec_apply, Complex.intCast_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.intCast_im, Complex.I_im, mul_one, sub_self,
          add_zero] at hwm
        have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
        linarith
    · rcases lt_or_gt_of_ne hn with hn_neg | hn_pos
      · obtain ⟨w, hwB, hwmin⟩ :=
          hB.isCompact.exists_isMinOn hB.nonempty Complex.continuous_im.continuousOn
        have hwn : w.im ≤ (T w).im :=
          filledHull_subset_ge_im (fun u hu => hwmin hu) (T w)
            (TauCeti.jordanInside_subset_filledHull _
              (TauCeti.jordanStrictlyEncloses_iff.mp h21 (mem_image_of_mem T hwB)))
        change w.im ≤ (w + latticeVec m n).im at hwn
        simp only [Complex.add_im, latticeVec_apply, Complex.intCast_im, Complex.mul_im,
          Complex.intCast_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero,
          zero_add] at hwn
        have hn_r : (n : ℝ) < 0 := by exact_mod_cast hn_neg
        linarith
      · obtain ⟨w, hwB, hwmax⟩ :=
          hB.isCompact.exists_isMaxOn hB.nonempty Complex.continuous_im.continuousOn
        have hwn : (T w).im ≤ w.im :=
          filledHull_subset_le_im (fun u hu => hwmax hu) (T w)
            (TauCeti.jordanInside_subset_filledHull _
              (TauCeti.jordanStrictlyEncloses_iff.mp h21 (mem_image_of_mem T hwB)))
        change (w + latticeVec m n).im ≤ w.im at hwn
        simp only [Complex.add_im, latticeVec_apply, Complex.intCast_im, Complex.mul_im,
          Complex.intCast_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero,
          zero_add] at hwn
        have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
        linarith
  · exact hd

/-- Any point outside all integer shifts of a closed interval has an avoiding neighborhood. -/
theorem exists_nhd_avoid_periodic_Icc {u v t : ℝ}
    (havoid : ∀ m : ℤ, t - (m : ℝ) ∉ Icc u v) :
    ∃ r > 0, ∀ s ∈ Ioo (t - r) (t + r), ∀ m : ℤ, s - (m : ℝ) ∉ Ioo u v := by
  let m₀ : ℤ := ⌊t - u⌋
  have hm₀_le : (m₀ : ℝ) ≤ t - u := Int.floor_le (t - u)
  have hm₀_lt : t - u < (m₀ : ℝ) + 1 := Int.lt_floor_add_one (t - u)
  have h1 : v < t - (m₀ : ℝ) := by
    by_contra hle
    push Not at hle
    exact havoid m₀ ⟨by linarith, hle⟩
  have h2 : t - ((m₀ + 1 : ℤ) : ℝ) < u := by
    push_cast
    linarith
  let r : ℝ := min ((t - (m₀ : ℝ) - v) / 2) ((u - (t - ((m₀ + 1 : ℤ) : ℝ))) / 2)
  have hr : 0 < r := lt_min (half_pos (by linarith)) (half_pos (by linarith))
  refine ⟨r, hr, fun s hs m hmem => ?_⟩
  have hr1 : r ≤ (t - (m₀ : ℝ) - v) / 2 := min_le_left _ _
  have hr2 : r ≤ (u - (t - ((m₀ + 1 : ℤ) : ℝ))) / 2 := min_le_right _ _
  have hm_lt_or : m ≤ m₀ ∨ m₀ + 1 ≤ m := by omega
  rcases hm_lt_or with hle | hge
  · have hler : (m : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hle
    have : v < s - (m : ℝ) := by linarith [hs.1, hmem.2]
    linarith [hmem.2]
  · have hger : ((m₀ + 1 : ℤ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hge
    have : s - (m : ℝ) < u := by linarith [hs.2, hmem.1]
    linarith [hmem.1]

/-! ### 2. Stage A1: Periodic Horizontal Bigon Elimination -/

private lemma exists_upperCap_of_horiz_crossing {H : ℂ ≃ₜ ℂ} (hH : IsZ2Equiv H) (y₀ : ℝ)
    (htrans : ∀ (t : ℝ) (k : ℤ), (H (t : ℂ)).im = y₀ + (k : ℝ) →
      HasLocalStrictCrossing (fun s : ℝ => (H (s : ℂ)).im) t (y₀ + (k : ℝ)))
    {t₀ : ℝ} {k₀ : ℤ} (ht₀ : (H (t₀ : ℂ)).im = y₀ + (k₀ : ℝ)) :
    ∃ (a b : ℝ) (k : ℤ), a ∈ Ico (0 : ℝ) 1 ∧ a < b ∧ b - a < 1 ∧
      (H (a : ℂ)).im = y₀ + (k : ℝ) ∧ (H (b : ℂ)).im = y₀ + (k : ℝ) ∧
      ∀ t ∈ Ioo a b, y₀ + (k : ℝ) < (H (t : ℂ)).im ∧ (H (t : ℂ)).im < y₀ + (k : ℝ) + 1 := by
  let f : ℝ → ℝ := fun t => (H (t : ℂ)).im
  have hf_cont : Continuous f :=
    Complex.continuous_im.comp (H.continuous.comp Complex.continuous_ofReal)
  have hf_per : ∀ (t : ℝ) (m : ℤ), f (t + (m : ℝ)) = f t := fun t m => by
    dsimp only [f]
    rw [horiz_curve_add_int hH t m]
    simp [latticeVec_apply]
  have hf_shift : ∀ t : ℝ, ∃ t' ∈ Icc (0 : ℝ) 1, f t = f t' := fun t => by
    refine ⟨t - (⌊t⌋ : ℝ), ⟨by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩, ?_⟩
    have h1 := hf_per (t - (⌊t⌋ : ℝ)) ⌊t⌋
    simpa [sub_add_cancel] using h1
  obtain ⟨tM, -, htM_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hf_cont.continuousOn
  obtain ⟨tm, -, htm_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hf_cont.continuousOn
  have hM_all : ∀ t : ℝ, f t ≤ f tM := fun t => by
    obtain ⟨t', ht', hfeq⟩ := hf_shift t
    rw [hfeq]; exact htM_max ht'
  have hm_all : ∀ t : ℝ, f tm ≤ f t := fun t => by
    obtain ⟨t', ht', hfeq⟩ := hf_shift t
    rw [hfeq]; exact htm_min ht'
  have hm_lt : f tm < y₀ + (k₀ : ℝ) ∧ y₀ + (k₀ : ℝ) < f tM := by
    obtain ⟨-, δ, hδ, hcases⟩ := htrans t₀ k₀ ht₀
    rcases hcases with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact ⟨lt_of_le_of_lt (hm_all (t₀ - δ / 2)) (hl _ ⟨by linarith, by linarith⟩),
        lt_of_lt_of_le (hr (t₀ + δ / 2) ⟨by linarith, by linarith⟩) (hM_all _)⟩
    · exact ⟨lt_of_le_of_lt (hm_all (t₀ + δ / 2)) (hr _ ⟨by linarith, by linarith⟩),
        lt_of_lt_of_le (hl (t₀ - δ / 2) ⟨by linarith, by linarith⟩) (hM_all _)⟩
  let k : ℤ := ⌊f tM - y₀⌋
  have hk_le : y₀ + (k : ℝ) ≤ f tM := by linarith [Int.floor_le (f tM - y₀)]
  have hk_lt1 : f tM < y₀ + (k : ℝ) + 1 := by linarith [Int.lt_floor_add_one (f tM - y₀)]
  have hk_lt : y₀ + (k : ℝ) < f tM := lt_of_le_of_ne hk_le fun heq =>
    not_hasLocalStrictCrossing_of_isMax (a := tM - 1) (b := tM + 1) ⟨by linarith, by linarith⟩
      (fun t _ => by rw [heq]; exact hM_all t) (htrans tM k heq.symm)
  have hk_ge_k₀ : k₀ ≤ k := by
    have : (k₀ : ℝ) ≤ f tM - y₀ := by linarith [hm_lt.2]
    exact Int.le_floor.mpr this
  have hmk : f tm < y₀ + (k : ℝ) := by
    have hkr : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_k₀
    linarith [hm_lt.1]
  let n_shift : ℤ := ⌊tm - (tM - 1)⌋
  let tm' : ℝ := tm - (n_shift : ℝ)
  have htm'_per : f tm' = f tm := by
    have h1 := hf_per tm' n_shift
    simpa [tm', sub_add_cancel] using h1.symm
  have htm'_ge : tM - 1 ≤ tm' := by
    dsimp only [tm', n_shift]; linarith [Int.floor_le (tm - (tM - 1))]
  have htm'_lt : tm' < tM := by
    dsimp only [tm', n_shift]; linarith [Int.lt_floor_add_one (tm - (tM - 1))]
  have htm'1_per : f (tm' + 1) = f tm := by
    rw [← htm'_per]; simpa using hf_per tm' 1
  have htm'1_gt : tM < tm' + 1 :=
    lt_of_le_of_ne (by linarith) fun heq => by linarith [htm'1_per, heq ▸ htm'1_per]
  let AL : Set ℝ := {t ∈ Icc tm' tM | f t ≤ y₀ + (k : ℝ)}
  let AR : Set ℝ := {t ∈ Icc tM (tm' + 1) | f t ≤ y₀ + (k : ℝ)}
  have hAL_cl : IsClosed AL := isClosed_Icc.inter (isClosed_le hf_cont continuous_const)
  have hAR_cl : IsClosed AR := isClosed_Icc.inter (isClosed_le hf_cont continuous_const)
  have hAL_ne : AL.Nonempty := ⟨tm', left_mem_Icc.mpr htm'_lt.le, by rw [htm'_per]; exact hmk.le⟩
  have hAR_ne : AR.Nonempty :=
    ⟨tm' + 1, right_mem_Icc.mpr htm'1_gt.le, by rw [htm'1_per]; exact hmk.le⟩
  have hAL_bdd : BddAbove AL := ⟨tM, fun t ht => ht.1.2⟩
  have hAR_bdd : BddBelow AR := ⟨tM, fun t ht => ht.1.1⟩
  let a₀ : ℝ := sSup AL
  let b₀ : ℝ := sInf AR
  have ha₀_mem : a₀ ∈ AL := hAL_cl.csSup_mem hAL_ne hAL_bdd
  have hb₀_mem : b₀ ∈ AR := hAR_cl.csInf_mem hAR_ne hAR_bdd
  have ha₀_lt : a₀ < tM := lt_of_le_of_ne ha₀_mem.1.2 fun heq => by linarith [heq ▸ ha₀_mem.2]
  have hb₀_gt : tM < b₀ := lt_of_le_of_ne hb₀_mem.1.1 fun heq => by linarith [heq.symm ▸ hb₀_mem.2]
  have ha₀_gt : tm' < a₀ := lt_of_le_of_ne ha₀_mem.1.1 fun heq => by
    obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc htm'_lt.le hf_cont.continuousOn
      ⟨by rw [htm'_per]; exact hmk.le, hk_lt.le⟩
    have ht_AL : t ∈ AL := ⟨ht_mem, ht_eq.le⟩
    have hle : t ≤ a₀ := le_csSup hAL_bdd ht_AL
    have hne : t ≠ tm' := fun h => by rw [h, htm'_per] at ht_eq; linarith
    exact hne (le_antisymm (by linarith) ht_mem.1)
  have hb₀_lt : b₀ < tm' + 1 := lt_of_le_of_ne hb₀_mem.1.2 fun heq => by
    obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc' htm'1_gt.le hf_cont.continuousOn
      ⟨by rw [htm'1_per]; exact hmk.le, hk_lt.le⟩
    have ht_AR : t ∈ AR := ⟨ht_mem, ht_eq.le⟩
    have hle : b₀ ≤ t := csInf_le hAR_bdd ht_AR
    have hne : t ≠ tm' + 1 := fun h => by rw [h, htm'1_per] at ht_eq; linarith
    exact hne (le_antisymm ht_mem.2 (by linarith))
  have hgt_ab : ∀ t ∈ Ioo a₀ b₀, y₀ + (k : ℝ) < f t := by
    intro t ht
    by_contra hle; push Not at hle
    by_cases htm_le : t ≤ tM
    · exact ht.1.not_ge (le_csSup hAL_bdd ⟨⟨le_trans ha₀_mem.1.1 ht.1.le, htm_le⟩, hle⟩)
    · exact ht.2.not_ge
        (csInf_le hAR_bdd ⟨⟨le_of_not_ge htm_le, le_trans ht.2.le hb₀_mem.1.2⟩, hle⟩)
  have hfa₀ : f a₀ = y₀ + (k : ℝ) := le_antisymm ha₀_mem.2 (by
    have hcl : a₀ ∈ closure (Ioo a₀ b₀) := by
      rw [closure_Ioo (by linarith : a₀ ≠ b₀)]; exact left_mem_Icc.mpr (by linarith)
    have h1 := mem_closure_image hf_cont.continuousAt hcl
    have hsub : f '' Ioo a₀ b₀ ⊆ Ici (y₀ + (k : ℝ)) := by
      rintro _ ⟨t, ht, rfl⟩; exact (hgt_ab t ht).le
    exact isClosed_Ici.closure_subset_iff.mpr hsub h1)
  have hfb₀ : f b₀ = y₀ + (k : ℝ) := le_antisymm hb₀_mem.2 (by
    have hcl : b₀ ∈ closure (Ioo a₀ b₀) := by
      rw [closure_Ioo (by linarith : a₀ ≠ b₀)]; exact right_mem_Icc.mpr (by linarith)
    have h1 := mem_closure_image hf_cont.continuousAt hcl
    have hsub : f '' Ioo a₀ b₀ ⊆ Ici (y₀ + (k : ℝ)) := by
      rintro _ ⟨t, ht, rfl⟩; exact (hgt_ab t ht).le
    exact isClosed_Ici.closure_subset_iff.mpr hsub h1)
  let ms : ℤ := ⌊a₀⌋
  refine ⟨a₀ - (ms : ℝ), b₀ - (ms : ℝ), k,
    ⟨by linarith [Int.floor_le a₀], by linarith [Int.lt_floor_add_one a₀]⟩,
    by linarith, by linarith, ?_, ?_, ?_⟩
  · have h1 := hf_per (a₀ - (ms : ℝ)) ms; simpa [sub_add_cancel, f, hfa₀] using h1.symm
  · have h1 := hf_per (b₀ - (ms : ℝ)) ms; simpa [sub_add_cancel, f, hfb₀] using h1.symm
  · intro t ht
    have ht' : t + (ms : ℝ) ∈ Ioo a₀ b₀ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 := hf_per t ms
    exact ⟨by change y₀ + (k : ℝ) < f t; rw [← h1]; exact hgt_ab _ ht',
      lt_of_le_of_lt (by change f t ≤ f tM; rw [← h1]; exact hM_all _) hk_lt1⟩

/-- **Stage A1 (periodic horizontal bigon elimination)**: if the image of `ℝ` under a
`ℤ²`-equivariant homeomorphism `H : ℂ ≃ₜ ℂ` crosses `ℝ × (y₀ + ℤ)` only transversely, then there
exists a `ℤ²`-equivariant ambient isotopy pushing `H(ℝ)` completely off `ℝ × (y₀ + ℤ)`. -/
theorem exists_z2Equiv_disjoint_horiz_of_transverse
    {H : ℂ ≃ₜ ℂ} (hH : IsZ2Equiv H) (y₀ : ℝ)
    (htrans : ∀ (t : ℝ) (k : ℤ), (H (t : ℂ)).im = y₀ + (k : ℝ) →
      HasLocalStrictCrossing (fun s : ℝ => (H (s : ℂ)).im) t (y₀ + (k : ℝ))) :
    ∃ Φ : TauCeti.AmbientIsotopy ℂ, IsZ2EquivIsotopy Φ ∧
      ∀ (t : ℝ) (k : ℤ), (Φ.final (H (t : ℂ))).im ≠ y₀ + (k : ℝ) := by
  let X (G : ℂ ≃ₜ ℂ) : Set ℝ := {t ∈ Ico (0 : ℝ) 1 | ∃ k : ℤ, (G (t : ℂ)).im = y₀ + (k : ℝ)}
  suffices hmain : ∀ N : ℕ, ∀ (G : ℂ ≃ₜ ℂ), IsZ2Equiv G →
      (∀ (t : ℝ) (k : ℤ), (G (t : ℂ)).im = y₀ + (k : ℝ) →
        HasLocalStrictCrossing (fun s : ℝ => (G (s : ℂ)).im) t (y₀ + (k : ℝ))) →
      (X G).ncard = N →
      ∃ Φ : TauCeti.AmbientIsotopy ℂ, IsZ2EquivIsotopy Φ ∧
        ∀ (t : ℝ) (k : ℤ), (Φ.final (G (t : ℂ))).im ≠ y₀ + (k : ℝ) from
    hmain (X H).ncard H hH htrans rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro G hG hG_trans hcard
    let Γ : ℝ → ℂ := fun t => G (t : ℂ)
    have hΓ_emb : IsClosedEmbedding Γ := isClosedEmbedding_horiz_curve G
    have hΓ_cont : Continuous Γ := hΓ_emb.continuous
    have hΓ_inj : Injective Γ := hΓ_emb.injective
    have hΓ_per : ∀ (t : ℝ) (m : ℤ), Γ (t + (m : ℝ)) = Γ t + latticeVec m 0 :=
      fun t m => horiz_curve_add_int hG t m
    have him_per : ∀ (t : ℝ) (m : ℤ), (Γ (t + (m : ℝ))).im = (Γ t).im := fun t m => by
      rw [hΓ_per t m]; simp [latticeVec_apply]
    have hX_fin : (X G).Finite := by
      have hsub : X G ⊆ {t ∈ Icc (0 : ℝ) 1 | ∃ k : ℤ, (Γ t).im = y₀ + (k : ℝ)} :=
        fun t ht => ⟨⟨ht.1.1, ht.1.2.le⟩, ht.2⟩
      exact (finite_crossings_Icc (Complex.continuous_im.comp hΓ_cont) y₀ 0 1
        (fun t _ k hk => hG_trans t k hk)).subset hsub
    by_cases hX_empty : X G = ∅
    · refine ⟨TauCeti.AmbientIsotopy.refl ℂ, isZ2EquivIsotopy_refl, fun t k hk => ?_⟩
      simp only [TauCeti.AmbientIsotopy.final_apply, TauCeti.AmbientIsotopy.refl_apply] at hk
      let t' : ℝ := t - (⌊t⌋ : ℝ)
      have ht'_mem : t' ∈ Ico (0 : ℝ) 1 :=
        ⟨by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩
      have hfeq : (Γ t').im = y₀ + (k : ℝ) := by
        have h1 := him_per t' ⌊t⌋
        simpa [t', sub_add_cancel, Γ, hk] using h1.symm
      have : t' ∈ X G := ⟨ht'_mem, k, hfeq⟩
      rw [hX_empty] at this
      exact this
    · obtain ⟨t₀, -, k₀, hk₀⟩ := nonempty_iff_ne_empty.mpr hX_empty
      let isCap (a b : ℝ) (k : ℤ) : Prop :=
        a ∈ Ico (0 : ℝ) 1 ∧ a < b ∧ b - a < 1 ∧
        (Γ a).im = y₀ + (k : ℝ) ∧ (Γ b).im = y₀ + (k : ℝ) ∧
        ∀ t ∈ Ioo a b, y₀ + (k : ℝ) < (Γ t).im ∧ (Γ t).im < y₀ + (k : ℝ) + 1
      let P : Set (ℝ × ℝ) := {p | ∃ k : ℤ, isCap p.1 p.2 k}
      have hP_ne : P.Nonempty := by
        obtain ⟨a₁, b₁, k₁, h1, h2, h3, h4, h5, h6⟩ :=
          exists_upperCap_of_horiz_crossing hG y₀ hG_trans hk₀
        exact ⟨(a₁, b₁), k₁, h1, h2, h3, h4, h5, h6⟩
      have hS₂_fin : ({t ∈ Icc (0 : ℝ) 2 | ∃ k : ℤ, (Γ t).im = y₀ + (k : ℝ)}).Finite :=
        finite_crossings_Icc (Complex.continuous_im.comp hΓ_cont) y₀ 0 2
          (fun t _ k hk => hG_trans t k hk)
      have hP_fin : P.Finite := by
        refine (hS₂_fin.prod hS₂_fin).subset ?_
        rintro ⟨a, b⟩ ⟨k, ha_Ico, hab, hba, hfa, hfb, -⟩
        exact ⟨⟨⟨ha_Ico.1, by linarith [ha_Ico.2]⟩, k, hfa⟩,
          ⟨⟨by linarith [ha_Ico.1], by linarith [ha_Ico.2]⟩, k, hfb⟩⟩
      obtain ⟨⟨a, b⟩, hab_mem, hab_min⟩ :=
        Finset.exists_min_image hP_fin.toFinset (fun p : ℝ × ℝ => |(Γ p.2).re - (Γ p.1).re|)
          (by rwa [Set.Finite.toFinset_nonempty])
      have hab_P : (a, b) ∈ P := hP_fin.mem_toFinset.mp hab_mem
      obtain ⟨k, ha_Ico, hab, hba, hfa, hfb, harc_band⟩ := hab_P
      have hmin_cap : ∀ (a' b' : ℝ) (k' : ℤ), isCap a' b' k' →
          |(Γ b).re - (Γ a).re| ≤ |(Γ b').re - (Γ a').re| := fun a' b' k' hc =>
        hab_min (a', b') (hP_fin.mem_toFinset.mpr ⟨k', hc⟩)
      set B : Set ℂ := Γ '' Icc a b ∪ segment ℝ (Γ a) (Γ b)
      have hB : TauCeti.IsJordanCurve B :=
        isJordanCurve_upperBigon_of_gt hΓ_cont hΓ_inj hab hfa hfb
          (fun t ht => (harc_band t ht).1)
      have hB_ge : ∀ z ∈ B, y₀ + (k : ℝ) ≤ z.im := by
        rintro z (⟨t, ht, rfl⟩ | hseg)
        · by_cases h1 : t = a
          · rw [h1, hfa]
          · by_cases h2 : t = b
            · rw [h2, hfb]
            · exact (harc_band t ⟨lt_of_le_of_ne ht.1 (Ne.symm h1),
                lt_of_le_of_ne ht.2 h2⟩).1.le
        · rw [segment_eq_image] at hseg
          obtain ⟨u, -, rfl⟩ := hseg
          have him : ((1 - u) • Γ a + u • Γ b).im = y₀ + (k : ℝ) := by simp [hfa, hfb]; ring
          linarith
      have hB_lt : ∀ z ∈ B, z.im < y₀ + (k : ℝ) + 1 := by
        rintro z (⟨t, ht, rfl⟩ | hseg)
        · by_cases h1 : t = a
          · rw [h1, hfa]; linarith
          · by_cases h2 : t = b
            · rw [h2, hfb]; linarith
            · exact (harc_band t ⟨lt_of_le_of_ne ht.1 (Ne.symm h1),
                lt_of_le_of_ne ht.2 h2⟩).2
        · rw [segment_eq_image] at hseg
          obtain ⟨u, -, rfl⟩ := hseg
          have him : ((1 - u) • Γ a + u • Γ b).im = y₀ + (k : ℝ) := by simp [hfa, hfb]; ring
          linarith
      have hfh_ge : ∀ z ∈ TauCeti.filledHull B, y₀ + (k : ℝ) ≤ z.im :=
        filledHull_subset_ge_im hB_ge
      have hfh_lt : ∀ z ∈ TauCeti.filledHull B, z.im < y₀ + (k : ℝ) + 1 :=
        filledHull_subset_lt_im_of_isCompact hB.isCompact hB_lt
      have hin_gt : ∀ z ∈ TauCeti.jordanInside B, y₀ + (k : ℝ) < z.im :=
        jordanInside_subset_gt_im hB hB_ge
      have ha_left : ∃ δa > 0, ∀ t ∈ Ico (a - δa) a, (Γ t).im < y₀ + (k : ℝ) := by
        obtain ⟨-, δa, hδa, hcases⟩ := hG_trans a k hfa
        rcases hcases with ⟨hl, -⟩ | ⟨-, hr⟩
        · exact ⟨δa, hδa, hl⟩
        · exfalso
          let ε := min (δa / 2) ((b - a) / 2)
          have hε : 0 < ε := lt_min (half_pos hδa) (half_pos (by linarith))
          have h1 := hr (a + ε) ⟨by linarith, by linarith [min_le_left (δa / 2) ((b - a) / 2)]⟩
          have h2 := (harc_band (a + ε)
            ⟨by linarith, by linarith [min_le_right (δa / 2) ((b - a) / 2)]⟩).1
          linarith
      have hb_right : ∃ δb > 0, ∀ t ∈ Ioc b (b + δb), (Γ t).im < y₀ + (k : ℝ) := by
        obtain ⟨-, δb, hδb, hcases⟩ := hG_trans b k hfb
        rcases hcases with ⟨hl, -⟩ | ⟨-, hr⟩
        · exfalso
          let ε := min (δb / 2) ((b - a) / 2)
          have hε : 0 < ε := lt_min (half_pos hδb) (half_pos (by linarith))
          have h1 := hl (b - ε) ⟨by linarith [min_le_left (δb / 2) ((b - a) / 2)], by linarith⟩
          have h2 := (harc_band (b - ε)
            ⟨by linarith [min_le_right (δb / 2) ((b - a) / 2)], by linarith⟩).1
          linarith
        · exact ⟨δb, hδb, hr⟩
      obtain ⟨δa, hδa_pos, hδa_lt⟩ := ha_left
      obtain ⟨δb, hδb_pos, hδb_lt⟩ := hb_right
      have hB_disj : ∀ t : ℝ, t ∉ Icc a b → Γ t ∉ TauCeti.filledHull B := by
        intro t₀ ht₀_not hmem
        obtain ⟨sL₀, sR₀, hsL₀, hsR₀, houtL₀, houtR₀⟩ :=
          exists_out_left_right_of_horiz_curve hΓ_cont hΓ_per hB.isCompact_filledHull.isBounded
            (min t₀ (a - δa / 2)) (max t₀ (b + δb / 2))
        have hex_sub : ∃ s₁ s₂ : ℝ, s₁ < s₂ ∧ (Γ s₁).im = y₀ + (k : ℝ) ∧
            (Γ s₂).im = y₀ + (k : ℝ) ∧
            (∀ s ∈ Ioo s₁ s₂, Γ s ∈ TauCeti.jordanInside B) ∧
            |(Γ s₂).re - (Γ s₁).re| < |(Γ b).re - (Γ a).re| := by
          by_cases hlt_a : t₀ < a
          · have ht₀_lt : t₀ < a - δa / 2 := by
              by_contra hge; push Not at hge
              have h1 := hδa_lt t₀ ⟨by linarith, hlt_a⟩
              have h2 := hfh_ge (Γ t₀) hmem
              linarith
            have houtR : Γ (a - δa / 2) ∉ TauCeti.filledHull B := fun hm =>
              by linarith [hδa_lt (a - δa / 2) ⟨by linarith, by linarith⟩, hfh_ge _ hm]
            obtain ⟨s₁, s₂, -, hs12, -, h1, h2, h3, h4⟩ :=
              exists_subcap_of_mem_filledHull_upper hΓ_cont hΓ_inj hΓ_cont hab hfa hfb
                (fun t ht => (harc_band t ht).1)
                (lt_of_lt_of_le hsL₀ (min_le_left _ _)) ht₀_lt hmem
                (fun s hs ⟨t, ht, hteq⟩ => by
                  have := hΓ_inj hteq; linarith [hs.2, ht.1])
                houtL₀ houtR (fun s _ hys => hG_trans s k hys)
            exact ⟨s₁, s₂, hs12, h1, h2, h3, h4⟩
          · have hgt_b : b < t₀ := by
              by_contra hle; push Not at hle
              exact ht₀_not ⟨le_of_not_gt hlt_a, hle⟩
            have ht₀_gt : b + δb / 2 < t₀ := by
              by_contra hle; push Not at hle
              have h1 := hδb_lt t₀ ⟨hgt_b, by linarith⟩
              have h2 := hfh_ge (Γ t₀) hmem
              linarith
            have houtL : Γ (b + δb / 2) ∉ TauCeti.filledHull B := fun hm =>
              by linarith [hδb_lt (b + δb / 2) ⟨by linarith, by linarith⟩, hfh_ge _ hm]
            obtain ⟨s₁, s₂, -, hs12, -, h1, h2, h3, h4⟩ :=
              exists_subcap_of_mem_filledHull_upper hΓ_cont hΓ_inj hΓ_cont hab hfa hfb
                (fun t ht => (harc_band t ht).1)
                ht₀_gt (lt_of_le_of_lt (le_max_left _ _) hsR₀) hmem
                (fun s hs ⟨t, ht, hteq⟩ => by
                  have := hΓ_inj hteq; linarith [hs.1, ht.2])
                houtL houtR₀ (fun s _ hys => hG_trans s k hys)
            exact ⟨s₁, s₂, hs12, h1, h2, h3, h4⟩
        obtain ⟨s₁, s₂, hs12, hfs₁, hfs₂, hin_s, hwidth⟩ := hex_sub
        have hs_lt1 : s₂ - s₁ < 1 :=
          sub_lt_one_of_periodic_gt_Ioo him_per hfs₁ (fun s hs => hin_gt _ (hin_s s hs))
            (hG_trans s₁ k hfs₁)
        let ms : ℤ := ⌊s₁⌋
        have hcap' : isCap (s₁ - (ms : ℝ)) (s₂ - (ms : ℝ)) k := by
          refine ⟨⟨by linarith [Int.floor_le s₁], by linarith [Int.lt_floor_add_one s₁]⟩,
            by linarith, by linarith, ?_, ?_, ?_⟩
          · have h1 := him_per (s₁ - (ms : ℝ)) ms; simpa [sub_add_cancel, hfs₁] using h1.symm
          · have h1 := him_per (s₂ - (ms : ℝ)) ms; simpa [sub_add_cancel, hfs₂] using h1.symm
          · intro s hs
            have hs' : s + (ms : ℝ) ∈ Ioo s₁ s₂ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
            have h1 := him_per s ms
            rw [← h1]
            exact ⟨hin_gt _ (hin_s _ hs'),
              hfh_lt _ (TauCeti.jordanInside_subset_filledHull _ (hin_s _ hs'))⟩
        have hre_eq : (Γ (s₂ - (ms : ℝ))).re - (Γ (s₁ - (ms : ℝ))).re = (Γ s₂).re - (Γ s₁).re := by
          have h1 := hΓ_per (s₁ - (ms : ℝ)) ms
          have h2 := hΓ_per (s₂ - (ms : ℝ)) ms
          rw [sub_add_cancel] at h1 h2
          have hr1 : (Γ s₁).re = (Γ (s₁ - (ms : ℝ))).re + (ms : ℝ) := by
            rw [h1]; simp [latticeVec_apply]
          have hr2 : (Γ s₂).re = (Γ (s₂ - (ms : ℝ))).re + (ms : ℝ) := by
            rw [h2]; simp [latticeVec_apply]
          linarith
        have hle := hmin_cap (s₁ - (ms : ℝ)) (s₂ - (ms : ℝ)) k hcap'
        rw [hre_eq] at hle
        linarith
      have hwidth_lt1 : |(Γ b).re - (Γ a).re| < 1 := by
        by_contra hge; push Not at hge
        rcases lt_or_gt_of_ne (fun heq => by
          have : Γ a = Γ b := Complex.ext heq (by rw [hfa, hfb])
          exact hab.ne (hΓ_inj this)) with hlt | hgt
        · have hdiff : 1 ≤ (Γ b).re - (Γ a).re := by rwa [abs_of_pos (by linarith)] at hge
          have hseg : Γ (a + 1) ∈ segment ℝ (Γ a) (Γ b) := by
            rw [segment_eq_image]
            let u : ℝ := 1 / ((Γ b).re - (Γ a).re)
            refine ⟨u, ⟨by positivity, (div_le_one (by linarith)).mpr hdiff⟩, ?_⟩
            have h1 : Γ (a + 1) = Γ a + latticeVec 1 0 := by simpa using hΓ_per a 1
            rw [h1]
            apply Complex.ext
            · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero, latticeVec_apply, Int.cast_one,
                Int.cast_zero, Complex.one_re, add_zero]
              dsimp only [u]
              have hne : (Γ b).re - (Γ a).re ≠ 0 := by linarith
              field_simp [hne]; ring
            · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, add_zero, latticeVec_apply, Int.cast_one,
                Int.cast_zero, Complex.one_im, hfa, hfb]
              ring
          exact hB_disj (a + 1) (fun h => by linarith [h.2])
            (TauCeti.subset_filledHull (Or.inr hseg))
        · have hdiff : 1 ≤ (Γ a).re - (Γ b).re := by
            rw [abs_of_neg (by linarith)] at hge; linarith
          have hseg : Γ (b + 1) ∈ segment ℝ (Γ a) (Γ b) := by
            rw [segment_eq_image]
            let u : ℝ := 1 - 1 / ((Γ a).re - (Γ b).re)
            have hinv_le : 1 / ((Γ a).re - (Γ b).re) ≤ 1 := (div_le_one (by linarith)).mpr hdiff
            have hpos_inv : 0 ≤ 1 / ((Γ a).re - (Γ b).re) := by positivity
            refine ⟨u, ⟨by linarith, by linarith⟩, ?_⟩
            have h1 : Γ (b + 1) = Γ b + latticeVec 1 0 := by simpa using hΓ_per b 1
            rw [h1]
            apply Complex.ext
            · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero, latticeVec_apply, Int.cast_one,
                Int.cast_zero, Complex.one_re, add_zero]
              dsimp only [u]
              have hne : (Γ a).re - (Γ b).re ≠ 0 := by linarith
              field_simp [hne]; ring
            · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, add_zero, latticeVec_apply, Int.cast_one,
                Int.cast_zero, Complex.one_im, hfa, hfb]
              ring
          exact hB_disj (b + 1) (fun h => by linarith [h.2])
            (TauCeti.subset_filledHull (Or.inr hseg))
      let Sother : Set ℂ := G '' {w : ℂ | ∃ n : ℤ, n ≠ 0 ∧ w.im = (n : ℝ)}
      have hSother_cl : IsClosed Sother := by
        have hcl : IsClosed {w : ℂ | ∃ n : ℤ, n ≠ 0 ∧ w.im = (n : ℝ)} :=
          isClosed_int_ne_zero.preimage Complex.continuous_im
        exact G.isClosedMap _ hcl
      have hB_disj_other : Disjoint (TauCeti.filledHull B) Sother := by
        rw [disjoint_left]
        rintro z hz ⟨w, ⟨n, hn_ne, hw_im⟩, rfl⟩
        have hw_eq : G w = Γ w.re + latticeVec 0 n := by
          have hw' : w = (w.re : ℂ) + latticeVec 0 n := by
            apply Complex.ext <;> simp [latticeVec_apply, hw_im]
          conv_lhs => rw [hw']
          rw [hG 0 n (w.re : ℂ)]
        let η : ℝ → ℂ := fun s => Γ s + latticeVec 0 n
        have hη_cont : Continuous η := hΓ_cont.add continuous_const
        have hη_per : ∀ (t : ℝ) (m : ℤ), η (t + (m : ℝ)) = η t + latticeVec m 0 := fun t m => by
          dsimp only [η]; rw [hΓ_per t m]; ring
        obtain ⟨sL, sR, hsL, hsR, houtL, houtR⟩ :=
          exists_out_left_right_of_horiz_curve hη_cont hη_per hB.isCompact_filledHull.isBounded
            w.re w.re
        have hη_disj : ∀ s ∈ Icc sL sR, η s ∉ Γ '' Icc a b := by
          rintro s - ⟨t, -, hteq⟩
          have h1 : G ((s : ℂ) + latticeVec 0 n) = G (t : ℂ) := by
            rw [hG 0 n (s : ℂ)]; exact hteq.symm
          have h2 := congrArg Complex.im (G.injective h1)
          simp only [Complex.add_im, Complex.ofReal_im, latticeVec_apply, Int.cast_zero,
            Complex.mul_im, Complex.intCast_re, Complex.I_im, mul_one, Complex.I_re, mul_zero,
            add_zero, zero_add] at h2
          exact hn_ne (by exact_mod_cast h2)
        have hη_cross : ∀ s ∈ Ioo sL sR, (η s).im = y₀ + (k : ℝ) →
            HasLocalStrictCrossing (fun t => (η t).im) s (y₀ + (k : ℝ)) := by
          intro s _ hys
          have hys' : (Γ s).im = y₀ + ((k - n : ℤ) : ℝ) := by
            dsimp only [η] at hys
            simp only [Complex.add_im, latticeVec_apply, Int.cast_zero, Complex.intCast_im,
              Complex.mul_im, Complex.intCast_re, Complex.I_im, mul_one, Complex.I_re, mul_zero,
              add_zero, zero_add] at hys
            push_cast; linarith
          have hc := hasLocalStrictCrossing_add_const (d := (n : ℝ)) (hG_trans s (k - n) hys')
          have hfn : (fun t => (Γ t).im + (n : ℝ)) = (fun t => (η t).im) := by
            ext t; dsimp only [η]; simp [latticeVec_apply]
          have hval : y₀ + ((k - n : ℤ) : ℝ) + (n : ℝ) = y₀ + (k : ℝ) := by push_cast; ring
          rwa [hfn, hval] at hc
        have hη_w_mem : η w.re ∈ TauCeti.filledHull (Γ '' Icc a b ∪ segment ℝ (Γ a) (Γ b)) := by
          change Γ w.re + latticeVec 0 n ∈ TauCeti.filledHull B
          rw [← hw_eq]; exact hz
        obtain ⟨s₁, s₂, -, hs12, -, hη1, hη2, hin_s, hwidth⟩ :=
          exists_subcap_of_mem_filledHull_upper hΓ_cont hΓ_inj hη_cont hab hfa hfb
            (fun t ht => (harc_band t ht).1) hsL hsR hη_w_mem hη_disj houtL houtR hη_cross
        have hfs₁ : (Γ s₁).im = y₀ + ((k - n : ℤ) : ℝ) := by
          dsimp only [η] at hη1; simp [latticeVec_apply] at hη1; push_cast; linarith
        have hfs₂ : (Γ s₂).im = y₀ + ((k - n : ℤ) : ℝ) := by
          dsimp only [η] at hη2; simp [latticeVec_apply] at hη2; push_cast; linarith
        have hgt_s : ∀ s ∈ Ioo s₁ s₂, y₀ + ((k - n : ℤ) : ℝ) < (Γ s).im ∧
            (Γ s).im < y₀ + ((k - n : ℤ) : ℝ) + 1 := fun s hs => by
          have h1 := hin_gt _ (hin_s s hs)
          have h2 := hfh_lt _ (TauCeti.jordanInside_subset_filledHull _ (hin_s s hs))
          dsimp only [η] at h1 h2; simp [latticeVec_apply] at h1 h2
          push_cast; exact ⟨by linarith, by linarith⟩
        have hs_lt1 : s₂ - s₁ < 1 :=
          sub_lt_one_of_periodic_gt_Ioo him_per hfs₁ (fun s hs => (hgt_s s hs).1)
            (hG_trans s₁ (k - n) hfs₁)
        let ms : ℤ := ⌊s₁⌋
        have hcap' : isCap (s₁ - (ms : ℝ)) (s₂ - (ms : ℝ)) (k - n) := by
          refine ⟨⟨by linarith [Int.floor_le s₁], by linarith [Int.lt_floor_add_one s₁]⟩,
            by linarith, by linarith, ?_, ?_, ?_⟩
          · have h1 := him_per (s₁ - (ms : ℝ)) ms; simpa [sub_add_cancel, hfs₁] using h1.symm
          · have h1 := him_per (s₂ - (ms : ℝ)) ms; simpa [sub_add_cancel, hfs₂] using h1.symm
          · intro s hs
            have hs' : s + (ms : ℝ) ∈ Ioo s₁ s₂ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
            have h1 := him_per s ms
            rw [← h1]; exact hgt_s _ hs'
        have hre_eq : (Γ (s₂ - (ms : ℝ))).re - (Γ (s₁ - (ms : ℝ))).re =
            (η s₂).re - (η s₁).re := by
          have h1 := hΓ_per (s₁ - (ms : ℝ)) ms
          have h2 := hΓ_per (s₂ - (ms : ℝ)) ms
          rw [sub_add_cancel] at h1 h2
          have hr1 : (Γ s₁).re = (Γ (s₁ - (ms : ℝ))).re + (ms : ℝ) := by
            rw [h1]; simp [latticeVec_apply]
          have hr2 : (Γ s₂).re = (Γ (s₂ - (ms : ℝ))).re + (ms : ℝ) := by
            rw [h2]; simp [latticeVec_apply]
          have hηr1 : (η s₁).re = (Γ s₁).re := by dsimp only [η]; simp [latticeVec_apply]
          have hηr2 : (η s₂).re = (Γ s₂).re := by dsimp only [η]; simp [latticeVec_apply]
          linarith
        have hle := hmin_cap (s₁ - (ms : ℝ)) (s₂ - (ms : ℝ)) (k - n) hcap'
        rw [hre_eq] at hle
        linarith
      have hfh_disj_trans : ∀ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) →
          Disjoint (TauCeti.filledHull B)
            ((fun z : ℂ => z + latticeVec m n) '' TauCeti.filledHull B) := by
        intro m n hmn
        by_cases hn : n ≠ 0
        · rw [disjoint_left]
          rintro z hz ⟨w, hw, hzw⟩
          have hz_ge := hfh_ge z hz
          have hz_lt := hfh_lt z hz
          have hw_ge := hfh_ge w hw
          have hw_lt := hfh_lt w hw
          have him : z.im = w.im + (n : ℝ) := by
            rw [← hzw]; simp [latticeVec_apply]
          rcases lt_or_gt_of_ne hn with hn_neg | hn_pos
          · have hnr : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
            linarith
          · have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
            linarith
        · push Not at hn; subst hn
          have hm : m ≠ 0 := hmn.resolve_right (not_not.mpr rfl)
          refine disjoint_filledHull_translate_of_disjoint hB hmn ?_
          rw [disjoint_left]
          rintro z hzB ⟨w, hwB, hzw⟩
          rcases hwB with ⟨t, ht, rfl⟩ | hw_seg
          · have htm : t + (m : ℝ) ∉ Icc a b := fun h => by
              have hm_abs : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
              rcases abs_cases (m : ℝ) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [ht.1, ht.2, h.1, h.2]
            have hz_eq : z = Γ (t + (m : ℝ)) := by rw [← hzw, hΓ_per t m]
            exact hB_disj (t + (m : ℝ)) htm (hz_eq ▸ TauCeti.subset_filledHull hzB)
          · rcases hzB with ⟨t, ht, rfl⟩ | hz_seg
            · have htm : t + ((-m : ℤ) : ℝ) ∉ Icc a b := fun h => by
                have hm_abs : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
                push_cast at h
                rcases abs_cases (m : ℝ) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [ht.1, ht.2, h.1, h.2]
              have hw_eq : w = Γ (t + ((-m : ℤ) : ℝ)) := by
                rw [hΓ_per t (-m)]
                have : Γ t = w + latticeVec m 0 := hzw.symm
                rw [this]; simp [latticeVec_apply]
              exact hB_disj (t + ((-m : ℤ) : ℝ)) htm
                (hw_eq ▸ TauCeti.subset_filledHull (Or.inr hw_seg))
            · rw [segment_eq_image] at hz_seg hw_seg
              obtain ⟨u₁, hu₁, hu₁_eq⟩ := hz_seg
              obtain ⟨u₂, hu₂, hu₂_eq⟩ := hw_seg
              have hre_diff : z.re - w.re = (u₁ - u₂) * ((Γ b).re - (Γ a).re) := by
                rw [← hu₁_eq, ← hu₂_eq]; simp; ring
              have hre_m : z.re - w.re = (m : ℝ) := by
                rw [← hzw]; simp [latticeVec_apply]
              have hm_abs : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
              have hu_le : |u₁ - u₂| ≤ 1 :=
                abs_le.mpr ⟨by linarith [hu₁.1, hu₂.2], by linarith [hu₁.2, hu₂.1]⟩
              have hprod : |(m : ℝ)| ≤ 1 * |(Γ b).re - (Γ a).re| := by
                rw [← hre_m, hre_diff, abs_mul]
                exact mul_le_mul_of_nonneg_right hu_le (abs_nonneg _)
              linarith
      obtain ⟨R₀, hR₀⟩ := hB.isCompact_filledHull.isBounded.subset_ball 0
      let W : Set ℂ :=
        {z : ℂ | y₀ + (k : ℝ) - 1 < z.im ∧ z.im < y₀ + (k : ℝ) + 1} ∩ Sotherᶜ ∩ ball 0 (R₀ + 1)
      have hW_open : IsOpen W :=
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)).inter
          hSother_cl.isOpen_compl |>.inter isOpen_ball
      have hB_W : TauCeti.filledHull B ⊆ W := fun z hz =>
        ⟨⟨⟨by linarith [hfh_ge z hz], hfh_lt z hz⟩,
          fun hS => disjoint_left.mp hB_disj_other hz hS⟩,
          ball_subset_ball (by linarith) (hR₀ hz)⟩
      obtain ⟨U, hU_open, hB_U, hU_W, hU_disj⟩ :=
        exists_open_disjoint_translates hB.isCompact_filledHull hW_open hB_W hfh_disj_trans
      have hU_bdd : Bornology.IsBounded U := isBounded_ball.subset (fun z hz => (hU_W hz).2)
      obtain ⟨da, hda_pos, hda_gt⟩ := Metric.continuousAt_iff.mp
        ((Complex.continuous_im.comp hΓ_cont).continuousAt (x := a)) (1 / 2) (by norm_num)
      obtain ⟨db, hdb_pos, hdb_gt⟩ := Metric.continuousAt_iff.mp
        ((Complex.continuous_im.comp hΓ_cont).continuousAt (x := b)) (1 / 2) (by norm_num)
      let δ : ℝ := min (min δa δb) (min ((1 - (b - a)) / 4) (min (da / 2) (db / 2)))
      have hδ_pos : 0 < δ :=
        lt_min (lt_min hδa_pos hδb_pos)
          (lt_min (by linarith) (lt_min (half_pos hda_pos) (half_pos hdb_pos)))
      have hδ_a : δ ≤ δa := le_trans (min_le_left _ _) (min_le_left _ _)
      have hδ_b : δ ≤ δb := le_trans (min_le_left _ _) (min_le_right _ _)
      have hδ_len : δ ≤ (1 - (b - a)) / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hδ_da : δ ≤ da / 2 :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      have hδ_db : δ ≤ db / 2 :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
      have htail_a_gt : ∀ t ∈ Icc (a - δ) a, y₀ + (k : ℝ) - 1 < (Γ t).im := fun t ht => by
        have hd : dist t a < da := by
          rw [Real.dist_eq, abs_of_nonpos (by linarith [ht.2])]; linarith [ht.1]
        have h1 := hda_gt hd
        rw [Real.dist_eq] at h1
        change |(Γ t).im - (Γ a).im| < 1 / 2 at h1
        rw [hfa] at h1; linarith [(abs_lt.mp h1).1]
      have htail_b_gt : ∀ t ∈ Icc b (b + δ), y₀ + (k : ℝ) - 1 < (Γ t).im := fun t ht => by
        have hd : dist t b < db := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
        have h1 := hdb_gt hd
        rw [Real.dist_eq] at h1
        change |(Γ t).im - (Γ b).im| < 1 / 2 at h1
        rw [hfb] at h1; linarith [(abs_lt.mp h1).1]
      obtain ⟨Φ₀, hΦ₀_supp, hΦ₀_fix, hΦ₀_lt⟩ := exists_ambientIsotopy_eliminate_upper_bigon
        hΓ_emb hU_open hab hδ_pos hfa hfb (fun t ht => (harc_band t ht).1)
        (fun t ht => hδa_lt t ⟨by linarith [ht.1], ht.2⟩)
        (fun t ht => hδb_lt t ⟨ht.1, by linarith [ht.2]⟩)
        hB_U hB_disj
      obtain ⟨Ψ, hΨ_eq, hΨ_U, hΨ_out⟩ :=
        exists_z2Equiv_ambientIsotopy_of_disjoint_translates hU_bdd
          (fun m n hne => hU_disj m n (by
            by_contra h0; push Not at h0; exact hne (Prod.ext h0.1 h0.2)))
          Φ₀ hΦ₀_supp
      have hΦ₀_maps_U : ∀ z ∈ U, Φ₀.final z ∈ U := by
        intro z hz
        by_contra hnot
        have h1 : Φ₀.finalHomeomorph (Φ₀.finalHomeomorph z) = Φ₀.finalHomeomorph z := by
          rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply,
            TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
          exact hΦ₀_supp 1 _ hnot
        have h2 := Φ₀.finalHomeomorph.injective h1
        rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply] at h2
        exact hnot (h2.symm ▸ hz)
      have hno_vert_shift : ∀ (t : ℝ) (m n : ℤ), Γ t - latticeVec m n ∈ U → n = 0 := by
        intro t m n hmem
        by_contra hn
        have hS : Γ t - latticeVec m n ∈ Sother := by
          refine ⟨((t - (m : ℝ) : ℝ) : ℂ) + (((-n : ℤ) : ℝ) : ℂ) * Complex.I,
            ⟨-n, neg_ne_zero.mpr hn, by simp⟩, ?_⟩
          have hw : ((t - (m : ℝ) : ℝ) : ℂ) + (((-n : ℤ) : ℝ) : ℂ) * Complex.I =
              (t : ℂ) + latticeVec (-m) (-n) := by
            simp [latticeVec_apply]; ring
          rw [hw, hG (-m) (-n) (t : ℂ)]
          simp [Γ, latticeVec_apply]; ring
        exact (hU_W hmem).1.2 hS
      have hΨ_shift_Γ : ∀ (t : ℝ) (m : ℤ), Γ t - latticeVec m 0 ∈ U →
          Ψ.final (Γ t) = Φ₀.final (Γ (t - (m : ℝ))) + latticeVec m 0 := by
        intro t m hmem
        have hsub : Γ t - latticeVec m 0 = Γ (t - (m : ℝ)) := by
          have h1 := hΓ_per (t - (m : ℝ)) m
          rw [sub_add_cancel] at h1; rw [h1]; ring
        have hmem' : Γ (t - (m : ℝ)) ∈ U := hsub ▸ hmem
        have h2 : Γ t = Γ (t - (m : ℝ)) + latticeVec m 0 := by rw [← hsub]; ring
        rw [h2, TauCeti.AmbientIsotopy.final_apply, hΨ_eq 1 m 0 (Γ (t - (m : ℝ))),
          hΨ_U 1 (Γ (t - (m : ℝ))) hmem', ← TauCeti.AmbientIsotopy.final_apply]
      have hΨ_on_oo : ∀ (t : ℝ) (m : ℤ), t - (m : ℝ) ∈ Ioo (a - δ) (b + δ) →
          y₀ + (k : ℝ) - 1 < (Ψ.final (Γ t)).im ∧ (Ψ.final (Γ t)).im < y₀ + (k : ℝ) := by
        intro t m htm
        have h2 : Γ t = Γ (t - (m : ℝ)) + latticeVec m 0 := by
          have h1 := hΓ_per (t - (m : ℝ)) m; rw [sub_add_cancel] at h1; exact h1
        have him_eq : (Ψ.final (Γ t)).im = (Ψ.final (Γ (t - (m : ℝ)))).im := by
          rw [h2, TauCeti.AmbientIsotopy.final_apply, hΨ_eq 1 m 0,
            ← TauCeti.AmbientIsotopy.final_apply]
          simp [latticeVec_apply]
        rw [him_eq]
        have hval : Ψ.final (Γ (t - (m : ℝ))) = Φ₀.final (Γ (t - (m : ℝ))) := by
          by_cases hU' : Γ (t - (m : ℝ)) ∈ U
          · rw [TauCeti.AmbientIsotopy.final_apply, hΨ_U 1 _ hU',
              ← TauCeti.AmbientIsotopy.final_apply]
          · by_cases hex : ∃ p : ℤ × ℤ, Γ (t - (m : ℝ)) - latticeVec p.1 p.2 ∈ U
            · rcases hex with ⟨⟨m', n'⟩, hmem'⟩
              have hn' : n' = 0 := hno_vert_shift (t - (m : ℝ)) m' n' hmem'
              subst hn'
              have hm'_ne : m' ≠ 0 := fun h0 => by
                subst h0
                simp only [latticeVec_apply, Int.cast_zero, zero_mul, add_zero, sub_zero] at hmem'
                exact hU' hmem'
              have hout : t - (m : ℝ) - (m' : ℝ) ∉ Ioo (a - δ) (b + δ) := fun h => by
                have hm_abs : (1 : ℝ) ≤ |(m' : ℝ)| := by exact_mod_cast Int.one_le_abs hm'_ne
                rcases abs_cases (m' : ℝ) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
                  linarith [htm.1, htm.2, h.1, h.2]
              rw [hΨ_shift_Γ (t - (m : ℝ)) m' hmem', hΦ₀_fix _ hout]
              have hper' := hΓ_per (t - (m : ℝ) - (m' : ℝ)) m'
              rw [sub_add_cancel] at hper'
              rw [← hper', TauCeti.AmbientIsotopy.final_apply, hΦ₀_supp 1 _ hU']
            · rw [TauCeti.AmbientIsotopy.final_apply,
                hΨ_out 1 _ (fun m' n' h => hex ⟨(m', n'), h⟩),
                TauCeti.AmbientIsotopy.final_apply, hΦ₀_supp 1 _ hU']
        rw [hval]
        refine ⟨?_, hΦ₀_lt _ htm⟩
        by_cases hU' : Γ (t - (m : ℝ)) ∈ U
        · exact (hU_W (hΦ₀_maps_U _ hU')).1.1.1
        · rw [TauCeti.AmbientIsotopy.final_apply, hΦ₀_supp 1 _ hU']
          have hnot_ab : t - (m : ℝ) ∉ Icc a b := fun h =>
            hU' (hB_U (TauCeti.subset_filledHull (Or.inl ⟨_, h, rfl⟩)))
          by_cases hlt : t - (m : ℝ) < a
          · exact htail_a_gt _ ⟨htm.1.le, hlt.le⟩
          · exact htail_b_gt _ ⟨by by_contra h; exact hnot_ab ⟨le_of_not_gt hlt, le_of_not_ge h⟩,
              htm.2.le⟩
      have hΨ_off_oo : ∀ t : ℝ, (∀ m : ℤ, t - (m : ℝ) ∉ Ioo (a - δ) (b + δ)) →
          Ψ.final (Γ t) = Γ t := by
        intro t havoid
        by_cases hex : ∃ p : ℤ × ℤ, Γ t - latticeVec p.1 p.2 ∈ U
        · rcases hex with ⟨⟨m', n'⟩, hmem'⟩
          have hn' : n' = 0 := hno_vert_shift t m' n' hmem'
          subst hn'
          rw [hΨ_shift_Γ t m' hmem', hΦ₀_fix _ (havoid m')]
          have h1 := hΓ_per (t - (m' : ℝ)) m'
          rw [sub_add_cancel] at h1; exact h1.symm
        · rw [TauCeti.AmbientIsotopy.final_apply]
          exact hΨ_out 1 (Γ t) (fun m' n' h => hex ⟨(m', n'), h⟩)
      let G' : ℂ ≃ₜ ℂ := G.trans Ψ.finalHomeomorph
      have hG'_apply : ∀ z : ℂ, G' z = Ψ.final (G z) := fun z => by
        rw [Homeomorph.trans_apply, TauCeti.AmbientIsotopy.finalHomeomorph_apply]
      have hG'_eq : IsZ2Equiv G' := fun m n z => by
        rw [hG'_apply, hG'_apply, hG m n z, TauCeti.AmbientIsotopy.final_apply,
          TauCeti.AmbientIsotopy.final_apply, hΨ_eq 1 m n (G z)]
      have hG'_cross_avoid : ∀ (t : ℝ) (j : ℤ), (G' (t : ℂ)).im = y₀ + (j : ℝ) →
          ∀ m : ℤ, t - (m : ℝ) ∉ Icc (a - δ) (b + δ) := by
        intro t j hj m hmem
        by_cases hoo : t - (m : ℝ) ∈ Ioo (a - δ) (b + δ)
        · have ⟨h1, h2⟩ := hΨ_on_oo t m hoo
          rw [hG'_apply] at hj
          have hk1 : k - 1 < j := Int.cast_lt (R := ℝ).mp (by push_cast; linarith)
          have hk2 : j < k := Int.cast_lt (R := ℝ).mp (by linarith)
          omega
        · have hend : t - (m : ℝ) = a - δ ∨ t - (m : ℝ) = b + δ := by
            rcases eq_or_lt_of_le hmem.1 with h1 | h1
            · exact Or.inl h1.symm
            · rcases eq_or_lt_of_le hmem.2 with h2 | h2
              · exact Or.inr h2
              · exact False.elim (hoo ⟨h1, h2⟩)
          have havoid : ∀ m' : ℤ, t - (m' : ℝ) ∉ Ioo (a - δ) (b + δ) := fun m' hm' => by
            by_cases heq : m' = m
            · exact hoo (heq ▸ hm')
            · have hm_abs : (1 : ℝ) ≤ |((m' - m : ℤ) : ℝ)| := by
                exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr heq)
              push_cast at hm_abs
              rcases abs_cases ((m' : ℝ) - (m : ℝ)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
                linarith [hmem.1, hmem.2, hm'.1, hm'.2]
          have heq_t : G' (t : ℂ) = Γ t := by rw [hG'_apply]; exact hΨ_off_oo t havoid
          rw [heq_t] at hj
          have him_m : (Γ (t - (m : ℝ))).im = y₀ + (j : ℝ) := by
            have h1 := him_per (t - (m : ℝ)) m; rw [sub_add_cancel] at h1; linarith
          have hband : y₀ + (k : ℝ) - 1 < (Γ (t - (m : ℝ))).im ∧
              (Γ (t - (m : ℝ))).im < y₀ + (k : ℝ) := by
            rcases hend with h1 | h1
            · rw [h1]
              exact ⟨htail_a_gt (a - δ) ⟨le_rfl, by linarith⟩,
                hδa_lt (a - δ) ⟨by linarith, by linarith⟩⟩
            · rw [h1]
              exact ⟨htail_b_gt (b + δ) ⟨by linarith, le_rfl⟩,
                hδb_lt (b + δ) ⟨by linarith, by linarith⟩⟩
          have hk1 : k - 1 < j := Int.cast_lt (R := ℝ).mp (by push_cast; linarith [hband.1, him_m])
          have hk2 : j < k := Int.cast_lt (R := ℝ).mp (by linarith [hband.2, him_m])
          omega
      have hG'_trans : ∀ (t : ℝ) (j : ℤ), (G' (t : ℂ)).im = y₀ + (j : ℝ) →
          HasLocalStrictCrossing (fun s : ℝ => (G' (s : ℂ)).im) t (y₀ + (j : ℝ)) := by
        intro t j hj
        have havoid := hG'_cross_avoid t j hj
        obtain ⟨r, hr, hnhd⟩ := exists_nhd_avoid_periodic_Icc havoid
        have hΓ_eq_t : (Γ t).im = y₀ + (j : ℝ) := by
          have h1 := hΨ_off_oo t (fun m hm => havoid m ⟨hm.1.le, hm.2.le⟩)
          rw [hG'_apply] at hj; rw [h1] at hj; exact hj
        exact hasLocalStrictCrossing_of_eqOn hr
          (fun s hs => by rw [hG'_apply]; exact congrArg Complex.im (hΨ_off_oo s (hnhd s hs)))
          (hG_trans t j hΓ_eq_t)
      have hX'_ssub : X G' ⊂ X G := by
        refine ssubset_iff_subset_ne.mpr ⟨fun t ht => ?_, fun heq => ?_⟩
        · obtain ⟨ht_Ico, j, hj⟩ := ht
          have havoid := hG'_cross_avoid t j hj
          have h1 := hΨ_off_oo t (fun m hm => havoid m ⟨hm.1.le, hm.2.le⟩)
          rw [hG'_apply] at hj; rw [h1] at hj
          exact ⟨ht_Ico, j, hj⟩
        · have ha_in : a ∈ X G := ⟨ha_Ico, k, hfa⟩
          rw [← heq] at ha_in
          obtain ⟨-, j, hj⟩ := ha_in
          exact hG'_cross_avoid a j hj 0 ⟨by simp; linarith, by simp; linarith⟩
      have hcard_lt : (X G').ncard < N := hcard ▸ Set.ncard_lt_ncard hX'_ssub hX_fin
      obtain ⟨Φ_rest, hΦ_rest_eq, hΦ_rest_disj⟩ :=
        ih (X G').ncard hcard_lt G' hG'_eq hG'_trans rfl
      refine ⟨Ψ.trans Φ_rest, isZ2EquivIsotopy_trans hΨ_eq hΦ_rest_eq, fun t j => ?_⟩
      simpa [TauCeti.AmbientIsotopy.final_apply, TauCeti.AmbientIsotopy.trans_apply,
        hG'_apply] using hΦ_rest_disj t j


end LowComplexityTorus

end
