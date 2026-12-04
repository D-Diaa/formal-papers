module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.LowComplexity.BigonTopology
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.LowComplexity.TorusCover
public import TauCeti.Topology.Homotopy.Isotopy.Basic

import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.LowComplexity.BigonReduction
import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.LowComplexity.BigonShear
import Mathlib.Data.Set.Card

/-!
# Strip Vertical Bigon Reduction on the Universal Cover of the Torus

This module implements Stage A2 (`exists_z2Equiv_single_vert_in_strip_of_transverse`) of the
bigon-reduction pipeline for a `ℤ²`-equivariant self-homeomorphism `H : ℂ ≃ₜ ℂ`, together with
directional vertical bigon helpers shared with `VerticalReduction`:

- **Stage A2 (`exists_z2Equiv_single_vert_in_strip_of_transverse`)**: given
  `H(ℝ) ⊆ ℝ × (-1/2, 1/2)`
  crossing `(x₀ + ℤ) × ℝ` transversely, eliminates excess vertical crossings until `H(ℝ)` meets
  `(x₀ + ℤ) × ℝ` exactly once per period while staying inside `ℝ × (-1/2, 1/2)`.

## Main declarations

- `LowComplexityTorus.exists_z2Equiv_single_vert_in_strip_of_transverse`
-/

public section

noncomputable section

open Set Metric Topology Filter Function Complex
open scoped unitInterval

namespace LowComplexityTorus

open PaperLib.LowComplexityTorus

/-! ### 3. Vertical Bigon Helpers and Stage A2 (Periodic Vertical Reduction in Strip) -/

/-- Every point in the Jordan inside of a curve in `{re ≥ x}` satisfies `x < z.re`. -/
theorem jordanInside_subset_gt_re {B : Set ℂ} (hB : TauCeti.IsJordanCurve B) {x : ℝ}
    (hge : ∀ z ∈ B, x ≤ z.re) :
    ∀ z ∈ TauCeti.jordanInside B, x < z.re := by
  intro z hz
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hB.isOpen_jordanInside z hz
  have hw : z - ((r / 2 : ℝ) : ℂ) ∈ ball z r := by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    linarith
  have hle := filledHull_subset_ge_re hge _ (TauCeti.jordanInside_subset_filledHull B (hball hw))
  simp only [Complex.sub_re, Complex.ofReal_re] at hle
  linarith

/-- Every point in the Jordan inside of a curve in `{re ≤ x}` satisfies `z.re < x`. -/
theorem jordanInside_subset_lt_re {B : Set ℂ} (hB : TauCeti.IsJordanCurve B) {x : ℝ}
    (hleB : ∀ z ∈ B, z.re ≤ x) :
    ∀ z ∈ TauCeti.jordanInside B, z.re < x := by
  intro z hz
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hB.isOpen_jordanInside z hz
  have hw : z + ((r / 2 : ℝ) : ℂ) ∈ ball z r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    linarith
  have hle := filledHull_subset_le_re hleB _ (TauCeti.jordanInside_subset_filledHull B (hball hw))
  simp only [Complex.add_re, Complex.ofReal_re] at hle
  linarith

/-- Directional vertical sub-cap extraction combining right (`true`) and left (`false`) bigons. -/
theorem exists_subcap_vert_dir (dir : Bool)
    {γ η : ℝ → ℂ} (hγ_cont : Continuous γ) (hγ_inj : Injective γ) (hη_cont : Continuous η)
    {a b x : ℝ} (hab : a < b) (hxa : (γ a).re = x) (hxb : (γ b).re = x)
    (harc : if dir then ∀ t ∈ Ioo a b, x < (γ t).re else ∀ t ∈ Ioo a b, (γ t).re < x)
    {sL s₀ sR : ℝ} (hsL : sL < s₀) (hsR : s₀ < sR)
    (hη_mem : η s₀ ∈ TauCeti.filledHull (γ '' Icc a b ∪ segment ℝ (γ a) (γ b)))
    (hη_disj : ∀ s ∈ Icc sL sR, η s ∉ γ '' Icc a b)
    (hη_outL : η sL ∉ TauCeti.filledHull (γ '' Icc a b ∪ segment ℝ (γ a) (γ b)))
    (hη_outR : η sR ∉ TauCeti.filledHull (γ '' Icc a b ∪ segment ℝ (γ a) (γ b)))
    (hη_cross : ∀ s ∈ Ioo sL sR, (η s).re = x →
      HasLocalStrictCrossing (fun t => (η t).re) s x) :
    ∃ s₁ s₂ : ℝ, sL < s₁ ∧ s₁ < s₂ ∧ s₂ < sR ∧
      (η s₁).re = x ∧ (η s₂).re = x ∧
      (∀ s ∈ Ioo s₁ s₂,
        η s ∈ TauCeti.jordanInside (γ '' Icc a b ∪ segment ℝ (γ a) (γ b))) ∧
      |(η s₂).im - (η s₁).im| < |(γ b).im - (γ a).im| := by
  cases dir
  · exact exists_subcap_of_mem_filledHull_left hγ_cont hγ_inj hη_cont hab hxa hxb harc
      hsL hsR hη_mem hη_disj hη_outL hη_outR hη_cross
  · exact exists_subcap_of_mem_filledHull_right hγ_cont hγ_inj hη_cont hab hxa hxb harc
      hsL hsR hη_mem hη_disj hη_outL hη_outR hη_cross

/-- Directional vertical bigon elimination combining right (`true`) and left (`false`) bigons. -/
theorem exists_eliminate_vert_dir (dir : Bool)
    {γ : ℝ → ℂ} (hγ : IsClosedEmbedding γ) {U : Set ℂ} (hU : IsOpen U)
    {t₁ t₂ x₀ δ : ℝ} (ht : t₁ < t₂) (hδ : 0 < δ)
    (hx₁ : (γ t₁).re = x₀) (hx₂ : (γ t₂).re = x₀)
    (harc : if dir then ∀ t ∈ Ioo t₁ t₂, x₀ < (γ t).re else ∀ t ∈ Ioo t₁ t₂, (γ t).re < x₀)
    (hleft : if dir then ∀ t ∈ Ico (t₁ - δ) t₁, (γ t).re < x₀
      else ∀ t ∈ Ico (t₁ - δ) t₁, x₀ < (γ t).re)
    (hright : if dir then ∀ t ∈ Ioc t₂ (t₂ + δ), (γ t).re < x₀
      else ∀ t ∈ Ioc t₂ (t₂ + δ), x₀ < (γ t).re)
    (hB_U : TauCeti.filledHull (γ '' Icc t₁ t₂ ∪ segment ℝ (γ t₁) (γ t₂)) ⊆ U)
    (hB_disj : ∀ t : ℝ, t ∉ Icc t₁ t₂ →
      γ t ∉ TauCeti.filledHull (γ '' Icc t₁ t₂ ∪ segment ℝ (γ t₁) (γ t₂))) :
    ∃ Φ : TauCeti.AmbientIsotopy ℂ,
      (∀ (s : I) (z : ℂ), z ∉ U → Φ.toContinuousMap (s, z) = z) ∧
      (∀ t : ℝ, t ∉ Ioo (t₁ - δ) (t₂ + δ) → Φ.final (γ t) = γ t) ∧
      (if dir then ∀ t ∈ Ioo (t₁ - δ) (t₂ + δ), (Φ.final (γ t)).re < x₀
        else ∀ t ∈ Ioo (t₁ - δ) (t₂ + δ), x₀ < (Φ.final (γ t)).re) := by
  cases dir
  · exact exists_ambientIsotopy_eliminate_left_bigon hγ hU ht hδ hx₁ hx₂ harc hleft hright
      hB_U hB_disj
  · exact exists_ambientIsotopy_eliminate_right_bigon hγ hU ht hδ hx₁ hx₂ harc hleft hright
      hB_U hB_disj

private lemma exists_vertCap_of_two_crossings {H : ℂ ≃ₜ ℂ} (hH : IsZ2Equiv H) (x₀ : ℝ)
    (htrans : ∀ (t : ℝ) (k : ℤ), (H (t : ℂ)).re = x₀ + (k : ℝ) →
      HasLocalStrictCrossing (fun s : ℝ => (H (s : ℂ)).re) t (x₀ + (k : ℝ)))
    {t₀ t' : ℝ} {k₀ k' : ℤ}
    (ht₀_Ico : t₀ ∈ Ico (0 : ℝ) 1) (ht'_Ico : t' ∈ Ico (0 : ℝ) 1) (hne : t' ≠ t₀)
    (ht₀ : (H (t₀ : ℂ)).re = x₀ + (k₀ : ℝ)) (ht' : (H (t' : ℂ)).re = x₀ + (k' : ℝ)) :
    ∃ (a b : ℝ) (k : ℤ) (dir : Bool), a ∈ Ico (0 : ℝ) 1 ∧ a < b ∧ b - a < 1 ∧
      (H (a : ℂ)).re = x₀ + (k : ℝ) ∧ (H (b : ℂ)).re = x₀ + (k : ℝ) ∧
      if dir then ∀ t ∈ Ioo a b, x₀ + (k : ℝ) < (H (t : ℂ)).re ∧ (H (t : ℂ)).re < x₀ + (k : ℝ) + 1
      else ∀ t ∈ Ioo a b, x₀ + (k : ℝ) - 1 < (H (t : ℂ)).re ∧ (H (t : ℂ)).re < x₀ + (k : ℝ) := by
  let g : ℝ → ℝ := fun t => (H (t : ℂ)).re
  have hg_cont : Continuous g :=
    Complex.continuous_re.comp (H.continuous.comp Complex.continuous_ofReal)
  have hg_per : ∀ (t : ℝ) (m : ℤ), g (t + (m : ℝ)) = g t + (m : ℝ) := fun t m => by
    dsimp only [g]; rw [horiz_curve_add_int hH t m]; simp [latticeVec_apply]
  have hg_t₀1 : g (t₀ + 1) = x₀ + (k₀ : ℝ) + 1 := by
    have h1 := hg_per t₀ 1; simp only [Int.cast_one] at h1; linarith
  have hS_ne : ({t ∈ Ioo t₀ (t₀ + 1) | ∃ j : ℤ, g t = x₀ + (j : ℝ)}).Nonempty := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨t' + 1, ⟨by linarith [ht₀_Ico.2, ht'_Ico.1], by linarith⟩, k' + 1, ?_⟩
      have h1 := hg_per t' 1; simp only [Int.cast_one] at h1; push_cast; linarith
    · exact ⟨t', ⟨hgt, by linarith [ht₀_Ico.1, ht'_Ico.2]⟩, k', ht'⟩
  obtain ⟨-, δ₀, hδ₀, hcases⟩ := htrans t₀ k₀ ht₀
  rcases hcases with ⟨-, hright_up⟩ | ⟨-, hright_dn⟩
  · -- Case B: g goes UP just right of t₀
    let S : Set ℝ := {t ∈ Ioo t₀ (t₀ + 1) | ∃ j : ℤ, g t = x₀ + (j : ℝ)}
    have hS_fin : S.Finite :=
      (finite_crossings_Icc hg_cont x₀ t₀ (t₀ + 1) (fun t _ j hj => htrans t j hj)).subset
        (fun t ht => ⟨⟨ht.1.1.le, ht.1.2.le⟩, ht.2⟩)
    obtain ⟨t₁, ht₁_mem, ht₁_min⟩ :=
      Finset.exists_min_image hS_fin.toFinset id (by rwa [Set.Finite.toFinset_nonempty])
    have ht₁_S : t₁ ∈ S := hS_fin.mem_toFinset.mp ht₁_mem
    have ht₁_oo : t₁ ∈ Ioo t₀ (t₀ + 1) := ht₁_S.1
    obtain ⟨k₁, hk₁⟩ := ht₁_S.2
    have hno_cross : ∀ t ∈ Ioo t₀ t₁, ∀ j : ℤ, g t ≠ x₀ + (j : ℝ) := fun t ht j hj => by
      have ht_S : t ∈ S := ⟨⟨ht.1, lt_trans ht.2 ht₁_oo.2⟩, j, hj⟩
      have hle : t₁ ≤ t := ht₁_min t (hS_fin.mem_toFinset.mpr ht_S)
      linarith [ht.2]
    have hband : ∀ t ∈ Ioo t₀ t₁, x₀ + (k₀ : ℝ) < g t ∧ g t < x₀ + (k₀ : ℝ) + 1 := by
      obtain ⟨δc, hδc, hcont0⟩ :=
        Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := t₀)) (1 / 2) (by norm_num)
      let ε : ℝ := min (min (δ₀ / 2) (δc / 2)) ((t₁ - t₀) / 2)
      have hε : 0 < ε :=
        lt_min (lt_min (half_pos hδ₀) (half_pos hδc)) (half_pos (by linarith [ht₁_oo.1]))
      have hε1 : ε ≤ δ₀ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
      have hε2 : ε ≤ δc / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
      have hε3 : ε ≤ (t₁ - t₀) / 2 := min_le_right _ _
      have hmid_gt : x₀ + (k₀ : ℝ) < g (t₀ + ε) := hright_up (t₀ + ε) ⟨by linarith, by linarith⟩
      have hmid_lt : g (t₀ + ε) < x₀ + (k₀ : ℝ) + 1 := by
        have h1 := hcont0 (by
          rw [Real.dist_eq, show t₀ + ε - t₀ = ε by ring, abs_of_pos hε]; linarith)
        rw [Real.dist_eq] at h1; linarith [(abs_lt.mp h1).2, ht₀]
      intro t ht
      constructor
      · by_contra hle; push Not at hle
        have hlt : g t < x₀ + (k₀ : ℝ) := lt_of_le_of_ne hle (hno_cross t ht k₀)
        rcases le_total t (t₀ + ε) with hle' | hge'
        · obtain ⟨u, hu, hueq⟩ :=
            intermediate_value_Icc hle' hg_cont.continuousOn ⟨hlt.le, hmid_gt.le⟩
          exact hno_cross u ⟨lt_of_lt_of_le ht.1 hu.1, lt_of_le_of_lt hu.2 (by linarith)⟩ k₀ hueq
        · obtain ⟨u, hu, hueq⟩ :=
            intermediate_value_Icc' hge' hg_cont.continuousOn ⟨hlt.le, hmid_gt.le⟩
          exact hno_cross u ⟨lt_of_lt_of_le (by linarith) hu.1, lt_of_le_of_lt hu.2 ht.2⟩ k₀ hueq
      · by_contra hge; push Not at hge
        have hgt : x₀ + (k₀ : ℝ) + 1 < g t :=
          lt_of_le_of_ne hge (fun h => hno_cross t ht (k₀ + 1) (by push_cast; linarith))
        rcases le_total (t₀ + ε) t with hle' | hge'
        · obtain ⟨u, hu, hueq⟩ :=
            intermediate_value_Icc hle' hg_cont.continuousOn ⟨hmid_lt.le, hgt.le⟩
          exact hno_cross u ⟨lt_of_lt_of_le (by linarith) hu.1, lt_of_le_of_lt hu.2 ht.2⟩ (k₀ + 1)
            (by push_cast; linarith)
        · obtain ⟨u, hu, hueq⟩ :=
            intermediate_value_Icc' hge' hg_cont.continuousOn ⟨hmid_lt.le, hgt.le⟩
          exact hno_cross u ⟨lt_of_lt_of_le ht.1 hu.1, lt_of_le_of_lt hu.2 (by linarith)⟩ (k₀ + 1)
            (by push_cast; linarith)
    have ht₁_range : x₀ + (k₀ : ℝ) ≤ g t₁ ∧ g t₁ ≤ x₀ + (k₀ : ℝ) + 1 := by
      have hcl : t₁ ∈ closure (Ioo t₀ t₁) := by
        rw [closure_Ioo ht₁_oo.1.ne]; exact right_mem_Icc.mpr ht₁_oo.1.le
      have h1 := mem_closure_image hg_cont.continuousAt hcl
      exact ⟨isClosed_Ici.closure_subset_iff.mpr
          (by rintro _ ⟨t, ht, rfl⟩; exact (hband t ht).1.le) h1,
        isClosed_Iic.closure_subset_iff.mpr (by rintro _ ⟨t, ht, rfl⟩; exact (hband t ht).2.le) h1⟩
    have hk₁_cases : k₁ = k₀ ∨ k₁ = k₀ + 1 := by
      have h1 : (k₀ : ℝ) ≤ (k₁ : ℝ) := by linarith [ht₁_range.1, hk₁]
      have h2 : (k₁ : ℝ) ≤ ((k₀ + 1 : ℤ) : ℝ) := by push_cast; linarith [ht₁_range.2, hk₁]
      have h1' : k₀ ≤ k₁ := Int.cast_le.mp h1
      have h2' : k₁ ≤ k₀ + 1 := Int.cast_le.mp h2
      omega
    rcases hk₁_cases with hk₁_eq | hk₁_eq
    · subst hk₁_eq
      exact ⟨t₀, t₁, k₁, true, ht₀_Ico, ht₁_oo.1, by linarith [ht₁_oo.2], ht₀, hk₁, hband⟩
    · subst hk₁_eq
      obtain ⟨-, δ₁, hδ₁, hcases₁⟩ := htrans t₁ (k₀ + 1) hk₁
      have hright₁ : ∀ t ∈ Ioc t₁ (t₁ + δ₁), x₀ + ((k₀ + 1 : ℤ) : ℝ) < g t := by
        rcases hcases₁ with ⟨-, hr⟩ | ⟨hl, -⟩
        · exact hr
        · exfalso
          let ε := min (δ₁ / 2) ((t₁ - t₀) / 2)
          have hε : 0 < ε := lt_min (half_pos hδ₁) (half_pos (by linarith [ht₁_oo.1]))
          have hε1 : ε ≤ δ₁ / 2 := min_le_left _ _
          have hε2 : ε ≤ (t₁ - t₀) / 2 := min_le_right _ _
          have h1 : x₀ + ((k₀ + 1 : ℤ) : ℝ) < g (t₁ - ε) :=
            hl (t₁ - ε) ⟨by linarith, by linarith⟩
          have h2 := (hband (t₁ - ε) ⟨by linarith, by linarith⟩).2
          simp only [Int.cast_add, Int.cast_one] at h1; linarith
      obtain ⟨tM, htM_mem, htM_max⟩ :=
        isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht₁_oo.2.le) hg_cont.continuousOn
      have htM_gt : x₀ + (k₀ : ℝ) + 1 < g tM := by
        let ε := min (δ₁ / 2) ((t₀ + 1 - t₁) / 2)
        have hε : 0 < ε := lt_min (half_pos hδ₁) (half_pos (by linarith [ht₁_oo.2]))
        have hε1 : ε ≤ δ₁ / 2 := min_le_left _ _
        have hε2 : ε ≤ (t₀ + 1 - t₁) / 2 := min_le_right _ _
        have h1 := hright₁ (t₁ + ε) ⟨by linarith, by linarith⟩
        have h2 : g (t₁ + ε) ≤ g tM := htM_max ⟨by linarith, by linarith⟩
        simp only [Int.cast_add, Int.cast_one] at h1; linarith
      have htM_oo : tM ∈ Ioo t₁ (t₀ + 1) :=
        ⟨lt_of_le_of_ne htM_mem.1 fun h => by rw [h] at hk₁; push_cast at hk₁; linarith,
         lt_of_le_of_ne htM_mem.2 fun h => by rw [← h] at hg_t₀1; linarith⟩
      let k : ℤ := ⌊g tM - x₀⌋
      have hk_le : x₀ + (k : ℝ) ≤ g tM := by linarith [Int.floor_le (g tM - x₀)]
      have hk_lt1 : g tM < x₀ + (k : ℝ) + 1 := by linarith [Int.lt_floor_add_one (g tM - x₀)]
      have hk_lt : x₀ + (k : ℝ) < g tM := lt_of_le_of_ne hk_le fun heq =>
        not_hasLocalStrictCrossing_of_isMax htM_oo (fun t ht => by rw [heq]; exact htM_max ht)
          (htrans tM k heq.symm)
      have hk_ge : k₀ + 1 ≤ k := Int.le_floor.mpr (by push_cast; linarith)
      have hgt1_le : g t₁ ≤ x₀ + (k : ℝ) := by
        have hkr : ((k₀ + 1 : ℤ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
        linarith [hk₁]
      have hgt01_le : g (t₀ + 1) ≤ x₀ + (k : ℝ) := by
        have hkr : ((k₀ + 1 : ℤ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
        push_cast at hkr; linarith
      let AL : Set ℝ := {t ∈ Icc t₁ tM | g t ≤ x₀ + (k : ℝ)}
      let AR : Set ℝ := {t ∈ Icc tM (t₀ + 1) | g t ≤ x₀ + (k : ℝ)}
      have hAL_cl : IsClosed AL := isClosed_Icc.inter (isClosed_le hg_cont continuous_const)
      have hAR_cl : IsClosed AR := isClosed_Icc.inter (isClosed_le hg_cont continuous_const)
      have hAL_ne : AL.Nonempty := ⟨t₁, left_mem_Icc.mpr htM_oo.1.le, hgt1_le⟩
      have hAR_ne : AR.Nonempty := ⟨t₀ + 1, right_mem_Icc.mpr htM_oo.2.le, hgt01_le⟩
      have hAL_bdd : BddAbove AL := ⟨tM, fun t ht => ht.1.2⟩
      have hAR_bdd : BddBelow AR := ⟨tM, fun t ht => ht.1.1⟩
      let a₀ : ℝ := sSup AL
      let b₀ : ℝ := sInf AR
      have ha₀_mem : a₀ ∈ AL := hAL_cl.csSup_mem hAL_ne hAL_bdd
      have hb₀_mem : b₀ ∈ AR := hAR_cl.csInf_mem hAR_ne hAR_bdd
      have ha₀_lt : a₀ < tM := lt_of_le_of_ne ha₀_mem.1.2 fun h => by linarith [h ▸ ha₀_mem.2]
      have hb₀_gt : tM < b₀ := lt_of_le_of_ne hb₀_mem.1.1 fun h => by linarith [h.symm ▸ hb₀_mem.2]
      have hgt_ab : ∀ t ∈ Ioo a₀ b₀, x₀ + (k : ℝ) < g t := by
        intro t ht
        by_contra hle; push Not at hle
        by_cases hleM : t ≤ tM
        · exact ht.1.not_ge (le_csSup hAL_bdd ⟨⟨le_trans ha₀_mem.1.1 ht.1.le, hleM⟩, hle⟩)
        · exact ht.2.not_ge
            (csInf_le hAR_bdd ⟨⟨le_of_not_ge hleM, le_trans ht.2.le hb₀_mem.1.2⟩, hle⟩)
      have hga₀ : g a₀ = x₀ + (k : ℝ) := le_antisymm ha₀_mem.2 (by
        have hcl : a₀ ∈ closure (Ioo a₀ b₀) := by
          rw [closure_Ioo (by linarith : a₀ ≠ b₀)]; exact left_mem_Icc.mpr (by linarith)
        exact isClosed_Ici.closure_subset_iff.mpr
          (by rintro _ ⟨t, ht, rfl⟩; exact (hgt_ab t ht).le)
          (mem_closure_image hg_cont.continuousAt hcl))
      have hgb₀ : g b₀ = x₀ + (k : ℝ) := le_antisymm hb₀_mem.2 (by
        have hcl : b₀ ∈ closure (Ioo a₀ b₀) := by
          rw [closure_Ioo (by linarith : a₀ ≠ b₀)]; exact right_mem_Icc.mpr (by linarith)
        exact isClosed_Ici.closure_subset_iff.mpr
          (by rintro _ ⟨t, ht, rfl⟩; exact (hgt_ab t ht).le)
          (mem_closure_image hg_cont.continuousAt hcl))
      let ms : ℤ := ⌊a₀⌋
      refine ⟨a₀ - (ms : ℝ), b₀ - (ms : ℝ), k - ms, true,
        ⟨by linarith [Int.floor_le a₀], by linarith [Int.lt_floor_add_one a₀]⟩,
        by linarith, by linarith [ht₁_oo.1, ha₀_mem.1.1, hb₀_mem.1.2], ?_, ?_, ?_⟩
      · have h1 := hg_per (a₀ - (ms : ℝ)) ms
        rw [sub_add_cancel] at h1
        change g (a₀ - (ms : ℝ)) = x₀ + ((k - ms : ℤ) : ℝ)
        push_cast; linarith
      · have h1 := hg_per (b₀ - (ms : ℝ)) ms
        rw [sub_add_cancel] at h1
        change g (b₀ - (ms : ℝ)) = x₀ + ((k - ms : ℤ) : ℝ)
        push_cast; linarith
      · intro t ht
        have ht' : t + (ms : ℝ) ∈ Ioo a₀ b₀ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have h1 := hg_per t ms
        have h2 := hgt_ab _ ht'
        have h3 : g (t + (ms : ℝ)) ≤ g tM :=
          htM_max ⟨le_trans ha₀_mem.1.1 ht'.1.le, le_trans ht'.2.le hb₀_mem.1.2⟩
        change x₀ + ((k - ms : ℤ) : ℝ) < g t ∧ g t < x₀ + ((k - ms : ℤ) : ℝ) + 1
        push_cast; exact ⟨by linarith, by linarith⟩
  · -- Case A: g goes DOWN just right of t₀
    obtain ⟨tm, htm_mem, htm_min⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by linarith : t₀ ≤ t₀ + 1))
        hg_cont.continuousOn
    have htm_lt : g tm < x₀ + (k₀ : ℝ) := by
      let ε := min (δ₀ / 2) (1 / 2)
      have hε : 0 < ε := lt_min (half_pos hδ₀) (by norm_num)
      have hε1 : ε ≤ δ₀ / 2 := min_le_left _ _
      have hε2 : ε ≤ 1 / 2 := min_le_right _ _
      have h1 : g (t₀ + ε) < x₀ + (k₀ : ℝ) := hright_dn (t₀ + ε) ⟨by linarith, by linarith⟩
      have h2 : g tm ≤ g (t₀ + ε) := htm_min ⟨by linarith, by linarith⟩
      linarith
    have htm_oo : tm ∈ Ioo t₀ (t₀ + 1) :=
      ⟨lt_of_le_of_ne htm_mem.1 fun h => by rw [h] at ht₀; linarith,
       lt_of_le_of_ne htm_mem.2 fun h => by rw [← h] at hg_t₀1; linarith⟩
    let k : ℤ := ⌈g tm - x₀⌉
    have hk_ge : g tm ≤ x₀ + (k : ℝ) := by linarith [Int.le_ceil (g tm - x₀)]
    have hk_gt1 : x₀ + (k : ℝ) - 1 < g tm := by linarith [Int.ceil_lt_add_one (g tm - x₀)]
    have hk_gt : g tm < x₀ + (k : ℝ) := lt_of_le_of_ne hk_ge fun heq =>
      not_hasLocalStrictCrossing_of_isMin htm_oo (fun t ht => by rw [← heq]; exact htm_min ht)
        (htrans tm k heq)
    have hk_le_k₀ : k ≤ k₀ := Int.ceil_le.mpr (by linarith)
    have hgt₀_ge : x₀ + (k : ℝ) ≤ g t₀ := by
      have hkr : (k : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk_le_k₀
      linarith [ht₀]
    have hgt01_gt : x₀ + (k : ℝ) < g (t₀ + 1) := by
      linarith
    let AL : Set ℝ := {t ∈ Icc t₀ tm | x₀ + (k : ℝ) ≤ g t}
    let AR : Set ℝ := {t ∈ Icc tm (t₀ + 1) | x₀ + (k : ℝ) ≤ g t}
    have hAL_cl : IsClosed AL := isClosed_Icc.inter (isClosed_le continuous_const hg_cont)
    have hAR_cl : IsClosed AR := isClosed_Icc.inter (isClosed_le continuous_const hg_cont)
    have hAL_ne : AL.Nonempty := ⟨t₀, left_mem_Icc.mpr htm_oo.1.le, hgt₀_ge⟩
    have hAR_ne : AR.Nonempty := ⟨t₀ + 1, right_mem_Icc.mpr htm_oo.2.le, hgt01_gt.le⟩
    have hAL_bdd : BddAbove AL := ⟨tm, fun t ht => ht.1.2⟩
    have hAR_bdd : BddBelow AR := ⟨tm, fun t ht => ht.1.1⟩
    let a₀ : ℝ := sSup AL
    let b₀ : ℝ := sInf AR
    have ha₀_mem : a₀ ∈ AL := hAL_cl.csSup_mem hAL_ne hAL_bdd
    have hb₀_mem : b₀ ∈ AR := hAR_cl.csInf_mem hAR_ne hAR_bdd
    have ha₀_lt : a₀ < tm := lt_of_le_of_ne ha₀_mem.1.2 fun h => by linarith [h ▸ ha₀_mem.2]
    have hb₀_gt : tm < b₀ := lt_of_le_of_ne hb₀_mem.1.1 fun h => by linarith [h.symm ▸ hb₀_mem.2]
    have hb₀_lt : b₀ < t₀ + 1 := lt_of_le_of_ne hb₀_mem.1.2 fun heq => by
      obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc htm_oo.2.le hg_cont.continuousOn
        ⟨hk_gt.le, hgt01_gt.le⟩
      have hle : b₀ ≤ t := csInf_le hAR_bdd ⟨ht_mem, ht_eq.ge⟩
      have hne : t ≠ t₀ + 1 := fun h => by rw [h] at ht_eq; linarith
      exact hne (le_antisymm ht_mem.2 (heq ▸ hle))
    have hlt_ab : ∀ t ∈ Ioo a₀ b₀, g t < x₀ + (k : ℝ) := by
      intro t ht
      by_contra hge; push Not at hge
      by_cases hlem : t ≤ tm
      · exact ht.1.not_ge (le_csSup hAL_bdd ⟨⟨le_trans ha₀_mem.1.1 ht.1.le, hlem⟩, hge⟩)
      · exact ht.2.not_ge
          (csInf_le hAR_bdd ⟨⟨le_of_not_ge hlem, le_trans ht.2.le hb₀_mem.1.2⟩, hge⟩)
    have hga₀ : g a₀ = x₀ + (k : ℝ) := le_antisymm (by
      have hcl : a₀ ∈ closure (Ioo a₀ b₀) := by
        rw [closure_Ioo (by linarith : a₀ ≠ b₀)]; exact left_mem_Icc.mpr (by linarith)
      exact isClosed_Iic.closure_subset_iff.mpr
        (by rintro _ ⟨t, ht, rfl⟩; exact (hlt_ab t ht).le)
        (mem_closure_image hg_cont.continuousAt hcl))
      ha₀_mem.2
    have hgb₀ : g b₀ = x₀ + (k : ℝ) := le_antisymm (by
      have hcl : b₀ ∈ closure (Ioo a₀ b₀) := by
        rw [closure_Ioo (by linarith : a₀ ≠ b₀)]; exact right_mem_Icc.mpr (by linarith)
      exact isClosed_Iic.closure_subset_iff.mpr
        (by rintro _ ⟨t, ht, rfl⟩; exact (hlt_ab t ht).le)
        (mem_closure_image hg_cont.continuousAt hcl))
      hb₀_mem.2
    let ms : ℤ := ⌊a₀⌋
    refine ⟨a₀ - (ms : ℝ), b₀ - (ms : ℝ), k - ms, false,
      ⟨by linarith [Int.floor_le a₀], by linarith [Int.lt_floor_add_one a₀]⟩,
      by linarith, by linarith [ha₀_mem.1.1], ?_, ?_, ?_⟩
    · have h1 := hg_per (a₀ - (ms : ℝ)) ms
      rw [sub_add_cancel] at h1
      change g (a₀ - (ms : ℝ)) = x₀ + ((k - ms : ℤ) : ℝ)
      push_cast; linarith
    · have h1 := hg_per (b₀ - (ms : ℝ)) ms
      rw [sub_add_cancel] at h1
      change g (b₀ - (ms : ℝ)) = x₀ + ((k - ms : ℤ) : ℝ)
      push_cast; linarith
    · intro t ht
      have ht' : t + (ms : ℝ) ∈ Ioo a₀ b₀ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h1 := hg_per t ms
      have h2 := hlt_ab _ ht'
      have h3 : g tm ≤ g (t + (ms : ℝ)) :=
        htm_min ⟨le_trans ha₀_mem.1.1 ht'.1.le, le_trans ht'.2.le hb₀_mem.1.2⟩
      change x₀ + ((k - ms : ℤ) : ℝ) - 1 < g t ∧ g t < x₀ + ((k - ms : ℤ) : ℝ)
      push_cast; exact ⟨by linarith, by linarith⟩

/-- **Stage A2 (periodic vertical bigon elimination in a horizontal strip)**: if `H(ℝ)` lies in
`ℝ × (-1/2, 1/2)` and crosses `(x₀ + ℤ) × ℝ` only transversely, then a `ℤ²`-equivariant ambient
isotopy keeping `H(ℝ)` inside `ℝ × (-1/2, 1/2)` reduces it to a single crossing per period. -/
theorem exists_z2Equiv_single_vert_in_strip_of_transverse
    {H : ℂ ≃ₜ ℂ} (hH : IsZ2Equiv H)
    (hstrip : ∀ t : ℝ, -(1 / 2 : ℝ) < (H (t : ℂ)).im ∧ (H (t : ℂ)).im < (1 / 2 : ℝ))
    (x₀ : ℝ)
    (htrans : ∀ (t : ℝ) (k : ℤ), (H (t : ℂ)).re = x₀ + (k : ℝ) →
      HasLocalStrictCrossing (fun s : ℝ => (H (s : ℂ)).re) t (x₀ + (k : ℝ))) :
    ∃ Φ : TauCeti.AmbientIsotopy ℂ, IsZ2EquivIsotopy Φ ∧
      (∀ t : ℝ, -(1 / 2 : ℝ) < (Φ.final (H (t : ℂ))).im ∧
        (Φ.final (H (t : ℂ))).im < (1 / 2 : ℝ)) ∧
      ∃ (t₀ : ℝ) (k₀ : ℤ), (Φ.final (H (t₀ : ℂ))).re = x₀ + (k₀ : ℝ) ∧
        ∀ t ∈ Ioo t₀ (t₀ + 1),
          x₀ + (k₀ : ℝ) < (Φ.final (H (t : ℂ))).re ∧
          (Φ.final (H (t : ℂ))).re < x₀ + (k₀ : ℝ) + 1 := by
  let Y (G : ℂ ≃ₜ ℂ) : Set ℝ := {t ∈ Ico (0 : ℝ) 1 | ∃ k : ℤ, (G (t : ℂ)).re = x₀ + (k : ℝ)}
  suffices hmain : ∀ N : ℕ, ∀ (G : ℂ ≃ₜ ℂ), IsZ2Equiv G →
      (∀ t : ℝ, -(1 / 2 : ℝ) < (G (t : ℂ)).im ∧ (G (t : ℂ)).im < (1 / 2 : ℝ)) →
      (∀ (t : ℝ) (k : ℤ), (G (t : ℂ)).re = x₀ + (k : ℝ) →
        HasLocalStrictCrossing (fun s : ℝ => (G (s : ℂ)).re) t (x₀ + (k : ℝ))) →
      (Y G).ncard = N →
      ∃ Φ : TauCeti.AmbientIsotopy ℂ, IsZ2EquivIsotopy Φ ∧
        (∀ t : ℝ, -(1 / 2 : ℝ) < (Φ.final (G (t : ℂ))).im ∧
          (Φ.final (G (t : ℂ))).im < (1 / 2 : ℝ)) ∧
        ∃ (t₀ : ℝ) (k₀ : ℤ), (Φ.final (G (t₀ : ℂ))).re = x₀ + (k₀ : ℝ) ∧
          ∀ t ∈ Ioo t₀ (t₀ + 1),
            x₀ + (k₀ : ℝ) < (Φ.final (G (t : ℂ))).re ∧
            (Φ.final (G (t : ℂ))).re < x₀ + (k₀ : ℝ) + 1 from
    hmain (Y H).ncard H hH hstrip htrans rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro G hG hG_strip hG_trans hcard
    let Γ : ℝ → ℂ := fun t => G (t : ℂ)
    have hΓ_emb : IsClosedEmbedding Γ :=
      G.isClosedEmbedding.comp Complex.isometry_ofReal.isClosedEmbedding
    have hΓ_cont : Continuous Γ := hΓ_emb.continuous
    have hΓ_inj : Injective Γ := hΓ_emb.injective
    have hg_cont : Continuous (fun t => (Γ t).re) := Complex.continuous_re.comp hΓ_cont
    have hΓ_per : ∀ (t : ℝ) (m : ℤ), Γ (t + (m : ℝ)) = Γ t + latticeVec m 0 :=
      fun t m => horiz_curve_add_int hG t m
    have hg_per : ∀ (t : ℝ) (m : ℤ), (Γ (t + (m : ℝ))).re = (Γ t).re + (m : ℝ) := fun t m => by
      rw [hΓ_per t m]; simp [latticeVec_apply]
    have hY_fin : (Y G).Finite :=
      (finite_crossings_Icc hg_cont x₀ 0 1 (fun t _ k hk => hG_trans t k hk)).subset
        (fun t ht => ⟨⟨ht.1.1, ht.1.2.le⟩, ht.2⟩)
    have hY_ne : (Y G).Nonempty := by
      let k₁ : ℤ := ⌈(Γ 0).re - x₀⌉
      have hle : (Γ 0).re ≤ x₀ + (k₁ : ℝ) := by linarith [Int.le_ceil ((Γ 0).re - x₀)]
      have hlt : x₀ + (k₁ : ℝ) < (Γ 1).re := by
        have h1 : (Γ 1).re = (Γ 0).re + 1 := by simpa using hg_per 0 1
        linarith [Int.ceil_lt_add_one ((Γ 0).re - x₀)]
      obtain ⟨t, ht_Icc, ht_eq⟩ :=
        intermediate_value_Icc zero_le_one hg_cont.continuousOn ⟨hle, hlt.le⟩
      have ht_lt1 : t < 1 := lt_of_le_of_ne ht_Icc.2 fun h => by rw [h] at ht_eq; linarith
      exact ⟨t, ⟨ht_Icc.1, ht_lt1⟩, k₁, ht_eq⟩
    by_cases hsub : (Y G).Subsingleton
    · obtain ⟨t₀, ht₀_Ico, k₀, hk₀⟩ := hY_ne
      refine ⟨TauCeti.AmbientIsotopy.refl ℂ, isZ2EquivIsotopy_refl, ?_, t₀, k₀, ?_, ?_⟩
      · simpa [TauCeti.AmbientIsotopy.final_apply, TauCeti.AmbientIsotopy.refl_apply] using hG_strip
      · simpa [TauCeti.AmbientIsotopy.final_apply, TauCeti.AmbientIsotopy.refl_apply] using hk₀
      · have hno : ∀ t ∈ Ioo t₀ (t₀ + 1), ∀ j : ℤ, (Γ t).re ≠ x₀ + (j : ℝ) := by
          intro t ht j hj
          let ms : ℤ := ⌊t⌋
          have ht'_mem : t - (ms : ℝ) ∈ Y G := by
            refine ⟨⟨by linarith [Int.floor_le t],
              by linarith [Int.lt_floor_add_one t]⟩, j - ms, ?_⟩
            have h1 := hg_per (t - (ms : ℝ)) ms
            rw [sub_add_cancel] at h1
            change (Γ (t - (ms : ℝ))).re = x₀ + ((j - ms : ℤ) : ℝ)
            push_cast; linarith
          have heq : t - (ms : ℝ) = t₀ := hsub ht'_mem ⟨ht₀_Ico, k₀, hk₀⟩
          have h0 : (0 : ℝ) < (ms : ℝ) := by linarith [ht.1]
          have h1 : (ms : ℝ) < 1 := by linarith [ht.2]
          have hm0 : (0 : ℤ) < ms := Int.cast_lt (R := ℝ).mp (by exact_mod_cast h0)
          have hm1 : ms < 1 := Int.cast_lt (R := ℝ).mp (by exact_mod_cast h1)
          omega
        have hg1 : (Γ (t₀ + 1)).re = x₀ + (k₀ : ℝ) + 1 := by
          have h1 := hg_per t₀ 1; simp only [Int.cast_one] at h1; linarith
        have hmid_mem : x₀ + (k₀ : ℝ) + 1 / 2 ∈ Icc ((Γ t₀).re) ((Γ (t₀ + 1)).re) :=
          ⟨by linarith [hk₀], by linarith [hg1]⟩
        obtain ⟨tmid, htmid_Icc, htmid_eq⟩ := intermediate_value_Icc (by linarith : t₀ ≤ t₀ + 1)
          hg_cont.continuousOn hmid_mem
        have htmid_oo : tmid ∈ Ioo t₀ (t₀ + 1) :=
          ⟨lt_of_le_of_ne htmid_Icc.1 fun h => by rw [h] at hk₀; linarith,
           lt_of_le_of_ne htmid_Icc.2 fun h => by rw [← h] at hg1; linarith⟩
        intro t ht
        simp only [TauCeti.AmbientIsotopy.final_apply, TauCeti.AmbientIsotopy.refl_apply]
        constructor
        · by_contra hle; push Not at hle
          have hlt : (Γ t).re < x₀ + (k₀ : ℝ) := lt_of_le_of_ne hle (hno t ht k₀)
          rcases le_total t tmid with h1 | h2
          · obtain ⟨u, hu, hueq⟩ :=
              intermediate_value_Icc h1 hg_cont.continuousOn ⟨hlt.le, by linarith⟩
            exact hno u ⟨lt_of_lt_of_le ht.1 hu.1, lt_of_le_of_lt hu.2 htmid_oo.2⟩ k₀ hueq
          · obtain ⟨u, hu, hueq⟩ :=
              intermediate_value_Icc' h2 hg_cont.continuousOn ⟨hlt.le, by linarith⟩
            exact hno u ⟨lt_of_lt_of_le htmid_oo.1 hu.1, lt_of_le_of_lt hu.2 ht.2⟩ k₀ hueq
        · by_contra hge; push Not at hge
          have hgt : x₀ + (k₀ : ℝ) + 1 < (Γ t).re :=
            lt_of_le_of_ne hge (fun h => hno t ht (k₀ + 1) (by push_cast; linarith))
          rcases le_total tmid t with h1 | h2
          · obtain ⟨u, hu, hueq⟩ :=
              intermediate_value_Icc h1 hg_cont.continuousOn ⟨by linarith, hgt.le⟩
            exact hno u ⟨lt_of_lt_of_le htmid_oo.1 hu.1, lt_of_le_of_lt hu.2 ht.2⟩ (k₀ + 1)
              (by push_cast; linarith)
          · obtain ⟨u, hu, hueq⟩ :=
              intermediate_value_Icc' h2 hg_cont.continuousOn ⟨by linarith, hgt.le⟩
            exact hno u ⟨lt_of_lt_of_le ht.1 hu.1, lt_of_le_of_lt hu.2 htmid_oo.2⟩ (k₀ + 1)
              (by push_cast; linarith)
    · rw [Set.not_subsingleton_iff] at hsub
      obtain ⟨t₀, ⟨ht₀_Ico, k₀, hk₀⟩, t', ⟨ht'_Ico, k', hk'⟩, hne⟩ := hsub
      let isCap (a b : ℝ) (k : ℤ) (dir : Bool) : Prop :=
        a ∈ Ico (0 : ℝ) 1 ∧ a < b ∧ b - a < 1 ∧
        (Γ a).re = x₀ + (k : ℝ) ∧ (Γ b).re = x₀ + (k : ℝ) ∧
        if dir then ∀ t ∈ Ioo a b, x₀ + (k : ℝ) < (Γ t).re ∧ (Γ t).re < x₀ + (k : ℝ) + 1
        else ∀ t ∈ Ioo a b, x₀ + (k : ℝ) - 1 < (Γ t).re ∧ (Γ t).re < x₀ + (k : ℝ)
      let P : Set (ℝ × ℝ) := {p | ∃ (k : ℤ) (dir : Bool), isCap p.1 p.2 k dir}
      have hP_ne : P.Nonempty := by
        obtain ⟨a₁, b₁, k₁, d₁, h1, h2, h3, h4, h5, h6⟩ :=
          exists_vertCap_of_two_crossings hG x₀ hG_trans ht₀_Ico ht'_Ico hne.symm hk₀ hk'
        exact ⟨(a₁, b₁), k₁, d₁, h1, h2, h3, h4, h5, h6⟩
      have hS₂_fin : ({t ∈ Icc (0 : ℝ) 2 | ∃ k : ℤ, (Γ t).re = x₀ + (k : ℝ)}).Finite :=
        finite_crossings_Icc hg_cont x₀ 0 2 (fun t _ k hk => hG_trans t k hk)
      have hP_fin : P.Finite := by
        refine (hS₂_fin.prod hS₂_fin).subset ?_
        rintro ⟨a, b⟩ ⟨k, _, ha_Ico, hab, hba, hga, hgb, -⟩
        exact ⟨⟨⟨ha_Ico.1, by linarith [ha_Ico.2]⟩, k, hga⟩,
          ⟨⟨by linarith [ha_Ico.1], by linarith [ha_Ico.2]⟩, k, hgb⟩⟩
      obtain ⟨⟨a, b⟩, hab_mem, hab_min⟩ :=
        Finset.exists_min_image hP_fin.toFinset (fun p : ℝ × ℝ => |(Γ p.2).im - (Γ p.1).im|)
          (by rwa [Set.Finite.toFinset_nonempty])
      obtain ⟨k, dir, ha_Ico, hab, hba, hga, hgb, harc_band⟩ := hP_fin.mem_toFinset.mp hab_mem
      have hmin_cap : ∀ (a' b' : ℝ) (k' : ℤ) (d' : Bool), isCap a' b' k' d' →
          |(Γ b).im - (Γ a).im| ≤ |(Γ b').im - (Γ a').im| := fun a' b' k' d' hc =>
        hab_min (a', b') (hP_fin.mem_toFinset.mpr ⟨k', d', hc⟩)
      set B : Set ℂ := Γ '' Icc a b ∪ segment ℝ (Γ a) (Γ b)
      have harc_side : if dir then ∀ t ∈ Ioo a b, x₀ + (k : ℝ) < (Γ t).re
          else ∀ t ∈ Ioo a b, (Γ t).re < x₀ + (k : ℝ) := by
        cases dir
        · exact fun t ht => (harc_band t ht).2
        · exact fun t ht => (harc_band t ht).1
      have hB : TauCeti.IsJordanCurve B :=
        isJordanCurve_vertBigon_of_ne hΓ_cont hΓ_inj hab hga hgb (by
          cases dir
          · exact Or.inr harc_side
          · exact Or.inl harc_side)
      have hB_im : ∀ z ∈ B, -(1 / 2 : ℝ) < z.im ∧ z.im < (1 / 2 : ℝ) := by
        rintro z (⟨t, _, rfl⟩ | hseg)
        · exact hG_strip t
        · rw [segment_eq_image] at hseg
          obtain ⟨u, ⟨hu0, hu1⟩, rfl⟩ := hseg
          have ha_im : -(1 / 2 : ℝ) < (Γ a).im ∧ (Γ a).im < (1 / 2 : ℝ) := hG_strip a
          have hb_im : -(1 / 2 : ℝ) < (Γ b).im ∧ (Γ b).im < (1 / 2 : ℝ) := hG_strip b
          have him_eq : ((1 - u) • Γ a + u • Γ b).im = (1 - u) * (Γ a).im + u * (Γ b).im := by
            simp [Complex.real_smul]
          rw [him_eq]
          by_cases hu : u = 0
          · subst hu; exact ⟨by linarith, by linarith⟩
          · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
            have h1 : 0 ≤ (1 - u) * ((Γ a).im + 1 / 2) :=
              mul_nonneg (by linarith) (by linarith)
            have h2 : 0 < u * ((Γ b).im + 1 / 2) :=
              mul_pos hu_pos (by linarith)
            have h3 : 0 ≤ (1 - u) * (1 / 2 - (Γ a).im) :=
              mul_nonneg (by linarith) (by linarith)
            have h4 : 0 < u * (1 / 2 - (Γ b).im) :=
              mul_pos hu_pos (by linarith)
            exact ⟨by linarith, by linarith⟩
      have hfh_im : ∀ z ∈ TauCeti.filledHull B,
          -(1 / 2 : ℝ) < z.im ∧ z.im < (1 / 2 : ℝ) := fun z hz =>
        ⟨filledHull_subset_gt_im_of_isCompact hB.isCompact (fun w hw => (hB_im w hw).1) z hz,
         filledHull_subset_lt_im_of_isCompact hB.isCompact (fun w hw => (hB_im w hw).2) z hz⟩
      have hB_re : ∀ z ∈ B, if dir then x₀ + (k : ℝ) ≤ z.re ∧ z.re < x₀ + (k : ℝ) + 1
          else x₀ + (k : ℝ) - 1 < z.re ∧ z.re ≤ x₀ + (k : ℝ) := by
        rintro z (⟨t, ht, rfl⟩ | hseg)
        · by_cases h1 : t = a
          · subst h1; cases dir <;> simp only [↓reduceIte, hga] <;> exact ⟨by linarith, by linarith⟩
          · by_cases h2 : t = b
            · subst h2
              cases dir <;> simp only [↓reduceIte, hgb] <;> exact ⟨by linarith, by linarith⟩
            · have hoo : t ∈ Ioo a b := ⟨lt_of_le_of_ne ht.1 (Ne.symm h1), lt_of_le_of_ne ht.2 h2⟩
              cases dir
              · exact ⟨(harc_band t hoo).1, (harc_band t hoo).2.le⟩
              · exact ⟨(harc_band t hoo).1.le, (harc_band t hoo).2⟩
        · rw [segment_eq_image] at hseg
          obtain ⟨u, -, rfl⟩ := hseg
          have hre : ((1 - u) • Γ a + u • Γ b).re = x₀ + (k : ℝ) := by simp [hga, hgb]; ring
          cases dir <;> simp only [↓reduceIte, hre] <;> exact ⟨by linarith, by linarith⟩
      have hfh_re : ∀ z ∈ TauCeti.filledHull B,
          if dir then x₀ + (k : ℝ) ≤ z.re ∧ z.re < x₀ + (k : ℝ) + 1
          else x₀ + (k : ℝ) - 1 < z.re ∧ z.re ≤ x₀ + (k : ℝ) := by
        cases dir
        · intro z hz
          exact ⟨filledHull_subset_gt_re_of_isCompact hB.isCompact
              (fun w hw => (hB_re w hw).1) z hz,
            filledHull_subset_le_re (fun w hw => (hB_re w hw).2) z hz⟩
        · intro z hz
          exact ⟨filledHull_subset_ge_re (fun w hw => (hB_re w hw).1) z hz,
            filledHull_subset_lt_re_of_isCompact hB.isCompact (fun w hw => (hB_re w hw).2) z hz⟩
      have hin_re : ∀ z ∈ TauCeti.jordanInside B,
          if dir then x₀ + (k : ℝ) < z.re ∧ z.re < x₀ + (k : ℝ) + 1
          else x₀ + (k : ℝ) - 1 < z.re ∧ z.re < x₀ + (k : ℝ) := by
        cases dir
        · intro z hz
          exact ⟨(hfh_re z (TauCeti.jordanInside_subset_filledHull _ hz)).1,
            jordanInside_subset_lt_re hB (fun w hw => (hB_re w hw).2) z hz⟩
        · intro z hz
          exact ⟨jordanInside_subset_gt_re hB (fun w hw => (hB_re w hw).1) z hz,
            (hfh_re z (TauCeti.jordanInside_subset_filledHull _ hz)).2⟩
      have htails : ∃ δa > 0, ∃ δb > 0,
          (if dir then ∀ t ∈ Ico (a - δa) a, (Γ t).re < x₀ + (k : ℝ)
            else ∀ t ∈ Ico (a - δa) a, x₀ + (k : ℝ) < (Γ t).re) ∧
          (if dir then ∀ t ∈ Ioc b (b + δb), (Γ t).re < x₀ + (k : ℝ)
            else ∀ t ∈ Ioc b (b + δb), x₀ + (k : ℝ) < (Γ t).re) := by
        obtain ⟨-, δa, hδa, hca⟩ := hG_trans a k hga
        obtain ⟨-, δb, hδb, hcb⟩ := hG_trans b k hgb
        refine ⟨δa, hδa, δb, hδb, ?_, ?_⟩
        · cases dir
          · rcases hca with ⟨-, hr⟩ | ⟨hl, -⟩
            · exfalso
              let ε := min (δa / 2) ((b - a) / 2)
              have hε : 0 < ε := lt_min (half_pos hδa) (half_pos (by linarith))
              have hε1 : ε ≤ δa / 2 := min_le_left _ _
              have hε2 : ε ≤ (b - a) / 2 := min_le_right _ _
              have h1 := hr (a + ε) ⟨by linarith, by linarith⟩
              have h2 := harc_side (a + ε) ⟨by linarith, by linarith⟩
              linarith
            · exact hl
          · rcases hca with ⟨hl, -⟩ | ⟨-, hr⟩
            · exact hl
            · exfalso
              let ε := min (δa / 2) ((b - a) / 2)
              have hε : 0 < ε := lt_min (half_pos hδa) (half_pos (by linarith))
              have hε1 : ε ≤ δa / 2 := min_le_left _ _
              have hε2 : ε ≤ (b - a) / 2 := min_le_right _ _
              have h1 := hr (a + ε) ⟨by linarith, by linarith⟩
              have h2 := harc_side (a + ε) ⟨by linarith, by linarith⟩
              linarith
        · cases dir
          · rcases hcb with ⟨-, hr⟩ | ⟨hl, -⟩
            · exact hr
            · exfalso
              let ε := min (δb / 2) ((b - a) / 2)
              have hε : 0 < ε := lt_min (half_pos hδb) (half_pos (by linarith))
              have hε1 : ε ≤ δb / 2 := min_le_left _ _
              have hε2 : ε ≤ (b - a) / 2 := min_le_right _ _
              have h1 := hl (b - ε) ⟨by linarith, by linarith⟩
              have h2 := harc_side (b - ε) ⟨by linarith, by linarith⟩
              linarith
          · rcases hcb with ⟨hl, -⟩ | ⟨-, hr⟩
            · exfalso
              let ε := min (δb / 2) ((b - a) / 2)
              have hε : 0 < ε := lt_min (half_pos hδb) (half_pos (by linarith))
              have hε1 : ε ≤ δb / 2 := min_le_left _ _
              have hε2 : ε ≤ (b - a) / 2 := min_le_right _ _
              have h1 := hl (b - ε) ⟨by linarith, by linarith⟩
              have h2 := harc_side (b - ε) ⟨by linarith, by linarith⟩
              linarith
            · exact hr
      obtain ⟨δa, hδa_pos, δb, hδb_pos, hδa_side, hδb_side⟩ := htails
      have hB_disj : ∀ t : ℝ, t ∉ Icc a b → Γ t ∉ TauCeti.filledHull B := by
        intro t₀ ht₀_not hmem
        obtain ⟨sL₀, sR₀, hsL₀, hsR₀, houtL₀, houtR₀⟩ :=
          exists_out_left_right_of_horiz_curve hΓ_cont hΓ_per hB.isCompact_filledHull.isBounded
            (min t₀ (a - δa / 2)) (max t₀ (b + δb / 2))
        have hex_sub : ∃ s₁ s₂ : ℝ, s₁ < s₂ ∧ (Γ s₁).re = x₀ + (k : ℝ) ∧
            (Γ s₂).re = x₀ + (k : ℝ) ∧
            (∀ s ∈ Ioo s₁ s₂, Γ s ∈ TauCeti.jordanInside B) ∧
            |(Γ s₂).im - (Γ s₁).im| < |(Γ b).im - (Γ a).im| := by
          by_cases hlt_a : t₀ < a
          · have ht₀_lt : t₀ < a - δa / 2 := by
              by_contra hge; push Not at hge
              have h1 := hfh_re (Γ t₀) hmem
              cases dir
              · linarith [hδa_side t₀ ⟨by linarith, hlt_a⟩, h1.2]
              · linarith [hδa_side t₀ ⟨by linarith, hlt_a⟩, h1.1]
            have houtR : Γ (a - δa / 2) ∉ TauCeti.filledHull B := fun hm => by
              have h1 := hfh_re _ hm
              cases dir
              · linarith [hδa_side (a - δa / 2) ⟨by linarith, by linarith⟩, h1.2]
              · linarith [hδa_side (a - δa / 2) ⟨by linarith, by linarith⟩, h1.1]
            obtain ⟨s₁, s₂, -, hs12, -, h1, h2, h3, h4⟩ :=
              exists_subcap_vert_dir dir hΓ_cont hΓ_inj hΓ_cont hab hga hgb harc_side
                (lt_of_lt_of_le hsL₀ (min_le_left _ _)) ht₀_lt hmem
                (fun s hs ⟨t, ht, hteq⟩ => by have := hΓ_inj hteq; linarith [hs.2, ht.1])
                houtL₀ houtR (fun s _ hxs => hG_trans s k hxs)
            exact ⟨s₁, s₂, hs12, h1, h2, h3, h4⟩
          · have hgt_b : b < t₀ := by
              by_contra hle; push Not at hle
              exact ht₀_not ⟨le_of_not_gt hlt_a, hle⟩
            have ht₀_gt : b + δb / 2 < t₀ := by
              by_contra hle; push Not at hle
              have h1 := hfh_re (Γ t₀) hmem
              cases dir
              · linarith [hδb_side t₀ ⟨hgt_b, by linarith⟩, h1.2]
              · linarith [hδb_side t₀ ⟨hgt_b, by linarith⟩, h1.1]
            have houtL : Γ (b + δb / 2) ∉ TauCeti.filledHull B := fun hm => by
              have h1 := hfh_re _ hm
              cases dir
              · linarith [hδb_side (b + δb / 2) ⟨by linarith, by linarith⟩, h1.2]
              · linarith [hδb_side (b + δb / 2) ⟨by linarith, by linarith⟩, h1.1]
            obtain ⟨s₁, s₂, -, hs12, -, h1, h2, h3, h4⟩ :=
              exists_subcap_vert_dir dir hΓ_cont hΓ_inj hΓ_cont hab hga hgb harc_side
                ht₀_gt (lt_of_le_of_lt (le_max_left _ _) hsR₀) hmem
                (fun s hs ⟨t, ht, hteq⟩ => by have := hΓ_inj hteq; linarith [hs.1, ht.2])
                houtL houtR₀ (fun s _ hxs => hG_trans s k hxs)
            exact ⟨s₁, s₂, hs12, h1, h2, h3, h4⟩
        obtain ⟨s₁, s₂, hs12, hgs₁, hgs₂, hin_s, hht⟩ := hex_sub
        have hs_lt1 : s₂ - s₁ < 1 := by
          by_contra hge; push Not at hge
          have hg_p1 : (Γ (s₁ + 1)).re = x₀ + (k : ℝ) + 1 := by
            have h1 := hg_per s₁ 1; simp only [Int.cast_one] at h1; linarith
          rcases eq_or_lt_of_le hge with heq | hlt
          · have : s₂ = s₁ + 1 := by linarith
            rw [this] at hgs₂; linarith
          · have hmem1 := hin_re (Γ (s₁ + 1)) (hin_s (s₁ + 1) ⟨by linarith, by linarith⟩)
            cases dir
            · simp only [Bool.false_eq_true, ↓reduceIte] at hmem1; linarith
            · simp only [↓reduceIte] at hmem1; linarith
        let ms : ℤ := ⌊s₁⌋
        have hcap' : isCap (s₁ - (ms : ℝ)) (s₂ - (ms : ℝ)) (k - ms) dir := by
          refine ⟨⟨by linarith [Int.floor_le s₁], by linarith [Int.lt_floor_add_one s₁]⟩,
            by linarith, by linarith, ?_, ?_, ?_⟩
          · have h1 := hg_per (s₁ - (ms : ℝ)) ms
            rw [sub_add_cancel] at h1
            change (Γ (s₁ - (ms : ℝ))).re = x₀ + ((k - ms : ℤ) : ℝ)
            push_cast; linarith
          · have h1 := hg_per (s₂ - (ms : ℝ)) ms
            rw [sub_add_cancel] at h1
            change (Γ (s₂ - (ms : ℝ))).re = x₀ + ((k - ms : ℤ) : ℝ)
            push_cast; linarith
          · cases dir
            · intro s hs
              have hs' : s + (ms : ℝ) ∈ Ioo s₁ s₂ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
              have h1 := hg_per s ms
              have h2 := hin_re _ (hin_s _ hs')
              push_cast; exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
            · intro s hs
              have hs' : s + (ms : ℝ) ∈ Ioo s₁ s₂ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
              have h1 := hg_per s ms
              have h2 := hin_re _ (hin_s _ hs')
              push_cast; exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
        have him_eq : (Γ (s₂ - (ms : ℝ))).im - (Γ (s₁ - (ms : ℝ))).im = (Γ s₂).im - (Γ s₁).im := by
          have h1 := hΓ_per (s₁ - (ms : ℝ)) ms
          have h2 := hΓ_per (s₂ - (ms : ℝ)) ms
          rw [sub_add_cancel] at h1 h2
          have hi1 : (Γ s₁).im = (Γ (s₁ - (ms : ℝ))).im := by rw [h1]; simp [latticeVec_apply]
          have hi2 : (Γ s₂).im = (Γ (s₂ - (ms : ℝ))).im := by rw [h2]; simp [latticeVec_apply]
          linarith
        have hle := hmin_cap (s₁ - (ms : ℝ)) (s₂ - (ms : ℝ)) (k - ms) dir hcap'
        rw [him_eq] at hle; linarith
      have hfh_disj_trans : ∀ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) →
          Disjoint (TauCeti.filledHull B)
            ((fun z : ℂ => z + latticeVec m n) '' TauCeti.filledHull B) := by
        intro m n hmn
        rw [disjoint_left]
        rintro z hz ⟨w, hw, hzw⟩
        by_cases hn : n ≠ 0
        · have hz_im := hfh_im z hz
          have hw_im := hfh_im w hw
          have him : z.im = w.im + (n : ℝ) := by rw [← hzw]; simp [latticeVec_apply]
          rcases lt_or_gt_of_ne hn with hn_neg | hn_pos
          · have hnr : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
            linarith
          · have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
            linarith
        · push Not at hn
          have hm : m ≠ 0 := hmn.resolve_right (not_not.mpr hn)
          have hz_re := hfh_re z hz
          have hw_re := hfh_re w hw
          have hre : z.re = w.re + (m : ℝ) := by rw [← hzw]; simp [latticeVec_apply]
          rcases lt_or_gt_of_ne hm with hm_neg | hm_pos
          · have hmr : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
            cases dir
            · simp only [Bool.false_eq_true, ↓reduceIte] at hz_re hw_re; linarith
            · simp only [↓reduceIte] at hz_re hw_re; linarith
          · have hmr : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
            cases dir
            · simp only [Bool.false_eq_true, ↓reduceIte] at hz_re hw_re; linarith
            · simp only [↓reduceIte] at hz_re hw_re; linarith
      let W : Set ℂ :=
        {z : ℂ | -(1 / 2 : ℝ) < z.im ∧ z.im < (1 / 2 : ℝ) ∧
          x₀ + (k : ℝ) - 1 < z.re ∧ z.re < x₀ + (k : ℝ) + 1}
      have hW_open : IsOpen W :=
        (isOpen_lt continuous_const Complex.continuous_im).inter
          ((isOpen_lt Complex.continuous_im continuous_const).inter
            ((isOpen_lt continuous_const Complex.continuous_re).inter
              (isOpen_lt Complex.continuous_re continuous_const)))
      have hB_W : TauCeti.filledHull B ⊆ W := fun z hz => by
        have hi := hfh_im z hz
        have hr := hfh_re z hz
        cases dir
        · simp only [Bool.false_eq_true, ↓reduceIte] at hr
          exact ⟨hi.1, hi.2, by linarith, by linarith⟩
        · simp only [↓reduceIte] at hr
          exact ⟨hi.1, hi.2, by linarith, by linarith⟩
      obtain ⟨U, hU_open, hB_U, hU_W, hU_disj⟩ :=
        exists_open_disjoint_translates hB.isCompact_filledHull hW_open hB_W hfh_disj_trans
      have hU_bdd : Bornology.IsBounded U := by
        refine (isBounded_ball (x := (0 : ℂ)) (r := |x₀ + (k : ℝ)| + 3)).subset fun z hz => ?_
        rcases hU_W hz with ⟨hW1, hW2, hW3, hW4⟩
        rw [mem_ball_zero_iff]
        have hre : |z.re| ≤ |x₀ + (k : ℝ)| + 1 := abs_le.mpr
          ⟨by linarith [neg_abs_le (x₀ + (k : ℝ))], by linarith [le_abs_self (x₀ + (k : ℝ))]⟩
        have him : |z.im| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
          _ < |x₀ + (k : ℝ)| + 3 := by linarith
      obtain ⟨da, hda_pos, hda_bd⟩ :=
        Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := a)) (1 / 2) (by norm_num)
      obtain ⟨db, hdb_pos, hdb_bd⟩ :=
        Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := b)) (1 / 2) (by norm_num)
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
      have htail_a_bd : ∀ t ∈ Icc (a - δ) a,
          x₀ + (k : ℝ) - 1 < (Γ t).re ∧ (Γ t).re < x₀ + (k : ℝ) + 1 := fun t ht => by
        have hd : dist t a < da := by
          rw [Real.dist_eq, abs_of_nonpos (by linarith [ht.2])]; linarith [ht.1]
        have h1 := abs_lt.mp (by simpa [Real.dist_eq, hga] using hda_bd hd)
        exact ⟨by linarith, by linarith⟩
      have htail_b_bd : ∀ t ∈ Icc b (b + δ),
          x₀ + (k : ℝ) - 1 < (Γ t).re ∧ (Γ t).re < x₀ + (k : ℝ) + 1 := fun t ht => by
        have hd : dist t b < db := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
        have h1 := abs_lt.mp (by simpa [Real.dist_eq, hgb] using hdb_bd hd)
        exact ⟨by linarith, by linarith⟩
      obtain ⟨Φ₀, hΦ₀_supp, hΦ₀_fix, hΦ₀_push⟩ := exists_eliminate_vert_dir dir hΓ_emb hU_open hab
        hδ_pos hga hgb harc_side
        (by cases dir <;> exact fun t ht => hδa_side t ⟨by linarith [ht.1], ht.2⟩)
        (by cases dir <;> exact fun t ht => hδb_side t ⟨ht.1, by linarith [ht.2]⟩)
        hB_U hB_disj
      obtain ⟨Ψ, hΨ_eq, hΨ_U, hΨ_out⟩ :=
        exists_z2Equiv_ambientIsotopy_of_disjoint_translates hU_bdd
          (fun m n hne => hU_disj m n (by
            by_contra h0; push Not at h0; exact hne (Prod.ext h0.1 h0.2)))
          Φ₀ hΦ₀_supp
      have hΦ₀_maps_U : ∀ z ∈ U, Φ₀.final z ∈ U := by
        intro z hz; by_contra hnot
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
        have hi1 := hG_strip t
        rcases hU_W hmem with ⟨hi2a, hi2b, -, -⟩
        have him : (Γ t - latticeVec m n).im = (Γ t).im - (n : ℝ) := by simp [latticeVec_apply]
        rw [him] at hi2a hi2b
        rcases lt_or_gt_of_ne hn with hn_neg | hn_pos
        · have hnr : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
          linarith
        · have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
          linarith
      have hΨ_shift_Γ : ∀ (t : ℝ) (m : ℤ), Γ t - latticeVec m 0 ∈ U →
          Ψ.final (Γ t) = Φ₀.final (Γ (t - (m : ℝ))) + latticeVec m 0 := by
        intro t m hmem
        have hsub : Γ t - latticeVec m 0 = Γ (t - (m : ℝ)) := by
          have h1 := hΓ_per (t - (m : ℝ)) m; rw [sub_add_cancel] at h1; rw [h1]; ring
        have hmem' : Γ (t - (m : ℝ)) ∈ U := hsub ▸ hmem
        have h2 : Γ t = Γ (t - (m : ℝ)) + latticeVec m 0 := by rw [← hsub]; ring
        rw [h2, TauCeti.AmbientIsotopy.final_apply, hΨ_eq 1 m 0 (Γ (t - (m : ℝ))),
          hΨ_U 1 (Γ (t - (m : ℝ))) hmem', ← TauCeti.AmbientIsotopy.final_apply]
      have hΨ_strip : ∀ t : ℝ,
          -(1 / 2 : ℝ) < (Ψ.final (Γ t)).im ∧ (Ψ.final (Γ t)).im < (1 / 2 : ℝ) := by
        intro t
        by_cases hex : ∃ p : ℤ × ℤ, Γ t - latticeVec p.1 p.2 ∈ U
        · rcases hex with ⟨⟨m', n'⟩, hmem'⟩
          have hn' : n' = 0 := hno_vert_shift t m' n' hmem'
          subst hn'
          rw [hΨ_shift_Γ t m' hmem']
          have hsub : Γ t - latticeVec m' 0 = Γ (t - (m' : ℝ)) := by
            have h1 := hΓ_per (t - (m' : ℝ)) m'; rw [sub_add_cancel] at h1; rw [h1]; ring
          have hU' : Φ₀.final (Γ (t - (m' : ℝ))) ∈ U := hΦ₀_maps_U _ (hsub ▸ hmem')
          rcases hU_W hU' with ⟨hi1, hi2, -, -⟩
          have him : (Φ₀.final (Γ (t - (m' : ℝ))) + latticeVec m' 0).im =
              (Φ₀.final (Γ (t - (m' : ℝ)))).im := by simp [latticeVec_apply]
          rw [him]
          exact ⟨hi1, hi2⟩
        · rw [TauCeti.AmbientIsotopy.final_apply, hΨ_out 1 _ (fun m' n' h => hex ⟨(m', n'), h⟩)]
          exact hG_strip t
      have hΨ_on_oo : ∀ (t : ℝ) (m : ℤ), t - (m : ℝ) ∈ Ioo (a - δ) (b + δ) →
          if dir then x₀ + ((k + m : ℤ) : ℝ) - 1 < (Ψ.final (Γ t)).re ∧
              (Ψ.final (Γ t)).re < x₀ + ((k + m : ℤ) : ℝ)
          else x₀ + ((k + m : ℤ) : ℝ) < (Ψ.final (Γ t)).re ∧
              (Ψ.final (Γ t)).re < x₀ + ((k + m : ℤ) : ℝ) + 1 := by
        intro t m htm
        have h2 : Γ t = Γ (t - (m : ℝ)) + latticeVec m 0 := by
          have h1 := hΓ_per (t - (m : ℝ)) m; rw [sub_add_cancel] at h1; exact h1
        have hre_eq : (Ψ.final (Γ t)).re = (Ψ.final (Γ (t - (m : ℝ)))).re + (m : ℝ) := by
          rw [h2, TauCeti.AmbientIsotopy.final_apply, hΨ_eq 1 m 0,
            ← TauCeti.AmbientIsotopy.final_apply]
          simp [latticeVec_apply]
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
        have hbd_re : x₀ + (k : ℝ) - 1 < (Φ₀.final (Γ (t - (m : ℝ)))).re ∧
            (Φ₀.final (Γ (t - (m : ℝ)))).re < x₀ + (k : ℝ) + 1 := by
          by_cases hU' : Γ (t - (m : ℝ)) ∈ U
          · have hW := hU_W (hΦ₀_maps_U _ hU'); exact ⟨hW.2.2.1, hW.2.2.2⟩
          · rw [TauCeti.AmbientIsotopy.final_apply, hΦ₀_supp 1 _ hU']
            have hnot_ab : t - (m : ℝ) ∉ Icc a b := fun h =>
              hU' (hB_U (TauCeti.subset_filledHull (Or.inl ⟨_, h, rfl⟩)))
            by_cases hlt : t - (m : ℝ) < a
            · exact htail_a_bd _ ⟨htm.1.le, hlt.le⟩
            · exact htail_b_bd _ ⟨by by_contra h; exact hnot_ab ⟨le_of_not_gt hlt, le_of_not_ge h⟩,
                htm.2.le⟩
        rw [hre_eq, hval]
        cases dir
        · simp only [Int.cast_add] at hΦ₀_push ⊢
          exact ⟨by linarith [hΦ₀_push _ htm], by linarith [hbd_re.2]⟩
        · simp only [Int.cast_add] at hΦ₀_push ⊢
          exact ⟨by linarith [hbd_re.1], by linarith [hΦ₀_push _ htm]⟩
      have hΨ_off_oo : ∀ t : ℝ, (∀ m : ℤ, t - (m : ℝ) ∉ Ioo (a - δ) (b + δ)) →
          Ψ.final (Γ t) = Γ t := by
        intro t havoid
        by_cases hex : ∃ p : ℤ × ℤ, Γ t - latticeVec p.1 p.2 ∈ U
        · rcases hex with ⟨⟨m', n'⟩, hmem'⟩
          have hn' : n' = 0 := hno_vert_shift t m' n' hmem'
          subst hn'
          rw [hΨ_shift_Γ t m' hmem', hΦ₀_fix _ (havoid m')]
          have h1 := hΓ_per (t - (m' : ℝ)) m'; rw [sub_add_cancel] at h1; exact h1.symm
        · rw [TauCeti.AmbientIsotopy.final_apply]
          exact hΨ_out 1 (Γ t) (fun m' n' h => hex ⟨(m', n'), h⟩)
      let G' : ℂ ≃ₜ ℂ := G.trans Ψ.finalHomeomorph
      have hG'_apply : ∀ z : ℂ, G' z = Ψ.final (G z) := fun z => by
        rw [Homeomorph.trans_apply, TauCeti.AmbientIsotopy.finalHomeomorph_apply]
      have hG'_eq : IsZ2Equiv G' := fun m n z => by
        rw [hG'_apply, hG'_apply, hG m n z, TauCeti.AmbientIsotopy.final_apply,
          TauCeti.AmbientIsotopy.final_apply, hΨ_eq 1 m n (G z)]
      have hG'_strip' : ∀ t : ℝ, -(1 / 2 : ℝ) < (G' (t : ℂ)).im ∧ (G' (t : ℂ)).im < (1 / 2 : ℝ) :=
        fun t => by rw [hG'_apply]; exact hΨ_strip t
      have hG'_cross_avoid : ∀ (t : ℝ) (j : ℤ), (G' (t : ℂ)).re = x₀ + (j : ℝ) →
          ∀ m : ℤ, t - (m : ℝ) ∉ Icc (a - δ) (b + δ) := by
        intro t j hj m hmem
        by_cases hoo : t - (m : ℝ) ∈ Ioo (a - δ) (b + δ)
        · have h1 := hΨ_on_oo t m hoo
          rw [hG'_apply] at hj
          cases dir
          · simp only [Bool.false_eq_true, ↓reduceIte] at h1
            have hk1 : k + m < j :=
              Int.cast_lt (R := ℝ).mp (by push_cast at h1 ⊢; linarith [h1.1, hj])
            have hk2 : j < k + m + 1 :=
              Int.cast_lt (R := ℝ).mp (by push_cast at h1 ⊢; linarith [h1.2, hj])
            omega
          · simp only [↓reduceIte] at h1
            have hk1 : k + m - 1 < j :=
              Int.cast_lt (R := ℝ).mp (by push_cast at h1 ⊢; linarith [h1.1, hj])
            have hk2 : j < k + m :=
              Int.cast_lt (R := ℝ).mp (by push_cast at h1 ⊢; linarith [h1.2, hj])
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
          have hre_m : (Γ (t - (m : ℝ))).re = x₀ + ((j - m : ℤ) : ℝ) := by
            have h1 := hg_per (t - (m : ℝ)) m; rw [sub_add_cancel] at h1; push_cast; linarith
          have hband_end : x₀ + (k : ℝ) - 1 < (Γ (t - (m : ℝ))).re ∧
              (Γ (t - (m : ℝ))).re < x₀ + (k : ℝ) + 1 ∧
              (Γ (t - (m : ℝ))).re ≠ x₀ + (k : ℝ) := by
            rcases hend with h1 | h1
            · rw [h1]
              have hbd := htail_a_bd (a - δ) ⟨le_rfl, by linarith⟩
              refine ⟨hbd.1, hbd.2, ?_⟩
              cases dir
              · exact (hδa_side (a - δ) ⟨by linarith, by linarith⟩).ne'
              · exact (hδa_side (a - δ) ⟨by linarith, by linarith⟩).ne
            · rw [h1]
              have hbd := htail_b_bd (b + δ) ⟨by linarith, le_rfl⟩
              refine ⟨hbd.1, hbd.2, ?_⟩
              cases dir
              · exact (hδb_side (b + δ) ⟨by linarith, by linarith⟩).ne'
              · exact (hδb_side (b + δ) ⟨by linarith, by linarith⟩).ne
          have hk1 : k - 1 < j - m :=
            Int.cast_lt (R := ℝ).mp (by push_cast at hre_m ⊢; linarith [hband_end.1, hre_m])
          have hk2 : j - m < k + 1 :=
            Int.cast_lt (R := ℝ).mp (by push_cast at hre_m ⊢; linarith [hband_end.2.1, hre_m])
          have hne : j - m ≠ k := fun h => hband_end.2.2 (by rw [hre_m, h])
          omega
      have hG'_trans : ∀ (t : ℝ) (j : ℤ), (G' (t : ℂ)).re = x₀ + (j : ℝ) →
          HasLocalStrictCrossing (fun s : ℝ => (G' (s : ℂ)).re) t (x₀ + (j : ℝ)) := by
        intro t j hj
        have havoid := hG'_cross_avoid t j hj
        obtain ⟨r, hr, hnhd⟩ := exists_nhd_avoid_periodic_Icc havoid
        have hΓ_eq_t : (Γ t).re = x₀ + (j : ℝ) := by
          have h1 := hΨ_off_oo t (fun m hm => havoid m ⟨hm.1.le, hm.2.le⟩)
          rw [hG'_apply] at hj; rw [h1] at hj; exact hj
        exact hasLocalStrictCrossing_of_eqOn hr
          (fun s hs => by rw [hG'_apply]; exact congrArg Complex.re (hΨ_off_oo s (hnhd s hs)))
          (hG_trans t j hΓ_eq_t)
      have hY'_ssub : Y G' ⊂ Y G := by
        refine ssubset_iff_subset_ne.mpr ⟨fun t ht => ?_, fun heq => ?_⟩
        · obtain ⟨ht_Ico, j, hj⟩ := ht
          have havoid := hG'_cross_avoid t j hj
          have h1 := hΨ_off_oo t (fun m hm => havoid m ⟨hm.1.le, hm.2.le⟩)
          rw [hG'_apply] at hj; rw [h1] at hj
          exact ⟨ht_Ico, j, hj⟩
        · have ha_in : a ∈ Y G := ⟨ha_Ico, k, hga⟩
          rw [← heq] at ha_in
          obtain ⟨-, j, hj⟩ := ha_in
          exact hG'_cross_avoid a j hj 0 ⟨by simp; linarith, by simp; linarith⟩
      have hcard_lt : (Y G').ncard < N := hcard ▸ Set.ncard_lt_ncard hY'_ssub hY_fin
      obtain ⟨Φ_rest, hΦ_rest_eq, hΦ_rest_strip, t₁, k₁, ht₁_eq, ht₁_oo⟩ :=
        ih (Y G').ncard hcard_lt G' hG'_eq hG'_strip' hG'_trans rfl
      refine ⟨Ψ.trans Φ_rest, isZ2EquivIsotopy_trans hΨ_eq hΦ_rest_eq, ?_, t₁, k₁, ?_, ?_⟩
      · intro t
        simpa [TauCeti.AmbientIsotopy.final_apply, TauCeti.AmbientIsotopy.trans_apply,
          hG'_apply] using hΦ_rest_strip t
      · simpa [TauCeti.AmbientIsotopy.final_apply, TauCeti.AmbientIsotopy.trans_apply,
          hG'_apply] using ht₁_eq
      · intro t ht
        simpa [TauCeti.AmbientIsotopy.final_apply, TauCeti.AmbientIsotopy.trans_apply,
          hG'_apply] using ht₁_oo t ht


end LowComplexityTorus

end
