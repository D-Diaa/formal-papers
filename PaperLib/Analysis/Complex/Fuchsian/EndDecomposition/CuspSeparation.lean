/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.Fuchsian.EndDecomposition.CoreSeparation

import TauCeti.Analysis.Complex.Fuchsian.Cusp.Datum
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Affine
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Height
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Bounded Disc and Cusp-End Classification of Regular Level Curves

Building on `PaperLib.Analysis.Complex.Fuchsian.EndDecomposition.CoreSeparation`, this module
classifies the complementary components `Ω` of `(closure (coreComponent F c))ᶜ` along regular
level curves `Set.range (flow p)` (`p ∈ frontier (coreComponent F c)`, minimal return time `T > 0`,
deck element `g ∈ Γ` with `flow p T = g • p.1`) in the trivial-deck and parabolic cases:

1. **Case 1 (`g = 1`) — Bounded disc component (`compact_closure_of_return_eq_one`)**:
   `J := UpperHalfPlane.coe '' Set.range (flow p)` is a `C^1` planar Jordan curve,
   `UpperHalfPlane.coe '' coreComponent F c ⊆ (filledHull J)ᶜ`,
   `UpperHalfPlane.coe '' Ω ⊆ filledHull J \ J`, `frontier Ω = Set.range (flow p)`,
   `{h : Γ | h • Ω = Ω} = {1}`, and `IsCompact (closure Ω)`.
2. **Case 2 (`g ≠ 1` parabolic) — Cusp end (`cusp_region_of_isParabolic`)**:
   up to replacing `g` by `g⁻¹`, `s * g₀ * s⁻¹ = upperRightHom w` (`w > 0`); under
   `φ(z) = Complex.exp (2 * π * I * (s • z) / w)`, `J := φ '' Set.range (flow p)` is a `C^1`
   planar Jordan curve enclosing `0`, `φ '' coreComponent F c ⊆ (filledHull J)ᶜ`,
   `φ '' Ω ⊆ filledHull J \ J`, `frontier Ω = Set.range (flow p)`,
   `{h : Γ | h • Ω = Ω} = Subgroup.zpowers g`, and `Ω` contains a horoball `{H < (s • z).im}`
   whose complement in `Ω` is covered by `Subgroup.zpowers g • K_band` for a compact `K_band ⊆ ℍ`.

## Main declarations

* `Fuchsian.compact_closure_of_return_eq_one` — Case 1 (`g = 1`): bounded Jordan disc with
  compact `closure Ω`.
* `Fuchsian.cusp_region_of_isParabolic` — Case 2 (`g ≠ 1` parabolic): cusp `q`-coordinate Jordan
  separation, cyclic stabilizer, horoball inclusion, and compact band decomposition.

## Source correspondence

* Bounded-disc and cusp-end classification of regular level curves for finitely generated discrete
  torsion-free non-abelian Fuchsian groups; combined with the hyperbolic funnel classification in
  `PaperLib.Analysis.Complex.Fuchsian.EndDecomposition.Separation`.
-/

public section

noncomputable section

open Bornology Complex Filter Matrix.ProjectiveSpecialLinearGroup MulAction Set
open TauCeti Topology UpperHalfPlane
open scoped ContDiff MatrixGroups NNReal Pointwise

namespace Fuchsian

/-! ### 1. Case 1 (`g = 1`): Bounded Disc Component with Compact Closure -/

/-- **Case 1 (`g = 1`): Bounded planar Jordan disc with compact closure in `ℍ`.**
When the minimal return time `T > 0` has trivial deck element `g = 1` (`flow p T = p.1`), the
projected curve `J := UpperHalfPlane.coe '' Set.range (flow p)` is a `C^1` planar Jordan curve
such that:
- `UpperHalfPlane.coe '' coreComponent F c ⊆ (filledHull J)ᶜ`;
- `UpperHalfPlane.coe '' Ω ⊆ filledHull J \ J`;
- `frontier Ω = Set.range (flow p)` and `{h : Γ | h • Ω = Ω} = {1}`;
- `closure Ω` is compact in `ℍ`. -/
theorem compact_closure_of_return_eq_one {Γ : Subgroup PSL(2, ℝ)}
    [DiscreteTopology Γ] [Infinite Γ]
    {K_conn : Set ℍ} {F : ℂ → ℝ} {c : ℝ}
    (hF : ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im})
    (hI_K : UpperHalfPlane.I ∈ K_conn)
    (hX_path : IsPathConnected (⋃ g : Γ, g • K_conn))
    (hinv : ∀ (g : Γ) (z : ℍ), F ((g • z : ℍ) : ℂ) = F z)
    (hF_ge1 : ∀ z ∈ ⋃ g : Γ, g • K_conn, 1 ≤ F z) (hc_lt1 : c < 1)
    (hreg : ∀ z : ℍ, F z = c → fderiv ℝ F (z : ℂ) ≠ 0)
    {flow : {z : ℍ // F z = c} → ℝ → ℍ}
    (hflow0 : ∀ p, flow p 0 = p.1)
    (hflowF : ∀ p t, F (flow p t) = c)
    (hflowD : ∀ p t, HasDerivAt (fun s ↦ (flow p s : ℂ)) (levelFlowField F (flow p t)) t)
    (hflow_add : ∀ (p : {z : ℍ // F z = c}) (t₁ t₂ : ℝ) (hFc : F (flow p t₁) = c),
      flow ⟨flow p t₁, hFc⟩ t₂ = flow p (t₁ + t₂))
    (p : {z : ℍ // F z = c}) (hp_fr : p.1 ∈ frontier (coreComponent F c))
    {T : ℝ} (hT_pos : 0 < T)
    (hflow_zpow : ∀ (t : ℝ) (n : ℤ), flow p (t + (n : ℝ) * T) = ((1 : Γ) ^ n) • flow p t)
    (hperiod_inj : ∀ t₁ ∈ Ico (0 : ℝ) T, ∀ t₂ ∈ Ico (0 : ℝ) T, ∀ h : Γ,
      flow p t₁ = h • flow p t₂ → t₁ = t₂ ∧ h = 1)
    (hstab_range : {h : Γ | h • Set.range (flow p) = Set.range (flow p)} =
      (Subgroup.zpowers (1 : Γ) : Set Γ))
    {z₀ : ℍ} (hz₀ : z₀ ∈ (closure (coreComponent F c))ᶜ)
    (hp_Ω : p.1 ∈ frontier (connectedComponentIn (closure (coreComponent F c))ᶜ z₀)) :
    let Ω : Set ℍ := connectedComponentIn (closure (coreComponent F c))ᶜ z₀
    let J : Set ℂ := UpperHalfPlane.coe '' Set.range (flow p)
    IsJordanCurve J ∧
      UpperHalfPlane.coe '' coreComponent F c ⊆ (filledHull J)ᶜ ∧
      UpperHalfPlane.coe '' Ω ⊆ filledHull J \ J ∧
      frontier Ω = Set.range (flow p) ∧
      {h : Γ | h • Ω = Ω} = ({(1 : Γ)} : Set Γ) ∧
      IsCompact (closure Ω) := by
  intro Ω J
  have hI_in_C₀ : UpperHalfPlane.I ∈ coreComponent F c :=
    (iUnion_smul_subset_coreComponent hI_K hX_path hF_ge1 hc_lt1)
      (mem_iUnion.mpr ⟨1, by simpa using hI_K⟩)
  have hI_core : c < F UpperHalfPlane.I := connectedComponentIn_subset _ _ hI_in_C₀
  have hcore_inv_all : ∀ h : Γ, h • coreComponent F c = coreComponent F c :=
    smul_coreComponent hI_K hX_path hinv hF_ge1 hc_lt1
  have hflow_cont : Continuous (flow p) :=
    UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
      (continuous_iff_continuousAt.mpr fun t ↦ (hflowD p t).continuousAt)
  let σ₀ : ℝ → ℂ := fun t ↦ (flow p t : ℂ)
  let J₀ : Set ℂ := σ₀ '' Icc 0 T
  have hJ₀_eq : J₀ = UpperHalfPlane.coe '' Set.range (flow p) := by
    ext w
    constructor
    · rintro ⟨t, -, rfl⟩; exact ⟨flow p t, ⟨t, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      set n : ℤ := ⌊t / T⌋
      let r : ℝ := t - (n : ℝ) * T
      have hr_Ico : r ∈ Ico 0 T := ⟨by
        have := (le_div_iff₀ hT_pos).mp (Int.floor_le (t / T)); dsimp [r]; linarith,
        by have := (div_lt_iff₀ hT_pos).mp (Int.lt_floor_add_one (t / T)); dsimp [r]; linarith⟩
      refine ⟨r, Ico_subset_Icc_self hr_Ico, ?_⟩
      have ht_eq : flow p t = ((1 : Γ) ^ n) • flow p r := by
        have h1 : t = r + (n : ℝ) * T := by dsimp [r]; ring
        rw [h1, hflow_zpow]
      simp [σ₀, ht_eq]
  have hJ₀_compact : IsCompact J₀ :=
    isCompact_Icc.image (UpperHalfPlane.continuous_coe.comp hflow_cont)
  have hJ₀_im_pos : ∀ w ∈ J₀, 0 < w.im := by
    rintro _ ⟨t, _, rfl⟩; exact (flow p t).im_pos
  obtain ⟨m, hm_mem, hm_min⟩ := hJ₀_compact.exists_isMinOn
    ⟨σ₀ 0, ⟨0, ⟨le_rfl, hT_pos.le⟩, rfl⟩⟩ Complex.continuous_im.continuousOn
  have hm_pos : 0 < m.im := hJ₀_im_pos m hm_mem
  have hJ₀_im_ge : ∀ w ∈ J₀, m.im ≤ w.im := fun w hw ↦ hm_min hw
  have hhull_bdd : IsBounded (filledHull J₀) := isBounded_filledHull.mpr hJ₀_compact.isBounded
  obtain ⟨R_hull, -, hhull_sub⟩ :
      ∃ R > (0 : ℝ), filledHull J₀ ⊆ Metric.closedBall 0 R := by
    obtain ⟨R₀, hR₀⟩ := hhull_bdd.subset_closedBall 0
    refine ⟨max R₀ 1, by positivity,
      hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩
  have him_outside : ∀ w : ℂ, w.im < m.im → w ∉ filledHull J₀ := by
    intro w hw_im hw_hull
    let H_low : Set ℂ := {ζ : ℂ | ζ.im < m.im}
    have hH_conv : Convex ℝ H_low := by
      have him_lin : H_low = Complex.imCLM ⁻¹' Iio m.im := rfl
      rw [him_lin]
      exact (convex_Iio m.im).linear_preimage Complex.imCLM.toLinearMap
    have hH_disj : H_low ⊆ J₀ᶜ := fun ζ (hζ : ζ.im < m.im) hJ ↦
      not_lt_of_ge (hJ₀_im_ge ζ hJ) hζ
    have hH_sub_comp : H_low ⊆ connectedComponentIn J₀ᶜ w :=
      hH_conv.isPreconnected.subset_connectedComponentIn hw_im hH_disj
    have hw_bdd : IsBounded H_low := (mem_filledHull_iff.mp hw_hull).subset hH_sub_comp
    obtain ⟨R, hR⟩ := hw_bdd.subset_closedBall 0
    let n : ℕ := ⌈R⌉₊ + 1
    have hpt_mem : (-(n : ℝ) : ℂ) * Complex.I ∈ H_low := by
      change ((-(n : ℝ) : ℂ) * Complex.I).im < m.im
      simp only [Complex.mul_im, Complex.neg_re, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.neg_im, Complex.ofReal_im, neg_zero, Complex.I_re, mul_zero, add_zero]
      linarith [hm_pos, Nat.cast_nonneg (α := ℝ) n]
    have hnorm : ‖(-(n : ℝ) : ℂ) * Complex.I‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hpt_mem
    have hnorm_eq : ‖(-(n : ℝ) : ℂ) * Complex.I‖ = (n : ℝ) := by
      rw [norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_real, Real.norm_natCast]
    rw [hnorm_eq] at hnorm
    have hn_gt : R < (n : ℝ) := by
      have : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
      have : (⌈R⌉₊ : ℝ) + 1 = (n : ℝ) := by push_cast [n]; rfl
      linarith
    linarith
  have hout : ∃ w_out ∈ coreComponent F c,
      id (((1 : PSL(2, ℝ)) • w_out : ℍ) : ℂ) ∉
        filledHull ((fun t ↦ id (((1 : PSL(2, ℝ)) • flow p t : ℍ) : ℂ)) '' Icc 0 T) := by
    let K_box : Set ℍ := {z : ℍ | z.re ∈ Icc (-R_hull) R_hull ∧ z.im ∈ Icc m.im R_hull}
    have hK_compact : IsCompact K_box :=
      TauCeti.UpperHalfPlane.isCompact_setOf_re_mem_Icc_im_mem_Icc hm_pos
    have hfin : {h : Γ | (h • ({UpperHalfPlane.I} : Set ℍ) ∩ K_box).Nonempty}.Finite :=
      ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) isCompact_singleton
        hK_compact
    obtain ⟨h, hh_not⟩ : ∃ h : Γ, h • UpperHalfPlane.I ∉ K_box := by
      by_contra hall
      push Not at hall
      have huniv :
          (Set.univ : Set Γ) ⊆ {h : Γ | (h • ({UpperHalfPlane.I} : Set ℍ) ∩ K_box).Nonempty} :=
        fun h _ ↦ ⟨h • UpperHalfPlane.I, ⟨UpperHalfPlane.I, rfl, rfl⟩, hall h⟩
      exact Set.infinite_univ (hfin.subset huniv)
    have hh_C₀ : h • UpperHalfPlane.I ∈ coreComponent F c := by
      rw [← hcore_inv_all h]
      exact ⟨UpperHalfPlane.I, hI_in_C₀, rfl⟩
    refine ⟨h • UpperHalfPlane.I, hh_C₀, fun hmem ↦ ?_⟩
    have hmem' : ((h • UpperHalfPlane.I : ℍ) : ℂ) ∈ filledHull J₀ := by
      simpa [id, one_smul, J₀, σ₀] using hmem
    have hcb := Metric.mem_closedBall.mp (hhull_sub hmem')
    rw [dist_zero_right] at hcb
    have him_ge : m.im ≤ (h • UpperHalfPlane.I).im := by
      by_contra hlt
      exact him_outside _ (not_le.mp hlt) hmem'
    have hre_abs : |(h • UpperHalfPlane.I).re| ≤ R_hull := by
      simpa [UpperHalfPlane.coe_re] using (Complex.abs_re_le_norm _).trans hcb
    have him_le : (h • UpperHalfPlane.I).im ≤ R_hull := by
      have h1 : |(h • UpperHalfPlane.I).im| ≤ R_hull := by
        simpa [UpperHalfPlane.coe_im] using (Complex.abs_im_le_norm _).trans hcb
      exact (abs_le.mp h1).2
    exact hh_not ⟨abs_le.mp hre_abs, ⟨him_ge, him_le⟩⟩
  have hsep := planar_jordan_separation_of_holomorphic_proj hF hI_core hreg hflow0 hflowF hflowD
    hflow_add p hp_fr hT_pos hflow_zpow hperiod_inj (fun n ↦ hcore_inv_all ((1 : Γ) ^ n))
    hz₀ hp_Ω (s := (1 : PSL(2, ℝ))) (G := id) differentiableOn_id
    (fun ζ _ ↦ by simp) (fun z₁ z₂ ↦ by
      simp only [id, one_smul, UpperHalfPlane.coe_inj]
      constructor
      · intro h; exact ⟨0, by simp [h]⟩
      · rintro ⟨n, rfl⟩; simp) hout
  rcases hsep with ⟨-, hJ_jordan, hC₀_out, hΩ_in, hfrΩ_eq, -⟩
  have hJ_eq : (fun t ↦ id (((1 : PSL(2, ℝ)) • flow p t : ℍ) : ℂ)) '' Icc 0 T = J := by
    simpa [id, one_smul] using hJ₀_eq
  rw [hJ_eq] at hJ_jordan hC₀_out hΩ_in
  have hC₀_out' : UpperHalfPlane.coe '' coreComponent F c ⊆ (filledHull J)ᶜ := by
    simpa [id, one_smul] using hC₀_out
  have hΩ_in' : UpperHalfPlane.coe '' Ω ⊆ filledHull J \ J := by
    simpa [id, one_smul] using hΩ_in
  have hstab_Ω : {h : Γ | h • Ω = Ω} = ({(1 : Γ)} : Set Γ) := by
    rw [stabilizer_compl_component_eq_zpowers hF hreg hflow0 hflowF hflowD hflow_add
      p hp_fr hz₀ hp_Ω hcore_inv_all hstab_range hfrΩ_eq]
    ext h; simp
  have hclΩ_compact : IsCompact (closure Ω) := by
    let K_box : Set ℍ := {z : ℍ | z.re ∈ Icc (-R_hull) R_hull ∧ z.im ∈ Icc m.im R_hull}
    have hK_compact : IsCompact K_box :=
      TauCeti.UpperHalfPlane.isCompact_setOf_re_mem_Icc_im_mem_Icc hm_pos
    have hΩ_sub_box : Ω ⊆ K_box := by
      intro z hzΩ
      have hz_hull : (z : ℂ) ∈ filledHull J := (hΩ_in' ⟨z, hzΩ, rfl⟩).1
      have hz_hull₀ : (z : ℂ) ∈ filledHull J₀ := by rwa [hJ₀_eq]
      have hcb : ‖(z : ℂ)‖ ≤ R_hull := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hhull_sub hz_hull₀
      have him_ge : m.im ≤ z.im := by
        by_contra hlt
        exact him_outside (z : ℂ) (not_le.mp hlt) hz_hull₀
      have hre_abs : |z.re| ≤ R_hull := by
        simpa [UpperHalfPlane.coe_re] using (Complex.abs_re_le_norm _).trans hcb
      have him_le : z.im ≤ R_hull := by
        have h1 : |z.im| ≤ R_hull := by
          simpa [UpperHalfPlane.coe_im] using (Complex.abs_im_le_norm _).trans hcb
        exact (abs_le.mp h1).2
      exact ⟨abs_le.mp hre_abs, ⟨him_ge, him_le⟩⟩
    exact hK_compact.of_isClosed_subset isClosed_closure
      (closure_minimal hΩ_sub_box hK_compact.isClosed)
  exact ⟨hJ_jordan, hC₀_out', hΩ_in', hfrΩ_eq, hstab_Ω, hclΩ_compact⟩

/-! ### 2. Case 2 (`g ≠ 1` Parabolic): Cusp End and Horoball Decomposition -/

/-- **Case 2 (`g ≠ 1` parabolic): Cusp `q`-coordinate Jordan separation and horoball
decomposition.**
For a parabolic minimal-return deck element `g ∈ Γ` (`flow p T = g • p.1`), there exist
`g₀ ∈ {g, g⁻¹}`, `s : PSL(2, ℝ)`, and `w > 0` with `s * (g₀ : PSL(2, ℝ)) * s⁻¹ = upperRightHom w`
such that under `φ z := Complex.exp (2 * π * I * (s • z) / w)`:
- `J := φ '' Set.range (flow p)` is a `C^1` planar Jordan curve with `0 ∈ filledHull J \ J`;
- `φ '' coreComponent F c ⊆ (filledHull J)ᶜ` and `φ '' Ω ⊆ filledHull J \ J`;
- `frontier Ω = Set.range (flow p)` and `{h : Γ | h • Ω = Ω} = Subgroup.zpowers g`;
- there exist `H > 0` and compact `K_band ⊆ ℍ` with `{z : ℍ | H < (s • z).im} ⊆ Ω` and every
  `z ∈ Ω` satisfying `H < (s • z).im ∨ ∃ n : ℤ, (g ^ n) • z ∈ K_band`. -/
theorem cusp_region_of_isParabolic {Γ : Subgroup PSL(2, ℝ)}
    [DiscreteTopology Γ] (h_nonab : ∃ a b : Γ, ¬ Commute a b)
    {K_conn : Set ℍ} {F : ℂ → ℝ} {c : ℝ}
    (hF : ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im})
    (hI_K : UpperHalfPlane.I ∈ K_conn)
    (hX_path : IsPathConnected (⋃ g : Γ, g • K_conn))
    (hinv : ∀ (g : Γ) (z : ℍ), F ((g • z : ℍ) : ℂ) = F z)
    (hF_ge1 : ∀ z ∈ ⋃ g : Γ, g • K_conn, 1 ≤ F z) (hc_lt1 : c < 1)
    (hreg : ∀ z : ℍ, F z = c → fderiv ℝ F (z : ℂ) ≠ 0)
    {flow : {z : ℍ // F z = c} → ℝ → ℍ}
    (hflow0 : ∀ p, flow p 0 = p.1)
    (hflowF : ∀ p t, F (flow p t) = c)
    (hflowD : ∀ p t, HasDerivAt (fun s ↦ (flow p s : ℂ)) (levelFlowField F (flow p t)) t)
    (hflow_add : ∀ (p : {z : ℍ // F z = c}) (t₁ t₂ : ℝ) (hFc : F (flow p t₁) = c),
      flow ⟨flow p t₁, hFc⟩ t₂ = flow p (t₁ + t₂))
    (p : {z : ℍ // F z = c}) (hp_fr : p.1 ∈ frontier (coreComponent F c))
    {T : ℝ} {g : Γ} (hT_pos : 0 < T) (hg_par : IsParabolic (g : PSL(2, ℝ)))
    (hflow_zpow : ∀ (t : ℝ) (n : ℤ), flow p (t + (n : ℝ) * T) = (g ^ n) • flow p t)
    (hperiod_inj : ∀ t₁ ∈ Ico (0 : ℝ) T, ∀ t₂ ∈ Ico (0 : ℝ) T, ∀ h : Γ,
      flow p t₁ = h • flow p t₂ → t₁ = t₂ ∧ h = 1)
    (hstab_range : {h : Γ | h • Set.range (flow p) = Set.range (flow p)} =
      (Subgroup.zpowers g : Set Γ))
    {z₀ : ℍ} (hz₀ : z₀ ∈ (closure (coreComponent F c))ᶜ)
    (hp_Ω : p.1 ∈ frontier (connectedComponentIn (closure (coreComponent F c))ᶜ z₀)) :
    ∃ (g₀ : Γ) (s : PSL(2, ℝ)) (w : ℝ),
      (g₀ = g ∨ g₀ = g⁻¹) ∧ 0 < w ∧
      s * (g₀ : PSL(2, ℝ)) * s⁻¹ = upperRightHom w ∧
      let Ω : Set ℍ := connectedComponentIn (closure (coreComponent F c))ᶜ z₀
      let φ : ℍ → ℂ := fun z ↦ Complex.exp (2 * Real.pi * Complex.I * ((s • z : ℍ) : ℂ) / w)
      let J : Set ℂ := φ '' Set.range (flow p)
      IsJordanCurve J ∧
        (0 : ℂ) ∈ filledHull J \ J ∧
        φ '' coreComponent F c ⊆ (filledHull J)ᶜ ∧
        φ '' Ω ⊆ filledHull J \ J ∧
        frontier Ω = Set.range (flow p) ∧
        {h : Γ | h • Ω = Ω} = (Subgroup.zpowers g : Set Γ) ∧
        ∃ (H : ℝ) (K_band : Set ℍ), 0 < H ∧ IsCompact K_band ∧
          {z : ℍ | H < (s • z).im} ⊆ Ω ∧
          ∀ z ∈ Ω, H < (s • z).im ∨ ∃ n : ℤ, (g ^ n) • z ∈ K_band := by
  obtain ⟨g₀, s, w, hg₀_or, hw_pos, hconj⟩ :=
    exists_conj_upperRightHom_pos_of_isParabolic hg_par
  have hI_in_C₀ : UpperHalfPlane.I ∈ coreComponent F c :=
    (iUnion_smul_subset_coreComponent hI_K hX_path hF_ge1 hc_lt1)
      (mem_iUnion.mpr ⟨1, by simpa using hI_K⟩)
  have hI_core : c < F UpperHalfPlane.I := connectedComponentIn_subset _ _ hI_in_C₀
  have hcore_inv_all : ∀ h : Γ, h • coreComponent F c = coreComponent F c :=
    smul_coreComponent hI_K hX_path hinv hF_ge1 hc_lt1
  let G : ℂ → ℂ := fun ζ ↦ Complex.exp (2 * Real.pi * Complex.I * ζ / w)
  let Φ : ℍ → ℂ := fun z ↦ G ((s • z : ℍ) : ℂ)
  have hG_deriv : ∀ ζ : ℂ,
      HasDerivAt G (G ζ * (2 * Real.pi * Complex.I / w)) ζ := by
    intro ζ
    have hlin : HasDerivAt (fun u : ℂ ↦ 2 * Real.pi * Complex.I * u / w)
        (2 * Real.pi * Complex.I / w) ζ := by
      have h1 : (fun u : ℂ ↦ 2 * Real.pi * Complex.I * u / w) =
          fun u : ℂ ↦ (2 * Real.pi * Complex.I / w) * u := by ext u; ring
      rw [h1]
      simpa using (hasDerivAt_id ζ).const_mul (2 * Real.pi * Complex.I / w)
    exact hlin.cexp
  have hG_diff : DifferentiableOn ℂ G {ζ : ℂ | 0 < ζ.im} :=
    fun ζ _ ↦ (hG_deriv ζ).differentiableAt.differentiableWithinAt
  have hG_deriv_ne : ∀ ζ : ℂ, 0 < ζ.im → deriv G ζ ≠ 0 := by
    intro ζ _
    rw [(hG_deriv ζ).deriv]
    have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    exact mul_ne_zero (Complex.exp_ne_zero _)
      (div_ne_zero h2piI (Complex.ofReal_ne_zero.mpr hw_pos.ne'))
  have hsg₀_zpow : ∀ (n : ℤ) (z : ℍ),
      ((s • ((g₀ ^ n) • z) : ℍ) : ℂ) = ((s • z : ℍ) : ℂ) + ((n : ℝ) * w : ℂ) := by
    intro n z
    have hpow : s * ((g₀ ^ n : Γ) : PSL(2, ℝ)) * s⁻¹ = upperRightHom ((n : ℝ) * w) := by
      rw [Subgroup.coe_zpow]
      have hm := congrArg (fun x ↦ x ^ n) hconj
      have hconj_pow : (s * (g₀ : PSL(2, ℝ)) * s⁻¹) ^ n =
          s * (g₀ : PSL(2, ℝ)) ^ n * s⁻¹ :=
        ((MulAut.conj s).toMonoidHom.map_zpow (g₀ : PSL(2, ℝ)) n).symm
      rw [hconj_pow] at hm
      rw [hm, ← AddChar.map_zsmul_eq_zpow upperRightHom n w, zsmul_eq_mul]
    have hsmul : s • ((g₀ ^ n) • z) = upperRightHom ((n : ℝ) * w) • (s • z) := by
      calc s • ((g₀ ^ n) • z) = (s * ((g₀ ^ n : Γ) : PSL(2, ℝ)) * s⁻¹) • (s • z) := by
            simp [mul_smul, Subgroup.smul_def]
        _ = upperRightHom ((n : ℝ) * w) • (s • z) := by rw [hpow]
    rw [hsmul, upperRightHom_smul, UpperHalfPlane.coe_vadd]
    push_cast; ring
  have hΦ_eq_iff : ∀ z₁ z₂ : ℍ, Φ z₁ = Φ z₂ ↔ ∃ n : ℤ, z₁ = (g ^ n) • z₂ := by
    have h1 : ∀ z₁ z₂ : ℍ, Φ z₁ = Φ z₂ ↔ ∃ n : ℤ, z₁ = (g₀ ^ n) • z₂ := by
      intro z₁ z₂
      simp only [Φ, G, Complex.exp_eq_exp_iff_exists_int]
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hwC : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
      constructor
      · rintro ⟨n, hn⟩
        refine ⟨n, (MulAction.injective s) (UpperHalfPlane.coe_injective ?_)⟩
        rw [hsg₀_zpow]
        have hmul := congrArg (fun u ↦ u * (w : ℂ) / (2 * Real.pi * Complex.I)) hn
        have hstep : ((s • z₁ : ℍ) : ℂ) = ((s • z₂ : ℍ) : ℂ) + (n : ℂ) * (w : ℂ) := by
          field_simp [h2piI, hwC] at hmul
          linear_combination hmul
        simpa using hstep
      · rintro ⟨n, rfl⟩
        refine ⟨n, ?_⟩
        rw [hsg₀_zpow]
        push_cast
        field_simp [hwC]
    intro z₁ z₂
    rw [h1]
    rcases hg₀_or with rfl | rfl
    · exact Iff.rfl
    · constructor
      · rintro ⟨n, rfl⟩; exact ⟨-n, by simp [zpow_neg]⟩
      · rintro ⟨n, rfl⟩; exact ⟨-n, by simp [zpow_neg]⟩
  -- Winding number of `σ(t) = Φ (flow p t)` around `0` is `±1`, so `0 ∈ filledHull J₀ \ J₀`.
  have hflow_cont : Continuous (flow p) :=
    UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
      (continuous_iff_continuousAt.mpr fun t ↦ (hflowD p t).continuousAt)
  let L : ℝ → ℂ := fun t ↦ 2 * Real.pi * Complex.I * ((s • flow p t : ℍ) : ℂ) / w
  let L' : ℝ → ℂ := fun t ↦ 2 * Real.pi * Complex.I *
    (smulDeriv s (flow p t) * levelFlowField F (flow p t : ℂ)) / w
  have hL_deriv : ∀ t, HasDerivAt L (L' t) t := by
    intro t
    have h1 : HasDerivAt (fun u ↦ ((s • flow p u : ℍ) : ℂ))
        (smulDeriv s (flow p t) * levelFlowField F (flow p t : ℂ)) t := by
      have hcomp := (hasStrictDerivAt_coe_smul s (flow p t)).hasDerivAt.comp t (hflowD p t)
      refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
      simp [UpperHalfPlane.ofComplex_apply]
    exact (h1.const_mul (2 * Real.pi * Complex.I)).div_const (w : ℂ)
  have hL'_cont : Continuous L' :=
    (continuous_const.mul (((continuous_smulDeriv s).comp hflow_cont).mul
      (continuous_levelFlowField_comp_flow hF hreg hflowF hflowD p))).div_const _
  have hL_per : ∃ k : ℤ, (k = 1 ∨ k = -1) ∧
      L T = L 0 + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    have hT : flow p T = (g ^ (1 : ℤ)) • flow p 0 := by simpa using hflow_zpow 0 1
    have hwC : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
    rcases hg₀_or with rfl | rfl
    · refine ⟨1, Or.inl rfl, ?_⟩
      simp only [L, hT, hsg₀_zpow 1 (flow p 0)]
      push_cast
      field_simp [hwC]
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have hT' : flow p T = ((g⁻¹ : Γ) ^ (-1 : ℤ)) • flow p 0 := by
        simpa [zpow_neg] using hT
      simp only [L, hT', hsg₀_zpow (-1) (flow p 0)]
      push_cast
      field_simp [hwC]
  obtain ⟨k_per, hk_or, hL_per_eq⟩ := hL_per
  let σ : ℝ → ℂ := fun t ↦ Φ (flow p t)
  let J₀ : Set ℂ := σ '' Icc 0 T
  have h0_mem : (0 : ℂ) ∈ filledHull J₀ \ J₀ :=
    zero_mem_filledHull_exp_of_period hT_pos hL_deriv hL'_cont hk_or hL_per_eq
  have hσ_cont : Continuous σ :=
    (Complex.continuous_exp.comp (((continuous_const.mul (UpperHalfPlane.continuous_coe.comp
      (continuous_const_smul s))).div_const _))).comp hflow_cont
  have hJ₀_comp : IsCompact J₀ := isCompact_Icc.image hσ_cont
  have hnorm_Φ : ∀ z : ℍ, ‖Φ z‖ = Real.exp (-2 * Real.pi * (s • z).im / w) := by
    intro z
    rw [show Φ z = Complex.exp (2 * Real.pi * Complex.I * ((s • z : ℍ) : ℂ) / w) from rfl,
      Complex.norm_exp]
    congr 1
    simp [Complex.div_ofReal_re]
  have hΦ_lt_one : ∀ z : ℍ, ‖Φ z‖ < 1 := fun z ↦ by
    rw [hnorm_Φ, Real.exp_lt_one_iff]
    have hneg : -2 * Real.pi * (s • z).im < 0 := by
      have := mul_pos Real.two_pi_pos (s • z).im_pos; linarith
    exact div_neg_of_neg_of_pos hneg hw_pos
  have hJ₀_sub_ball : J₀ ⊆ Metric.ball (0 : ℂ) 1 := by
    rintro _ ⟨t, _, rfl⟩
    simpa [Metric.mem_ball, dist_zero_right] using hΦ_lt_one (flow p t)
  obtain ⟨r_max, hr_max_pos, hr_max_lt1, hhull_sub_cb⟩ :=
    filledHull_subset_closedBall_lt_of_subset_ball hJ₀_comp zero_lt_one hJ₀_sub_ball
  -- Non-abelianness of `Γ` gives `h ∈ Γ` not fixing `parabolicFixedPoint g₀`, so
  -- `(s • (h * g₀ ^ n) • I).im → 0` and `‖Φ ((h * g₀ ^ n) • I)‖ → 1 > r_max`.
  have hout : ∃ w_out ∈ coreComponent F c, Φ w_out ∉ filledHull J₀ := by
    have hg₀_par : IsParabolic (g₀ : PSL(2, ℝ)) := by
      rcases hg₀_or with rfl | rfl
      · exact hg_par
      · exact hg_par.inv
    let c_cusp : OnePoint ℝ := Matrix.ProjectiveSpecialLinearGroup.parabolicFixedPoint
      (g₀ : PSL(2, ℝ))
    have hc_cusp_smul : s • c_cusp = OnePoint.infty := by
      have hpar_w : IsParabolic (upperRightHom w : PSL(2, ℝ)) :=
        isParabolic_upperRightHom_iff.mpr hw_pos.ne'
      have hfix : (upperRightHom w : PSL(2, ℝ)) • (s • c_cusp) = s • c_cusp := by
        rw [← hconj, mul_smul, mul_smul, inv_smul_smul]
        exact congrArg (s • ·) hg₀_par.smul_parabolicFixedPoint
      rw [hpar_w.smul_eq_self_iff, parabolicFixedPoint_upperRightHom] at hfix
      exact hfix
    obtain ⟨h, hh_not_fix⟩ : ∃ h : Γ, (h : PSL(2, ℝ)) • c_cusp ≠ c_cusp := by
      by_contra hall
      push Not at hall
      obtain ⟨a, b, hab⟩ := h_nonab
      obtain ⟨D, hD⟩ := (Subgroup.isCuspPoint_iff_exists_parabolicFixedPoint_eq.mpr
        ⟨g₀, hg₀_par, rfl⟩).exists_cuspDatum_cusp_eq
      obtain ⟨ma, hma⟩ := (D.mem_stabilizer_iff (g := a)).mp
        (mem_stabilizer_iff.mpr (by rw [hD]; exact hall a))
      obtain ⟨mb, hmb⟩ := (D.mem_stabilizer_iff (g := b)).mp
        (mem_stabilizer_iff.mpr (by rw [hD]; exact hall b))
      exact hab (hma ▸ hmb ▸ Commute.zpow_zpow_self D.generator ma mb)
    let k : PSL(2, ℝ) := s * (h : PSL(2, ℝ)) * s⁻¹
    have hk_not_infty : k • (OnePoint.infty : OnePoint ℝ) ≠ OnePoint.infty := by
      intro hfix
      apply hh_not_fix
      have h1 : s • ((h : PSL(2, ℝ)) • c_cusp) = s • c_cusp := by
        calc s • ((h : PSL(2, ℝ)) • c_cusp) = k • (s • c_cusp) := by
              simp [k, mul_smul]
          _ = k • OnePoint.infty := by rw [hc_cusp_smul]
          _ = OnePoint.infty := hfix
          _ = s • c_cusp := hc_cusp_smul.symm
      exact MulAction.injective s h1
    obtain ⟨ξ, hξ⟩ := TauCeti.UpperHalfPlane.exists_smul_coe_eq_infty hk_not_infty
    obtain ⟨c₀, hc₀_pos, hk_im⟩ :=
      TauCeti.UpperHalfPlane.exists_im_smul_eq_div_of_smul_coe_eq_infty hξ
    let τ : ℍ := s • UpperHalfPlane.I
    have htend : Tendsto (fun n : ℕ ↦ (s • ((h * g₀ ^ (n : ℤ)) • UpperHalfPlane.I)).im)
        atTop (nhds 0) := by
      have hstep : ∀ n : ℕ, (s • ((h * g₀ ^ (n : ℤ)) • UpperHalfPlane.I)).im =
          τ.im / (c₀ * Complex.normSq (((τ : ℂ) + ((n : ℝ) * w : ℂ)) - ξ)) := by
        intro n
        have h1 : s • ((h * g₀ ^ (n : ℤ)) • UpperHalfPlane.I) =
            k • (s • ((g₀ ^ (n : ℤ)) • UpperHalfPlane.I)) := by
          simp [k, mul_smul, Subgroup.smul_def]
        have h2 : ((s • ((g₀ ^ (n : ℤ)) • UpperHalfPlane.I) : ℍ) : ℂ) =
            (τ : ℂ) + ((n : ℝ) * w : ℂ) := hsg₀_zpow (n : ℤ) UpperHalfPlane.I
        have him_eq : (s • ((g₀ ^ (n : ℤ)) • UpperHalfPlane.I)).im = τ.im := by
          rw [← UpperHalfPlane.coe_im, h2]; simp
        rw [h1, hk_im, h2, him_eq]
      simp_rw [hstep]
      have hnormSq_atTop : Tendsto (fun n : ℕ ↦
          c₀ * Complex.normSq (((τ : ℂ) + ((n : ℝ) * w : ℂ)) - ξ)) atTop atTop := by
        refine Tendsto.const_mul_atTop hc₀_pos ?_
        have hre_atTop : Tendsto (fun n : ℕ ↦ (τ.re + (n : ℝ) * w - ξ) ^ 2) atTop atTop := by
          have hlin : Tendsto (fun n : ℕ ↦ τ.re + (n : ℝ) * w - ξ) atTop atTop := by
            have hn : Tendsto (fun n : ℕ ↦ (n : ℝ) * w) atTop atTop :=
              tendsto_natCast_atTop_atTop.atTop_mul_const hw_pos
            have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) * w + (τ.re - ξ)) atTop atTop :=
              hn.atTop_add tendsto_const_nhds
            exact hadd.congr fun n ↦ by ring
          exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlin
        refine tendsto_atTop_mono (fun n ↦ ?_) hre_atTop
        rw [Complex.normSq_apply]
        have hre_eq : (((τ : ℂ) + ((n : ℝ) * w : ℂ)) - ξ).re = τ.re + (n : ℝ) * w - ξ := by
          simp
        rw [hre_eq]
        nlinarith [mul_self_nonneg (((τ : ℂ) + ((n : ℝ) * w : ℂ)) - ξ).im]
      exact tendsto_const_nhds.div_atTop hnormSq_atTop
    have hnorm_tend : Tendsto (fun n : ℕ ↦ ‖Φ ((h * g₀ ^ (n : ℤ)) • UpperHalfPlane.I)‖)
        atTop (nhds 1) := by
      have hexp : ∀ n : ℕ, ‖Φ ((h * g₀ ^ (n : ℤ)) • UpperHalfPlane.I)‖ =
          Real.exp (-2 * Real.pi * (s • ((h * g₀ ^ (n : ℤ)) • UpperHalfPlane.I)).im / w) :=
        fun n ↦ hnorm_Φ _
      simp_rw [hexp]
      have harg : Tendsto (fun n : ℕ ↦
          -2 * Real.pi * (s • ((h * g₀ ^ (n : ℤ)) • UpperHalfPlane.I)).im / w) atTop (nhds 0) := by
        simpa using ((htend.const_mul (-2 * Real.pi)).div_const w)
      have hcomp := Real.continuous_exp.continuousAt.tendsto.comp harg
      simpa [Function.comp_def] using hcomp
    obtain ⟨N, hN⟩ := (hnorm_tend.eventually (lt_mem_nhds hr_max_lt1)).exists
    refine ⟨(h * g₀ ^ (N : ℤ)) • UpperHalfPlane.I, ?_, fun hmem ↦ ?_⟩
    · rw [← hcore_inv_all (h * g₀ ^ (N : ℤ))]
      exact ⟨UpperHalfPlane.I, hI_in_C₀, rfl⟩
    · have hcb := Metric.mem_closedBall.mp (hhull_sub_cb hmem)
      rw [dist_zero_right] at hcb
      linarith
  -- Invoke the master projection-separation theorem.
  have hsep := planar_jordan_separation_of_holomorphic_proj hF hI_core hreg hflow0 hflowF hflowD
    hflow_add p hp_fr hT_pos hflow_zpow hperiod_inj (fun n ↦ hcore_inv_all (g ^ n))
    hz₀ hp_Ω hG_diff hG_deriv_ne hΦ_eq_iff hout
  rcases hsep with ⟨hJ_eq, hJ_jordan, hC₀_out, hΩ_in, hfrΩ_eq, -⟩
  let J : Set ℂ := Φ '' Set.range (flow p)
  have hJ_eq' : J₀ = J := hJ_eq
  have h0_mem_J : (0 : ℂ) ∈ filledHull J \ J := hJ_eq' ▸ h0_mem
  have hJ_jordan' : IsJordanCurve J := hJ_eq' ▸ hJ_jordan
  have hC₀_out' : Φ '' coreComponent F c ⊆ (filledHull J)ᶜ := hJ_eq' ▸ hC₀_out
  have hΩ_in' : Φ '' connectedComponentIn (closure (coreComponent F c))ᶜ z₀ ⊆ filledHull J \ J :=
    hJ_eq' ▸ hΩ_in
  have hstab_Ω : {h : Γ | h • connectedComponentIn (closure (coreComponent F c))ᶜ z₀ =
      connectedComponentIn (closure (coreComponent F c))ᶜ z₀} = (Subgroup.zpowers g : Set Γ) :=
    stabilizer_compl_component_eq_zpowers hF hreg hflow0 hflowF hflowD hflow_add
      p hp_fr hz₀ hp_Ω hcore_inv_all hstab_range hfrΩ_eq
  have hΩ_zpow : ∀ n : ℤ, (g ^ n) • connectedComponentIn (closure (coreComponent F c))ᶜ z₀ =
      connectedComponentIn (closure (coreComponent F c))ᶜ z₀ := by
    intro n
    have hn : g ^ n ∈ {h : Γ | h • connectedComponentIn (closure (coreComponent F c))ᶜ z₀ =
        connectedComponentIn (closure (coreComponent F c))ᶜ z₀} := by
      rw [hstab_Ω]; exact Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩
    exact hn
  -- Identify `Ω = Φ ⁻¹' (filledHull J \ J)`.
  have hrange_Φ : Set.range Φ = Metric.ball (0 : ℂ) 1 \ ({0} : Set ℂ) := by
    ext ζ
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨by simpa [Metric.mem_ball, dist_zero_right] using hΦ_lt_one z,
        by simp [Φ, G, Complex.exp_ne_zero]⟩
    · rintro ⟨hball, hne0⟩
      have hnorm_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr (by simpa using hne0)
      have hnorm_lt1 : ‖ζ‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hball
      have hlog_neg : Real.log ‖ζ‖ < 0 := Real.log_neg hnorm_pos hnorm_lt1
      let τℂ : ℂ := ((w : ℂ) * Complex.log ζ) / (2 * Real.pi * Complex.I)
      have hτ_im : 0 < τℂ.im := by
        have h1 : τℂ.im = -w * Real.log ‖ζ‖ / (2 * Real.pi) := by
          have hI : (2 * Real.pi * Complex.I)⁻¹ = ((-(1 / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I := by
            have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
            push_cast
            field_simp [hpi]
            rw [Complex.I_sq]; ring
          rw [show τℂ = (w : ℂ) * Complex.log ζ * (2 * Real.pi * Complex.I)⁻¹
            from div_eq_mul_inv _ _, hI]
          simp [Complex.log_re]
          ring
        rw [h1]
        have hnum : 0 < -w * Real.log ‖ζ‖ :=
          mul_pos_of_neg_of_neg (neg_neg_iff_pos.mpr hw_pos) hlog_neg
        exact div_pos hnum Real.two_pi_pos
      refine ⟨s⁻¹ • (⟨τℂ, hτ_im⟩ : ℍ), ?_⟩
      simp only [Φ, G, smul_inv_smul, UpperHalfPlane.coe_mk]
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hwC : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
      have hexp_arg : 2 * Real.pi * Complex.I * τℂ / w = Complex.log ζ := by
        dsimp [τℂ]; field_simp [h2piI, hwC]
      rw [hexp_arg, Complex.exp_log (by simpa using hne0)]
  have hhull_sub_ball : filledHull J ⊆ Metric.ball (0 : ℂ) 1 := by
    intro ζ hζ
    rw [← hJ_eq'] at hζ
    have hcb := hhull_sub_cb hζ
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hcb) hr_max_lt1
  obtain ⟨r_min, hr_min_pos, hr_min_sub⟩ := ball_subset_filledHull_sdiff_of_zero_mem
    (hJ_eq' ▸ hJ₀_comp) h0_mem_J (r₁ := 0) le_rfl
    (fun ζ hζ ↦ norm_pos_iff.mpr fun h0 ↦ h0_mem_J.2 (h0 ▸ hζ))
  have hD_sdiff_0_conn : IsConnected ((filledHull J \ J) ∩ Set.range Φ) := by
    have heq : (filledHull J \ J) ∩ Set.range Φ = (filledHull J \ J) \ ({0} : Set ℂ) := by
      ext ζ
      simp only [mem_inter_iff, Set.mem_sdiff, mem_singleton_iff, hrange_Φ, Metric.mem_ball,
        dist_zero_right]
      constructor
      · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        have hlt := hhull_sub_ball h1.1
        rw [Metric.mem_ball, dist_zero_right] at hlt
        exact ⟨h1, hlt, h2⟩
    rw [heq]
    have hB_conn : IsConnected (Metric.ball (0 : ℂ) r_min \ ({0} : Set ℂ)) := by
      let ψ : ℂ → ℂ := fun u ↦ Complex.exp u
      have himg : ψ '' {u : ℂ | u.re < Real.log r_min} =
          Metric.ball (0 : ℂ) r_min \ ({0} : Set ℂ) := by
        ext ζ
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact ⟨by simpa [ψ, Metric.mem_ball, dist_zero_right, Complex.norm_exp] using
            (Real.exp_lt_exp.mpr hu).trans_eq (Real.exp_log hr_min_pos),
            Complex.exp_ne_zero u⟩
        · rintro ⟨hball, hne0⟩
          have hnorm_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr (by simpa using hne0)
          have hnorm_lt : ‖ζ‖ < r_min := by simpa [Metric.mem_ball, dist_zero_right] using hball
          refine ⟨Complex.log ζ, ?_, Complex.exp_log (by simpa using hne0)⟩
          simpa [Complex.log_re] using Real.log_lt_log hnorm_pos hnorm_lt
      rw [← himg]
      have hconv : Convex ℝ {u : ℂ | u.re < Real.log r_min} := by
        have h1 : {u : ℂ | u.re < Real.log r_min} = Complex.reCLM ⁻¹' Iio (Real.log r_min) := rfl
        rw [h1]; exact (convex_Iio _).linear_preimage Complex.reCLM.toLinearMap
      have hdom : IsConnected {u : ℂ | u.re < Real.log r_min} :=
        ⟨⟨Real.log (r_min / 2), by
          simp [Real.log_lt_log (half_pos hr_min_pos) (half_lt_self hr_min_pos)]⟩,
          hconv.isPreconnected⟩
      exact hdom.image ψ Complex.continuous_exp.continuousOn
    exact isConnected_sdiff_of_isOpen_isConnected hJ_jordan'.isClosed.isOpen_filledHull_sdiff
      hJ_jordan'.isConnected_filledHull_sdiff Metric.isOpen_ball hr_min_sub isClosed_singleton
      (singleton_subset_iff.mpr (Metric.mem_ball_self hr_min_pos)) hB_conn
  have hΩ_eq_pre : connectedComponentIn (closure (coreComponent F c))ᶜ z₀ =
      {z : ℍ | Φ z ∈ filledHull J \ J} :=
    domain_eq_preimage_filledHull_sdiff hz₀ hG_diff hG_deriv_ne hΦ_eq_iff hΩ_in' hC₀_out'
      hJ_jordan' hΩ_zpow hD_sdiff_0_conn
  -- Choose `H > 0` so `{z : ℍ | H < (s • z).im}` maps into `Metric.ball 0 r_min ⊆ Ω`.
  let r_safe : ℝ := min (r_min / 2) (1 / 2)
  have hr_safe_pos : 0 < r_safe := lt_min (half_pos hr_min_pos) (by norm_num)
  have hr_safe_lt_min : r_safe < r_min := (min_le_left _ _).trans_lt (half_lt_self hr_min_pos)
  have hr_safe_lt1 : r_safe < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let H : ℝ := -w * Real.log r_safe / (2 * Real.pi)
  have hH_pos : 0 < H := by
    have hlog : Real.log r_safe < 0 := Real.log_neg hr_safe_pos hr_safe_lt1
    have hnum : 0 < -w * Real.log r_safe :=
      mul_pos_of_neg_of_neg (neg_neg_iff_pos.mpr hw_pos) hlog
    exact div_pos hnum Real.two_pi_pos
  have hhoro_sub : {z : ℍ | H < (s • z).im} ⊆
      connectedComponentIn (closure (coreComponent F c))ᶜ z₀ := by
    intro z hz
    rw [hΩ_eq_pre]
    apply hr_min_sub
    rw [Metric.mem_ball, dist_zero_right, hnorm_Φ]
    have hneg : -2 * Real.pi * (s • z).im / w < Real.log r_safe := by
      have h1 : Real.log r_safe = -2 * Real.pi * H / w := by
        dsimp [H]; field_simp [hw_pos.ne', Real.two_pi_pos.ne']
      rw [h1]
      have hmul : 2 * Real.pi * H < 2 * Real.pi * (s • z).im :=
        mul_lt_mul_of_pos_left hz Real.two_pi_pos
      exact div_lt_div_of_pos_right (by linarith) hw_pos
    exact (Real.exp_lt_exp.mpr hneg).trans_eq (Real.exp_log hr_safe_pos) |>.trans hr_safe_lt_min
  -- Compact band `K_band`: for `z ∈ Ω` with `(s • z).im ≤ H`, we also have `(s • z).im ≥ H_min`,
  -- and translating by `g₀ ^ m` moves `(s • z).re` into `[0, w]`.
  let H_min : ℝ := -w * Real.log r_max / (2 * Real.pi)
  have hH_min_pos : 0 < H_min := by
    have hlog : Real.log r_max < 0 := Real.log_neg hr_max_pos hr_max_lt1
    have hnum : 0 < -w * Real.log r_max :=
      mul_pos_of_neg_of_neg (neg_neg_iff_pos.mpr hw_pos) hlog
    exact div_pos hnum Real.two_pi_pos
  let H_top : ℝ := max H H_min
  let K_box : Set ℍ := {τ : ℍ | τ.re ∈ Icc 0 w ∧ τ.im ∈ Icc H_min H_top}
  have hK_box_comp : IsCompact K_box :=
    TauCeti.UpperHalfPlane.isCompact_setOf_re_mem_Icc_im_mem_Icc hH_min_pos
  let K_band : Set ℍ := (fun τ : ℍ ↦ s⁻¹ • τ) '' K_box
  have hK_band_comp : IsCompact K_band := hK_box_comp.image (continuous_const_smul s⁻¹)
  refine ⟨g₀, s, w, hg₀_or, hw_pos, hconj, hJ_jordan', h0_mem_J, hC₀_out', hΩ_in', hfrΩ_eq,
    hstab_Ω, H, K_band, hH_pos, hK_band_comp, hhoro_sub, ?_⟩
  intro z hzΩ
  by_cases hz_im : H < (s • z).im
  · exact Or.inl hz_im
  · right
    have hz_le_H : (s • z).im ≤ H := not_lt.mp hz_im
    have hz_hull : Φ z ∈ filledHull J := (hΩ_in' ⟨z, hzΩ, rfl⟩).1
    have hz_norm : ‖Φ z‖ ≤ r_max := by
      have h1 := hhull_sub_cb (hJ_eq' ▸ hz_hull)
      simpa [Metric.mem_closedBall, dist_zero_right] using h1
    have hz_ge_Hmin : H_min ≤ (s • z).im := by
      rw [hnorm_Φ] at hz_norm
      have hlog : -2 * Real.pi * (s • z).im / w ≤ Real.log r_max :=
        Real.exp_le_exp.mp ((Real.exp_log hr_max_pos).symm ▸ hz_norm)
      have hmul : -2 * Real.pi * (s • z).im ≤ Real.log r_max * w :=
        (div_le_iff₀ hw_pos).mp hlog
      dsimp [H_min]
      rw [div_le_iff₀ Real.two_pi_pos]
      linarith
    set m : ℤ := -⌊(s • z).re / w⌋
    have hm_re_ge : 0 ≤ (s • z).re + (m : ℝ) * w := by
      have h1 := (le_div_iff₀ hw_pos).mp (Int.floor_le ((s • z).re / w))
      push_cast [m]; linarith
    have hm_re_le : (s • z).re + (m : ℝ) * w ≤ w := by
      have h1 := (div_lt_iff₀ hw_pos).mp (Int.lt_floor_add_one ((s • z).re / w))
      push_cast [m]; linarith
    have hm_box : s • ((g₀ ^ m) • z) ∈ K_box := by
      have hre : (s • ((g₀ ^ m) • z)).re = (s • z).re + (m : ℝ) * w := by
        rw [← UpperHalfPlane.coe_re, hsg₀_zpow]
        simp
      have him : (s • ((g₀ ^ m) • z)).im = (s • z).im := by
        rw [← UpperHalfPlane.coe_im, hsg₀_zpow]
        simp
      refine ⟨⟨hre ▸ hm_re_ge, hre ▸ hm_re_le⟩,
        ⟨him ▸ hz_ge_Hmin, him ▸ hz_le_H.trans (le_max_left _ _)⟩⟩
    have hm_band : (g₀ ^ m) • z ∈ K_band :=
      ⟨s • ((g₀ ^ m) • z), hm_box, inv_smul_smul s _⟩
    rcases hg₀_or with rfl | rfl
    · exact ⟨m, hm_band⟩
    · exact ⟨-m, by simpa [zpow_neg] using hm_band⟩

end Fuchsian

end
