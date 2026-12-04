/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.Fuchsian.EndDecomposition.Curves
public import TauCeti.Analysis.Complex.UpperHalfPlane.SmulDeriv
public import TauCeti.Topology.FilledHull
public import TauCeti.Topology.JordanCurve

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Connected.PathConnected
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Core Component and Planar Jordan Separation Infrastructure

For a finitely generated, discrete, torsion-free, non-abelian Fuchsian group `Γ ≤ PSL(2, ℝ)`, let
`F : ℂ → ℝ`, `K_conn`, `c ∈ (0, 1)`, and `flow : {z : ℍ // F z = c} → ℝ → ℍ` be the regular
level-set data from `LevelSet.lean`, and let
`coreComponent F c := connectedComponentIn {z : ℍ | c < F z} UpperHalfPlane.I` be the
`Γ`-invariant cocompact connected core component.

This module establishes the general topological and complex-analytic separation machinery used in
`PaperLib.Analysis.Complex.Fuchsian.EndDecomposition.Separation` to classify every connected
component `Ω` of `(closure (coreComponent F c))ᶜ`:

1. **Core component properties & local two-sidedness**: `coreComponent F c` is open, connected,
   `Γ`-invariant, contains `⋃ g : Γ, g • K_conn`, and has `frontier (coreComponent F c) ⊆ {F = c}`.
   At every `p ∈ frontier (coreComponent F c)`, `(closure (coreComponent F c))ᶜ` locally coincides
   with `{F < c}`, so a unique component `Ω` of `(closure (coreComponent F c))ᶜ` has
   `p ∈ frontier Ω`, and `Set.range (flow p) ⊆ frontier Ω`.
2. **Master planar Jordan separation principle (`planar_jordan_separation_of_holomorphic_proj`)**:
   for any holomorphic deck projection `Φ(z) = G(s • z)` sending a periodic flow orbit `flow p`
   to a simple closed `C^1` Jordan curve `J`, if `Φ '' coreComponent F c` meets `(filledHull J)ᶜ`,
   then `Φ '' coreComponent F c ⊆ (filledHull J)ᶜ`, `Φ '' Ω ⊆ filledHull J \ J`, and
   `frontier Ω = Set.range (flow p)`.
3. **Exact preimage identification, stabilizers, and winding-number enclosure**:
   `stabilizer_compl_component_eq_zpowers`, `domain_eq_preimage_filledHull_sdiff`,
   `isConnected_sdiff_of_isOpen_isConnected`, `zero_mem_filledHull_exp_of_period`,
   `filledHull_subset_closedBall_lt_of_subset_ball`, and
   `ball_subset_filledHull_sdiff_of_zero_mem`.

## Main declarations

* `Fuchsian.coreComponent`, `Fuchsian.coreComponent_def`, `Fuchsian.isOpen_coreComponent`,
  `Fuchsian.isConnected_coreComponent`, `Fuchsian.iUnion_smul_subset_coreComponent`,
  `Fuchsian.smul_coreComponent`, `Fuchsian.frontier_coreComponent_subset_levelSet`.
* `Fuchsian.local_structure_at_frontier_coreComponent`,
  `Fuchsian.range_levelFlow_subset_frontier_compl_component`,
  `Fuchsian.exists_compl_component_of_mem_frontier_coreComponent`.
* `Fuchsian.planar_jordan_separation_of_holomorphic_proj`,
  `Fuchsian.stabilizer_compl_component_eq_zpowers`,
  `Fuchsian.domain_eq_preimage_filledHull_sdiff`,
  `Fuchsian.zero_mem_filledHull_exp_of_period`.

## Source correspondence

* Core component and planar Jordan separation infrastructure for regular level curves on `ℍ`,
  punctured cusp discs, and funnel annuli; used directly by
  `PaperLib.Analysis.Complex.Fuchsian.EndDecomposition.Separation`.
-/

public section

noncomputable section

open Bornology Complex Filter Matrix.ProjectiveSpecialLinearGroup MulAction Set
open TauCeti TauCeti.Contour Topology UpperHalfPlane
open scoped ContDiff MatrixGroups NNReal Pointwise

namespace Fuchsian

/-! ### 1. Core Component `C₀`, Local Two-Sidedness, and Planar Projection Separation -/

/-- The `Γ`-invariant cocompact connected core component of `{z : ℍ | c < F z}` containing
`UpperHalfPlane.I`. -/
@[expose] def coreComponent (F : ℂ → ℝ) (c : ℝ) : Set ℍ :=
  connectedComponentIn {z : ℍ | c < F z} UpperHalfPlane.I

theorem coreComponent_def (F : ℂ → ℝ) (c : ℝ) :
    coreComponent F c = connectedComponentIn {z : ℍ | c < F z} UpperHalfPlane.I := rfl

private lemma continuous_comp_coe {F : ℂ → ℝ} (hF : ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im}) :
    Continuous fun z : ℍ ↦ F z :=
  continuous_iff_continuousAt.mpr fun z ↦
    ((hF.contDiffAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
      z.im_pos)).continuousAt).comp UpperHalfPlane.continuous_coe.continuousAt

/-- `coreComponent F c` is open in `ℍ`. -/
theorem isOpen_coreComponent {F : ℂ → ℝ} (hF : ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im}) (c : ℝ) :
    IsOpen (coreComponent F c) :=
  (isOpen_lt continuous_const (continuous_comp_coe hF)).connectedComponentIn

/-- When `c < F I`, `coreComponent F c` is connected and contains `UpperHalfPlane.I`. -/
theorem isConnected_coreComponent {F : ℂ → ℝ} {c : ℝ} (hI : c < F UpperHalfPlane.I) :
    IsConnected (coreComponent F c) :=
  isConnected_connectedComponentIn_iff.mpr hI

/-- When `K_conn` contains `I`, `⋃ g : Γ, g • K_conn` is path-connected, and `c < 1 ≤ F` on
`⋃ g : Γ, g • K_conn`, the entire `Γ`-saturation `⋃ g : Γ, g • K_conn` lies in
`coreComponent F c`. -/
theorem iUnion_smul_subset_coreComponent {Γ : Subgroup PSL(2, ℝ)} {K_conn : Set ℍ} {F : ℂ → ℝ}
    {c : ℝ} (hI_K : UpperHalfPlane.I ∈ K_conn)
    (hX_path : IsPathConnected (⋃ g : Γ, g • K_conn))
    (hF_ge1 : ∀ z ∈ ⋃ g : Γ, g • K_conn, 1 ≤ F z) (hc_lt1 : c < 1) :
    (⋃ g : Γ, g • K_conn) ⊆ coreComponent F c := by
  have hI_X : UpperHalfPlane.I ∈ ⋃ g : Γ, g • K_conn :=
    mem_iUnion.mpr ⟨1, by simpa using hI_K⟩
  have hsub : (⋃ g : Γ, g • K_conn) ⊆ {z : ℍ | c < F z} :=
    fun z hz ↦ lt_of_lt_of_le hc_lt1 (hF_ge1 z hz)
  exact hX_path.isConnected.isPreconnected.subset_connectedComponentIn hI_X hsub

/-- `coreComponent F c` is `Γ`-invariant whenever `F` is `Γ`-invariant and `⋃ g : Γ, g • K_conn` is
path-connected with `I ∈ K_conn` and `c < 1 ≤ F` on `⋃ g : Γ, g • K_conn`. -/
theorem smul_coreComponent {Γ : Subgroup PSL(2, ℝ)} {K_conn : Set ℍ} {F : ℂ → ℝ} {c : ℝ}
    (hI_K : UpperHalfPlane.I ∈ K_conn)
    (hX_path : IsPathConnected (⋃ g : Γ, g • K_conn))
    (hinv : ∀ (g : Γ) (z : ℍ), F ((g • z : ℍ) : ℂ) = F z)
    (hF_ge1 : ∀ z ∈ ⋃ g : Γ, g • K_conn, 1 ≤ F z) (hc_lt1 : c < 1) (g : Γ) :
    g • coreComponent F c = coreComponent F c := by
  have hsub_core := iUnion_smul_subset_coreComponent hI_K hX_path hF_ge1 hc_lt1
  have hI_in : UpperHalfPlane.I ∈ coreComponent F c :=
    hsub_core (mem_iUnion.mpr ⟨1, by simpa using hI_K⟩)
  have hsmul_sub : ∀ h : Γ, h • coreComponent F c ⊆ coreComponent F c := by
    intro h
    have hhI : h • UpperHalfPlane.I ∈ coreComponent F c :=
      hsub_core (mem_iUnion.mpr ⟨h, ⟨UpperHalfPlane.I, hI_K, rfl⟩⟩)
    have hconn : IsPreconnected (h • coreComponent F c) :=
      isPreconnected_connectedComponentIn.image (fun z ↦ h • z)
        (continuous_const_smul h).continuousOn
    have hlev : h • coreComponent F c ⊆ {z : ℍ | c < F z} := by
      rintro _ ⟨z, hz, rfl⟩
      have hzF : c < F z := connectedComponentIn_subset _ _ hz
      change c < F ((h • z : ℍ) : ℂ)
      rwa [hinv h z]
    have h1 := hconn.subset_connectedComponentIn ⟨UpperHalfPlane.I, hI_in, rfl⟩ hlev
    have heq : connectedComponentIn {z : ℍ | c < F z} (h • UpperHalfPlane.I) = coreComponent F c :=
      (connectedComponentIn_eq hhI).symm
    exact heq ▸ h1
  refine Subset.antisymm (hsmul_sub g) fun z hz ↦ ?_
  have hz' : g⁻¹ • z ∈ coreComponent F c := hsmul_sub g⁻¹ ⟨z, hz, rfl⟩
  exact ⟨g⁻¹ • z, hz', smul_inv_smul g z⟩

/-- Every point of `frontier (coreComponent F c)` lies in the regular level set `{z : ℍ | F z = c}`,
and `closure (coreComponent F c) ⊆ ⋃ g : Γ, g • K_supp`. -/
theorem frontier_coreComponent_subset_levelSet {Γ : Subgroup PSL(2, ℝ)} {K_supp : Set ℍ}
    {F : ℂ → ℝ} {c : ℝ} (hF : ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im})
    (hsupp : ∀ z : ℍ, F z ≠ 0 → ∃ g : Γ, g • z ∈ K_supp) (hc_pos : 0 < c) :
    frontier (coreComponent F c) ⊆ {z : ℍ | F z = c} ∧
      closure (coreComponent F c) ⊆ ⋃ g : Γ, g • K_supp := by
  have hF_cont := continuous_comp_coe hF
  have hopen := isOpen_coreComponent hF c
  have hcl_ge : closure (coreComponent F c) ⊆ {z : ℍ | c ≤ F z} :=
    closure_minimal ((connectedComponentIn_subset _ _).trans fun _ (hz : c < F _) ↦ hz.le)
      (isClosed_le continuous_const hF_cont)
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hge : c ≤ F z := hcl_ge hz.1
    have hnot_in : z ∉ coreComponent F c := by
      have hz2 := hz.2
      rwa [hopen.interior_eq] at hz2
    by_contra hne
    have hgt : c < F z := lt_of_le_of_ne hge (Ne.symm hne)
    let U := connectedComponentIn {w : ℍ | c < F w} z
    have hU_open : IsOpen U := (isOpen_lt continuous_const hF_cont).connectedComponentIn
    have hz_U : z ∈ U := mem_connectedComponentIn hgt
    obtain ⟨w, hw_U, hw_core⟩ := mem_closure_iff.mp hz.1 U hU_open hz_U
    have heq : U = coreComponent F c :=
      (connectedComponentIn_eq hw_U).trans (connectedComponentIn_eq hw_core).symm
    exact hnot_in (heq ▸ hz_U)
  · have hge : c ≤ F z := hcl_ge hz
    obtain ⟨g, hg⟩ := hsupp z (by linarith)
    exact mem_iUnion.mpr ⟨g⁻¹, ⟨g • z, hg, inv_smul_smul g z⟩⟩

/-- Normal-ray witness lemma: at any regular point `q : ℍ` with `F q = c` and any open neighborhood
`W` of `q`, small positive steps along `-I * levelFlowField F q` lie in `W ∩ {c < F}`, while small
negative steps lie in `W ∩ {F < c}`. -/
private lemma exists_normal_step_gt_and_lt {F : ℂ → ℝ} {c : ℝ}
    (hF : ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im})
    (hreg : ∀ z : ℍ, F z = c → fderiv ℝ F (z : ℂ) ≠ 0)
    {q : ℍ} (hq : F q = c) {W : Set ℍ} (hW : IsOpen W) (hqW : q ∈ W) :
    (∃ z₁ ∈ W, c < F z₁) ∧ (∃ z₂ ∈ W, F z₂ < c) := by
  set nq : ℂ := -Complex.I * levelFlowField F (q : ℂ)
  have hfd_pos : 0 < fderiv ℝ F (q : ℂ) nq :=
    fderiv_apply_neg_I_mul_levelFlowField_pos q.im_pos (hreg q hq)
  have hU_im : {ζ : ℂ | 0 < ζ.im} ∈ 𝓝 (q : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds q.im_pos
  have hFdiff : DifferentiableAt ℝ F (q : ℂ) :=
    (hF.contDiffAt hU_im).differentiableAt (by simp)
  have hlin_pos : HasDerivAt (fun s : ℝ ↦ (q : ℂ) + (s : ℂ) * nq) nq 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const nq).const_add (q : ℂ)
  have hray_pos : HasDerivAt (fun s : ℝ ↦ F ((q : ℂ) + (s : ℂ) * nq))
      (fderiv ℝ F (q : ℂ) nq) 0 :=
    (by simpa using hFdiff.hasFDerivAt :
      HasFDerivAt F _ ((q : ℂ) + ((0 : ℝ) : ℂ) * nq)).comp_hasDerivAt 0 hlin_pos
  have hsub_pos : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun s (hs : 0 < s) ↦ ne_of_gt hs
  have hsub_neg : Iio (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun s (hs : s < 0) ↦ ne_of_lt hs
  have hev_gt : ∀ᶠ s : ℝ in 𝓝[>] 0, c < F ((q : ℂ) + (s : ℂ) * nq) := by
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hray_pos).mono_left
      (nhdsWithin_mono 0 hsub_pos)
    filter_upwards [self_mem_nhdsWithin, hslope.eventually (lt_mem_nhds (half_lt_self hfd_pos))]
      with s (hs : 0 < s) hsl
    rw [slope_def_field] at hsl
    simp only [Complex.ofReal_zero, zero_mul, add_zero, hq, sub_zero] at hsl
    have hpos : 0 < (F ((q : ℂ) + (s : ℂ) * nq) - c) / s := lt_trans (half_pos hfd_pos) hsl
    linarith [(div_pos_iff_of_pos_right hs).mp hpos]
  have hev_lt : ∀ᶠ s : ℝ in 𝓝[<] 0, F ((q : ℂ) + (s : ℂ) * nq) < c := by
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hray_pos).mono_left
      (nhdsWithin_mono 0 hsub_neg)
    filter_upwards [self_mem_nhdsWithin, hslope.eventually (lt_mem_nhds (half_lt_self hfd_pos))]
      with s (hs : s < 0) hsl
    rw [slope_def_field] at hsl
    simp only [Complex.ofReal_zero, zero_mul, add_zero, hq, sub_zero] at hsl
    have hpos : 0 < (F ((q : ℂ) + (s : ℂ) * nq) - c) / s := lt_trans (half_pos hfd_pos) hsl
    have hneg : F ((q : ℂ) + (s : ℂ) * nq) - c < 0 := by
      rcases div_pos_iff.mp hpos with ⟨_, h2⟩ | ⟨h1, _⟩
      · linarith
      · exact h1
    linarith
  have hcont_H :
      ContinuousAt (fun s : ℝ ↦ UpperHalfPlane.ofComplex ((q : ℂ) + (s : ℂ) * nq)) 0 := by
    have h1 : ContinuousAt (fun s : ℝ ↦ (q : ℂ) + (s : ℂ) * nq) 0 := by fun_prop
    have h2 : ContinuousAt UpperHalfPlane.ofComplex ((q : ℂ) + ((0 : ℝ) : ℂ) * nq) := by
      have him0 : 0 < ((q : ℂ) + ((0 : ℝ) : ℂ) * nq).im := by simp [q.im_pos]
      exact (UpperHalfPlane.contMDiffAt_ofComplex (n := ∞) him0).continuousAt
    exact ContinuousAt.comp (f := fun s : ℝ ↦ (q : ℂ) + (s : ℂ) * nq)
      (g := UpperHalfPlane.ofComplex) h2 h1
  have h0_W : UpperHalfPlane.ofComplex ((q : ℂ) + ((0 : ℝ) : ℂ) * nq) ∈ W := by
    simpa [UpperHalfPlane.ofComplex_apply] using hqW
  have hev_W : ∀ᶠ s : ℝ in 𝓝 0,
      UpperHalfPlane.ofComplex ((q : ℂ) + (s : ℂ) * nq) ∈ W ∧
        0 < ((q : ℂ) + (s : ℂ) * nq).im := by
    have hev1 := hcont_H.eventually (hW.mem_nhds h0_W)
    have h1 : ContinuousAt (fun s : ℝ ↦ ((q : ℂ) + (s : ℂ) * nq).im) 0 := by fun_prop
    have him0 : 0 < ((q : ℂ) + ((0 : ℝ) : ℂ) * nq).im := by simp [q.im_pos]
    have hev2 := h1.eventually (lt_mem_nhds him0)
    exact hev1.and hev2
  have hev_pos : ∀ᶠ s : ℝ in 𝓝[>] 0,
      (UpperHalfPlane.ofComplex ((q : ℂ) + (s : ℂ) * nq) ∈ W ∧
        0 < ((q : ℂ) + (s : ℂ) * nq).im) ∧
      c < F ((q : ℂ) + (s : ℂ) * nq) :=
    (hev_W.filter_mono nhdsWithin_le_nhds).and hev_gt
  have hev_neg : ∀ᶠ s : ℝ in 𝓝[<] 0,
      (UpperHalfPlane.ofComplex ((q : ℂ) + (s : ℂ) * nq) ∈ W ∧
        0 < ((q : ℂ) + (s : ℂ) * nq).im) ∧
      F ((q : ℂ) + (s : ℂ) * nq) < c :=
    (hev_W.filter_mono nhdsWithin_le_nhds).and hev_lt
  obtain ⟨s₁, ⟨hs₁_W, hs₁_im⟩, hs₁_gt⟩ := Filter.Eventually.exists (f := 𝓝[>] (0 : ℝ)) hev_pos
  obtain ⟨s₂, ⟨hs₂_W, hs₂_im⟩, hs₂_lt⟩ := Filter.Eventually.exists (f := 𝓝[<] (0 : ℝ)) hev_neg
  refine ⟨⟨UpperHalfPlane.ofComplex ((q : ℂ) + (s₁ : ℂ) * nq), hs₁_W, ?_⟩,
    ⟨UpperHalfPlane.ofComplex ((q : ℂ) + (s₂ : ℂ) * nq), hs₂_W, ?_⟩⟩
  · rwa [UpperHalfPlane.ofComplex_apply_of_im_pos hs₁_im]
  · rwa [UpperHalfPlane.ofComplex_apply_of_im_pos hs₂_im]

/-- **Local flow-box structure at `frontier (coreComponent F c)`.**
At every `p ∈ frontier (coreComponent F c)`, the flow box `V` around `p` from
`exists_levelSet_flowBox` satisfies `V ∩ coreComponent F c = V ∩ {c < F}`,
`V ∩ (closure (coreComponent F c))ᶜ = V ∩ {F < c}`, with both half-boxes connected. -/
theorem local_structure_at_frontier_coreComponent {F : ℂ → ℝ} {c : ℝ}
    (hF : ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im})
    (hreg : ∀ z : ℍ, F z = c → fderiv ℝ F (z : ℂ) ≠ 0)
    {flow : {z : ℍ // F z = c} → ℝ → ℍ}
    (hflow0 : ∀ p, flow p 0 = p.1)
    (hflowF : ∀ p t, F (flow p t) = c)
    (hflowD : ∀ p t, HasDerivAt (fun s ↦ (flow p s : ℂ)) (levelFlowField F (flow p t)) t)
    (p : {z : ℍ // F z = c}) (hp_fr : p.1 ∈ frontier (coreComponent F c)) :
    ∃ (δ : ℝ) (V : Set ℍ), 0 < δ ∧ IsOpen V ∧ p.1 ∈ V ∧
      V ∩ {z : ℍ | F z = c} = flow p '' Ioo (-δ) δ ∧
      V ∩ coreComponent F c = V ∩ {z : ℍ | c < F z} ∧
      V ∩ (closure (coreComponent F c))ᶜ = V ∩ {z : ℍ | F z < c} ∧
      IsConnected (V ∩ {z : ℍ | c < F z}) ∧
      IsConnected (V ∩ {z : ℍ | F z < c}) := by
  have hF_cont := continuous_comp_coe hF
  obtain ⟨δ, V, hδ_pos, hV_open, hp_V, -, -, -, hV_eq, -, -, hconn_gt, hconn_lt, -⟩ :=
    exists_levelSet_flowBox hF hreg hflow0 hflowF hflowD p
  obtain ⟨w₀, hw₀_V, hw₀_core⟩ := mem_closure_iff.mp hp_fr.1 V hV_open hp_V
  have hw₀_gt : w₀ ∈ V ∩ {z : ℍ | c < F z} :=
    ⟨hw₀_V, connectedComponentIn_subset _ _ hw₀_core⟩
  have hgt_sub_core : V ∩ {z : ℍ | c < F z} ⊆ coreComponent F c := by
    have h1 := hconn_gt.isPreconnected.subset_connectedComponentIn hw₀_gt inter_subset_right
    have heq : connectedComponentIn {z : ℍ | c < F z} w₀ = coreComponent F c :=
      (connectedComponentIn_eq hw₀_core).symm
    exact heq ▸ h1
  have hV_core : V ∩ coreComponent F c = V ∩ {z : ℍ | c < F z} :=
    Subset.antisymm (fun z ⟨hzV, hzC⟩ ↦ ⟨hzV, connectedComponentIn_subset _ _ hzC⟩)
      (fun z hz ↦ ⟨hz.1, hgt_sub_core hz⟩)
  have hcl_ge : closure (coreComponent F c) ⊆ {z : ℍ | c ≤ F z} :=
    closure_minimal ((connectedComponentIn_subset _ _).trans fun _ (hz : c < F _) ↦ hz.le)
      (isClosed_le continuous_const hF_cont)
  have hseg_cl : flow p '' Ioo (-δ) δ ⊆ closure (coreComponent F c) := by
    rintro _ ⟨t, ht, rfl⟩
    rw [mem_closure_iff]
    intro W hW_open hpt_W
    have hpt_mem : flow p t ∈ V ∩ {z : ℍ | F z = c} := hV_eq.symm ▸ ⟨t, ht, rfl⟩
    obtain ⟨⟨z₁, hz₁_WV, hz₁_gt⟩, -⟩ := exists_normal_step_gt_and_lt hF hreg (hflowF p t)
      (hW_open.inter hV_open) ⟨hpt_W, hpt_mem.1⟩
    exact ⟨z₁, hz₁_WV.1, hgt_sub_core ⟨hz₁_WV.2, hz₁_gt⟩⟩
  have hV_compl : V ∩ (closure (coreComponent F c))ᶜ = V ∩ {z : ℍ | F z < c} := by
    ext z
    constructor
    · rintro ⟨hzV, hz_not_cl⟩
      refine ⟨hzV, ?_⟩
      rcases lt_trichotomy (F z) c with hlt | heq | hgt
      · exact hlt
      · exfalso
        have hmem : z ∈ V ∩ {w : ℍ | F w = c} := ⟨hzV, heq⟩
        rw [hV_eq] at hmem
        exact hz_not_cl (hseg_cl hmem)
      · exfalso
        exact hz_not_cl (subset_closure (hgt_sub_core ⟨hzV, hgt⟩))
    · rintro ⟨hzV, hz_lt⟩
      refine ⟨hzV, fun hz_cl ↦ ?_⟩
      have hge : c ≤ F z := hcl_ge hz_cl
      have hlt : F z < c := hz_lt
      linarith
  exact ⟨δ, V, hδ_pos, hV_open, hp_V, hV_eq, hV_core, hV_compl, hconn_gt, hconn_lt⟩

/-- **Connectedness propagation along a regular flow orbit.**
Let `p : {z : ℍ // F z = c}` satisfy `p.1 ∈ frontier (coreComponent F c)`, and let `Ω` be any
connected component of `(closure (coreComponent F c))ᶜ` with `p.1 ∈ frontier Ω`. Then:
1. `Set.range (flow p) ⊆ frontier Ω ∩ frontier (coreComponent F c)`;
2. Every connected component `Ω'` of `(closure (coreComponent F c))ᶜ` whose frontier meets
   `Set.range (flow p)` equals `Ω`. -/
theorem range_levelFlow_subset_frontier_compl_component {F : ℂ → ℝ} {c : ℝ}
    (hF : ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im})
    (hreg : ∀ z : ℍ, F z = c → fderiv ℝ F (z : ℂ) ≠ 0)
    {flow : {z : ℍ // F z = c} → ℝ → ℍ}
    (hflow0 : ∀ p, flow p 0 = p.1)
    (hflowF : ∀ p t, F (flow p t) = c)
    (hflowD : ∀ p t, HasDerivAt (fun s ↦ (flow p s : ℂ)) (levelFlowField F (flow p t)) t)
    (hflow_add : ∀ (p : {z : ℍ // F z = c}) (t₁ t₂ : ℝ) (hFc : F (flow p t₁) = c),
      flow ⟨flow p t₁, hFc⟩ t₂ = flow p (t₁ + t₂))
    (p : {z : ℍ // F z = c}) (hp_fr : p.1 ∈ frontier (coreComponent F c))
    {z₀ : ℍ} (_hz₀ : z₀ ∈ (closure (coreComponent F c))ᶜ)
    (hp_Ω : p.1 ∈ frontier (connectedComponentIn (closure (coreComponent F c))ᶜ z₀)) :
    let Ω := connectedComponentIn (closure (coreComponent F c))ᶜ z₀
    Set.range (flow p) ⊆ frontier Ω ∧
      Set.range (flow p) ⊆ frontier (coreComponent F c) ∧
      ∀ z₁ ∈ (closure (coreComponent F c))ᶜ,
        (Set.range (flow p) ∩
          frontier (connectedComponentIn (closure (coreComponent F c))ᶜ z₁)).Nonempty →
        connectedComponentIn (closure (coreComponent F c))ᶜ z₁ = Ω := by
  intro Ω
  have hC₀_open := isOpen_coreComponent hF c
  have hΩ_open : IsOpen Ω := isClosed_closure.isOpen_compl.connectedComponentIn
  have hflow_cont : Continuous (flow p) :=
    UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
      (continuous_iff_continuousAt.mpr fun t ↦ (hflowD p t).continuousAt)
  have hall_frC₀ : ∀ t : ℝ, flow p t ∈ frontier (coreComponent F c) := by
    let S₁ : Set ℝ := {t : ℝ | flow p t ∈ frontier (coreComponent F c)}
    have hS₁_cl : IsClosed S₁ := isClosed_frontier.preimage hflow_cont
    have hS₁_open : IsOpen S₁ := by
      rw [isOpen_iff_mem_nhds]
      intro t ht
      let pt : {z : ℍ // F z = c} := ⟨flow p t, hflowF p t⟩
      obtain ⟨δ, V, hδ_pos, _, -, hV_eq, -, hV_compl, -, -⟩ :=
        local_structure_at_frontier_coreComponent hF hreg hflow0 hflowF hflowD pt ht
      filter_upwards [isOpen_Ioo.mem_nhds
          (show t ∈ Ioo (t - δ) (t + δ) from ⟨by linarith, by linarith⟩)]
        with s hs
      have hsub_δ : s - t ∈ Ioo (-δ) δ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have heq_s : flow pt (s - t) = flow p s := by
        rw [hflow_add p t (s - t) (hflowF p t)]; ring_nf
      have hs_mem : flow p s ∈ V ∩ {z : ℍ | F z = c} := hV_eq.symm ▸ ⟨s - t, hsub_δ, heq_s⟩
      have hs_cl : flow p s ∈ closure (coreComponent F c) := by
        by_contra hnot
        have hmem : flow p s ∈ V ∩ (closure (coreComponent F c))ᶜ := ⟨hs_mem.1, hnot⟩
        rw [hV_compl] at hmem
        have hlt : F (flow p s) < c := hmem.2
        linarith [hflowF p s]
      refine ⟨hs_cl, ?_⟩
      rw [hC₀_open.interior_eq]
      intro hs_in
      have hgt : c < F (flow p s) := connectedComponentIn_subset _ _ hs_in
      linarith [hflowF p s]
    have h0 : (0 : ℝ) ∈ S₁ := by simpa [S₁, hflow0] using hp_fr
    have hS₁_univ : S₁ = Set.univ := IsClopen.eq_univ ⟨hS₁_cl, hS₁_open⟩ ⟨0, h0⟩
    intro t
    have ht : t ∈ S₁ := hS₁_univ ▸ Set.mem_univ t
    exact ht
  have hloc_unique : ∀ (t : ℝ) {z₁ z₂ : ℍ},
      flow p t ∈ frontier (connectedComponentIn (closure (coreComponent F c))ᶜ z₁) →
      flow p t ∈ frontier (connectedComponentIn (closure (coreComponent F c))ᶜ z₂) →
      connectedComponentIn (closure (coreComponent F c))ᶜ z₁ =
        connectedComponentIn (closure (coreComponent F c))ᶜ z₂ := by
    intro t z₁ z₂ h1 h2
    let pt : {z : ℍ // F z = c} := ⟨flow p t, hflowF p t⟩
    obtain ⟨δ, V, _, hV_open, hpt_V, -, -, hV_compl, -, hconn_lt⟩ :=
      local_structure_at_frontier_coreComponent hF hreg hflow0 hflowF hflowD pt (hall_frC₀ t)
    obtain ⟨w₁, hw₁_V, hw₁_1⟩ := mem_closure_iff.mp h1.1 V hV_open hpt_V
    obtain ⟨w₂, hw₂_V, hw₂_2⟩ := mem_closure_iff.mp h2.1 V hV_open hpt_V
    have hw₁_lt : w₁ ∈ V ∩ {z : ℍ | F z < c} :=
      hV_compl ▸ ⟨hw₁_V, connectedComponentIn_subset _ _ hw₁_1⟩
    have hw₂_lt : w₂ ∈ V ∩ {z : ℍ | F z < c} :=
      hV_compl ▸ ⟨hw₂_V, connectedComponentIn_subset _ _ hw₂_2⟩
    have hsub : V ∩ {z : ℍ | F z < c} ⊆
        connectedComponentIn (closure (coreComponent F c))ᶜ w₁ :=
      hconn_lt.isPreconnected.subset_connectedComponentIn hw₁_lt
        (hV_compl ▸ inter_subset_right)
    calc connectedComponentIn (closure (coreComponent F c))ᶜ z₁
        = connectedComponentIn (closure (coreComponent F c))ᶜ w₁ :=
          connectedComponentIn_eq hw₁_1
      _ = connectedComponentIn (closure (coreComponent F c))ᶜ w₂ :=
          connectedComponentIn_eq (hsub hw₂_lt)
      _ = connectedComponentIn (closure (coreComponent F c))ᶜ z₂ :=
          (connectedComponentIn_eq hw₂_2).symm
  have hall_frΩ : ∀ t : ℝ, flow p t ∈ frontier Ω := by
    let S₂ : Set ℝ := {t : ℝ | flow p t ∈ frontier Ω}
    have hS₂_cl : IsClosed S₂ := isClosed_frontier.preimage hflow_cont
    have hS₂_open : IsOpen S₂ := by
      rw [isOpen_iff_mem_nhds]
      intro t ht
      let pt : {z : ℍ // F z = c} := ⟨flow p t, hflowF p t⟩
      obtain ⟨δ, V, hδ_pos, hV_open, hpt_V, hV_eq, -, hV_compl, -, hconn_lt⟩ :=
        local_structure_at_frontier_coreComponent hF hreg hflow0 hflowF hflowD pt (hall_frC₀ t)
      obtain ⟨w₁, hw₁_V, hw₁_Ω⟩ := mem_closure_iff.mp ht.1 V hV_open hpt_V
      have hw₁_lt : w₁ ∈ V ∩ {z : ℍ | F z < c} :=
        hV_compl ▸ ⟨hw₁_V, connectedComponentIn_subset _ _ hw₁_Ω⟩
      have hsub_Ω : V ∩ {z : ℍ | F z < c} ⊆ Ω := by
        have h1 := hconn_lt.isPreconnected.subset_connectedComponentIn hw₁_lt
          (hV_compl ▸ inter_subset_right)
        have heq : connectedComponentIn (closure (coreComponent F c))ᶜ w₁ = Ω :=
          (connectedComponentIn_eq hw₁_Ω).symm
        exact heq ▸ h1
      filter_upwards [isOpen_Ioo.mem_nhds
          (show t ∈ Ioo (t - δ) (t + δ) from ⟨by linarith, by linarith⟩)]
        with s hs
      have hsub_δ : s - t ∈ Ioo (-δ) δ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have heq_s : flow pt (s - t) = flow p s := by
        rw [hflow_add p t (s - t) (hflowF p t)]; ring_nf
      have hs_mem : flow p s ∈ V ∩ {z : ℍ | F z = c} := hV_eq.symm ▸ ⟨s - t, hsub_δ, heq_s⟩
      have hs_cl : flow p s ∈ closure Ω := by
        rw [mem_closure_iff]
        intro W hW_open hs_W
        obtain ⟨-, ⟨z₂, hz₂_WV, hz₂_lt⟩⟩ := exists_normal_step_gt_and_lt hF hreg (hflowF p s)
          (hW_open.inter hV_open) ⟨hs_W, hs_mem.1⟩
        exact ⟨z₂, hz₂_WV.1, hsub_Ω ⟨hz₂_WV.2, hz₂_lt⟩⟩
      refine ⟨hs_cl, ?_⟩
      rw [hΩ_open.interior_eq]
      intro hs_in
      exact connectedComponentIn_subset _ _ hs_in (hall_frC₀ s).1
    have h0 : (0 : ℝ) ∈ S₂ := by simpa [S₂, hflow0] using hp_Ω
    have hS₂_univ : S₂ = Set.univ := IsClopen.eq_univ ⟨hS₂_cl, hS₂_open⟩ ⟨0, h0⟩
    intro t
    have ht : t ∈ S₂ := hS₂_univ ▸ Set.mem_univ t
    exact ht
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩; exact hall_frΩ t
  · rintro _ ⟨t, rfl⟩; exact hall_frC₀ t
  · rintro z₁ _ ⟨_, ⟨t, rfl⟩, ht₁⟩
    exact hloc_unique t ht₁ (hall_frΩ t)

/-- Existence of a connected component `Ω` of `(closure (coreComponent F c))ᶜ` having `p` in its
frontier for every `p ∈ frontier (coreComponent F c)`. -/
theorem exists_compl_component_of_mem_frontier_coreComponent {F : ℂ → ℝ} {c : ℝ}
    (hF : ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im})
    (hreg : ∀ z : ℍ, F z = c → fderiv ℝ F (z : ℂ) ≠ 0)
    {flow : {z : ℍ // F z = c} → ℝ → ℍ}
    (hflow0 : ∀ p, flow p 0 = p.1)
    (hflowF : ∀ p t, F (flow p t) = c)
    (hflowD : ∀ p t, HasDerivAt (fun s ↦ (flow p s : ℂ)) (levelFlowField F (flow p t)) t)
    (p : {z : ℍ // F z = c}) (hp_fr : p.1 ∈ frontier (coreComponent F c)) :
    ∃ z₀ ∈ (closure (coreComponent F c))ᶜ,
      p.1 ∈ frontier (connectedComponentIn (closure (coreComponent F c))ᶜ z₀) := by
  obtain ⟨δ, V, _, hV_open, hp_V, -, -, hV_compl, -, hconn_lt⟩ :=
    local_structure_at_frontier_coreComponent hF hreg hflow0 hflowF hflowD p hp_fr
  obtain ⟨z₀, hz₀_lt⟩ := hconn_lt.nonempty
  have hz₀_compl : z₀ ∈ (closure (coreComponent F c))ᶜ := (hV_compl ▸ hz₀_lt).2
  have hsub : V ∩ {z : ℍ | F z < c} ⊆
      connectedComponentIn (closure (coreComponent F c))ᶜ z₀ :=
    hconn_lt.isPreconnected.subset_connectedComponentIn hz₀_lt (hV_compl ▸ inter_subset_right)
  have hΩ_open : IsOpen (connectedComponentIn (closure (coreComponent F c))ᶜ z₀) :=
    isClosed_closure.isOpen_compl.connectedComponentIn
  refine ⟨z₀, hz₀_compl, ⟨?_, ?_⟩⟩
  · rw [mem_closure_iff]
    intro W hW_open hp_W
    obtain ⟨-, ⟨z₂, hz₂_WV, hz₂_lt⟩⟩ := exists_normal_step_gt_and_lt hF hreg p.2
      (hW_open.inter hV_open) ⟨hp_W, hp_V⟩
    exact ⟨z₂, hz₂_WV.1, hsub ⟨hz₂_WV.2, hz₂_lt⟩⟩
  · rw [hΩ_open.interior_eq]
    intro hp_in
    exact connectedComponentIn_subset _ _ hp_in hp_fr.1

/-- Any `C^1` curve `σ : ℝ → ℂ` with continuous derivative everywhere is absolutely continuous on
every compact interval `[a, b]`. -/
private lemma absolutelyContinuousOnInterval_of_hasDerivAt {σ σ' : ℝ → ℂ}
    (hderiv : ∀ t, HasDerivAt σ (σ' t) t) (hcont' : Continuous σ') (a b : ℝ) :
    AbsolutelyContinuousOnInterval σ a b := by
  obtain ⟨C, hC⟩ := (isCompact_uIcc (a := a) (b := b)).bddAbove_image hcont'.norm.continuousOn
  let M : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
  have hlip : LipschitzOnWith M σ (uIcc a b) := by
    refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_uIcc a b)
      (fun t _ ↦ (hderiv t).hasDerivWithinAt) fun t ht ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact (hC ⟨t, ht, rfl⟩).trans (le_max_left C 0)
  exact hlip.absolutelyContinuousOnInterval

/-- **Master planar Jordan separation principle for holomorphic deck projections of flow curves.**
Suppose `G : ℂ → ℂ` is holomorphic with nonvanishing derivative on `{0 < ζ.im}`, `s : PSL(2, ℝ)`,
and `Φ : ℍ → ℂ := fun z ↦ G ((s • z : ℍ) : ℂ)` maps a periodic flow curve `flow p` (`T > 0`,
`flow p T = g • p.1`) to a simple closed `C^1` curve `σ t := Φ (flow p t)` on `[0, T]`, with exact
fiber `Φ z₁ = Φ z₂ ↔ ∃ n : ℤ, z₁ = (g ^ n) • z₂` and `g ∈ Γ` preserving `coreComponent F c` and
`Ω := connectedComponentIn (closure (coreComponent F c))ᶜ z₀`.

If `Φ '' coreComponent F c` contains at least one point outside `filledHull J`
(`J := σ '' Icc 0 T = Φ '' Set.range (flow p)`), then:
1. `IsJordanCurve J`;
2. `Φ '' coreComponent F c ⊆ (filledHull J)ᶜ`;
3. `Φ '' Ω ⊆ filledHull J \ J`;
4. `frontier Ω = Set.range (flow p)`;
5. If `U_src ⊆ ℍ` is connected, `Φ '' U_src ⊆ filledHull J \ J`, and `U_src` meets `Ω`, then
   `U_src ⊆ Ω`. -/
theorem planar_jordan_separation_of_holomorphic_proj {Γ : Subgroup PSL(2, ℝ)}
    {F : ℂ → ℝ} {c : ℝ} (hF : ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im})
    (hI_core : c < F UpperHalfPlane.I)
    (hreg : ∀ z : ℍ, F z = c → fderiv ℝ F (z : ℂ) ≠ 0)
    {flow : {z : ℍ // F z = c} → ℝ → ℍ}
    (hflow0 : ∀ p, flow p 0 = p.1)
    (hflowF : ∀ p t, F (flow p t) = c)
    (hflowD : ∀ p t, HasDerivAt (fun u ↦ (flow p u : ℂ)) (levelFlowField F (flow p t)) t)
    (hflow_add : ∀ (p : {z : ℍ // F z = c}) (t₁ t₂ : ℝ) (hFc : F (flow p t₁) = c),
      flow ⟨flow p t₁, hFc⟩ t₂ = flow p (t₁ + t₂))
    (p : {z : ℍ // F z = c}) (hp_fr : p.1 ∈ frontier (coreComponent F c))
    {T : ℝ} {g : Γ} (hT_pos : 0 < T)
    (hflow_zpow : ∀ (t : ℝ) (n : ℤ), flow p (t + (n : ℝ) * T) = (g ^ n) • flow p t)
    (hperiod_inj : ∀ t₁ ∈ Ico (0 : ℝ) T, ∀ t₂ ∈ Ico (0 : ℝ) T, ∀ h : Γ,
      flow p t₁ = h • flow p t₂ → t₁ = t₂ ∧ h = 1)
    (hcore_inv : ∀ n : ℤ, (g ^ n) • coreComponent F c = coreComponent F c)
    {z₀ : ℍ} (hz₀ : z₀ ∈ (closure (coreComponent F c))ᶜ)
    (hp_Ω : p.1 ∈ frontier (connectedComponentIn (closure (coreComponent F c))ᶜ z₀))
    {s : PSL(2, ℝ)} {G : ℂ → ℂ}
    (hG_diff : DifferentiableOn ℂ G {ζ : ℂ | 0 < ζ.im})
    (hG_deriv_ne : ∀ ζ : ℂ, 0 < ζ.im → deriv G ζ ≠ 0)
    (hΦ_eq_iff : ∀ z₁ z₂ : ℍ,
      G ((s • z₁ : ℍ) : ℂ) = G ((s • z₂ : ℍ) : ℂ) ↔ ∃ n : ℤ, z₁ = (g ^ n) • z₂)
    (hout : ∃ w_out ∈ coreComponent F c,
      G ((s • w_out : ℍ) : ℂ) ∉
        filledHull ((fun t ↦ G ((s • flow p t : ℍ) : ℂ)) '' Icc 0 T)) :
    let Φ : ℍ → ℂ := fun z ↦ G ((s • z : ℍ) : ℂ)
    let σ : ℝ → ℂ := fun t ↦ Φ (flow p t)
    let J : Set ℂ := σ '' Icc 0 T
    let Ω : Set ℍ := connectedComponentIn (closure (coreComponent F c))ᶜ z₀
    J = Φ '' Set.range (flow p) ∧
      IsJordanCurve J ∧
      Φ '' coreComponent F c ⊆ (filledHull J)ᶜ ∧
      Φ '' Ω ⊆ filledHull J \ J ∧
      frontier Ω = Set.range (flow p) ∧
      ∀ U_src : Set ℍ, IsPreconnected U_src → Φ '' U_src ⊆ filledHull J \ J →
        (U_src ∩ Ω).Nonempty → U_src ⊆ Ω := by
  intro Φ σ J Ω
  have hC₀_conn := isConnected_coreComponent hI_core
  have hΩ_open : IsOpen Ω := isClosed_closure.isOpen_compl.connectedComponentIn
  have hΩ_conn : IsConnected Ω := isConnected_connectedComponentIn_iff.mpr hz₀
  obtain ⟨hrange_frΩ, hrange_frC₀, -⟩ :=
    range_levelFlow_subset_frontier_compl_component hF hreg hflow0 hflowF hflowD hflow_add
      p hp_fr hz₀ hp_Ω
  let ΨC : ℂ → ℂ := fun w ↦ G ((s • UpperHalfPlane.ofComplex w : ℍ) : ℂ)
  have hΨC_deriv : ∀ z : ℍ,
      HasDerivAt ΨC (deriv G ((s • z : ℍ) : ℂ) * smulDeriv s z) (z : ℂ) := by
    intro z
    have hs_deriv : HasDerivAt (fun w : ℂ ↦ ((s • UpperHalfPlane.ofComplex w : ℍ) : ℂ))
        (smulDeriv s z) (z : ℂ) :=
      (hasStrictDerivAt_coe_smul s z).hasDerivAt
    have hU : {ζ : ℂ | 0 < ζ.im} ∈ 𝓝 ((s • z : ℍ) : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (s • z).im_pos
    have hGd : HasDerivAt G (deriv G ((s • z : ℍ) : ℂ))
        (((s • UpperHalfPlane.ofComplex (z : ℂ) : ℍ) : ℂ)) := by
      rw [UpperHalfPlane.ofComplex_apply]
      exact (hG_diff.differentiableAt hU).hasDerivAt
    exact hGd.comp (z : ℂ) hs_deriv
  have hΦ_cont : Continuous Φ := by
    have hfun : Φ = fun z : ℍ ↦ ΨC (z : ℂ) := by
      ext z; simp [Φ, ΨC, UpperHalfPlane.ofComplex_apply]
    rw [hfun]
    exact continuous_iff_continuousAt.mpr fun z ↦
      (hΨC_deriv z).continuousAt.comp UpperHalfPlane.continuous_coe.continuousAt
  have hflow_cont : Continuous (flow p) :=
    UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
      (continuous_iff_continuousAt.mpr fun t ↦ (hflowD p t).continuousAt)
  have hσ_cont : Continuous σ := hΦ_cont.comp hflow_cont
  have hσ_closed : σ 0 = σ T := by
    have hT : flow p T = (g ^ (1 : ℤ)) • flow p 0 := by
      simpa using hflow_zpow 0 1
    exact ((hΦ_eq_iff (flow p 0) (flow p T)).mpr
      ⟨-1, by rw [hT, ← mul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul]⟩)
  have hσ_inj : InjOn σ (Ico 0 T) := by
    intro t₁ ht₁ t₂ ht₂ heq
    obtain ⟨n, hn⟩ := (hΦ_eq_iff (flow p t₁) (flow p t₂)).mp heq
    exact (hperiod_inj t₁ ht₁ t₂ ht₂ (g ^ n) hn).1
  have hJ_eq_range : J = Φ '' Set.range (flow p) := by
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
      have ht_eq : flow p t = (g ^ n) • flow p r := by
        have h1 : t = r + (n : ℝ) * T := by dsimp [r]; ring
        rw [h1, hflow_zpow]
      exact (hΦ_eq_iff (flow p r) (flow p t)).mpr
        ⟨-n, by rw [ht_eq, ← mul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul]⟩
  have hJ_jordan : IsJordanCurve J :=
    TauCeti.isJordanCurve_image_Icc hT_pos hσ_cont.continuousOn hσ_closed hσ_inj
  have hfrC₀_inv : ∀ n : ℤ, (g ^ n) • frontier (coreComponent F c) =
      frontier (coreComponent F c) := by
    intro n
    let eH : ℍ ≃ₜ ℍ :=
      { toEquiv := MulAction.toPerm (g ^ n)
        continuous_toFun := continuous_const_smul (g ^ n)
        continuous_invFun := continuous_const_smul (g ^ n)⁻¹ }
    have heq := eH.image_frontier (coreComponent F c)
    have himg : ∀ S : Set ℍ, ⇑eH '' S = (g ^ n) • S := fun _ ↦ rfl
    rw [himg, himg, hcore_inv n] at heq
    exact heq
  have hC₀_disj_J : Disjoint (Φ '' coreComponent F c) J := by
    rw [hJ_eq_range]
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨z, hzC₀, rfl⟩ ⟨_, ⟨t, rfl⟩, heq⟩
    obtain ⟨n, hzn⟩ := (hΦ_eq_iff (flow p t) z).mp heq
    have hz_fr : flow p t ∈ coreComponent F c := by
      rw [hzn, ← hcore_inv n]
      exact ⟨z, hzC₀, rfl⟩
    have hgt : c < F (flow p t) := connectedComponentIn_subset _ _ hz_fr
    linarith [hflowF p t]
  have hΩ_disj_J : Disjoint (Φ '' Ω) J := by
    rw [hJ_eq_range]
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨z, hzΩ, rfl⟩ ⟨_, ⟨t, rfl⟩, heq⟩
    obtain ⟨n, hzn⟩ := (hΦ_eq_iff (flow p t) z).mp heq
    have hft_cl : z ∈ closure (coreComponent F c) := by
      have h1 : (g ^ (-n)) • flow p t ∈ (g ^ (-n)) • frontier (coreComponent F c) :=
        ⟨flow p t, hrange_frC₀ ⟨t, rfl⟩, rfl⟩
      rw [hfrC₀_inv (-n), hzn, ← mul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul] at h1
      exact h1.1
    exact connectedComponentIn_subset _ _ hzΩ hft_cl
  obtain ⟨w_out, hw_out_C₀, hw_out_not⟩ := hout
  have hC₀_outside : Φ '' coreComponent F c ⊆ (filledHull J)ᶜ := by
    intro ζ hζ hζ_in
    have hconn : IsPreconnected (Φ '' coreComponent F c) :=
      hC₀_conn.isPreconnected.image Φ hΦ_cont.continuousOn
    have hall := hconn.subset_filledHull hC₀_disj_J ⟨ζ, hζ, hζ_in⟩
    exact hw_out_not (hall ⟨w_out, hw_out_C₀, rfl⟩)
  -- Use openness of holomorphic `ΨC` (`HasStrictDerivAt` ≠ 0 at `p.1`) +
  -- `frontier (filledHull J \ J) = J` to place `V ∩ {F < c} ⊆ Ω` inside `filledHull J \ J`.
  have hΩ_inside : Φ '' Ω ⊆ filledHull J \ J := by
    obtain ⟨δ, V, _, hV_open, hp_V, hV_eq, hV_core, hV_compl, -, hconn_lt⟩ :=
      local_structure_at_frontier_coreComponent hF hreg hflow0 hflowF hflowD p hp_fr
    obtain ⟨w₁, hw₁_V, hw₁_Ω⟩ := mem_closure_iff.mp hp_Ω.1 V hV_open hp_V
    have hw₁_lt : w₁ ∈ V ∩ {z : ℍ | F z < c} :=
      hV_compl ▸ ⟨hw₁_V, connectedComponentIn_subset _ _ hw₁_Ω⟩
    have hVlt_sub_Ω : V ∩ {z : ℍ | F z < c} ⊆ Ω := by
      have h1 := hconn_lt.isPreconnected.subset_connectedComponentIn hw₁_lt
        (hV_compl ▸ inter_subset_right)
      have heq : connectedComponentIn (closure (coreComponent F c))ᶜ w₁ = Ω :=
        (connectedComponentIn_eq hw₁_Ω).symm
      exact heq ▸ h1
    have hΨC_diffOn : DifferentiableOn ℂ ΨC {ζ : ℂ | 0 < ζ.im} :=
      fun ζ (hζ : 0 < ζ.im) ↦ (hΨC_deriv ⟨ζ, hζ⟩).differentiableAt.differentiableWithinAt
    have hΨC_smooth : ContDiffAt ℂ 1 ΨC (p.1 : ℂ) :=
      (hΨC_diffOn.contDiffOn (isOpen_lt continuous_const Complex.continuous_im)).contDiffAt
        ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds p.1.im_pos)
    have hΨC_strict : HasStrictDerivAt ΨC
        (deriv G ((s • p.1 : ℍ) : ℂ) * smulDeriv s p.1) (p.1 : ℂ) :=
      hΨC_smooth.hasStrictDerivAt (hΨC_deriv p.1) one_ne_zero
    have hd_ne : deriv G ((s • p.1 : ℍ) : ℂ) * smulDeriv s p.1 ≠ 0 :=
      mul_ne_zero (hG_deriv_ne _ (s • p.1).im_pos) (smulDeriv_ne_zero s p.1)
    let linEquiv : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hd_ne)
    have hΨC_fstrict : HasStrictFDerivAt ΨC (linEquiv : ℂ →L[ℂ] ℂ) (p.1 : ℂ) := by
      convert hΨC_strict.hasStrictFDerivAt
      apply ContinuousLinearMap.ext
      intro w
      simp [linEquiv, ContinuousLinearEquiv.unitsEquivAut_apply, smul_eq_mul]
    let eΨ := hΨC_fstrict.toOpenPartialHomeomorph ΨC
    let U_C : Set ℂ := (UpperHalfPlane.coe '' V) ∩ eΨ.source
    have hUC_open : IsOpen U_C :=
      (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap V hV_open).inter eΨ.open_source
    have hp_UC : (p.1 : ℂ) ∈ U_C :=
      ⟨⟨p.1, hp_V, rfl⟩, hΨC_fstrict.mem_toOpenPartialHomeomorph_source⟩
    have hW_open : IsOpen (ΨC '' U_C) := by
      have heq : ΨC '' U_C = eΨ '' U_C := Set.image_congr fun _ _ ↦ rfl
      rw [heq]
      exact eΨ.isOpen_image_of_subset_source hUC_open inter_subset_right
    have hp_J : ΨC (p.1 : ℂ) ∈ J := by
      have heq : ΨC (p.1 : ℂ) = σ 0 := by
        simp [ΨC, σ, Φ, hflow0, UpperHalfPlane.ofComplex_apply]
      rw [heq]
      exact ⟨0, ⟨le_rfl, hT_pos.le⟩, rfl⟩
    have hp_cl_in : ΨC (p.1 : ℂ) ∈ closure (filledHull J \ J) := by
      rw [hJ_jordan.closure_filledHull_sdiff]
      exact subset_filledHull hp_J
    obtain ⟨ζ, hζ_W, hζ_in⟩ := mem_closure_iff.mp hp_cl_in (ΨC '' U_C) hW_open
      ⟨(p.1 : ℂ), hp_UC, rfl⟩
    obtain ⟨_, ⟨⟨z, hzV, rfl⟩, -⟩, rfl⟩ := hζ_W
    have hΨz : ΨC (z : ℂ) = Φ z := by simp [ΨC, Φ, UpperHalfPlane.ofComplex_apply]
    rw [hΨz] at hζ_in
    have hz_lt : F z < c := by
      rcases lt_trichotomy (F z) c with hlt | heq | hgt
      · exact hlt
      · exfalso
        have hmem : z ∈ V ∩ {w : ℍ | F w = c} := ⟨hzV, heq⟩
        rw [hV_eq] at hmem
        obtain ⟨t, -, rfl⟩ := hmem
        exact hζ_in.2 (hJ_eq_range ▸ ⟨flow p t, ⟨t, rfl⟩, rfl⟩)
      · exfalso
        have hz_mem : z ∈ V ∩ coreComponent F c := hV_core.symm ▸ ⟨hzV, hgt⟩
        exact hC₀_outside ⟨z, hz_mem.2, rfl⟩ hζ_in.1
    have hzΩ : z ∈ Ω := hVlt_sub_Ω ⟨hzV, hz_lt⟩
    have hsub_hull : Φ '' Ω ⊆ filledHull J :=
      (hΩ_conn.isPreconnected.image Φ hΦ_cont.continuousOn).subset_filledHull hΩ_disj_J
        ⟨Φ z, ⟨z, hzΩ, rfl⟩, hζ_in.1⟩
    exact fun ξ hξ ↦ ⟨hsub_hull hξ, Set.disjoint_left.mp hΩ_disj_J hξ⟩
  have hfrΩ_eq : frontier Ω = Set.range (flow p) := by
    refine Subset.antisymm ?_ hrange_frΩ
    intro q hq
    have hq_clC₀ : q ∈ closure (coreComponent F c) := by
      by_contra hnot
      have hcomp_open : IsOpen (connectedComponentIn (closure (coreComponent F c))ᶜ q) :=
        isClosed_closure.isOpen_compl.connectedComponentIn
      obtain ⟨w, hw_q, hw_Ω⟩ := mem_closure_iff.mp hq.1 _ hcomp_open (mem_connectedComponentIn hnot)
      have heq : connectedComponentIn (closure (coreComponent F c))ᶜ q = Ω :=
        (connectedComponentIn_eq hw_q).trans (connectedComponentIn_eq hw_Ω).symm
      have hq_in_Ω : q ∈ Ω := heq ▸ mem_connectedComponentIn hnot
      exact hq.2 (hΩ_open.interior_eq.symm ▸ hq_in_Ω)
    have hΦq_hull : Φ q ∈ filledHull J := by
      have h1 : Φ q ∈ closure (Φ '' Ω) := image_closure_subset_closure_image hΦ_cont ⟨q, hq.1, rfl⟩
      exact (closure_minimal (hΩ_inside.trans sdiff_subset)
        hJ_jordan.isClosed.isClosed_filledHull) h1
    have hΦq_out_cl : Φ q ∈ closure (filledHull J)ᶜ := by
      have h1 : Φ q ∈ closure (Φ '' coreComponent F c) :=
        image_closure_subset_closure_image hΦ_cont ⟨q, hq_clC₀, rfl⟩
      exact closure_mono hC₀_outside h1
    rw [hJ_jordan.closure_compl_filledHull] at hΦq_out_cl
    have hΦq_J : Φ q ∈ J := by
      by_contra hnotJ
      exact hΦq_out_cl ⟨hΦq_hull, hnotJ⟩
    rw [hJ_eq_range] at hΦq_J
    obtain ⟨_, ⟨t, rfl⟩, heq⟩ := hΦq_J
    obtain ⟨n, hqn⟩ := (hΦ_eq_iff q (flow p t)).mp heq.symm
    rw [hqn]
    exact ⟨t + (n : ℝ) * T, hflow_zpow t n⟩
  refine ⟨hJ_eq_range, hJ_jordan, hC₀_outside, hΩ_inside, hfrΩ_eq, ?_⟩
  intro U_src hU_pre hU_in ⟨w₁, hw₁_U, hw₁_Ω⟩
  have hU_compl : U_src ⊆ (closure (coreComponent F c))ᶜ := by
    intro z hz hz_cl
    have hΦz_in : Φ z ∈ filledHull J \ J := hU_in ⟨z, hz, rfl⟩
    have hΦz_out : Φ z ∈ closure (filledHull J)ᶜ :=
      closure_mono hC₀_outside (image_closure_subset_closure_image hΦ_cont ⟨z, hz_cl, rfl⟩)
    rw [hJ_jordan.closure_compl_filledHull] at hΦz_out
    exact hΦz_out hΦz_in
  have hsub := hU_pre.subset_connectedComponentIn hw₁_U hU_compl
  have heq : connectedComponentIn (closure (coreComponent F c))ᶜ w₁ = Ω :=
    (connectedComponentIn_eq hw₁_Ω).symm
  exact heq ▸ hsub


/-! ### 2. Shared Continuity, Stabilizer, Preimage, and Winding-Number Lemmas -/

/-- The complex derivative `smulDeriv s : ℍ → ℂ` of a Möbius action `s ∈ PSL(2, ℝ)` is
continuous on `ℍ`. -/
theorem continuous_smulDeriv (s : PSL(2, ℝ)) : Continuous (fun z : ℍ ↦ smulDeriv s z) := by
  have hU_open : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hsm_diff : DifferentiableOn ℂ (fun w : ℂ ↦ ((s • UpperHalfPlane.ofComplex w : ℍ) : ℂ))
      {w : ℂ | 0 < w.im} := fun w (hw : 0 < w.im) ↦
    (hasStrictDerivAt_coe_smul s ⟨w, hw⟩).hasDerivAt.differentiableAt.differentiableWithinAt
  have hsm_cd : ContDiffOn ℂ 1 (fun w : ℂ ↦ ((s • UpperHalfPlane.ofComplex w : ℍ) : ℂ))
      {w : ℂ | 0 < w.im} :=
    hsm_diff.contDiffOn hU_open
  have hfd_cont : ContinuousOn
      (fun w : ℂ ↦ deriv (fun ζ : ℂ ↦ ((s • UpperHalfPlane.ofComplex ζ : ℍ) : ℂ)) w)
      {w : ℂ | 0 < w.im} := by
    have h1 := hsm_cd.continuousOn_fderivWithin hU_open.uniqueDiffOn le_rfl
    have h2 : ContinuousOn
        (fun w : ℂ ↦ fderiv ℂ (fun ζ : ℂ ↦ ((s • UpperHalfPlane.ofComplex ζ : ℍ) : ℂ)) w 1)
        {w : ℂ | 0 < w.im} :=
      (ContinuousLinearMap.apply ℂ ℂ 1).continuous.comp_continuousOn <|
        h1.congr fun w hw ↦ (fderivWithin_of_isOpen hU_open hw).symm
    exact h2.congr fun _ _ ↦ rfl
  refine continuous_iff_continuousAt.mpr fun z ↦ ?_
  have hcomp := (hfd_cont.continuousAt (hU_open.mem_nhds z.im_pos)).comp
    UpperHalfPlane.continuous_coe.continuousAt
  refine hcomp.congr (Eventually.of_forall fun y ↦ ?_)
  exact (hasStrictDerivAt_coe_smul s y).hasDerivAt.deriv

/-- Along any differentiable flow curve `flow p` inside a regular level set `{z : ℍ | F z = c}`,
the vector field `t ↦ levelFlowField F (flow p t)` is continuous. -/
theorem continuous_levelFlowField_comp_flow {F : ℂ → ℝ} {c : ℝ}
    (hF : ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im})
    (hreg : ∀ z : ℍ, F z = c → fderiv ℝ F (z : ℂ) ≠ 0)
    {flow : {z : ℍ // F z = c} → ℝ → ℍ}
    (hflowF : ∀ p t, F (flow p t) = c)
    (hflowD : ∀ p t, HasDerivAt (fun s ↦ (flow p s : ℂ)) (levelFlowField F (flow p t)) t)
    (p : {z : ℍ // F z = c}) :
    Continuous (fun t : ℝ ↦ levelFlowField F (flow p t : ℂ)) := by
  have hflow_cont : Continuous (flow p) :=
    UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
      (continuous_iff_continuousAt.mpr fun t ↦ (hflowD p t).continuousAt)
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  have hU_im : {ζ : ℂ | 0 < ζ.im} ∈ 𝓝 (flow p t : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (flow p t).im_pos
  have hfd_cont : ContinuousAt (fderiv ℝ F) (flow p t : ℂ) :=
    ((hF.contDiffAt hU_im).fderiv_right (m := 1) (by simp)).continuousAt
  have h1 : ContinuousAt (fun ζ : ℂ ↦ fderiv ℝ F ζ 1) (flow p t : ℂ) :=
    hfd_cont.clm_apply continuousAt_const
  have hI : ContinuousAt (fun ζ : ℂ ↦ fderiv ℝ F ζ Complex.I) (flow p t : ℂ) :=
    hfd_cont.clm_apply continuousAt_const
  have hraw_cont : ContinuousAt (rawRotGrad F) (flow p t : ℂ) := by
    have hfun : rawRotGrad F = fun ζ ↦
        -((fderiv ℝ F ζ Complex.I : ℝ) : ℂ) + ((fderiv ℝ F ζ 1 : ℝ) : ℂ) * Complex.I := by
      ext ζ; exact rawRotGrad_def F ζ
    rw [hfun]
    exact (Complex.continuous_ofReal.continuousAt.comp hI).neg.add
      ((Complex.continuous_ofReal.continuousAt.comp h1).mul continuousAt_const)
  have hnorm_ne : ‖rawRotGrad F (flow p t : ℂ)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((rawRotGrad_ne_zero_iff F (flow p t : ℂ)).mpr
      (hreg (flow p t) (hflowF p t)))
  have hdiv_cont : ContinuousAt (fun ζ : ℂ ↦ ζ.im / ‖rawRotGrad F ζ‖) (flow p t : ℂ) :=
    Complex.continuous_im.continuousAt.div hraw_cont.norm hnorm_ne
  have hlf_at : ContinuousAt (levelFlowField F) (flow p t : ℂ) := by
    have hfun : levelFlowField F = fun ζ ↦
        ((ζ.im / ‖rawRotGrad F ζ‖ : ℝ) : ℂ) * rawRotGrad F ζ := by
      ext ζ; exact levelFlowField_def F ζ
    rw [hfun]
    exact (Complex.continuous_ofReal.continuousAt.comp hdiv_cont).mul hraw_cont
  have hcoe_at : ContinuousAt (fun u : ℝ ↦ (flow p u : ℂ)) t :=
    (UpperHalfPlane.continuous_coe.comp hflow_cont).continuousAt
  exact ContinuousAt.comp (g := levelFlowField F) (f := fun u : ℝ ↦ (flow p u : ℂ)) hlf_at hcoe_at

/-- If `frontier Ω = Set.range (flow p)`, `coreComponent F c` is `Γ`-invariant, and the setwise
stabilizer of `Set.range (flow p)` equals `Subgroup.zpowers g`, then the setwise stabilizer of `Ω`
in `Γ` also equals `Subgroup.zpowers g`. -/
theorem stabilizer_compl_component_eq_zpowers {Γ : Subgroup PSL(2, ℝ)}
    {F : ℂ → ℝ} {c : ℝ}
    (hF : ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im})
    (hreg : ∀ z : ℍ, F z = c → fderiv ℝ F (z : ℂ) ≠ 0)
    {flow : {z : ℍ // F z = c} → ℝ → ℍ}
    (hflow0 : ∀ p, flow p 0 = p.1)
    (hflowF : ∀ p t, F (flow p t) = c)
    (hflowD : ∀ p t, HasDerivAt (fun s ↦ (flow p s : ℂ)) (levelFlowField F (flow p t)) t)
    (hflow_add : ∀ (p : {z : ℍ // F z = c}) (t₁ t₂ : ℝ) (hFc : F (flow p t₁) = c),
      flow ⟨flow p t₁, hFc⟩ t₂ = flow p (t₁ + t₂))
    (p : {z : ℍ // F z = c}) (hp_fr : p.1 ∈ frontier (coreComponent F c))
    {z₀ : ℍ} (hz₀ : z₀ ∈ (closure (coreComponent F c))ᶜ)
    (hp_Ω : p.1 ∈ frontier (connectedComponentIn (closure (coreComponent F c))ᶜ z₀))
    {g : Γ} (hcore_inv : ∀ h : Γ, h • coreComponent F c = coreComponent F c)
    (hstab_range : {h : Γ | h • Set.range (flow p) = Set.range (flow p)} =
      (Subgroup.zpowers g : Set Γ))
    (hfrΩ : frontier (connectedComponentIn (closure (coreComponent F c))ᶜ z₀) =
      Set.range (flow p)) :
    {h : Γ | h • connectedComponentIn (closure (coreComponent F c))ᶜ z₀ =
      connectedComponentIn (closure (coreComponent F c))ᶜ z₀} =
      (Subgroup.zpowers g : Set Γ) := by
  let Ω := connectedComponentIn (closure (coreComponent F c))ᶜ z₀
  obtain ⟨hrange_frΩ, -, huniq⟩ :=
    range_levelFlow_subset_frontier_compl_component hF hreg hflow0 hflowF hflowD hflow_add
      p hp_fr hz₀ hp_Ω
  have hcl_inv : ∀ h : Γ, h • (closure (coreComponent F c))ᶜ = (closure (coreComponent F c))ᶜ := by
    intro h
    let eH : ℍ ≃ₜ ℍ :=
      { toEquiv := MulAction.toPerm h
        continuous_toFun := continuous_const_smul h
        continuous_invFun := continuous_const_smul h⁻¹ }
    have himg : ∀ S : Set ℍ, ⇑eH '' S = h • S := fun _ ↦ rfl
    have hcl : h • closure (coreComponent F c) = closure (coreComponent F c) := by
      rw [← himg, eH.image_closure, himg, hcore_inv h]
    ext z
    simp only [mem_compl_iff, mem_smul_set_iff_inv_smul_mem]
    constructor
    · intro h1 h2
      apply h1
      rw [← hcl] at h2
      obtain ⟨w, hw, heq⟩ := h2
      have hzw : h⁻¹ • z = w := by rw [← heq, inv_smul_smul]
      rwa [hzw]
    · intro h1 h2
      apply h1
      rw [← hcl]
      exact ⟨h⁻¹ • z, h2, smul_inv_smul h z⟩
  have hsmul_comp : ∀ h : Γ,
      h • Ω = connectedComponentIn (closure (coreComponent F c))ᶜ (h • z₀) := by
    intro h
    let eH : ℍ ≃ₜ ℍ :=
      { toEquiv := MulAction.toPerm h
        continuous_toFun := continuous_const_smul h
        continuous_invFun := continuous_const_smul h⁻¹ }
    have himg : ∀ S : Set ℍ, ⇑eH '' S = h • S := fun _ ↦ rfl
    have heq := eH.image_connectedComponentIn hz₀
    rw [himg, himg, hcl_inv h] at heq
    exact heq
  ext h
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  constructor
  · intro hΩ_eq
    have hmem : h ∈ {k : Γ | k • Set.range (flow p) = Set.range (flow p)} := by
      let eH : ℍ ≃ₜ ℍ :=
        { toEquiv := MulAction.toPerm h
          continuous_toFun := continuous_const_smul h
          continuous_invFun := continuous_const_smul h⁻¹ }
      have himg : ∀ S : Set ℍ, ⇑eH '' S = h • S := fun _ ↦ rfl
      change h • Set.range (flow p) = Set.range (flow p)
      rw [← hfrΩ, ← himg, eH.image_frontier, himg, hΩ_eq]
    rwa [hstab_range] at hmem
  · intro hh
    have hrange_eq : h • Set.range (flow p) = Set.range (flow p) := by
      have hh' : h ∈ {k : Γ | k • Set.range (flow p) = Set.range (flow p)} := by
        rw [hstab_range]; exact hh
      exact hh'
    have hz₀_h : h • z₀ ∈ (closure (coreComponent F c))ᶜ := by
      rw [← hcl_inv h]; exact ⟨z₀, hz₀, rfl⟩
    let eH : ℍ ≃ₜ ℍ :=
      { toEquiv := MulAction.toPerm h
        continuous_toFun := continuous_const_smul h
        continuous_invFun := continuous_const_smul h⁻¹ }
    have himg : ∀ S : Set ℍ, ⇑eH '' S = h • S := fun _ ↦ rfl
    have hp_in_fr :
        p.1 ∈ frontier (connectedComponentIn (closure (coreComponent F c))ᶜ (h • z₀)) := by
      rw [← hsmul_comp h, ← himg, ← eH.image_frontier, himg, hfrΩ, hrange_eq, ← hfrΩ]
      exact hrange_frΩ ⟨0, hflow0 p⟩
    rw [hsmul_comp h]
    exact huniq (h • z₀) hz₀_h ⟨p.1, ⟨0, hflow0 p⟩, hp_in_fr⟩

/-- **Removing a closed, open-ball-enclosed hole from an open connected subset of `ℂ`
preserves connectedness.** -/
theorem isConnected_sdiff_of_isOpen_isConnected {D B K : Set ℂ}
    (hD_open : IsOpen D) (hD_conn : IsConnected D)
    (hB_open : IsOpen B) (hBD : B ⊆ D) (hK_cl : IsClosed K) (hKB : K ⊆ B)
    (hBK_conn : IsConnected (B \ K)) : IsConnected (D \ K) := by
  refine ⟨⟨hBK_conn.nonempty.some, hBD hBK_conn.nonempty.some_mem.1,
    hBK_conn.nonempty.some_mem.2⟩, isPreconnected_iff_subset_of_disjoint.mpr ?_⟩
  intro U V hU hV hsub hdisj
  have hDK_open : IsOpen (D \ K) := hD_open.sdiff hK_cl
  let U' := U ∩ (D \ K)
  let V' := V ∩ (D \ K)
  have hU'_open : IsOpen U' := hU.inter hDK_open
  have hV'_open : IsOpen V' := hV.inter hDK_open
  have hU'V'_eq : U' ∪ V' = D \ K := by
    ext z
    simp only [U', V', mem_union, mem_inter_iff]
    constructor
    · rintro (⟨_, hz⟩ | ⟨_, hz⟩) <;> exact hz
    · intro hz
      rcases hsub hz with hzU | hzV
      · exact Or.inl ⟨hzU, hz⟩
      · exact Or.inr ⟨hzV, hz⟩
  have hU'V'_disj : Disjoint U' V' := by
    rw [Set.disjoint_left]
    rintro z ⟨hzU, hzDK⟩ ⟨hzV, _⟩
    have hmem : z ∈ D \ K ∩ (U ∩ V) := ⟨hzDK, hzU, hzV⟩
    rw [hdisj] at hmem
    exact hmem
  have hBK_sub : B \ K ⊆ U' ∪ V' := hU'V'_eq.symm ▸ sdiff_subset_sdiff_left hBD
  have hBK_or : B \ K ⊆ U' ∨ B \ K ⊆ V' :=
    hBK_conn.isPreconnected.subset_or_subset hU'_open hV'_open hU'V'_disj hBK_sub
  have hstep : ∀ {A C : Set ℂ}, IsOpen A → IsOpen C → A ∪ C = D \ K →
      Disjoint A C → B \ K ⊆ A → D \ K ⊆ A := by
    intro A C hA hC hAC hdisjAC hBA
    have hAB_open : IsOpen (A ∪ B) := hA.union hB_open
    have hD_sub : D ⊆ (A ∪ B) ∪ C := fun z hz ↦ by
      by_cases hzK : z ∈ K
      · exact Or.inl (Or.inr (hKB hzK))
      · rcases (hAC.symm ▸ ⟨hz, hzK⟩ : z ∈ A ∪ C) with hA' | hC'
        · exact Or.inl (Or.inl hA')
        · exact Or.inr hC'
    have hdisj_AB_C : Disjoint (A ∪ B) C := by
      rw [Set.disjoint_left]
      rintro z hzAB hzC
      have hzDK : z ∈ D \ K := hAC ▸ Or.inr hzC
      rcases hzAB with hzA | hzB
      · exact Set.disjoint_left.mp hdisjAC hzA hzC
      · exact Set.disjoint_left.mp hdisjAC (hBA ⟨hzB, hzDK.2⟩) hzC
    have hD_or := hD_conn.isPreconnected.subset_or_subset hAB_open hC hdisj_AB_C hD_sub
    rcases hD_or with hD_AB | hD_C
    · intro z hz
      rcases hD_AB hz.1 with hzA | hzB
      · exact hzA
      · exact hBA ⟨hzB, hz.2⟩
    · exfalso
      obtain ⟨w, hwBK⟩ := hBK_conn.nonempty
      have hwC : w ∈ C := hD_C (hBD hwBK.1)
      exact Set.disjoint_left.mp hdisjAC (hBA hwBK) hwC
  rcases hBK_or with hB_U | hB_V
  · left
    exact (hstep hU'_open hV'_open hU'V'_eq hU'V'_disj hB_U).trans inter_subset_left
  · right
    exact (hstep hV'_open hU'_open (union_comm U' V' ▸ hU'V'_eq) hU'V'_disj.symm hB_V).trans
      inter_subset_left

/-- **Exact preimage identification `Ω = Φ ⁻¹' (filledHull J \ J)`.**
When `(filledHull J \ J) ∩ Set.range Φ` is connected and `Φ` is a holomorphic deck projection
with fiber `Φ z₁ = Φ z₂ ↔ ∃ n : ℤ, z₁ = (g ^ n) • z₂` and `(g ^ n) • Ω = Ω`, `Ω` equals
the full preimage `Φ ⁻¹' (filledHull J \ J)`. -/
theorem domain_eq_preimage_filledHull_sdiff {Γ : Subgroup PSL(2, ℝ)}
    {F : ℂ → ℝ} {c : ℝ}
    {z₀ : ℍ} (hz₀ : z₀ ∈ (closure (coreComponent F c))ᶜ)
    {g : Γ} {s : PSL(2, ℝ)} {G : ℂ → ℂ} {J : Set ℂ}
    (hG_diff : DifferentiableOn ℂ G {ζ : ℂ | 0 < ζ.im})
    (hG_deriv_ne : ∀ ζ : ℂ, 0 < ζ.im → deriv G ζ ≠ 0)
    (hΦ_eq_iff : ∀ z₁ z₂ : ℍ,
      G ((s • z₁ : ℍ) : ℂ) = G ((s • z₂ : ℍ) : ℂ) ↔ ∃ n : ℤ, z₁ = (g ^ n) • z₂)
    (hΩ_inside : (fun z ↦ G ((s • z : ℍ) : ℂ)) ''
      connectedComponentIn (closure (coreComponent F c))ᶜ z₀ ⊆ filledHull J \ J)
    (hC₀_outside : (fun z ↦ G ((s • z : ℍ) : ℂ)) '' coreComponent F c ⊆ (filledHull J)ᶜ)
    (hJ_jordan : IsJordanCurve J)
    (hΩ_zpow : ∀ n : ℤ, (g ^ n) • connectedComponentIn (closure (coreComponent F c))ᶜ z₀ =
      connectedComponentIn (closure (coreComponent F c))ᶜ z₀)
    (hTarget_conn : IsConnected ((filledHull J \ J) ∩
      Set.range (fun z : ℍ ↦ G ((s • z : ℍ) : ℂ)))) :
    connectedComponentIn (closure (coreComponent F c))ᶜ z₀ =
      {z : ℍ | G ((s • z : ℍ) : ℂ) ∈ filledHull J \ J} := by
  let Φ : ℍ → ℂ := fun z ↦ G ((s • z : ℍ) : ℂ)
  let Ω : Set ℍ := connectedComponentIn (closure (coreComponent F c))ᶜ z₀
  let W : Set ℍ := {z : ℍ | Φ z ∈ filledHull J \ J}
  have hΨC_deriv : ∀ z : ℍ,
      HasDerivAt (fun w : ℂ ↦ G ((s • UpperHalfPlane.ofComplex w : ℍ) : ℂ))
        (deriv G ((s • z : ℍ) : ℂ) * smulDeriv s z) (z : ℂ) := by
    intro z
    have hs_deriv : HasDerivAt (fun w : ℂ ↦ ((s • UpperHalfPlane.ofComplex w : ℍ) : ℂ))
        (smulDeriv s z) (z : ℂ) :=
      (hasStrictDerivAt_coe_smul s z).hasDerivAt
    have hU : {ζ : ℂ | 0 < ζ.im} ∈ 𝓝 ((s • z : ℍ) : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (s • z).im_pos
    have hGd : HasDerivAt G (deriv G ((s • z : ℍ) : ℂ))
        (((s • UpperHalfPlane.ofComplex (z : ℂ) : ℍ) : ℂ)) := by
      rw [UpperHalfPlane.ofComplex_apply]
      exact (hG_diff.differentiableAt hU).hasDerivAt
    exact hGd.comp (z : ℂ) hs_deriv
  have hΦ_cont : Continuous Φ := by
    have hfun : Φ = fun z : ℍ ↦ G ((s • UpperHalfPlane.ofComplex (z : ℂ) : ℍ) : ℂ) := by
      ext z; simp [Φ, UpperHalfPlane.ofComplex_apply]
    rw [hfun]
    exact continuous_iff_continuousAt.mpr fun z ↦
      (hΨC_deriv z).continuousAt.comp UpperHalfPlane.continuous_coe.continuousAt
  have hΦ_isOpenMap : IsOpenMap Φ := by
    intro U hU_open
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, hzU, rfl⟩
    let ΨC : ℂ → ℂ := fun w ↦ G ((s • UpperHalfPlane.ofComplex w : ℍ) : ℂ)
    have hΨC_diffOn : DifferentiableOn ℂ ΨC {ζ : ℂ | 0 < ζ.im} :=
      fun ζ (hζ : 0 < ζ.im) ↦ (hΨC_deriv ⟨ζ, hζ⟩).differentiableAt.differentiableWithinAt
    have hΨC_smooth : ContDiffAt ℂ 1 ΨC (z : ℂ) :=
      (hΨC_diffOn.contDiffOn (isOpen_lt continuous_const Complex.continuous_im)).contDiffAt
        ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos)
    have hΨC_strict : HasStrictDerivAt ΨC
        (deriv G ((s • z : ℍ) : ℂ) * smulDeriv s z) (z : ℂ) :=
      hΨC_smooth.hasStrictDerivAt (hΨC_deriv z) one_ne_zero
    have hd_ne : deriv G ((s • z : ℍ) : ℂ) * smulDeriv s z ≠ 0 :=
      mul_ne_zero (hG_deriv_ne _ (s • z).im_pos) (smulDeriv_ne_zero s z)
    let linEquiv : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hd_ne)
    have hΨC_fstrict : HasStrictFDerivAt ΨC (linEquiv : ℂ →L[ℂ] ℂ) (z : ℂ) := by
      convert hΨC_strict.hasStrictFDerivAt
      apply ContinuousLinearMap.ext
      intro w
      simp [linEquiv, ContinuousLinearEquiv.unitsEquivAut_apply, smul_eq_mul]
    let eΨ := hΨC_fstrict.toOpenPartialHomeomorph ΨC
    let U_C : Set ℂ := (UpperHalfPlane.coe '' U) ∩ eΨ.source
    have hUC_open : IsOpen U_C :=
      (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap U hU_open).inter eΨ.open_source
    have hz_UC : (z : ℂ) ∈ U_C :=
      ⟨⟨z, hzU, rfl⟩, hΨC_fstrict.mem_toOpenPartialHomeomorph_source⟩
    have hW_open : IsOpen (ΨC '' U_C) := by
      have heq : ΨC '' U_C = eΨ '' U_C := Set.image_congr fun _ _ ↦ rfl
      rw [heq]
      exact eΨ.isOpen_image_of_subset_source hUC_open inter_subset_right
    have hz_in : Φ z ∈ ΨC '' U_C :=
      ⟨(z : ℂ), hz_UC, by simp [ΨC, Φ, UpperHalfPlane.ofComplex_apply]⟩
    refine Filter.mem_of_superset (hW_open.mem_nhds hz_in) ?_
    rintro _ ⟨_, ⟨⟨w, hwU, rfl⟩, -⟩, rfl⟩
    exact ⟨w, hwU, by simp [ΨC, Φ, UpperHalfPlane.ofComplex_apply]⟩
  have hΩ_sub_W : Ω ⊆ W := fun z hz ↦ hΩ_inside ⟨z, hz, rfl⟩
  have hΩ_open : IsOpen Ω := isClosed_closure.isOpen_compl.connectedComponentIn
  have hW_open : IsOpen W := hJ_jordan.isClosed.isOpen_filledHull_sdiff.preimage hΦ_cont
  have hz₀_in_Ω : z₀ ∈ Ω := mem_connectedComponentIn hz₀
  have hW_sdiff_open : IsOpen (W \ Ω) := by
    have hΩ_closed_in_W : W ∩ closure Ω ⊆ Ω := by
      rintro z ⟨hzW, hz_clΩ⟩
      have hz_compl : z ∈ (closure (coreComponent F c))ᶜ := by
        intro hz_clC₀
        have hΦz_out : Φ z ∈ closure (filledHull J)ᶜ :=
          closure_mono hC₀_outside (image_closure_subset_closure_image hΦ_cont ⟨z, hz_clC₀, rfl⟩)
        rw [hJ_jordan.closure_compl_filledHull] at hΦz_out
        exact hΦz_out hzW
      have hconn_cl : IsPreconnected (insert z Ω) :=
        isPreconnected_connectedComponentIn.subset_closure (subset_insert z Ω)
          (insert_subset hz_clΩ subset_closure)
      have hsub_compl : insert z Ω ⊆ (closure (coreComponent F c))ᶜ :=
        insert_subset hz_compl (connectedComponentIn_subset _ _)
      exact (hconn_cl.subset_connectedComponentIn (mem_insert_of_mem z hz₀_in_Ω) hsub_compl)
        (mem_insert z Ω)
    rw [show W \ Ω = W ∩ (closure Ω)ᶜ by
      ext z
      exact ⟨fun ⟨hzW, hzΩ⟩ ↦ ⟨hzW, fun hcl ↦ hzΩ (hΩ_closed_in_W ⟨hzW, hcl⟩)⟩,
        fun ⟨hzW, hcl⟩ ↦ ⟨hzW, fun hΩ ↦ hcl (subset_closure hΩ)⟩⟩]
    exact hW_open.inter isClosed_closure.isOpen_compl
  have himg_union : (Φ '' Ω) ∪ (Φ '' (W \ Ω)) = (filledHull J \ J) ∩ Set.range Φ := by
    ext w
    constructor
    · rintro (⟨z, hzΩ, rfl⟩ | ⟨z, ⟨hzW, _⟩, rfl⟩)
      · exact ⟨hΩ_inside ⟨z, hzΩ, rfl⟩, ⟨z, rfl⟩⟩
      · exact ⟨hzW, ⟨z, rfl⟩⟩
    · rintro ⟨hw_in, ⟨z, rfl⟩⟩
      by_cases hzΩ : z ∈ Ω
      · exact Or.inl ⟨z, hzΩ, rfl⟩
      · exact Or.inr ⟨z, ⟨hw_in, hzΩ⟩, rfl⟩
  have himg_disj : Disjoint (Φ '' Ω) (Φ '' (W \ Ω)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, ⟨_, hz₂⟩, heq⟩
    obtain ⟨n, rfl⟩ := (hΦ_eq_iff z₂ z₁).mp heq
    have hmem : (g ^ n) • z₁ ∈ Ω := by
      change (g ^ n) • z₁ ∈ connectedComponentIn (closure (coreComponent F c))ᶜ z₀
      rw [← hΩ_zpow n]
      exact ⟨z₁, hz₁, rfl⟩
    exact hz₂ hmem
  have h_or := hTarget_conn.isPreconnected.subset_or_subset (hΦ_isOpenMap Ω hΩ_open)
    (hΦ_isOpenMap (W \ Ω) hW_sdiff_open) himg_disj himg_union.symm.subset
  have hW_sub_Ω : W ⊆ Ω := by
    intro z hzW
    rcases h_or with h_all | h_all
    · by_contra hz_not
      have hmem : Φ z ∈ Φ '' (W \ Ω) := ⟨z, ⟨hzW, hz_not⟩, rfl⟩
      have hmem' : Φ z ∈ Φ '' Ω := h_all ⟨hzW, ⟨z, rfl⟩⟩
      exact Set.disjoint_left.mp himg_disj hmem' hmem
    · exfalso
      have hmem : Φ z₀ ∈ Φ '' Ω := ⟨z₀, hz₀_in_Ω, rfl⟩
      have hmem' : Φ z₀ ∈ Φ '' (W \ Ω) := h_all ⟨hΩ_inside hmem, ⟨z₀, rfl⟩⟩
      exact Set.disjoint_left.mp himg_disj hmem hmem'
  exact Subset.antisymm hΩ_sub_W hW_sub_Ω

/-- **Winding-number enclosure of `0` via logarithmic lift.**
If `σ = Complex.exp ∘ L` on `ℝ` where `L` is `C^1` with `L T = L 0 + k * (2πi)` (`k = ±1`) and
`T > 0`, then `0 ∈ filledHull (σ '' Icc 0 T) \ (σ '' Icc 0 T)`. -/
theorem zero_mem_filledHull_exp_of_period {L L' : ℝ → ℂ} {T : ℝ}
    (hT_pos : 0 < T) (hL_deriv : ∀ t, HasDerivAt L (L' t) t) (hL'_cont : Continuous L')
    {k : ℤ} (hk : k = 1 ∨ k = -1) (hL_per : L T = L 0 + (k : ℂ) * (2 * Real.pi * Complex.I)) :
    (0 : ℂ) ∈ filledHull ((fun t ↦ Complex.exp (L t)) '' Icc 0 T) \
      ((fun t ↦ Complex.exp (L t)) '' Icc 0 T) := by
  let σ : ℝ → ℂ := fun t ↦ Complex.exp (L t)
  let σ' : ℝ → ℂ := fun t ↦ Complex.exp (L t) * L' t
  have hσ_deriv : ∀ t, HasDerivAt σ (σ' t) t := fun t ↦ (hL_deriv t).cexp
  have hσ'_cont : Continuous σ' := (Complex.continuous_exp.comp (continuous_iff_continuousAt.mpr
    fun t ↦ (hL_deriv t).continuousAt)).mul hL'_cont
  have hσ_ac : AbsolutelyContinuousOnInterval σ 0 T :=
    absolutelyContinuousOnInterval_of_hasDerivAt hσ_deriv hσ'_cont 0 T
  have hσ_closed : σ 0 = σ T := by
    simp only [σ, hL_per, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have h0_not : (0 : ℂ) ∉ σ '' Icc 0 T := by
    rintro ⟨t, _, ht⟩; exact Complex.exp_ne_zero (L t) ht
  have h0_not_uIcc : (0 : ℂ) ∉ σ '' uIcc 0 T := by
    rwa [Set.uIcc_of_le hT_pos.le]
  have hw_eq : windingNumber σ 0 T 0 = (k : ℂ) := by
    rw [hσ_ac.windingNumber_eq_integral h0_not_uIcc]
    have hint_eq : (fun t ↦ (σ t - 0)⁻¹ * deriv σ t) = L' := by
      ext t
      have hdt : deriv σ t = σ t * L' t := (hσ_deriv t).deriv
      rw [sub_zero, hdt, ← mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul]
    rw [hint_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hL_deriv t)
      (hL'_cont.intervalIntegrable 0 T), hL_per, add_sub_cancel_left]
    have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    field_simp [h2piI]
  have h0_mem_hull : (0 : ℂ) ∈ filledHull (σ '' Icc 0 T) := by
    by_contra hnot
    have hw0 := hσ_ac.windingNumber_eq_zero_of_notMem_filledHull hσ_closed
      (by simpa [Set.uIcc_of_le hT_pos.le] using hnot)
    rw [hw_eq] at hw0
    rcases hk with rfl | rfl <;> norm_num at hw0
  exact ⟨h0_mem_hull, h0_not⟩

/-- For any compact `J ⊆ Metric.ball 0 R` (`R > 0`), `filledHull J ⊆ Metric.closedBall 0 r` for
some `r ∈ (0, R)`. -/
theorem filledHull_subset_closedBall_lt_of_subset_ball {J : Set ℂ} (hJ_comp : IsCompact J)
    {R : ℝ} (hR_pos : 0 < R) (hJ_sub : J ⊆ Metric.ball 0 R) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ filledHull J ⊆ Metric.closedBall 0 r := by
  rcases J.eq_empty_or_nonempty with rfl | hJ_ne
  · exact ⟨R / 2, half_pos hR_pos, half_lt_self hR_pos, by rw [TauCeti.filledHull_empty]; simp⟩
  · obtain ⟨w₀, hw₀_mem, hw₀_max⟩ := hJ_comp.exists_isMaxOn hJ_ne continuous_norm.continuousOn
    have hw₀_lt : ‖w₀‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hJ_sub hw₀_mem
    let r := max ‖w₀‖ (R / 2)
    have hr_pos : 0 < r := lt_of_lt_of_le (half_pos hR_pos) (le_max_right _ _)
    have hr_lt : r < R := max_lt hw₀_lt (half_lt_self hR_pos)
    refine ⟨r, hr_pos, hr_lt, ?_⟩
    have hJ_cb : J ⊆ Metric.closedBall 0 r := fun w hw ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hw₀_max hw).trans (le_max_left _ _)
    have hcb_hull : filledHull (Metric.closedBall (0 : ℂ) r) ⊆ Metric.closedBall (0 : ℂ) r :=
      (filledHull_subset_closedConvexHull (Metric.nonempty_closedBall.mpr hr_pos.le)).trans
        (closedConvexHull_min Subset.rfl (convex_closedBall (0 : ℂ) r) Metric.isClosed_closedBall)
    exact (filledHull_mono hJ_cb).trans hcb_hull

/-- If `J ⊆ ℂ` is compact, `0 ∈ filledHull J \ J`, and `∀ w ∈ J, r₁ < ‖w‖` (`0 ≤ r₁`), then
`Metric.ball 0 r₂ ⊆ filledHull J \ J` for some `r₂ > r₁`. -/
theorem ball_subset_filledHull_sdiff_of_zero_mem {J : Set ℂ} (hJ_comp : IsCompact J)
    (h0_mem : (0 : ℂ) ∈ filledHull J \ J) {r₁ : ℝ} (hr₁ : 0 ≤ r₁)
    (hJ_out : ∀ w ∈ J, r₁ < ‖w‖) :
    ∃ r₂ : ℝ, r₁ < r₂ ∧ Metric.ball (0 : ℂ) r₂ ⊆ filledHull J \ J := by
  rcases J.eq_empty_or_nonempty with rfl | hJ_ne
  · exfalso
    have h0 := h0_mem.1
    rw [TauCeti.filledHull_empty] at h0
    exact h0
  · obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := hJ_comp.exists_isMinOn hJ_ne continuous_norm.continuousOn
    have hr₂_gt : r₁ < ‖w₀‖ := hJ_out w₀ hw₀_mem
    refine ⟨‖w₀‖, hr₂_gt, ?_⟩
    have hball_disj : Disjoint (Metric.ball (0 : ℂ) ‖w₀‖) J := by
      refine Set.disjoint_left.mpr fun ζ hζ hζJ ↦ ?_
      have h1 : ‖ζ‖ < ‖w₀‖ := by simpa [Metric.mem_ball, dist_zero_right] using hζ
      exact not_lt_of_ge (hw₀_min hζJ) h1
    have h0_in_ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) ‖w₀‖ :=
      Metric.mem_ball_self (lt_of_le_of_lt hr₁ hr₂_gt)
    have hsub := (convex_ball (0 : ℂ) ‖w₀‖).isPreconnected.subset_filledHull hball_disj
      ⟨0, h0_in_ball, h0_mem.1⟩
    exact fun ζ hζ ↦ ⟨hsub hζ, Set.disjoint_left.mp hball_disj hζ⟩

end Fuchsian

end
