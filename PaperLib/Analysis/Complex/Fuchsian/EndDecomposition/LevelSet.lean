/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import TauCeti.Analysis.Complex.Fuchsian.ProperAction
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action

import PaperLib.Analysis.Calculus.QuantitativeSard.Federer
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.GroupTheory.Finiteness
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Hausdorff
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Manifold
import TauCeti.Analysis.Complex.UpperHalfPlane.SmulDeriv
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Regular Level Sets and Invariant Tangent Flows for Finitely Generated Fuchsian Groups

Given a finitely generated discrete subgroup `Γ ≤ PSL(2, ℝ)`, this module constructs a smooth
`Γ`-invariant function `F : ℍ → ℝ` that is at least `1` on a connected `Γ`-invariant cocompact
core `Γ • K_conn` and vanishes outside `Γ • K_supp` for a compact set `K_supp ⊆ ℍ`. Applying the
quantitative Sard–Federer theorem yields a regular value `c ∈ (0, 1)` of `F`.

On the regular level set `F⁻¹(c)`, the rotated gradient vector field is smooth and `Γ`-equivariant,
has bounded Euclidean and hyperbolic speed, and preserves `F`. Every integral curve starting on
`F⁻¹(c)` exists globally, remains in `F⁻¹(c)`, and projects to a periodic orbit in the compact
quotient `Γ \ F⁻¹(c)`. Consequently, `Γ \ F⁻¹(c)` decomposes into finitely many `Γ`-orbits of
embedded curves, each stabilized by a cyclic subgroup `⟨g⟩ ≤ Γ`.

## Main declarations

* `Fuchsian.levelFlowField` — the rotated-gradient vector field on `ℂ` tangent to the level sets
  of `F`, scaled to unit hyperbolic speed on regular points in `{z : ℂ | 0 < z.im}`.
* `Fuchsian.exists_invariant_regular_levelSet` — constructs a smooth `Γ`-invariant function
  `F : ℂ → ℝ`, a compact path-connected core `K_conn`, a compact support witness `K_supp`, and a
  regular value `c ∈ (0, 1)` with `1 ≤ F` on `Γ • K_conn`, `F = 0` off `Γ • K_supp`, and nonzero
  `fderiv` along `{z : ℍ | F z = c}`.
* `Fuchsian.exists_levelSet_global_flow` — constructs the global `Γ`-equivariant additive flow
  `flow : {z : ℍ // F z = c} → ℝ → ℍ` on a regular level set `{z : ℍ | F z = c}`.

## Source correspondence

* Smooth `Γ`-invariant regular level sets and global `Γ`-equivariant tangent flow: supports the
  geometric end decomposition of finitely generated torsion-free Fuchsian groups in
  `PaperLib.Analysis.Complex.Fuchsian.EndDecomposition`.
-/

public section

noncomputable section

open Complex Filter Matrix.ProjectiveSpecialLinearGroup MeasureTheory Metric MulAction Set Topology
open UpperHalfPlane
open scoped ContDiff Manifold MatrixGroups NNReal Pointwise Real

namespace Fuchsian

/-! ### 1. Connected Core for a Finitely Generated Subgroup -/

/-- The straight Euclidean segment map `ℝ → ℍ` joining `p` to `q` on `[0, 1]`. -/
private def upperSeg (p q : ℍ) (t : ℝ) : ℍ :=
  let s := min (max t 0) 1
  ⟨(1 - s) * (p : ℂ) + s * (q : ℂ), by
    have hs0 : 0 ≤ s := le_min (le_max_right t 0) zero_le_one
    have hs1 : s ≤ 1 := min_le_right _ _
    simp only [Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
      Complex.sub_im, Complex.one_im, Complex.ofReal_im, sub_self, zero_mul, add_zero, coe_im]
    rcases eq_or_lt_of_le hs0 with h0 | h0
    · rw [← h0]; simpa using p.im_pos
    · have : 0 ≤ (1 - s) * p.im := mul_nonneg (by linarith) p.im_pos.le
      have : 0 < s * q.im := mul_pos h0 q.im_pos
      linarith⟩

private lemma continuous_upperSeg (p q : ℍ) : Continuous (upperSeg p q) := by
  rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
  change Continuous fun t : ℝ ↦
    (1 - ((min (max t 0) 1 : ℝ) : ℂ)) * (p : ℂ) + ((min (max t 0) 1 : ℝ) : ℂ) * (q : ℂ)
  fun_prop

private lemma upperSeg_zero (p q : ℍ) : upperSeg p q 0 = p := by
  apply UpperHalfPlane.ext
  simp [upperSeg]

private lemma upperSeg_one (p q : ℍ) : upperSeg p q 1 = q := by
  apply UpperHalfPlane.ext
  simp [upperSeg]

/-- Every finitely generated subgroup `Γ ≤ PSL(2, ℝ)` admits a compact path-connected set `K ⊆ ℍ`
containing `UpperHalfPlane.I` whose `Γ`-saturation `⋃ g : Γ, g • K` is path-connected. -/
private lemma exists_compact_connected_core {Γ : Subgroup PSL(2, ℝ)} (hfg : Γ.FG) :
    ∃ K : Set ℍ, IsCompact K ∧ IsPathConnected K ∧ UpperHalfPlane.I ∈ K ∧
      IsPathConnected (⋃ g : Γ, g • K) := by
  classical
  obtain ⟨S₀, hS₀_cl, hS₀_fin⟩ := (Subgroup.fg_iff Γ).mp hfg
  let S : Finset PSL(2, ℝ) := hS₀_fin.toFinset
  have hS_cl : Subgroup.closure (S : Set PSL(2, ℝ)) = Γ := by simpa [S] using hS₀_cl
  let segSet : PSL(2, ℝ) → Set ℍ :=
    fun g ↦ upperSeg UpperHalfPlane.I (g • UpperHalfPlane.I) '' Icc (0 : ℝ) 1
  let K : Set ℍ := {UpperHalfPlane.I} ∪ (⋃ g ∈ S, segSet g) ∪ (⋃ g ∈ S, segSet g⁻¹)
  have hI_mem : UpperHalfPlane.I ∈ K := Or.inl (Or.inl rfl)
  have hseg_cpt : ∀ g : PSL(2, ℝ), IsCompact (segSet g) := fun g ↦
    isCompact_Icc.image (continuous_upperSeg _ _)
  have hK_cpt : IsCompact K :=
    (isCompact_singleton.union (S.isCompact_biUnion fun g _ ↦ hseg_cpt g)).union
      (S.isCompact_biUnion fun g _ ↦ hseg_cpt g⁻¹)
  have hseg_joined : ∀ (g : PSL(2, ℝ)) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      JoinedIn (segSet g) UpperHalfPlane.I (upperSeg UpperHalfPlane.I (g • UpperHalfPlane.I) t) :=
    fun g {t} ht ↦ by
      refine ⟨{ toFun := fun s ↦ upperSeg UpperHalfPlane.I (g • UpperHalfPlane.I) ((s : ℝ) * t)
                continuous_toFun := (continuous_upperSeg _ _).comp
                  (continuous_subtype_val.mul continuous_const)
                source' := by simp [upperSeg_zero]
                target' := by simp }, fun s ↦ ?_⟩
      exact ⟨(s : ℝ) * t, ⟨mul_nonneg s.2.1 ht.1, by nlinarith [s.2.1, s.2.2, ht.1, ht.2]⟩, rfl⟩
  have hK_path : IsPathConnected K := by
    refine ⟨UpperHalfPlane.I, hI_mem, fun y hy ↦ ?_⟩
    rcases hy with (rfl | hy1) | hy2
    · exact JoinedIn.refl hI_mem
    · obtain ⟨g, hgS, t, ht, rfl⟩ := mem_iUnion₂.mp hy1
      exact (hseg_joined g ht).mono fun _ hz ↦ Or.inl (Or.inr (mem_iUnion₂.mpr ⟨g, hgS, hz⟩))
    · obtain ⟨g, hgS, t, ht, rfl⟩ := mem_iUnion₂.mp hy2
      exact (hseg_joined g⁻¹ ht).mono fun _ hz ↦ Or.inr (mem_iUnion₂.mpr ⟨g, hgS, hz⟩)
  set X : Set ℍ := ⋃ g : Γ, g • K
  have hI_X : UpperHalfPlane.I ∈ X := mem_iUnion.mpr ⟨1, by simpa using hI_mem⟩
  have hsmul_joined : ∀ (γ : Γ) {a b : ℍ}, JoinedIn X a b → JoinedIn X (γ • a) (γ • b) := by
    intro γ a b ⟨p, hp⟩
    refine ⟨p.map (continuous_const_smul γ), fun s ↦ ?_⟩
    obtain ⟨g, hg⟩ := mem_iUnion.mp (hp s)
    refine mem_iUnion.mpr ⟨γ * g, ?_⟩
    rw [mul_smul]
    exact Set.smul_mem_smul_set hg
  have hgen_joined : ∀ g : PSL(2, ℝ), g ∈ Subgroup.closure (S : Set PSL(2, ℝ)) →
      ∀ (hgΓ : g ∈ Γ), JoinedIn X UpperHalfPlane.I ((⟨g, hgΓ⟩ : Γ) • UpperHalfPlane.I) := by
    intro g hg
    refine Subgroup.closure_induction (p := fun g _ ↦ ∀ hgΓ : g ∈ Γ,
      JoinedIn X UpperHalfPlane.I ((⟨g, hgΓ⟩ : Γ) • UpperHalfPlane.I)) ?_ ?_ ?_ ?_ hg
    · intro s hsS hsΓ
      have h1 := hseg_joined s (right_mem_Icc.mpr zero_le_one)
      rw [upperSeg_one] at h1
      have hsub : segSet s ⊆ X := fun z hz ↦ by
        refine mem_iUnion.mpr ⟨1, ?_⟩
        rw [one_smul]
        exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨s, hsS, hz⟩))
      exact h1.mono hsub
    · intro _
      simpa using JoinedIn.refl hI_X
    · intro a b ha hb iha ihb habΓ
      have haΓ : a ∈ Γ := hS_cl ▸ ha
      have hbΓ : b ∈ Γ := hS_cl ▸ hb
      have h2 := hsmul_joined ⟨a, haΓ⟩ (ihb hbΓ)
      have heq : (⟨a, haΓ⟩ : Γ) • ((⟨b, hbΓ⟩ : Γ) • UpperHalfPlane.I) =
          (⟨a * b, habΓ⟩ : Γ) • UpperHalfPlane.I := by simp [mul_smul]
      rw [heq] at h2
      exact (iha haΓ).trans h2
    · intro a ha iha ha_invΓ
      have haΓ : a ∈ Γ := hS_cl ▸ ha
      have h2 := hsmul_joined ⟨a⁻¹, ha_invΓ⟩ (iha haΓ)
      have heq : (⟨a⁻¹, ha_invΓ⟩ : Γ) • ((⟨a, haΓ⟩ : Γ) • UpperHalfPlane.I) = UpperHalfPlane.I := by
        simp [Subgroup.smul_def, inv_smul_smul]
      rw [heq] at h2
      exact h2.symm
  refine ⟨K, hK_cpt, hK_path, hI_mem, UpperHalfPlane.I, hI_X, fun y hy ↦ ?_⟩
  obtain ⟨γ, z, hzK, rfl⟩ := mem_iUnion.mp hy
  have h1 : JoinedIn X UpperHalfPlane.I (γ • UpperHalfPlane.I) :=
    hgen_joined (γ : PSL(2, ℝ)) (hS_cl.symm ▸ γ.2) γ.2
  have h2 : JoinedIn X (γ • UpperHalfPlane.I) (γ • z) :=
    hsmul_joined γ ((hK_path.joinedIn UpperHalfPlane.I hI_mem z hzK).mono
      fun w hw ↦ mem_iUnion.mpr ⟨1, by simpa using hw⟩)
  exact h1.trans h2

/-! ### 2. Smooth `Γ`-Invariant Function and Sard Regular Level Set -/

/-- Smoothness of `z ↦ ((g • ofComplex z : ℍ) : ℂ)` on the open upper half-plane `{0 < z.im}`
over `ℝ`. -/
private lemma contDiffAt_coe_smul_ofComplex (g : PSL(2, ℝ)) {z : ℂ} (hz : 0 < z.im) :
    ContDiffAt ℝ ∞ (fun w : ℂ ↦ ((g • UpperHalfPlane.ofComplex w : ℍ) : ℂ)) z := by
  let τ : ℍ := ⟨z, hz⟩
  have hm : CMDiffAt ∞ (fun q : ℍ ↦ ((g • q : ℍ) : ℂ)) τ :=
    (UpperHalfPlane.contMDiff_coe (n := ∞) (g • τ)).comp τ (contMDiff_const_smul g τ)
  have hC : ContDiffAt ℂ ∞ (fun w : ℂ ↦ ((g • UpperHalfPlane.ofComplex w : ℍ) : ℂ)) (τ : ℂ) :=
    UpperHalfPlane.contMDiffAt_iff.mp hm
  exact hC.restrict_scalars ℝ

/-- Given a compact subset `K ⊆ ℍ` and a discrete subgroup `Γ ≤ PSL(2, ℝ)`, constructs a smooth
(`C^∞` on `{z : ℂ | 0 < z.im}`) nonnegative `Γ`-invariant function `F : ℂ → ℝ` together with a
compact set `K_supp ⊆ ℍ` such that `1 ≤ F z` for `z ∈ K` and `F z = 0` for `z : ℍ` outside
`Γ • K_supp`. -/
private lemma exists_smooth_invariant_function {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]
    {K : Set ℍ} (hK : IsCompact K) :
    ∃ (F : ℂ → ℝ) (K_supp : Set ℍ),
      IsCompact K_supp ∧ K ⊆ K_supp ∧
      ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im} ∧
      (∀ z : ℍ, 0 ≤ F z) ∧
      (∀ (g : Γ) (z : ℍ), F ((g • z : ℍ) : ℂ) = F z) ∧
      (∀ z ∈ K, 1 ≤ F z) ∧
      (∀ z : ℍ, F z ≠ 0 → ∃ g : Γ, g • z ∈ K_supp) := by
  classical
  have hball_exists : ∀ z : ℍ, ∃ r : ℝ, 0 < r ∧
      Metric.closedBall (z : ℂ) (2 * r) ⊆ {w : ℂ | 0 < w.im} := fun z ↦ by
    refine ⟨z.im / 4, by linarith [z.im_pos], fun w hw ↦ ?_⟩
    change 0 < w.im
    have hdist : ‖w - (z : ℂ)‖ ≤ z.im / 2 := by
      have := mem_closedBall_iff_norm.mp hw; linarith
    have him : |w.im - z.im| ≤ ‖w - (z : ℂ)‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - (z : ℂ))
    linarith [abs_le.mp (him.trans hdist), z.im_pos]
  choose rad hrad_pos hrad_sub using hball_exists
  obtain ⟨pts, hpts_cov⟩ := hK.elim_finite_subcover
    (fun z : ℍ ↦ UpperHalfPlane.coe ⁻¹' Metric.ball (z : ℂ) (rad z))
    (fun z ↦ isOpen_ball.preimage UpperHalfPlane.continuous_coe)
    (fun z _ ↦ mem_iUnion.mpr ⟨z, mem_ball_self (hrad_pos z)⟩)
  let b : ∀ p : ℍ, ContDiffBump (p : ℂ) := fun p ↦
    { rIn := rad p
      rOut := 2 * rad p
      rIn_pos := hrad_pos p
      rIn_lt_rOut := by linarith [hrad_pos p] }
  let χ : ℂ → ℝ := fun w ↦ ∑ p ∈ pts, b p w
  have hχ_smooth : ContDiff ℝ ∞ χ :=
    ContDiff.sum fun p _ ↦ (b p).contDiff (n := ⊤)
  have hχ_nonneg : ∀ w : ℂ, 0 ≤ χ w := fun w ↦
    Finset.sum_nonneg fun p _ ↦ (b p).nonneg' w
  have hχ_ge_one : ∀ z ∈ K, 1 ≤ χ z := fun z hz ↦ by
    obtain ⟨p, hp_mem, hzp⟩ := mem_iUnion₂.mp (hpts_cov hz)
    have hp1 : b p (z : ℂ) = 1 := (b p).one_of_mem_closedBall (ball_subset_closedBall hzp)
    exact hp1 ▸ Finset.single_le_sum (fun q _ ↦ (b q).nonneg' (z : ℂ)) hp_mem
  let C_supp : Set ℂ := ⋃ p ∈ pts, Metric.closedBall (p : ℂ) (2 * rad p)
  have hC_cpt : IsCompact C_supp :=
    pts.isCompact_biUnion fun p _ ↦ isCompact_closedBall (p : ℂ) (2 * rad p)
  have hC_sub : C_supp ⊆ {w : ℂ | 0 < w.im} :=
    iUnion₂_subset fun p _ ↦ hrad_sub p
  have hχ_supp : ∀ w : ℂ, χ w ≠ 0 → w ∈ C_supp := fun w hw ↦ by
    by_contra hnot
    refine hw (Finset.sum_eq_zero fun p hp ↦ (b p).zero_of_le_dist ?_)
    have hnot_p : w ∉ Metric.closedBall (p : ℂ) (2 * rad p) :=
      fun hm ↦ hnot (mem_iUnion₂.mpr ⟨p, hp, hm⟩)
    exact le_of_lt (not_le.mp (hnot_p ∘ mem_closedBall.mpr))
  let K_supp : Set ℍ := K ∪ UpperHalfPlane.ofComplex '' C_supp
  have hK_supp_cpt : IsCompact K_supp := by
    refine hK.union (hC_cpt.image_of_continuousOn ?_)
    intro w hw
    exact (UpperHalfPlane.contMDiffAt_ofComplex (n := ∞)
      (hC_sub hw)).continuousAt.continuousWithinAt
  have hχ_Ksupp : ∀ z : ℍ, χ z ≠ 0 → z ∈ K_supp := fun z hz ↦
    Or.inr ⟨(z : ℂ), hχ_supp z hz, UpperHalfPlane.ofComplex_apply z⟩
  let F : ℂ → ℝ := fun w ↦ ∑' g : Γ, χ ((g • UpperHalfPlane.ofComplex w : ℍ) : ℂ)
  have hloc_fin : ∀ z₀ : ℍ, ∃ U : Set ℂ, IsOpen U ∧ (z₀ : ℂ) ∈ U ∧ U ⊆ {w : ℂ | 0 < w.im} ∧
      ∃ A : Finset Γ, ∀ w ∈ U, ∀ g : Γ, g ∉ A →
        χ ((g • UpperHalfPlane.ofComplex w : ℍ) : ℂ) = 0 := by
    intro z₀
    let V : Set ℍ := Metric.closedBall z₀ 1
    have hV_cpt : IsCompact V := isCompact_closedBall z₀ 1
    have hfin := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) hV_cpt hK_supp_cpt
    let U : Set ℂ := UpperHalfPlane.coe '' Metric.ball z₀ 1
    have hU_open : IsOpen U := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
    have hz₀_U : (z₀ : ℂ) ∈ U := ⟨z₀, mem_ball_self one_pos, rfl⟩
    have hU_sub : U ⊆ {w : ℂ | 0 < w.im} := by rintro _ ⟨q, -, rfl⟩; exact q.im_pos
    refine ⟨U, hU_open, hz₀_U, hU_sub, hfin.toFinset, ?_⟩
    rintro _ ⟨q, hq, rfl⟩ g hg_not
    rw [UpperHalfPlane.ofComplex_apply]
    by_contra hne
    refine hg_not (hfin.mem_toFinset.mpr ?_)
    exact ⟨g • q, ⟨q, ball_subset_closedBall hq, rfl⟩, hχ_Ksupp (g • q) hne⟩
  refine ⟨F, K_supp, hK_supp_cpt, subset_union_left, ?_, ?_, ?_, ?_, ?_⟩
  · intro w (hw : 0 < w.im)
    obtain ⟨U, hU_open, hw_U, -, A, hA⟩ := hloc_fin ⟨w, hw⟩
    have hsum_at : ContDiffAt ℝ ∞
        (fun ζ : ℂ ↦ ∑ g ∈ A, χ ((g • UpperHalfPlane.ofComplex ζ : ℍ) : ℂ)) w :=
      ContDiffAt.sum fun g _ ↦ hχ_smooth.contDiffAt.comp w
        (contDiffAt_coe_smul_ofComplex (g : PSL(2, ℝ)) hw)
    have hev : F =ᶠ[𝓝 w] fun ζ : ℂ ↦ ∑ g ∈ A, χ ((g • UpperHalfPlane.ofComplex ζ : ℍ) : ℂ) :=
      Filter.eventuallyEq_of_mem (hU_open.mem_nhds hw_U) fun ζ hζ ↦ tsum_eq_sum (hA ζ hζ)
    exact (hsum_at.congr_of_eventuallyEq hev).contDiffWithinAt
  · intro z
    obtain ⟨U, _, hz_U, -, A, hA⟩ := hloc_fin z
    dsimp only [F]
    rw [tsum_eq_sum (hA (z : ℂ) hz_U)]
    exact Finset.sum_nonneg fun g _ ↦ hχ_nonneg _
  · intro g z
    dsimp only [F]
    rw [UpperHalfPlane.ofComplex_apply, UpperHalfPlane.ofComplex_apply]
    simp_rw [← mul_smul]
    exact Equiv.tsum_eq (Equiv.mulRight g) fun h ↦ χ ((h • z : ℍ) : ℂ)
  · intro z hz
    obtain ⟨U, _, hz_U, -, A, hA⟩ := hloc_fin z
    dsimp only [F]
    let A₁ : Finset Γ := insert 1 A
    have hA₁ : ∀ g ∉ A₁, χ ((g • UpperHalfPlane.ofComplex (z : ℂ) : ℍ) : ℂ) = 0 :=
      fun g hg ↦ hA (z : ℂ) hz_U g (fun hgA ↦ hg (Finset.mem_insert_of_mem hgA))
    rw [tsum_eq_sum hA₁]
    have h1 : 1 ≤ χ (((1 : Γ) • UpperHalfPlane.ofComplex (z : ℂ) : ℍ) : ℂ) := by
      simpa using hχ_ge_one z hz
    have hmem1 : (1 : Γ) ∈ A₁ := Finset.mem_insert_self 1 A
    exact h1.trans (Finset.single_le_sum
      (f := fun g : Γ ↦ χ ((g • UpperHalfPlane.ofComplex (z : ℂ) : ℍ) : ℂ))
      (fun g _ ↦ hχ_nonneg _) hmem1)
  · intro z hz
    obtain ⟨U, _, hz_U, -, A, hA⟩ := hloc_fin z
    dsimp only [F] at hz
    rw [tsum_eq_sum (hA (z : ℂ) hz_U), UpperHalfPlane.ofComplex_apply] at hz
    obtain ⟨g, -, hg_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    exact ⟨g, hχ_Ksupp (g • z) hg_ne⟩

/-- **Existence of a smooth `Γ`-invariant function and regular level set.**
For any finitely generated discrete subgroup `Γ ≤ PSL(2, ℝ)`, there exist a compact path-connected
core `K_conn ⊆ ℍ` containing `UpperHalfPlane.I`, a compact support witness `K_supp ⊆ ℍ`, a `C^∞`
function `F : ℂ → ℝ` on `{z : ℂ | 0 < z.im}`, and a regular value `c ∈ (0, 1)` such that:
1. `⋃ g : Γ, g • K_conn` is path-connected;
2. `F` is `Γ`-invariant on `ℍ`, nonnegative on `ℍ`, satisfies `1 ≤ F z` on `⋃ g : Γ, g • K_conn`,
   and vanishes outside `⋃ g : Γ, g • K_supp`;
3. For every `z : ℍ` with `F z = c`, `fderiv ℝ F (z : ℂ) ≠ 0`. -/
theorem exists_invariant_regular_levelSet (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    (hfg : Γ.FG) :
    ∃ (K_conn K_supp : Set ℍ) (F : ℂ → ℝ) (c : ℝ),
      IsCompact K_conn ∧ IsPathConnected K_conn ∧ UpperHalfPlane.I ∈ K_conn ∧
      IsPathConnected (⋃ g : Γ, g • K_conn) ∧
      IsCompact K_supp ∧ K_conn ⊆ K_supp ∧
      ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im} ∧
      (∀ z : ℍ, 0 ≤ F z) ∧
      (∀ (g : Γ) (z : ℍ), F ((g • z : ℍ) : ℂ) = F z) ∧
      (∀ z ∈ ⋃ g : Γ, g • K_conn, 1 ≤ F z) ∧
      (∀ z : ℍ, F z ≠ 0 → ∃ g : Γ, g • z ∈ K_supp) ∧
      0 < c ∧ c < 1 ∧
      (∀ z : ℍ, F z = c → fderiv ℝ F (z : ℂ) ≠ 0) := by
  obtain ⟨K_conn, hKc_cpt, hKc_path, hI_Kc, hX_path⟩ := exists_compact_connected_core hfg
  obtain ⟨F, K_supp, hKs_cpt, hKc_sub, hF_smooth, hF_nonneg, hF_inv, hF_ge1, hF_supp⟩ :=
    exists_smooth_invariant_function (Γ := Γ) hKc_cpt
  -- Apply Sard's theorem (`hausdorffMeasure_criticalValuesOn_eq_zero_of_le` with `r = 2`, `s = 1`)
  -- to `F : ℂ → ℝ` on `{z : ℂ | 0 < z.im}`.
  let U : Set ℂ := {z : ℂ | 0 < z.im}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hF_C2 : ContDiffOn ℝ (2 : ℕ) F U := hF_smooth.of_le (by simp)
  have hcrit_zero : μH[(1 : ℝ)] (F '' {z ∈ U | ¬ Function.Surjective (fderiv ℝ F z)}) = 0 := by
    refine MeasureTheory.hausdorffMeasure_criticalValuesOn_eq_zero_of_le hU_open (r := 2)
      (by omega) hF_C2 ?_ ?_ ?_
    · simp [Module.finrank_self]
    · simp [Module.finrank_self, Complex.finrank_real_complex]
    · simp [Module.finrank_self, Complex.finrank_real_complex]
  rw [MeasureTheory.hausdorffMeasure_real] at hcrit_zero
  have hIoo_pos : (volume (Ioo (0 : ℝ) 1) : ENNReal) ≠ 0 := by
    rw [Real.volume_Ioo]
    simp
  have hnot_sub : ¬ Ioo (0 : ℝ) 1 ⊆ F '' {z ∈ U | ¬ Function.Surjective (fderiv ℝ F z)} :=
    fun hsub ↦ hIoo_pos (measure_mono_null hsub hcrit_zero)
  obtain ⟨c, hc_mem, hc_reg⟩ := Set.not_subset.mp hnot_sub
  refine ⟨K_conn, K_supp, F, c, hKc_cpt, hKc_path, hI_Kc, hX_path, hKs_cpt, hKc_sub, hF_smooth,
    hF_nonneg, hF_inv, ?_, hF_supp, hc_mem.1, hc_mem.2, ?_⟩
  · rintro z ⟨_, ⟨g, rfl⟩, w, hw, rfl⟩
    rw [← hF_inv g⁻¹ (g • w), inv_smul_smul]
    exact hF_ge1 w hw
  · intro z hFz hfd0
    refine hc_reg ⟨(z : ℂ), ⟨z.im_pos, fun hsurj ↦ ?_⟩, hFz⟩
    obtain ⟨v, hv⟩ := hsurj 1
    simp [hfd0] at hv

/-! ### 3. Rotated Gradient Vector Field and `Γ`-Equivariance -/

/-- The raw rotated gradient of `F : ℂ → ℝ` at `w : ℂ`:
`rawRotGrad F w = -(fderiv ℝ F w Complex.I) + (fderiv ℝ F w 1) * Complex.I`. -/
@[expose] def rawRotGrad (F : ℂ → ℝ) (w : ℂ) : ℂ :=
  -((fderiv ℝ F w Complex.I : ℝ) : ℂ) + ((fderiv ℝ F w 1 : ℝ) : ℂ) * Complex.I

theorem rawRotGrad_def (F : ℂ → ℝ) (w : ℂ) :
    rawRotGrad F w =
      -((fderiv ℝ F w Complex.I : ℝ) : ℂ) + ((fderiv ℝ F w 1 : ℝ) : ℂ) * Complex.I := rfl

/-- Unit-hyperbolic-speed tangent vector field to the level sets of `F` on `ℂ`:
`levelFlowField F w = (w.im / ‖rawRotGrad F w‖) * rawRotGrad F w`. -/
@[expose] def levelFlowField (F : ℂ → ℝ) (w : ℂ) : ℂ :=
  ((w.im / ‖rawRotGrad F w‖ : ℝ) : ℂ) * rawRotGrad F w

theorem levelFlowField_def (F : ℂ → ℝ) (w : ℂ) :
    levelFlowField F w = ((w.im / ‖rawRotGrad F w‖ : ℝ) : ℂ) * rawRotGrad F w := rfl

theorem apply_eq_re_mul_add_im_mul (L : ℂ →L[ℝ] ℝ) (v : ℂ) :
    L v = v.re * L 1 + v.im * L Complex.I := by
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

@[simp]
theorem fderiv_apply_rawRotGrad_eq_zero (F : ℂ → ℝ) (w : ℂ) :
    fderiv ℝ F w (rawRotGrad F w) = 0 := by
  rw [apply_eq_re_mul_add_im_mul]
  simp [rawRotGrad]
  ring

@[simp]
theorem fderiv_apply_levelFlowField_eq_zero (F : ℂ → ℝ) (w : ℂ) :
    fderiv ℝ F w (levelFlowField F w) = 0 := by
  have hsmul : levelFlowField F w = (w.im / ‖rawRotGrad F w‖) • rawRotGrad F w := by
    rw [levelFlowField, Complex.real_smul]
  rw [hsmul, map_smul, fderiv_apply_rawRotGrad_eq_zero, smul_zero]

theorem norm_sq_rawRotGrad (F : ℂ → ℝ) (w : ℂ) :
    ‖rawRotGrad F w‖ ^ 2 = (fderiv ℝ F w 1) ^ 2 + (fderiv ℝ F w Complex.I) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [rawRotGrad]
  ring

theorem rawRotGrad_ne_zero_iff (F : ℂ → ℝ) (w : ℂ) :
    rawRotGrad F w ≠ 0 ↔ fderiv ℝ F w ≠ 0 := by
  constructor
  · intro hne h0
    exact hne (by simp [rawRotGrad, h0])
  · intro hne h0
    refine hne ?_
    ext v
    have hsq : (fderiv ℝ F w 1) ^ 2 + (fderiv ℝ F w Complex.I) ^ 2 = 0 := by
      rw [← norm_sq_rawRotGrad, h0, norm_zero, zero_pow two_ne_zero]
    have h1 : fderiv ℝ F w 1 = 0 := by nlinarith
    have hI : fderiv ℝ F w Complex.I = 0 := by nlinarith
    rw [apply_eq_re_mul_add_im_mul, h1, hI]
    simp

theorem norm_levelFlowField {F : ℂ → ℝ} {w : ℂ} (hw : 0 < w.im)
    (hreg : fderiv ℝ F w ≠ 0) :
    ‖levelFlowField F w‖ = w.im := by
  have hraw : ‖rawRotGrad F w‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((rawRotGrad_ne_zero_iff F w).mpr hreg)
  rw [levelFlowField, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ hraw]

private lemma contDiffAt_rawRotGrad {F : ℂ → ℝ} {w : ℂ} (hw : 0 < w.im)
    (hF : ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im}) :
    ContDiffAt ℝ ∞ (rawRotGrad F) w := by
  have hU : {z : ℂ | 0 < z.im} ∈ 𝓝 w :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hw
  have hFat : ContDiffAt ℝ ∞ F w := hF.contDiffAt hU
  have hfd : ContDiffAt ℝ ∞ (fderiv ℝ F) w := hFat.fderiv_right (by simp)
  have h1 : ContDiffAt ℝ ∞ (fun ζ : ℂ ↦ fderiv ℝ F ζ 1) w := hfd.clm_apply contDiffAt_const
  have hI : ContDiffAt ℝ ∞ (fun ζ : ℂ ↦ fderiv ℝ F ζ Complex.I) w :=
    hfd.clm_apply contDiffAt_const
  have hofR : ContDiff ℝ ∞ (fun r : ℝ ↦ (r : ℂ)) := Complex.ofRealCLM.contDiff
  exact (hofR.contDiffAt.comp w hI).neg.add
    ((hofR.contDiffAt.comp w h1).mul contDiffAt_const)

private lemma contDiffAt_levelFlowField {F : ℂ → ℝ} {w : ℂ} (hw : 0 < w.im)
    (hF : ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im}) (hreg : fderiv ℝ F w ≠ 0) :
    ContDiffAt ℝ ∞ (levelFlowField F) w := by
  have hraw_smooth : ContDiffAt ℝ ∞ (rawRotGrad F) w := contDiffAt_rawRotGrad hw hF
  have hraw_ne : rawRotGrad F w ≠ 0 := (rawRotGrad_ne_zero_iff F w).mpr hreg
  have hnorm_ne : ‖rawRotGrad F w‖ ≠ 0 := norm_ne_zero_iff.mpr hraw_ne
  have hnorm_smooth : ContDiffAt ℝ ∞ (fun ζ : ℂ ↦ ‖rawRotGrad F ζ‖) w :=
    (contDiffAt_norm ℝ hraw_ne).comp w hraw_smooth
  have him_smooth : ContDiffAt ℝ ∞ (fun ζ : ℂ ↦ ζ.im) w := Complex.imCLM.contDiff.contDiffAt
  have hdiv : ContDiffAt ℝ ∞ (fun ζ : ℂ ↦ ζ.im / ‖rawRotGrad F ζ‖) w :=
    him_smooth.div hnorm_smooth hnorm_ne
  have hofR : ContDiff ℝ ∞ (fun r : ℝ ↦ (r : ℂ)) := Complex.ofRealCLM.contDiff
  exact (hofR.contDiffAt.comp w hdiv).mul hraw_smooth

/-- Imaginary-part transformation formula `(g • z).im = z.im * ‖smulDeriv g z‖` for `g : PSL(2, ℝ)`
and `z : ℍ`. -/
private lemma im_smul_eq_im_mul_norm_smulDeriv (g : PSL(2, ℝ)) (z : ℍ) :
    (g • z).im = z.im * ‖smulDeriv g z‖ := by
  induction g using QuotientGroup.induction_on with | _ a =>
  rw [UpperHalfPlane.pslMk_smul, Matrix.SpecialLinearGroup.smulDeriv_coe, norm_inv, norm_pow,
    ← Complex.normSq_eq_norm_sq, MulAction.compHom_smul_def, UpperHalfPlane.im_smul_eq_div_normSq,
    Matrix.SpecialLinearGroup.det_mapGL, Units.val_one, abs_one, one_mul, div_eq_mul_inv]

/-- Equivariance of `rawRotGrad` under a `Γ`-invariant differentiable function `F`:
`rawRotGrad F (g • z) * conj (smulDeriv g z) = rawRotGrad F z`. -/
private lemma rawRotGrad_smul_mul_conj {Γ : Subgroup PSL(2, ℝ)} {F : ℂ → ℝ}
    (hF : ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im})
    (hinv : ∀ (g : Γ) (z : ℍ), F ((g • z : ℍ) : ℂ) = F z) (g : Γ) (z : ℍ) :
    rawRotGrad F ((g • z : ℍ) : ℂ) * starRingEnd ℂ (smulDeriv (g : PSL(2, ℝ)) z) =
      rawRotGrad F (z : ℂ) := by
  have hU_z : {w : ℂ | 0 < w.im} ∈ 𝓝 (z : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos
  have hU_gz : {w : ℂ | 0 < w.im} ∈ 𝓝 ((g • z : ℍ) : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (g • z).im_pos
  have hFgz_diff : DifferentiableAt ℝ F ((g • z : ℍ) : ℂ) :=
    (hF.contDiffAt hU_gz).differentiableAt (by simp)
  have hφ_C : HasDerivAt (fun w : ℂ ↦ (((g : PSL(2, ℝ)) • UpperHalfPlane.ofComplex w : ℍ) : ℂ))
      (smulDeriv (g : PSL(2, ℝ)) z) (z : ℂ) :=
    (hasStrictDerivAt_coe_smul (g : PSL(2, ℝ)) z).hasDerivAt
  have hφ_R := hφ_C.hasFDerivAt.restrictScalars ℝ
  have hev : (fun w : ℂ ↦ F (((g : PSL(2, ℝ)) • UpperHalfPlane.ofComplex w : ℍ) : ℂ)) =ᶠ[𝓝 (z : ℂ)]
      F := by
    filter_upwards [hU_z] with w (hw : 0 < w.im)
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
    exact hinv g ⟨w, hw⟩
  have hz_eq : (((g : PSL(2, ℝ)) • UpperHalfPlane.ofComplex (z : ℂ) : ℍ) : ℂ) =
      ((g • z : ℍ) : ℂ) := by
    rw [UpperHalfPlane.ofComplex_apply]; rfl
  have hcomp := (hz_eq ▸ hFgz_diff.hasFDerivAt).comp (z : ℂ) hφ_R
  have hfd_eq := (hcomp.congr_of_eventuallyEq hev.symm).fderiv
  set d : ℂ := smulDeriv (g : PSL(2, ℝ)) z
  set L : ℂ →L[ℝ] ℝ := fderiv ℝ F ((g • z : ℍ) : ℂ)
  have hL_eq : fderiv ℝ F (((g : PSL(2, ℝ)) • UpperHalfPlane.ofComplex (z : ℂ) : ℍ) : ℂ) = L := by
    rw [hz_eq]
  have hL1 : fderiv ℝ F (z : ℂ) 1 = d.re * L 1 + d.im * L Complex.I := by
    have happ := congrArg (fun M : ℂ →L[ℝ] ℝ ↦ M 1) hfd_eq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, one_smul, hL_eq] at happ
    rw [happ, apply_eq_re_mul_add_im_mul L d]
  have hLI : fderiv ℝ F (z : ℂ) Complex.I = -d.im * L 1 + d.re * L Complex.I := by
    have happ := congrArg (fun M : ℂ →L[ℝ] ℝ ↦ M Complex.I) hfd_eq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, hL_eq] at happ
    rw [happ, apply_eq_re_mul_add_im_mul L (Complex.I * d)]
    simp only [Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_sub,
      Complex.mul_im]
    ring
  apply Complex.ext
  · simp [rawRotGrad, d, L, hL1, hLI]
    ring
  · simp [rawRotGrad, d, L, hL1, hLI]
    ring

/-- **`Γ`-equivariance of `levelFlowField`.** For a smooth `Γ`-invariant function `F` and `z : ℍ`,
`levelFlowField F (g • z) = smulDeriv g z * levelFlowField F z`. -/
private lemma levelFlowField_smul {Γ : Subgroup PSL(2, ℝ)} {F : ℂ → ℝ}
    (hF : ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im})
    (hinv : ∀ (g : Γ) (z : ℍ), F ((g • z : ℍ) : ℂ) = F z) (g : Γ) (z : ℍ) :
    levelFlowField F ((g • z : ℍ) : ℂ) =
      smulDeriv (g : PSL(2, ℝ)) z * levelFlowField F (z : ℂ) := by
  set d : ℂ := smulDeriv (g : PSL(2, ℝ)) z
  have hd_ne : d ≠ 0 := smulDeriv_ne_zero (g : PSL(2, ℝ)) z
  have hconj_ne : starRingEnd ℂ d ≠ 0 := (map_ne_zero _).mpr hd_ne
  have hraw := rawRotGrad_smul_mul_conj hF hinv g z
  have hraw_gz : rawRotGrad F ((g • z : ℍ) : ℂ) = rawRotGrad F (z : ℂ) / starRingEnd ℂ d :=
    eq_div_of_mul_eq hconj_ne hraw
  have hnorm_gz : ‖rawRotGrad F ((g • z : ℍ) : ℂ)‖ = ‖rawRotGrad F (z : ℂ)‖ / ‖d‖ := by
    rw [hraw_gz, norm_div, Complex.norm_conj]
  have him_gz : (g • z).im = z.im * ‖d‖ := im_smul_eq_im_mul_norm_smulDeriv (g : PSL(2, ℝ)) z
  by_cases h0 : rawRotGrad F (z : ℂ) = 0
  · simp [levelFlowField, hraw_gz, h0]
  · have hnorm_d_ne : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd_ne
    have hd_sq_ne : ((‖d‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hnorm_d_ne)
    have hdiv_conj : rawRotGrad F (z : ℂ) / starRingEnd ℂ d =
        d * rawRotGrad F (z : ℂ) / ((‖d‖ ^ 2 : ℝ) : ℂ) := by
      rw [eq_div_iff hd_sq_ne]
      have hmul : d * starRingEnd ℂ d = ((‖d‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc rawRotGrad F (z : ℂ) / starRingEnd ℂ d * ((‖d‖ ^ 2 : ℝ) : ℂ)
          = rawRotGrad F (z : ℂ) / starRingEnd ℂ d * (d * starRingEnd ℂ d) := by rw [hmul]
        _ = d * rawRotGrad F (z : ℂ) := by field_simp [hconj_ne]
    simp only [levelFlowField, UpperHalfPlane.coe_im]
    rw [him_gz, hnorm_gz, hraw_gz, hdiv_conj]
    have hratio : z.im * ‖d‖ / (‖rawRotGrad F (z : ℂ)‖ / ‖d‖) =
        z.im * ‖d‖ ^ 2 / ‖rawRotGrad F (z : ℂ)‖ := by
      field_simp [hnorm_d_ne]
    rw [hratio]
    push_cast
    have hd2_C : (‖d‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_d_ne
    field_simp [hd2_C]

/-! ### 4. Uniform Local Step, Global Integral Curves, and `Γ`-Equivariance -/

/-- Along any local integral curve `γ : ℝ → ℂ` of `levelFlowField F` on `(a, b)` that stays in
`{z : ℂ | 0 < z.im}`, `F ∘ γ` has zero derivative everywhere and is therefore constant on
`(a, b)`. -/
private lemma level_const_along_integralCurve {F : ℂ → ℝ}
    (hF : ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im}) {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    {γ : ℝ → ℂ} (hγ_im : ∀ t ∈ Ioo a b, 0 < (γ t).im)
    (hγ_deriv : ∀ t ∈ Ioo a b, HasDerivAt γ (levelFlowField F (γ t)) t) :
    ∀ t ∈ Ioo a b, F (γ t) = F (γ t₀) := by
  have hderiv0 : ∀ t ∈ Ioo a b, HasDerivAt (F ∘ γ) 0 t := by
    intro t ht
    have hU : {z : ℂ | 0 < z.im} ∈ 𝓝 (γ t) :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (hγ_im t ht)
    have hFdiff : DifferentiableAt ℝ F (γ t) := (hF.contDiffAt hU).differentiableAt (by simp)
    have hcomp := hFdiff.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t ht)
    rwa [fderiv_apply_levelFlowField_eq_zero] at hcomp
  have hdiffOn : DifferentiableOn ℝ (F ∘ γ) (Ioo a b) :=
    fun t ht ↦ (hderiv0 t ht).differentiableAt.differentiableWithinAt
  intro t ht
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdiffOn
    (fun s hs ↦ (hderiv0 s hs).deriv) ht ht₀

/-- Any two integral curves of `levelFlowField F` on `(a, b)` staying in `{0 < z.im} ∩ {fderiv ≠ 0}`
and agreeing at `t₀ ∈ (a, b)` agree on all of `(a, b)`. -/
private lemma integralCurve_unique_on_Ioo {F : ℂ → ℝ}
    (hF : ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im}) {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    {γ₁ γ₂ : ℝ → ℂ}
    (h₁_im : ∀ t ∈ Ioo a b, 0 < (γ₁ t).im ∧ fderiv ℝ F (γ₁ t) ≠ 0)
    (h₁_d : ∀ t ∈ Ioo a b, HasDerivAt γ₁ (levelFlowField F (γ₁ t)) t)
    (h₂_d : ∀ t ∈ Ioo a b, HasDerivAt γ₂ (levelFlowField F (γ₂ t)) t)
    (heq₀ : γ₁ t₀ = γ₂ t₀) :
    EqOn γ₁ γ₂ (Ioo a b) := by
  let S : Set ℝ := {t ∈ Ioo a b | γ₁ t = γ₂ t}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro s ⟨hs_ab, hs_eq⟩
    have hsm : ContDiffAt ℝ 1 (levelFlowField F) (γ₁ s) :=
      (contDiffAt_levelFlowField (h₁_im s hs_ab).1 hF (h₁_im s hs_ab).2).of_le (by simp)
    obtain ⟨K, V, hV_nhds, hlip⟩ := hsm.exists_lipschitzOnWith
    have hγ₁_V : ∀ᶠ t in 𝓝 s, γ₁ t ∈ V := (h₁_d s hs_ab).continuousAt.eventually hV_nhds
    have hγ₂_V : ∀ᶠ t in 𝓝 s, γ₂ t ∈ V :=
      (h₂_d s hs_ab).continuousAt.eventually (hs_eq ▸ hV_nhds)
    have hab_nhds : Ioo a b ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs_ab
    have hev_eq : γ₁ =ᶠ[𝓝 s] γ₂ := by
      refine ODE_solution_unique_of_eventually (v := fun _ ↦ levelFlowField F) (s := fun _ ↦ V)
        (K := K) (Eventually.of_forall fun _ ↦ hlip) ?_ ?_ hs_eq
      · filter_upwards [hab_nhds, hγ₁_V] with t ht hV using ⟨h₁_d t ht, hV⟩
      · filter_upwards [hab_nhds, hγ₂_V] with t ht hV using ⟨h₂_d t ht, hV⟩
    filter_upwards [hab_nhds, hev_eq] with t ht heq using ⟨ht, heq⟩
  have hS_cl : closure S ∩ Ioo a b ⊆ S := by
    rintro t ⟨ht_cl, ht_ab⟩
    refine ⟨ht_ab, ?_⟩
    by_contra hne
    have hpos : 0 < ‖γ₁ t - γ₂ t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hcont : ContinuousAt (fun s ↦ ‖γ₁ s - γ₂ s‖) t :=
      ((h₁_d t ht_ab).continuousAt.sub (h₂_d t ht_ab).continuousAt).norm
    have hev : ∀ᶠ s in 𝓝 t, 0 < ‖γ₁ s - γ₂ s‖ := hcont.eventually (lt_mem_nhds hpos)
    obtain ⟨s, hs_pos, hsS⟩ := mem_closure_iff_nhds.mp ht_cl _ hev
    simp [hsS.2] at hs_pos
  have hall : Ioo a b ⊆ S :=
    isPreconnected_Ioo.subset_of_closure_inter_subset hS_open ⟨t₀, ht₀, ht₀, heq₀⟩ hS_cl
  exact fun t ht ↦ (hall ht).2

/-- Global uniqueness of integral curves of `levelFlowField F` staying in
`{0 < z.im} ∩ {fderiv ≠ 0}`: if `γ₁ t₀ = γ₂ t₀`, then `γ₁ t = γ₂ t` for all `t : ℝ`. -/
private lemma integralCurve_unique_univ {F : ℂ → ℝ}
    (hF : ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im}) {t₀ : ℝ}
    {γ₁ γ₂ : ℝ → ℂ}
    (h₁_im : ∀ t, 0 < (γ₁ t).im ∧ fderiv ℝ F (γ₁ t) ≠ 0)
    (h₁_d : ∀ t, HasDerivAt γ₁ (levelFlowField F (γ₁ t)) t)
    (h₂_d : ∀ t, HasDerivAt γ₂ (levelFlowField F (γ₂ t)) t)
    (heq₀ : γ₁ t₀ = γ₂ t₀) :
    γ₁ = γ₂ := by
  funext t
  let a : ℝ := min t t₀ - 1
  let b : ℝ := max t t₀ + 1
  have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp [a]; linarith [min_le_right t t₀],
    by dsimp [b]; linarith [le_max_right t t₀]⟩
  have ht : t ∈ Ioo a b := ⟨by dsimp [a]; linarith [min_le_left t t₀],
    by dsimp [b]; linarith [le_max_left t t₀]⟩
  exact integralCurve_unique_on_Ioo hF ht₀ (fun s _ ↦ h₁_im s) (fun s _ ↦ h₁_d s)
    (fun s _ ↦ h₂_d s) heq₀ ht

/-- Transporting a local integral curve `γ : ℝ → ℍ` by `g : Γ` gives a local integral curve
`t ↦ g • γ t` on the same open interval. -/
private lemma hasDerivAt_smul_integralCurve {Γ : Subgroup PSL(2, ℝ)} {F : ℂ → ℝ}
    (hF : ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im})
    (hinv : ∀ (g : Γ) (z : ℍ), F ((g • z : ℍ) : ℂ) = F z)
    (g : Γ) {γ : ℝ → ℍ} {t : ℝ}
    (hγ : HasDerivAt (fun s ↦ (γ s : ℂ)) (levelFlowField F (γ t)) t) :
    HasDerivAt (fun s ↦ ((g • γ s : ℍ) : ℂ)) (levelFlowField F ((g • γ t : ℍ) : ℂ)) t := by
  have hφ : HasDerivAt (fun w : ℂ ↦ (((g : PSL(2, ℝ)) • UpperHalfPlane.ofComplex w : ℍ) : ℂ))
      (smulDeriv (g : PSL(2, ℝ)) (γ t)) (γ t : ℂ) :=
    (hasStrictDerivAt_coe_smul (g : PSL(2, ℝ)) (γ t)).hasDerivAt
  have hcomp : HasDerivAt
      ((fun w : ℂ ↦ (((g : PSL(2, ℝ)) • UpperHalfPlane.ofComplex w : ℍ) : ℂ)) ∘
        fun s : ℝ ↦ (γ s : ℂ))
      (levelFlowField F (γ t) * smulDeriv (g : PSL(2, ℝ)) (γ t)) t := by
    simpa only [smul_eq_mul] using hφ.scomp t hγ
  rw [mul_comm, ← levelFlowField_smul hF hinv g (γ t)] at hcomp
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  change ((g • γ s : ℍ) : ℂ) = (((g : PSL(2, ℝ)) • UpperHalfPlane.ofComplex (γ s : ℂ) : ℍ) : ℂ)
  rw [UpperHalfPlane.ofComplex_apply]
  rfl

/-- Compactness of `K_supp ∩ {z : ℍ | F z = c}` and uniform positive step size `ε > 0` for local
integral curves starting anywhere on `{z : ℍ | F z = c}`. -/
private lemma exists_uniform_local_step {Γ : Subgroup PSL(2, ℝ)}
    {K_supp : Set ℍ} (hKs_cpt : IsCompact K_supp) {F : ℂ → ℝ} {c : ℝ}
    (hF : ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im})
    (hinv : ∀ (g : Γ) (z : ℍ), F ((g • z : ℍ) : ℂ) = F z)
    (hsupp : ∀ z : ℍ, F z ≠ 0 → ∃ g : Γ, g • z ∈ K_supp)
    (hc_pos : 0 < c)
    (hreg : ∀ z : ℍ, F z = c → fderiv ℝ F (z : ℂ) ≠ 0) :
    ∃ ε > (0 : ℝ), ∀ z : ℍ, F z = c →
      ∃ γ : ℝ → ℍ, γ 0 = z ∧
        (∀ t ∈ Ioo (-ε) ε, F (γ t) = c) ∧
        (∀ t ∈ Ioo (-ε) ε, HasDerivAt (fun s ↦ (γ s : ℂ)) (levelFlowField F (γ t)) t) := by
  let L_K : Set ℍ := K_supp ∩ {z : ℍ | F z = c}
  have hF_cont_H : Continuous fun z : ℍ ↦ F z := by
    refine continuous_iff_continuousAt.mpr fun z ↦ ?_
    have hU : {w : ℂ | 0 < w.im} ∈ 𝓝 (z : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos
    exact ((hF.contDiffAt hU).continuousAt).comp UpperHalfPlane.continuous_coe.continuousAt
  have hLK_cpt : IsCompact L_K :=
    hKs_cpt.inter_right (isClosed_eq hF_cont_H continuous_const)
  have hloc : ∀ p : L_K, ∃ (r δ : ℝ), 0 < r ∧ 0 < δ ∧
      ∀ w ∈ Metric.ball (p.1 : ℂ) r, ∃ α : ℝ → ℂ, α 0 = w ∧
        (∀ t ∈ Ioo (-δ) δ, 0 < (α t).im) ∧
        (∀ t ∈ Ioo (-δ) δ, HasDerivAt α (levelFlowField F (α t)) t) := by
    rintro ⟨p, -, hpF⟩
    have hsm : ContDiffAt ℝ 1 (levelFlowField F) (p : ℂ) :=
      (contDiffAt_levelFlowField p.im_pos hF (hreg p hpF)).of_le (by simp)
    obtain ⟨δ₀, hδ₀, a, r₀, L, K, hr₀, hpl⟩ := IsPicardLindelof.of_contDiffAt_one hsm
    let a' : ℝ≥0 := min a ⟨p.im / 2, by linarith [p.im_pos]⟩
    have ha_pos : (0 : ℝ) < a := by
      have hmul := (hpl 0).mul_max_le
      have hmax : (0 : ℝ) ≤ max (0 + δ₀ - ((⟨0, by simp [hδ₀.le]⟩ : Icc (0 - δ₀) (0 + δ₀)) : ℝ))
          (((⟨0, by simp [hδ₀.le]⟩ : Icc (0 - δ₀) (0 + δ₀)) : ℝ) - (0 - δ₀)) := by
        change (0 : ℝ) ≤ max (0 + δ₀ - 0) (0 - (0 - δ₀))
        exact le_max_of_le_left (by linarith)
      have hnonneg : (0 : ℝ) ≤ (L : ℝ) * max (0 + δ₀ - 0) (0 - (0 - δ₀)) :=
        mul_nonneg L.2 hmax
      change (L : ℝ) * max (0 + δ₀ - 0) (0 - (0 - δ₀)) ≤ (a : ℝ) - (r₀ : ℝ) at hmul
      have hr₀_pos : (0 : ℝ) < r₀ := hr₀
      linarith
    have ha'_pos : (0 : ℝ) < a' :=
      lt_min ha_pos (by change (0 : ℝ) < p.im / 2; linarith [p.im_pos])
    let r' : ℝ≥0 := a' / 2
    have hr'_lt : r' < a' := half_lt_self ha'_pos
    have hr'_pos : (0 : ℝ) < r' := half_pos ha'_pos
    obtain ⟨δ₁, hδ₁, hpl'⟩ := (hpl 0).exists_shrink_radius hδ₀ (min_le_left _ _) hr'_lt
    refine ⟨(r' : ℝ), δ₁, hr'_pos, hδ₁, fun w hw ↦ ?_⟩
    have hw_cb : w ∈ Metric.closedBall (p : ℂ) r' := ball_subset_closedBall hw
    obtain ⟨β, hβ⟩ := ODE.FunSpace.exists_isFixedPt_next hpl' hw_cb
    let α : ℝ → ℂ := β.compProj
    have hα0 : α 0 = w := by
      change β.compProj (⟨0, by simp [hδ₁.le]⟩ : Icc (0 - δ₁) (0 + δ₁)).1 = w
      rw [ODE.FunSpace.compProj_val, ← hβ, ODE.FunSpace.next_apply₀]
    have hα_ball : ∀ t : ℝ, α t ∈ Metric.closedBall (p : ℂ) a' :=
      fun t ↦ β.compProj_mem_closedBall hpl'.mul_max_le
    have hα_deriv_Icc : ∀ t ∈ Icc (0 - δ₁) (0 + δ₁),
        HasDerivWithinAt α (levelFlowField F (α t)) (Icc (0 - δ₁) (0 + δ₁)) t := fun t ht ↦ by
      refine (ODE.hasDerivWithinAt_picard_Icc
        (t₀ := (⟨0, by simp [hδ₁.le]⟩ : Icc (0 - δ₁) (0 + δ₁)).1)
        (⟨0, by simp [hδ₁.le]⟩ : Icc (0 - δ₁) (0 + δ₁)).2 hpl'.continuousOn_uncurry
        β.continuous_compProj.continuousOn (fun _ _ ↦ β.compProj_mem_closedBall hpl'.mul_max_le)
        w ht).congr_of_mem (fun t' ht' ↦ ?_) ht
      change β.compProj t' = _
      nth_rw 1 [← hβ]
      rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]
    refine ⟨α, hα0, fun t _ ↦ ?_, fun t ht ↦ ?_⟩
    · have h1 : ‖α t - (p : ℂ)‖ ≤ (a' : ℝ) := mem_closedBall_iff_norm.mp (hα_ball t)
      have h2 : (a' : ℝ) ≤ p.im / 2 := min_le_right (a : ℝ) (p.im / 2)
      have him : |(α t).im - p.im| ≤ ‖α t - (p : ℂ)‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (α t - (p : ℂ))
      linarith [abs_le.mp (him.trans (h1.trans h2)), p.im_pos]
    · have ht' : t ∈ Ioo ((0 : ℝ) - δ₁) ((0 : ℝ) + δ₁) := by simpa using ht
      exact (hα_deriv_Icc t (Ioo_subset_Icc_self ht')).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)
  choose rad step hrad hstep hsol using hloc
  obtain ⟨pts, hpts_cov⟩ := hLK_cpt.elim_finite_subcover
    (fun p : L_K ↦ UpperHalfPlane.coe ⁻¹' Metric.ball (p.1 : ℂ) (rad p))
    (fun p ↦ isOpen_ball.preimage UpperHalfPlane.continuous_coe)
    (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hrad ⟨z, hz⟩)⟩)
  obtain ⟨ε, hε_pos, hε_le⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ pts, ε ≤ step p := by
    rcases pts.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun _ hp ↦ absurd hp (Finset.notMem_empty _)⟩
    · exact ⟨pts.inf' hne step, (Finset.lt_inf'_iff hne).mpr fun p _ ↦ hstep p,
        fun p hp ↦ Finset.inf'_le step hp⟩
  refine ⟨ε, hε_pos, fun z hzF ↦ ?_⟩
  obtain ⟨g, hgz_K⟩ := hsupp z (by linarith)
  have hgz_F : F ((g • z : ℍ) : ℂ) = c := by rw [hinv g z, hzF]
  obtain ⟨p, hp_pts, hgz_ball⟩ := mem_iUnion₂.mp (hpts_cov ⟨hgz_K, hgz_F⟩)
  obtain ⟨α, hα0, hα_im, hα_d⟩ := hsol p ((g • z : ℍ) : ℂ) hgz_ball
  have hε_step : ∀ t ∈ Ioo (-ε) ε, t ∈ Ioo (-step p) (step p) := fun t ht ↦
    ⟨lt_of_le_of_lt (neg_le_neg (hε_le p hp_pts)) ht.1, lt_of_lt_of_le ht.2 (hε_le p hp_pts)⟩
  have hα_Fc : ∀ t ∈ Ioo (-ε) ε, F (α t) = c := fun t ht ↦ by
    have heq := level_const_along_integralCurve hF ⟨by linarith [hstep p], hstep p⟩ hα_im hα_d t
      (hε_step t ht)
    rwa [hα0, hgz_F] at heq
  let γ₀ : ℝ → ℍ := fun t ↦
    if ht : t ∈ Ioo (-ε) ε then ⟨α t, hα_im t (hε_step t ht)⟩ else g • z
  have hγ₀_eq : ∀ t ∈ Ioo (-ε) ε, (γ₀ t : ℂ) = α t := fun t ht ↦ by
    dsimp only [γ₀]; rw [dite_eq_left ht]
  have hγ₀_0 : γ₀ 0 = g • z :=
    UpperHalfPlane.ext (by rw [hγ₀_eq 0 ⟨by linarith, hε_pos⟩, hα0])
  refine ⟨fun t ↦ g⁻¹ • γ₀ t, by dsimp only; rw [hγ₀_0, inv_smul_smul],
    fun t ht ↦ by rw [hinv g⁻¹ (γ₀ t), hγ₀_eq t ht, hα_Fc t ht], fun t ht ↦ ?_⟩
  refine hasDerivAt_smul_integralCurve hF hinv g⁻¹ ?_
  have hev_t : (fun s ↦ (γ₀ s : ℂ)) =ᶠ[𝓝 t] α := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using hγ₀_eq s hs
  rw [hγ₀_eq t ht]
  exact (hα_d t (hε_step t ht)).congr_of_eventuallyEq hev_t

/-- **Global `Γ`-equivariant additive flow on a regular level set.**
Given a smooth `Γ`-invariant function `F` vanishing outside `Γ • K_supp` (`K_supp` compact) and a
positive regular value `c > 0`, there exists a map `flow : {z : ℍ // F z = c} → ℝ → ℍ` satisfying:
1. `flow p 0 = p.1` and `F (flow p t) = c`;
2. `HasDerivAt (fun s ↦ (flow p s : ℂ)) (levelFlowField F (flow p t)) t`;
3. Additivity: `flow ⟨flow p t₁, ...⟩ t₂ = flow p (t₁ + t₂)`;
4. `Γ`-equivariance: `flow ⟨g • p.1, ...⟩ t = g • flow p t`. -/
theorem exists_levelSet_global_flow {Γ : Subgroup PSL(2, ℝ)}
    {K_supp : Set ℍ} (hKs_cpt : IsCompact K_supp) {F : ℂ → ℝ} {c : ℝ}
    (hF : ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im})
    (hinv : ∀ (g : Γ) (z : ℍ), F ((g • z : ℍ) : ℂ) = F z)
    (hsupp : ∀ z : ℍ, F z ≠ 0 → ∃ g : Γ, g • z ∈ K_supp)
    (hc_pos : 0 < c)
    (hreg : ∀ z : ℍ, F z = c → fderiv ℝ F (z : ℂ) ≠ 0) :
    ∃ flow : {z : ℍ // F z = c} → ℝ → ℍ,
      (∀ p, flow p 0 = p.1) ∧
      (∀ p t, F (flow p t) = c) ∧
      (∀ p t, HasDerivAt (fun s ↦ (flow p s : ℂ)) (levelFlowField F (flow p t)) t) ∧
      (∀ (p : {z : ℍ // F z = c}) (t₁ t₂ : ℝ) (hFc : F (flow p t₁) = c),
        flow ⟨flow p t₁, hFc⟩ t₂ = flow p (t₁ + t₂)) ∧
      (∀ (g : Γ) (p : {z : ℍ // F z = c}) (t : ℝ) (hFc : F ((g • p.1 : ℍ) : ℂ) = c),
        flow ⟨g • p.1, hFc⟩ t = g • flow p t) := by
  obtain ⟨ε, hε, hstep⟩ := exists_uniform_local_step hKs_cpt hF hinv hsupp hc_pos hreg
  choose locCurve hloc0 hlocF hlocD using fun (p : {w : ℍ // F w = c}) ↦ hstep p.1 p.2
  let δ : ℝ := ε / 2
  have hδ_pos : 0 < δ := half_pos hε
  have hδ_mem : δ ∈ Ioo (-ε) ε := ⟨by dsimp [δ]; linarith, by dsimp [δ]; linarith⟩
  have hmδ_mem : -δ ∈ Ioo (-ε) ε := ⟨by dsimp [δ]; linarith, by dsimp [δ]; linarith⟩
  have hderiv_shift : ∀ (q : {w : ℍ // F w = c}) (c₀ u : ℝ), u + c₀ ∈ Ioo (-ε) ε →
      HasDerivAt (fun s ↦ (locCurve q (s + c₀) : ℂ)) (levelFlowField F (locCurve q (u + c₀))) u :=
    fun q c₀ u hu ↦ (hlocD q (u + c₀) hu).comp_add_const u c₀
  let stepPos : {w : ℍ // F w = c} → {w : ℍ // F w = c} :=
    fun q ↦ ⟨locCurve q δ, hlocF q δ hδ_mem⟩
  let stepNeg : {w : ℍ // F w = c} → {w : ℍ // F w = c} :=
    fun q ↦ ⟨locCurve q (-δ), hlocF q (-δ) hmδ_mem⟩
  -- Overlap lemma: on `(-δ / 2, 3 * δ / 2)`, `locCurve (stepPos q) (u - δ) = locCurve q u`!
  have h_ov_step : ∀ (q : {w : ℍ // F w = c}) {u : ℝ}, u ∈ Ioo (-δ / 2) (3 * δ / 2) →
      locCurve (stepPos q) (u - δ) = locCurve q u := by
    intro q u hu
    apply UpperHalfPlane.ext
    have hδ_in : δ ∈ Ioo (-δ / 2) (3 * δ / 2) := ⟨by linarith, by linarith⟩
    refine integralCurve_unique_on_Ioo hF hδ_in
      (γ₁ := fun s ↦ (locCurve (stepPos q) (s - δ) : ℂ)) (γ₂ := fun s ↦ (locCurve q s : ℂ))
      (fun s hs ↦ ?_) (fun s hs ↦ ?_) (fun s hs ↦ ?_) (by simp [hloc0, stepPos]) hu
    · have hs' : s - δ ∈ Ioo (-ε) ε :=
        ⟨by dsimp [δ] at hs ⊢; linarith [hs.1], by dsimp [δ] at hs ⊢; linarith [hs.2]⟩
      exact ⟨(locCurve (stepPos q) (s - δ)).im_pos, hreg _ (hlocF (stepPos q) _ hs')⟩
    · have hs' : s + (-δ) ∈ Ioo (-ε) ε :=
        ⟨by dsimp [δ] at hs ⊢; linarith [hs.1], by dsimp [δ] at hs ⊢; linarith [hs.2]⟩
      simpa [sub_eq_add_neg] using hderiv_shift (stepPos q) (-δ) s hs'
    · exact hlocD q s ⟨by dsimp [δ] at hs ⊢; linarith [hs.1],
        by dsimp [δ] at hs ⊢; linarith [hs.2]⟩
  have h_left_inv : Function.LeftInverse stepNeg stepPos := fun q ↦ by
    apply Subtype.ext
    have h0 := h_ov_step q (u := 0) ⟨by linarith, by linarith⟩
    simpa [stepNeg, hloc0 q] using h0
  have h_right_inv : Function.RightInverse stepNeg stepPos := fun q ↦ by
    apply Subtype.ext
    apply UpperHalfPlane.ext
    have hmδ_in : -δ ∈ Ioo (-3 * δ / 2) (δ / 2) := ⟨by linarith, by linarith⟩
    have h0_in : (0 : ℝ) ∈ Ioo (-3 * δ / 2) (δ / 2) := ⟨by linarith, by linarith⟩
    have hagree := integralCurve_unique_on_Ioo hF hmδ_in
      (γ₁ := fun s ↦ (locCurve (stepNeg q) (s + δ) : ℂ)) (γ₂ := fun s ↦ (locCurve q s : ℂ))
      (fun s hs ↦ ?_) (fun s hs ↦ ?_) (fun s hs ↦ ?_) (by simp [hloc0, stepNeg]) h0_in
    · simpa [stepPos, hloc0 q] using hagree
    · have hs' : s + δ ∈ Ioo (-ε) ε :=
        ⟨by dsimp [δ] at hs ⊢; linarith [hs.1], by dsimp [δ] at hs ⊢; linarith [hs.2]⟩
      exact ⟨(locCurve (stepNeg q) (s + δ)).im_pos, hreg _ (hlocF (stepNeg q) _ hs')⟩
    · exact hderiv_shift (stepNeg q) δ s
        ⟨by dsimp [δ] at hs ⊢; linarith [hs.1], by dsimp [δ] at hs ⊢; linarith [hs.2]⟩
    · exact hlocD q s ⟨by dsimp [δ] at hs ⊢; linarith [hs.1],
        by dsimp [δ] at hs ⊢; linarith [hs.2]⟩
  let stepPerm : Equiv.Perm {w : ℍ // F w = c} :=
    { toFun := stepPos, invFun := stepNeg, left_inv := h_left_inv, right_inv := h_right_inv }
  let flow : {w : ℍ // F w = c} → ℝ → ℍ := fun p t ↦
    let k : ℤ := ⌊t / δ⌋
    locCurve ((stepPerm ^ k) p) (t - (k : ℝ) * δ)
  have hrem_mem : ∀ t : ℝ, t - (⌊t / δ⌋ : ℝ) * δ ∈ Ico (0 : ℝ) δ := fun t ↦ by
    refine ⟨?_, ?_⟩
    · have := (le_div_iff₀ hδ_pos).mp (Int.floor_le (t / δ))
      linarith
    · have := (div_lt_iff₀ hδ_pos).mp (Int.lt_floor_add_one (t / δ))
      linarith
  have hrem_Ioo : ∀ t : ℝ, t - (⌊t / δ⌋ : ℝ) * δ ∈ Ioo (-ε) ε := fun t ↦ by
    have hr := hrem_mem t
    exact ⟨by dsimp [δ] at hr ⊢; linarith [hr.1], by dsimp [δ] at hr ⊢; linarith [hr.2]⟩
  have hflow_zero : ∀ p, flow p 0 = p.1 := fun p ↦ by
    dsimp [flow]
    simp [hloc0]
  have hflow_Fc : ∀ p t, F (flow p t) = c := fun p t ↦
    hlocF ((stepPerm ^ ⌊t / δ⌋) p) _ (hrem_Ioo t)
  -- Key agreement: on `(((k : ℝ) - 1 / 2) * δ, ((k : ℝ) + 3 / 2) * δ)`,
  -- `flow p u = locCurve ((stepPerm ^ k) p) (u - k * δ)`!
  have hflow_eq_near : ∀ (p : {w : ℍ // F w = c}) (k : ℤ) {u : ℝ},
      u ∈ Ioo (((k : ℝ) - 1 / 2) * δ) (((k : ℝ) + 3 / 2) * δ) →
      flow p u = locCurve ((stepPerm ^ k) p) (u - (k : ℝ) * δ) := by
    intro p k u hu
    dsimp only [flow]
    set m : ℤ := ⌊u / δ⌋
    have hm_ge : k - 1 ≤ m := by
      by_contra hnot
      have hle : m ≤ k - 2 := by omega
      have h1 : u / δ < (m : ℝ) + 1 := Int.lt_floor_add_one (u / δ)
      have h2 : (m : ℝ) ≤ (k : ℝ) - 2 := by exact_mod_cast hle
      have h3 : ((k : ℝ) - 1 / 2) * δ < u := hu.1
      have h4 : u < ((k : ℝ) - 1) * δ := (div_lt_iff₀ hδ_pos).mp (by linarith)
      linarith
    have hm_le : m ≤ k + 1 := by
      by_contra hnot
      have hge : k + 2 ≤ m := by omega
      have h1 : (m : ℝ) ≤ u / δ := Int.floor_le (u / δ)
      have h2 : (k : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast hge
      have h3 : u < ((k : ℝ) + 3 / 2) * δ := hu.2
      have h4 : ((k : ℝ) + 2) * δ ≤ u := (le_div_iff₀ hδ_pos).mp (h2.trans h1)
      linarith
    have hstep_succ : ∀ j : ℤ, (stepPerm ^ (j + 1)) p = stepPos ((stepPerm ^ j) p) := fun j ↦ by
      rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply]; rfl
    rcases (by omega : m = k - 1 ∨ m = k ∨ m = k + 1) with hm | hm | hm
    · rw [hm]
      have hk_eq : k = (k - 1) + 1 := by omega
      have hperm : (stepPerm ^ k) p = stepPos ((stepPerm ^ (k - 1)) p) := by
        conv_lhs => rw [hk_eq]
        exact hstep_succ (k - 1)
      have hu_arg : u - ((k - 1 : ℤ) : ℝ) * δ ∈ Ioo (-δ / 2) (3 * δ / 2) := by
        have hrem : u - (m : ℝ) * δ ∈ Ico 0 δ := hrem_mem u
        rw [hm] at hrem
        exact ⟨by linarith [hrem.1], by linarith [hrem.2]⟩
      have hov := h_ov_step ((stepPerm ^ (k - 1)) p) hu_arg
      rw [hperm]
      have hsub : u - ((k - 1 : ℤ) : ℝ) * δ - δ = u - (k : ℝ) * δ := by push_cast; ring
      rw [hsub] at hov
      exact hov.symm
    · rw [hm]
    · rw [hm, hstep_succ k]
      have hu_arg : u - (k : ℝ) * δ ∈ Ioo (-δ / 2) (3 * δ / 2) :=
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hov := h_ov_step ((stepPerm ^ k) p) hu_arg
      have hsub : u - ((k + 1 : ℤ) : ℝ) * δ = u - (k : ℝ) * δ - δ := by push_cast; ring
      rw [hsub, hov]
  have hflow_deriv : ∀ p t,
      HasDerivAt (fun s ↦ (flow p s : ℂ)) (levelFlowField F (flow p t)) t := by
    intro p t
    set k : ℤ := ⌊t / δ⌋
    have ht_in : t ∈ Ioo (((k : ℝ) - 1 / 2) * δ) (((k : ℝ) + 3 / 2) * δ) := by
      have hr := hrem_mem t
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hev : (fun s ↦ (flow p s : ℂ)) =ᶠ[𝓝 t]
        fun s ↦ (locCurve ((stepPerm ^ k) p) (s - (k : ℝ) * δ) : ℂ) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht_in] with s hs
      rw [hflow_eq_near p k hs]
    have hd : HasDerivAt (fun s ↦ (locCurve ((stepPerm ^ k) p) (s - (k : ℝ) * δ) : ℂ))
        (levelFlowField F (locCurve ((stepPerm ^ k) p) (t - (k : ℝ) * δ))) t := by
      simpa [sub_eq_add_neg] using hderiv_shift ((stepPerm ^ k) p) (-(k : ℝ) * δ) t
        (by simpa [sub_eq_add_neg] using hrem_Ioo t)
    exact hd.congr_of_eventuallyEq hev
  refine ⟨flow, hflow_zero, hflow_Fc, hflow_deriv, ?_, ?_⟩
  · intro p t₁ t₂ hFc
    apply UpperHalfPlane.ext
    rw [add_comm t₁ t₂]
    have heq := integralCurve_unique_univ hF (t₀ := 0)
      (γ₁ := fun s ↦ (flow ⟨flow p t₁, hFc⟩ s : ℂ))
      (γ₂ := fun s ↦ (flow p (s + t₁) : ℂ))
      (fun s ↦ ⟨(flow _ s).im_pos, hreg _ (hflow_Fc _ s)⟩)
      (fun s ↦ hflow_deriv _ s)
      (fun s ↦ (hflow_deriv p (s + t₁)).comp_add_const s t₁)
      (by simp [hflow_zero])
    exact congrFun heq t₂
  · intro g p t hFc
    apply UpperHalfPlane.ext
    have heq := integralCurve_unique_univ hF (t₀ := 0)
      (γ₁ := fun s ↦ (flow ⟨g • p.1, hFc⟩ s : ℂ))
      (γ₂ := fun s ↦ ((g • flow p s : ℍ) : ℂ))
      (fun s ↦ ⟨(flow _ s).im_pos, hreg _ (hflow_Fc _ s)⟩)
      (fun s ↦ hflow_deriv _ s)
      (fun s ↦ hasDerivAt_smul_integralCurve hF hinv g (hflow_deriv p s))
      (by simp [hflow_zero])
    exact congrFun heq t

end Fuchsian

end
