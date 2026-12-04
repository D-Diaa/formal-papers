/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.ResolventSpaces
public import TauCeti.Analysis.Sobolev.Embedding
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Convex.Exhaustion
import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.LipschitzDomain.SobolevEmbedding
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Basic
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.Mollification
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.Lp.Const
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Truncated Exterior Domain Lipschitz Geometry, $W^{1,p}$ Transport, and Local Regularity

This module establishes truncated-domain Lipschitz geometry, $W^{1,p}$ Sobolev transport
(Poincaré--Wirtinger, global extension, boundary-smooth density, and Sobolev embeddings),
and local-to-boundary $L^q$ integrability for weakly differentiable functions on domains in
$\mathbb{R}^n$ ($n > 1$):

1. **Spherical shells and truncated-domain connectedness**: connectedness of open spherical shells
   $\{x \in \mathbb{R}^n : r_1 < \|x\| < r_2\}$ ($n > 1$, $0 \le r_1 < r_2$) and preconnectedness
   of truncated domains $\Omega_{R'} = \Omega \cap B(0, R')$ for any preconnected
   $\Omega \subseteq \mathbb{R}^n$ containing $(\overline{B}(0, R))^c$ ($0 \le R < R'$).
2. **Truncated-domain $W^{1,p}$ transport**: Poincaré--Wirtinger inequality, bounded linear
   extension $W^{1,p}(\Omega_{R'}) \to W^{1,p}(\mathbb{R}^n)$, density of restrictions of
   $C_c^\infty(\mathbb{R}^n)$ in $W^{1,p}(\Omega_{R'})$, and bounded Sobolev embeddings on
   $\Omega_{R'}$ for any open set $\Omega \subseteq \mathbb{R}^n$ ($n > 1$) with uniformly
   Lipschitz boundary and $(\overline{B}(0, R))^c \subseteq \Omega$ ($0 \le R < R'$).
3. **Real/imaginary projections, weak-gradient bridges, and local-to-boundary $L^q$ regularity**:
   continuous $\mathbb{R}$-linear projections `reVecC`/`imVecC` on $\mathbb{C}^n$, bridges from
   coordinate multi-index weak derivatives to `TauCeti.HasWeakFDerivOn`, interior $L^q$
   integrability on bounded convex open sets in finite-dimensional real inner product spaces, and
   local-to-boundary $L^q(\Omega_R)$ integrability on any domain $\Omega \subseteq \mathbb{R}^n$
   with a uniformly $C^{k,\gamma}$ boundary ($k \ge 1$).

## Main declarations

* `PaperLib.Analysis.StokesOseenExterior.isConnected_sphericalShell`
* `PaperLib.Analysis.StokesOseenExterior.isPreconnected_truncatedDomain`
* `PaperLib.Analysis.StokesOseenExterior.exists_poincare_truncatedDomain`
* `PaperLib.Analysis.StokesOseenExterior.exists_extension_truncatedDomain`
* `PaperLib.Analysis.StokesOseenExterior.denseRange_restrictL_truncatedDomain`
* `PaperLib.Analysis.StokesOseenExterior.exists_sobolevEmbedding_truncatedDomain`
* `PaperLib.Analysis.StokesOseenExterior.reVecC`,
  `PaperLib.Analysis.StokesOseenExterior.imVecC`,
  `PaperLib.Analysis.StokesOseenExterior.reVecC_apply`,
  `PaperLib.Analysis.StokesOseenExterior.imVecC_apply`
* `PaperLib.Analysis.StokesOseenExterior.hasWeakFDerivOn_of_hasMultiIndexWeakDeriv`
* `PaperLib.Analysis.StokesOseenExterior.hasWeakFDerivOn_re_im_of_hasWeakGradScalarOn`
* `PaperLib.Analysis.StokesOseenExterior.memLp_of_hasWeakFDerivOn_convex`
* `PaperLib.Analysis.StokesOseenExterior.memLp_truncatedDomain_of_hasWeakFDerivOn`
-/

noncomputable section

open Filter _root_.MeasureTheory Metric Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff Convolution Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace PaperLib.Analysis.StokesOseenExterior

/-! ### Truncated-Domain Geometry and $W^{1,p}$ Transport -/

section TruncatedDomainGeometry

/-- Every open spherical shell $\{x \in \mathbb{R}^n : r_1 < \|x\| < r_2\}$ ($n > 1$,
$0 \le r_1 < r_2$) is connected. -/
public theorem isConnected_sphericalShell {n : ℕ} (hn : 1 < n) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (h : r₁ < r₂) :
    IsConnected (sphericalShell n r₁ r₂) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast hn
  have hs : IsConnected (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isConnected_sphere hrank 0 zero_le_one
  have hi : IsConnected (Ioo r₁ r₂) := isConnected_Ioo h
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.2 • p.1) :=
    continuous_snd.smul continuous_fst
  have himg : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.2 • p.1) ''
      (sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Ioo r₁ r₂) = sphericalShell n r₁ r₂ := by
    ext x
    simp only [mem_image, mem_prod, mem_sphere_zero_iff_norm, mem_Ioo, mem_sphericalShell]
    constructor
    · rintro ⟨⟨u, t⟩, ⟨hu, ht1, ht2⟩, rfl⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lt_of_le_of_lt hr₁ ht1), hu, mul_one]
      exact ⟨ht1, ht2⟩
    · rintro ⟨hx1, hx2⟩
      have hxpos : 0 < ‖x‖ := lt_of_le_of_lt hr₁ hx1
      refine ⟨(‖x‖⁻¹ • x, ‖x‖), ⟨?_, hx1, hx2⟩, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos),
          inv_mul_cancel₀ hxpos.ne']
      · rw [smul_smul, mul_inv_cancel₀ hxpos.ne', one_smul]
  rw [← himg]
  exact (hs.prod hi).image _ hcont.continuousOn

/-- If $\Omega \subseteq \mathbb{R}^n$ ($n > 1$) is preconnected and contains
$(\overline{B}(0, R))^c$ with $0 \le R < R'$, then the truncated domain
$\Omega_{R'} = \Omega \cap B(0, R')$ is preconnected. -/
public theorem isPreconnected_truncatedDomain {n : ℕ} (hn : 1 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsPreconnected Ω)
    {R R' : ℝ} (hR : 0 ≤ R) (hR' : R < R')
    (hcompl : (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ⊆ Ω) :
    IsPreconnected (truncatedDomain Ω R') := by
  intro U V hUo hVo hsub hU hV
  have hAconn : IsPreconnected (sphericalShell n R R') :=
    (isConnected_sphericalShell hn hR hR').isPreconnected
  have hAsub : sphericalShell n R R' ⊆ truncatedDomain Ω R' := fun x hx ↦ by
    rw [mem_truncatedDomain]
    exact ⟨hcompl (sphericalShell_subset_compl_closedBall n R R' hx),
      by simpa [mem_ball, dist_zero_right] using sphericalShell_subset_ball n R R' hx⟩
  by_contra hdisj
  have hUVdisj : ∀ x ∈ truncatedDomain Ω R', ¬ (x ∈ U ∧ x ∈ V) := by
    intro x hx ⟨hxU, hxV⟩
    exact hdisj ⟨x, hx, hxU, hxV⟩
  have hA_either : sphericalShell n R R' ⊆ U ∨ sphericalShell n R R' ⊆ V := by
    by_cases hAU : (sphericalShell n R R' ∩ U).Nonempty
    · by_cases hAV : (sphericalShell n R R' ∩ V).Nonempty
      · obtain ⟨x, hxA, hxU, hxV⟩ := hAconn U V hUo hVo (hAsub.trans hsub) hAU hAV
        exact absurd ⟨hxU, hxV⟩ (hUVdisj x (hAsub hxA))
      · left
        intro x hxA
        rcases hsub (hAsub hxA) with hxU | hxV
        · exact hxU
        · exact absurd ⟨x, hxA, hxV⟩ hAV
    · right
      intro x hxA
      rcases hsub (hAsub hxA) with hxU | hxV
      · exact absurd ⟨x, hxA, hxU⟩ hAU
      · exact hxV
  have hsep : ∀ (W₁ W₂ : Set (EuclideanSpace ℝ (Fin n))), IsOpen W₁ → IsOpen W₂ →
      truncatedDomain Ω R' ⊆ W₁ ∪ W₂ →
      (truncatedDomain Ω R' ∩ W₁).Nonempty →
      (truncatedDomain Ω R' ∩ W₂).Nonempty →
      (∀ x ∈ truncatedDomain Ω R', ¬ (x ∈ W₁ ∧ x ∈ W₂)) →
      sphericalShell n R R' ⊆ W₁ → False := by
    intro W₁ W₂ hW₁o hW₂o hsub' hW₁ hW₂ hdisj' hAW₁
    let U' : Set (EuclideanSpace ℝ (Fin n)) := W₁ ∪ (closedBall 0 R)ᶜ
    let V' : Set (EuclideanSpace ℝ (Fin n)) := W₂ ∩ ball 0 R'
    have hU'o : IsOpen U' := hW₁o.union isClosed_closedBall.isOpen_compl
    have hV'o : IsOpen V' := hW₂o.inter isOpen_ball
    have hΩsub : Ω ⊆ U' ∪ V' := by
      intro x hx
      by_cases hle : ‖x‖ ≤ R
      · have hxtr : x ∈ truncatedDomain Ω R' := by
          rw [mem_truncatedDomain]; exact ⟨hx, lt_of_le_of_lt hle hR'⟩
        rcases hsub' hxtr with hxW₁ | hxW₂
        · exact Or.inl (Or.inl hxW₁)
        · exact Or.inr ⟨hxW₂,
            by simpa [mem_ball, dist_zero_right] using (mem_truncatedDomain.1 hxtr).2⟩
      · exact Or.inl (Or.inr (by simpa [mem_closedBall, dist_zero_right] using lt_of_not_ge hle))
    have hΩU' : (Ω ∩ U').Nonempty := by
      obtain ⟨x, hxtr, hxW₁⟩ := hW₁
      exact ⟨x, (mem_truncatedDomain.1 hxtr).1, Or.inl hxW₁⟩
    have hΩV' : (Ω ∩ V').Nonempty := by
      obtain ⟨x, hxtr, hxW₂⟩ := hW₂
      exact ⟨x, (mem_truncatedDomain.1 hxtr).1, hxW₂,
        by simpa [mem_ball, dist_zero_right] using (mem_truncatedDomain.1 hxtr).2⟩
    obtain ⟨x, hxΩ, hxU', hxW₂, hxball⟩ := hΩ U' V' hU'o hV'o hΩsub hΩU' hΩV'
    have hxtr : x ∈ truncatedDomain Ω R' := by
      rw [mem_truncatedDomain]; exact ⟨hxΩ, by simpa [mem_ball, dist_zero_right] using hxball⟩
    rcases hxU' with hxW₁ | hxout
    · exact hdisj' x hxtr ⟨hxW₁, hxW₂⟩
    · have hxA : x ∈ sphericalShell n R R' := by
        rw [mem_sphericalShell]
        exact ⟨by simpa [mem_closedBall, dist_zero_right] using hxout,
          by simpa [mem_ball, dist_zero_right] using hxball⟩
      exact hdisj' x hxtr ⟨hAW₁ hxA, hxW₂⟩
  rcases hA_either with hAU | hAV
  · exact hsep U V hUo hVo hsub hU hV hUVdisj hAU
  · exact hsep V U hVo hUo (by simpa [union_comm] using hsub) hV hU
      (fun x hx ⟨h1, h2⟩ ↦ hUVdisj x hx ⟨h2, h1⟩) hAV

private lemma exists_isLipschitzDomainWith_truncatedDomain {n : ℕ} (hn : 1 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {r₁ M₁ : ℝ} (hLipΩ : HasLipschitzBoundary r₁ M₁ Ω)
    {R R' : ℝ} (hR : 0 ≤ R) (hR' : R < R')
    (hcompl : (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ⊆ Ω) :
    ∃ L : ℝ≥0,
      ((euclideanSplitEquiv (by omega : 0 < n)).toAffineIsometryEquiv ''
        truncatedDomain Ω R').IsLipschitzDomainWith L := by
  have hn_pos : 0 < n := by omega
  have hR'_pos : 0 < R' := lt_of_le_of_lt hR hR'
  obtain ⟨r₂, M₂, hckB⟩ := exists_hasCkHolderBoundary_ball
    (d := n) (k := 1) (γ := 0) (by omega) le_rfl le_rfl zero_le_one hR'_pos 0
  have hLipB : HasLipschitzBoundary r₂ M₂ (ball (0 : EuclideanSpace ℝ (Fin n)) R') :=
    hckB.hasLipschitzBoundary
  obtain ⟨L₁, hL₁⟩ := HasLipschitzBoundary.isLipschitzDomainWith_image hLipΩ hn_pos
  obtain ⟨L₂, hL₂⟩ := HasLipschitzBoundary.isLipschitzDomainWith_image hLipB hn_pos
  let g := (euclideanSplitEquiv hn_pos).toAffineIsometryEquiv
  have hL₁' := (Set.isLipschitzDomainWith_image_iff g).1 hL₁
  have hL₂' := (Set.isLipschitzDomainWith_image_iff g).1 hL₂
  let L : ℝ≥0 := max L₁ L₂
  refine ⟨L, (Set.isLipschitzDomainWith_image_iff g).2
    ⟨isOpen_truncatedDomain hLipΩ.isOpen R', fun z hz ↦ ?_⟩⟩
  have htr_eq : truncatedDomain Ω R' = Ω ∩ ball (0 : EuclideanSpace ℝ (Fin n)) R' :=
    truncatedDomain_def Ω R'
  have hfront_sub : frontier (truncatedDomain Ω R') ⊆
      frontier Ω ∪ frontier (ball (0 : EuclideanSpace ℝ (Fin n)) R') := by
    rw [htr_eq]
    exact (frontier_inter_subset Ω (ball 0 R')).trans
      (union_subset_union inter_subset_left inter_subset_right)
  have hshrink_chart : ∀ {S : Set (EuclideanSpace ℝ (Fin n))} {L₀ : ℝ≥0},
      S.IsLipschitzDomainAtWith (E := EuclideanSpace ℝ (Fin (n - 1))) L₀ z → L₀ ≤ L →
      (∃ δ > 0, ball z δ ∩ truncatedDomain Ω R' = ball z δ ∩ S) →
      (truncatedDomain Ω R').IsLipschitzDomainAtWith
        (E := EuclideanSpace ℝ (Fin (n - 1))) L z := by
    intro S L₀ hS hL₀ ⟨δ, hδ, heq⟩
    obtain ⟨e, φ, a, b, hez, hc⟩ := (Set.isLipschitzDomainAtWith_iff ..).1 hS
    have hc' := (Set.isLipschitzChartWith_iff ..).1 hc
    let a' := min a (δ / 2)
    let b' := min b (δ / 2)
    have ha' : 0 < a' := lt_min hc'.1 (half_pos hδ)
    have hb' : 0 < b' := lt_min hc'.2.1 (half_pos hδ)
    refine (Set.isLipschitzDomainAtWith_iff ..).2
      ⟨e, φ, a', b', hez, (Set.isLipschitzChartWith_iff ..).2
      ⟨ha', hb', hc'.2.2.1, hc'.2.2.2.1.weaken hL₀, fun w hw ↦ ?_⟩⟩
    have hw_big : w ∈ TauCeti.normalCylinder a b :=
      TauCeti.normalCylinder_mono (min_le_left _ _) (min_le_left _ _) hw
    have hmem_ball : e.symm w ∈ ball z δ := by
      rw [mem_ball, ← e.dist_map (e.symm w) z, e.apply_symm_apply, hez, dist_zero_right]
      rw [TauCeti.mem_normalCylinder] at hw
      have hfst : |w.fst| < δ / 2 := abs_lt.2
        ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hw.1,
          hw.2.1.trans_le (min_le_right _ _)⟩
      have hsnd : ‖w.snd‖ < δ / 2 := hw.2.2.trans_le (min_le_right _ _)
      have hsq : ‖w‖ ^ 2 = w.fst ^ 2 + ‖w.snd‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]
      have hlt : ‖w‖ ^ 2 < δ ^ 2 := by
        rw [hsq]
        have h1 : w.fst ^ 2 < (δ / 2) ^ 2 := by
          rw [← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg w.fst]) hfst
        have h2 : ‖w.snd‖ ^ 2 < (δ / 2) ^ 2 :=
          sq_lt_sq' (by linarith [norm_nonneg w.snd]) hsnd
        nlinarith
      nlinarith [norm_nonneg w]
    have heq_w := Set.ext_iff.mp heq (e.symm w)
    simp only [mem_inter_iff, hmem_ball, true_and] at heq_w
    rw [heq_w]
    exact hc'.2.2.2.2 w hw_big
  have hδ : 0 < (R' - R) / 2 := half_pos (sub_pos.2 hR')
  rcases hfront_sub hz with hzΩ | hzB
  · have hz_norm : ‖z‖ ≤ R := by
      by_contra hgt
      have hmem : z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ := by
        simpa [mem_closedBall, dist_zero_right] using lt_of_not_ge hgt
      have : z ∈ interior Ω := by
        rw [hLipΩ.isOpen.interior_eq]; exact hcompl hmem
      exact hzΩ.2 this
    refine hshrink_chart (hL₁'.2 z hzΩ) (le_max_left _ _) ⟨(R' - R) / 2, hδ, ?_⟩
    ext x
    simp only [mem_inter_iff, mem_truncatedDomain, mem_ball, dist_eq_norm]
    refine ⟨fun ⟨hx, hxΩ, _⟩ ↦ ⟨hx, hxΩ⟩, fun ⟨hx, hxΩ⟩ ↦ ⟨hx, hxΩ, ?_⟩⟩
    have htri : ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by simpa using norm_add_le (x - z) z
    linarith
  · rw [frontier_ball (0 : EuclideanSpace ℝ (Fin n)) hR'_pos.ne'] at hzB
    have hz_norm : ‖z‖ = R' := by simpa [mem_sphere, dist_zero_right] using hzB
    have hzB' : z ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin n)) R') := by
      rw [frontier_ball (0 : EuclideanSpace ℝ (Fin n)) hR'_pos.ne']; exact hzB
    refine hshrink_chart (hL₂'.2 z hzB') (le_max_right _ _) ⟨(R' - R) / 2, hδ, ?_⟩
    ext x
    simp only [mem_inter_iff, mem_truncatedDomain, mem_ball, dist_eq_norm, sub_zero]
    refine ⟨fun ⟨hx, _, hxB⟩ ↦ ⟨hx, hxB⟩, fun ⟨hx, hxB⟩ ↦ ⟨hx, ?_, hxB⟩⟩
    have htri : ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by simpa using norm_add_le (z - x) x
    have hsym : ‖z - x‖ = ‖x - z‖ := norm_sub_rev z x
    have hx_gt : R < ‖x‖ := by linarith
    exact hcompl (by simpa [mem_closedBall, dist_zero_right] using hx_gt)

/-- Transported Poincaré--Wirtinger inequality on the truncated domain
$\Omega_{R'} = \Omega \cap B(0, R')$ for any preconnected open set $\Omega \subseteq \mathbb{R}^n$
($n > 1$) with uniformly Lipschitz boundary and $(\overline{B}(0, R))^c \subseteq \Omega$
($0 \le R < R'$). -/
public theorem exists_poincare_truncatedDomain {n : ℕ} (hn : 1 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {r₀ M : ℝ} (hLip : HasLipschitzBoundary r₀ M Ω)
    (hconn : IsPreconnected Ω) {R R' : ℝ} (hR : 0 ≤ R) (hR' : R < R')
    (hcompl : (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ⊆ Ω)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    let ΩR' : Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨truncatedDomain Ω R', isOpen_truncatedDomain hLip.isOpen R'⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W1p volume ΩR' p,
      eLpNorm (fun x ↦ W1p.value u x -
          ⨍ y in (ΩR' : Set (EuclideanSpace ℝ (Fin n))), W1p.value u y) p
          (volume.restrict ΩR') ≤
        ENNReal.ofReal C * ‖W1p.gradient u‖ₑ := by
  intro ΩR'
  have hn_pos : 0 < n := by omega
  obtain ⟨L, hLip'⟩ := exists_isLipschitzDomainWith_truncatedDomain hn hLip hR hR' hcompl
  let g := (euclideanSplitEquiv hn_pos).toAffineIsometryEquiv
  let Model := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))
  let V : Opens Model :=
    ⟨g '' (ΩR' : Set (EuclideanSpace ℝ (Fin n))), g.toHomeomorph.isOpenMap _ ΩR'.isOpen⟩
  have hVU : (V : Set Model) = g.symm ⁻¹' (ΩR' : Set (EuclideanSpace ℝ (Fin n))) := by
    ext y
    change y ∈ g '' (ΩR' : Set (EuclideanSpace ℝ (Fin n))) ↔
      g.symm y ∈ (ΩR' : Set (EuclideanSpace ℝ (Fin n)))
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hy; exact ⟨g.symm y, hy, g.apply_symm_apply y⟩
  have hbV : Bornology.IsBounded (V : Set Model) :=
    g.lipschitzWith.isBounded_image (isBounded_truncatedDomain Ω R')
  have hconnV : IsPreconnected (V : Set Model) :=
    (isPreconnected_truncatedDomain hn hconn hR hR' hcompl).image _ g.continuous.continuousOn
  have hVne : (V : Set Model).Nonempty := by
    obtain ⟨x, hx⟩ := sphericalShell_nonempty_of_lt hn_pos hR hR'
    refine ⟨g x, x, ?_, rfl⟩
    change x ∈ truncatedDomain Ω R'
    rw [mem_truncatedDomain]
    exact ⟨hcompl (sphericalShell_subset_compl_closedBall n R R' hx),
      by simpa [mem_ball, dist_zero_right] using sphericalShell_subset_ball n R R' hx⟩
  have hVpos : volume (V : Set Model) ≠ 0 := (V.isOpen.measure_pos volume hVne).ne'
  obtain ⟨C, hC0, hC⟩ :=
    W1p.exists_eLpNorm_value_sub_setAverage_le_of_isLipschitzDomainWith (Ω := V) (p := p)
      hLip' hbV hconnV subset_rfl hVpos
  refine ⟨C, hC0, fun u ↦ ?_⟩
  let v : W1p volume V p := W1p.compAffineIsometryEquivL g.symm hVU u
  have hv_val := W1p.value_compAffineIsometryEquivL_ae (p := p) g.symm hVU u
  have hv_grad := W1p.gradient_compAffineIsometryEquivL_ae (p := p) g.symm hVU u
  have hmp : MeasurePreserving g.symm (volume.restrict (V : Set Model))
      (volume.restrict (ΩR' : Set (EuclideanSpace ℝ (Fin n)))) := by
    have := g.symm.measurePreserving.restrict_preimage ΩR'.isOpen.measurableSet
    simpa only [← hVU] using this
  have havg : (⨍ y in (V : Set Model), W1p.value v y) =
      ⨍ x in (ΩR' : Set (EuclideanSpace ℝ (Fin n))), W1p.value u x := by
    rw [average_congr hv_val, setAverage_eq, setAverage_eq]
    have hvol : volume (V : Set Model) = volume (ΩR' : Set (EuclideanSpace ℝ (Fin n))) := by
      have h1 := hmp.measure_preimage ΩR'.isOpen.measurableSet.nullMeasurableSet
      simpa [Measure.restrict_apply_univ, hVU, inter_self] using h1
    have hint : (∫ y in (V : Set Model), W1p.value u (g.symm y)) =
        ∫ x in (ΩR' : Set (EuclideanSpace ℝ (Fin n))), W1p.value u x :=
      hmp.integral_comp g.symm.toHomeomorph.measurableEmbedding (fun x ↦ W1p.value u x)
    rw [measureReal_def, measureReal_def, hvol, hint]
  have heLp_lhs : eLpNorm (fun x ↦ W1p.value u x -
        ⨍ y in (ΩR' : Set (EuclideanSpace ℝ (Fin n))), W1p.value u y) p
        (volume.restrict (ΩR' : Set (EuclideanSpace ℝ (Fin n)))) =
      eLpNorm (fun y ↦ W1p.value v y - ⨍ y' in (V : Set Model), W1p.value v y') p
        (volume.restrict (V : Set Model)) := by
    rw [havg]
    have h1 := eLpNorm_comp_measurePreserving (p := p)
      (g := fun x ↦ W1p.value u x - ⨍ y in (ΩR' : Set (EuclideanSpace ℝ (Fin n))), W1p.value u y)
      ((Lp.memLp (W1p.value u)).aestronglyMeasurable.sub aestronglyMeasurable_const) hmp
    rw [← h1]
    exact eLpNorm_congr_ae
      (hv_val.symm.mono fun y hy ↦ by dsimp only [Function.comp_apply, v]; rw [← hy])
  have heLp_rhs : ‖W1p.gradient v‖ₑ = ‖W1p.gradient u‖ₑ := by
    rw [MeasureTheory.Lp.eNorm_def, MeasureTheory.Lp.eNorm_def, eLpNorm_congr_ae hv_grad]
    have hnorm : eLpNorm (fun y ↦ g.symm.linearIsometryEquiv.symm (W1p.gradient u (g.symm y))) p
        (volume.restrict (V : Set Model)) =
        eLpNorm (fun y ↦ W1p.gradient u (g.symm y)) p (volume.restrict (V : Set Model)) :=
      eLpNorm_congr_norm_ae
        (((Lp.memLp (W1p.gradient u)).aestronglyMeasurable.comp_measurePreserving hmp).norm |>
          fun _ ↦ (g.symm.linearIsometryEquiv.symm.continuous.comp_aestronglyMeasurable
            ((Lp.memLp (W1p.gradient u)).aestronglyMeasurable.comp_measurePreserving hmp)))
        ((Lp.memLp (W1p.gradient u)).aestronglyMeasurable.comp_measurePreserving hmp)
        (ae_of_all _ fun y ↦ g.symm.linearIsometryEquiv.symm.norm_map _)
    rw [hnorm]
    exact eLpNorm_comp_measurePreserving (Lp.memLp (W1p.gradient u)).aestronglyMeasurable hmp
  rw [heLp_lhs, ← heLp_rhs]
  exact hC v

/-- Transported bounded linear Sobolev extension operator
$W^{1,p}(\Omega_{R'}) \to W^{1,p}(\mathbb{R}^n)$ for any open set $\Omega \subseteq \mathbb{R}^n$
($n > 1$) with uniformly Lipschitz boundary and $(\overline{B}(0, R))^c \subseteq \Omega$
($0 \le R < R'$). -/
public theorem exists_extension_truncatedDomain {n : ℕ} (hn : 1 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {r₀ M : ℝ} (hLip : HasLipschitzBoundary r₀ M Ω)
    {R R' : ℝ} (hR : 0 ≤ R) (hR' : R < R')
    (hcompl : (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ⊆ Ω)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    let ΩR' : Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨truncatedDomain Ω R', isOpen_truncatedDomain hLip.isOpen R'⟩
    ∃ T : W1p volume ΩR' p →L[ℝ] W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) p,
      (W1p.restrictL le_top).comp T = ContinuousLinearMap.id ℝ (W1p volume ΩR' p) := by
  intro ΩR'
  have hn_pos : 0 < n := by omega
  obtain ⟨L, hLip'⟩ := exists_isLipschitzDomainWith_truncatedDomain hn hLip hR hR' hcompl
  let g := (euclideanSplitEquiv hn_pos).toAffineIsometryEquiv
  let Model := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))
  let V : Opens Model :=
    ⟨g '' (ΩR' : Set (EuclideanSpace ℝ (Fin n))), g.toHomeomorph.isOpenMap _ ΩR'.isOpen⟩
  have hUV : (ΩR' : Set (EuclideanSpace ℝ (Fin n))) = g ⁻¹' (V : Set Model) := by
    ext x
    change x ∈ (ΩR' : Set (EuclideanSpace ℝ (Fin n))) ↔
      g x ∈ g '' (ΩR' : Set (EuclideanSpace ℝ (Fin n)))
    exact (g.injective.mem_set_image).symm
  have hVU : (V : Set Model) = g.symm ⁻¹' (ΩR' : Set (EuclideanSpace ℝ (Fin n))) := by
    ext y
    change y ∈ g '' (ΩR' : Set (EuclideanSpace ℝ (Fin n))) ↔
      g.symm y ∈ (ΩR' : Set (EuclideanSpace ℝ (Fin n)))
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hy; exact ⟨g.symm y, hy, g.apply_symm_apply y⟩
  have htop : ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) =
      g ⁻¹' ((⊤ : Opens Model) : Set Model) := by
    simp
  have hbV : Bornology.IsBounded (V : Set Model) :=
    g.lipschitzWith.isBounded_image (isBounded_truncatedDomain Ω R')
  obtain ⟨Tv, hTv⟩ := W1p.exists_extensionL_of_isLipschitzDomainWith (Ω := V) (p := p) hLip' hbV
  let T : W1p volume ΩR' p →L[ℝ] W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) p :=
    (W1p.compAffineIsometryEquivL g htop).comp (Tv.comp (W1p.compAffineIsometryEquivL g.symm hVU))
  refine ⟨T, ?_⟩
  refine ContinuousLinearMap.ext fun u ↦ W1p.ext_value (Lp.ext ?_)
  have h1 := W1p.value_restrictL_ae (le_top : ΩR' ≤ ⊤) (T u)
  have h2 := ae_restrict_of_ae_restrict_of_subset
    (by simp : (ΩR' : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (⊤ : Opens (EuclideanSpace ℝ (Fin n))))
    (W1p.value_compAffineIsometryEquivL_ae g htop
      (Tv (W1p.compAffineIsometryEquivL g.symm hVU u)))
  have hrest : W1p.restrictL (le_top : V ≤ ⊤)
      (Tv (W1p.compAffineIsometryEquivL g.symm hVU u)) =
      W1p.compAffineIsometryEquivL g.symm hVU u := by
    simpa using congrArg (· (W1p.compAffineIsometryEquivL g.symm hVU u)) hTv.1
  have h3_V : W1p.value (Tv (W1p.compAffineIsometryEquivL g.symm hVU u)) =ᵐ[
      volume.restrict (V : Set Model)]
      W1p.value (W1p.compAffineIsometryEquivL g.symm hVU u) := by
    refine (W1p.value_restrictL_ae (le_top : V ≤ ⊤)
      (Tv (W1p.compAffineIsometryEquivL g.symm hVU u))).symm.trans ?_
    rw [hrest]
  have h4_V := W1p.value_compAffineIsometryEquivL_ae (p := p) g.symm hVU u
  have hmp : MeasurePreserving g (volume.restrict (ΩR' : Set (EuclideanSpace ℝ (Fin n))))
      (volume.restrict (V : Set Model)) := by
    have := g.measurePreserving.restrict_preimage V.isOpen.measurableSet
    simpa only [← hUV] using this
  have h34_Ω : (fun x ↦ W1p.value (Tv (W1p.compAffineIsometryEquivL g.symm hVU u)) (g x))
      =ᵐ[volume.restrict (ΩR' : Set (EuclideanSpace ℝ (Fin n)))] W1p.value u := by
    have hpull := hmp.quasiMeasurePreserving.ae (h3_V.trans h4_V)
    filter_upwards [hpull] with x hx
    simpa using hx
  filter_upwards [h1, h2, h34_Ω] with x hx1 hx2 hx3
  exact hx1.trans (hx2.trans hx3)

/-- Density of restrictions of whole-space smooth compactly supported test functions in
$W^{1,p}(\Omega_{R'})$ for $1 \le p < \infty$, on any open set $\Omega \subseteq \mathbb{R}^n$
($n > 1$) with uniformly Lipschitz boundary and $(\overline{B}(0, R))^c \subseteq \Omega$
($0 \le R < R'$). -/
public theorem denseRange_restrictL_truncatedDomain {n : ℕ} (hn : 1 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {r₀ M : ℝ} (hLip : HasLipschitzBoundary r₀ M Ω)
    {R R' : ℝ} (hR : 0 ≤ R) (hR' : R < R')
    (hcompl : (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ⊆ Ω)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞)) :
    let ΩR' : Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨truncatedDomain Ω R', isOpen_truncatedDomain hLip.isOpen R'⟩
    DenseRange fun φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) ↦
      W1p.restrictL (le_top : ΩR' ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p φ) := by
  intro ΩR'
  obtain ⟨T, hT⟩ := exists_extension_truncatedDomain (p := p) hn hLip hR hR' hcompl
  have hsurj : Function.Surjective (W1p.restrictL (p := p) (mu := volume) (le_top : ΩR' ≤ ⊤)) :=
    fun u ↦ ⟨T u, by simpa using congrArg (· u) hT⟩
  exact hsurj.denseRange.comp (W1p.denseRange_ofTestFunctionₗ_top hp)
    (W1p.restrictL le_top).continuous

/-- Bounded Sobolev embedding on the truncated domain $\Omega_{R'} = \Omega \cap B(0, R')$ for any
open set $\Omega \subseteq \mathbb{R}^n$ ($n > 1$) with uniformly Lipschitz boundary and
$(\overline{B}(0, R))^c \subseteq \Omega$ ($0 \le R < R'$). -/
public theorem exists_sobolevEmbedding_truncatedDomain {n : ℕ} (hn : 1 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {r₀ M : ℝ} (hLip : HasLipschitzBoundary r₀ M Ω)
    {R R' : ℝ} (hR : 0 ≤ R) (hR' : R < R')
    (hcompl : (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ⊆ Ω)
    {p pstar : ℝ≥0∞} [Fact (1 ≤ p)] (hpstar : pstar ≠ (∞ : ℝ≥0∞))
    (hexp : pstar⁻¹ + (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ≥0∞)⁻¹ = p⁻¹) :
    let ΩR' : Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨truncatedDomain Ω R', isOpen_truncatedDomain hLip.isOpen R'⟩
    let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    ∃ S : W1p volume ΩR' p →L[ℝ]
        Lp ℝ pstar (volume.restrict (ΩR' : Set (EuclideanSpace ℝ (Fin n)))),
      ∀ u, S u =ᵐ[volume.restrict (ΩR' : Set (EuclideanSpace ℝ (Fin n)))] W1p.value u := by
  intro ΩR'
  let _ : Fact (1 ≤ pstar) := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  obtain ⟨T, hT⟩ := exists_extension_truncatedDomain (p := p) hn hLip hR hR' hcompl
  have hle : volume.restrict (ΩR' : Set (EuclideanSpace ℝ (Fin n))) ≤
      (1 : ℝ≥0∞) • volume.restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [one_smul]
    exact Measure.restrict_mono_set volume (by simp)
  refine ⟨(Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle).comp
    ((W1p.sobolevEmbeddingTopL hpstar hexp).comp T), fun u ↦ ?_⟩
  have hTu : W1p.value (T u) =ᵐ[volume.restrict (ΩR' : Set (EuclideanSpace ℝ (Fin n)))]
      W1p.value u := by
    have hrest : W1p.restrictL (le_top : ΩR' ≤ ⊤) (T u) = u := by
      simpa using congrArg (· u) hT
    refine (W1p.value_restrictL_ae (le_top : ΩR' ≤ ⊤) (T u)).symm.trans ?_
    rw [hrest]
  filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle
      (W1p.sobolevEmbeddingTopL hpstar hexp (T u)),
    ae_restrict_of_ae_restrict_of_subset
      (by simp : (ΩR' : Set (EuclideanSpace ℝ (Fin n))) ⊆
        (⊤ : Opens (EuclideanSpace ℝ (Fin n))))
      (W1p.coeFn_sobolevEmbeddingTopL hpstar hexp (T u)), hTu] with x h1 h2 h3
  exact h1.trans (h2.trans h3)

end TruncatedDomainGeometry

/-! ### Weak Gradient Bridge and Local-to-Boundary $L^q$ Integrability -/

section WeakGradBridge

/-- Coordinatewise real-part continuous $\mathbb{R}$-linear projection
$\mathbb{C}^n \to \mathbb{R}^n$. -/
public def reVecC {n : ℕ} :
    EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 fun k : Fin n ↦ (v k).re
      map_add' := fun u v ↦ by ext k; simp
      map_smul' := fun c v ↦ by ext k; simp }
    1 fun v ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      simpa [Real.norm_eq_abs, sq_abs] using sq_le_sq'
        (by linarith [Complex.abs_re_le_norm (v k), abs_nonneg (v k).re])
        (Complex.abs_re_le_norm (v k))

/-- Coordinatewise imaginary-part continuous $\mathbb{R}$-linear projection
$\mathbb{C}^n \to \mathbb{R}^n$. -/
public def imVecC {n : ℕ} :
    EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 fun k : Fin n ↦ (v k).im
      map_add' := fun u v ↦ by ext k; simp
      map_smul' := fun c v ↦ by ext k; simp }
    1 fun v ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      simpa [Real.norm_eq_abs, sq_abs] using sq_le_sq'
        (by linarith [Complex.abs_im_le_norm (v k), abs_nonneg (v k).im])
        (Complex.abs_im_le_norm (v k))

/-- Coordinate evaluation of `reVecC`. -/
@[simp] public theorem reVecC_apply {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) (k : Fin n) :
    reVecC v k = (v k).re := by
  rfl

/-- Coordinate evaluation of `imVecC`. -/
@[simp] public theorem imVecC_apply {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) (k : Fin n) :
    imVecC v k = (v k).im := by
  rfl

/-- Convert a real `HasMultiIndexWeakDeriv` in each coordinate direction `k : Fin 3` into
`TauCeti.HasWeakFDerivOn` with `innerSL ℝ ∘ g`. -/
public theorem hasWeakFDerivOn_of_hasMultiIndexWeakDeriv {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    {u : Euclid3 → ℝ} {g : Euclid3 → Euclid3}
    (h : ∀ k : Fin 3, HasMultiIndexWeakDeriv Ω (unitMultiIndex k) u (fun x ↦ g x k)) :
    HasWeakFDerivOn volume ⟨Ω, hΩ⟩ u (fun x ↦ innerSL ℝ (g x)) := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  refine b.hasWeakFDerivOn_of_forall (h 0).1 fun k ↦ ?_
  have hbk : b k = EuclideanSpace.single k (1 : ℝ) := by
    simp [b, EuclideanSpace.basisFun_apply]
  have hinner : (fun x ↦ innerSL ℝ (g x) (b k)) = fun x ↦ g x k := by
    ext x
    rw [hbk, innerSL_apply_apply, EuclideanSpace.inner_single_right]
    simp
  rw [hinner, hbk]
  refine (hasWeakLineDerivOn_iff (h k).1 (h k).2.1).2 fun φ hφ hφc hφs ↦ ?_
  have hφ_supp : IsSmoothCompactSupportedOn Ω φ := ⟨hφc, hφ, hφs⟩
  have hid := (h k).2.2 φ hφ_supp
  simp only [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unitMultiIndex, pow_one,
    neg_one_mul] at hid
  have hline : ∀ x, lineDeriv ℝ φ x (EuclideanSpace.single k 1) = partialDerivReal k φ x := by
    intro x
    rw [partialDerivReal_apply, (hφ.differentiable (by simp) x).lineDeriv_eq_fderiv]
  have hset1 : (∫ x in Ω, u x * partialDerivReal k φ x) =
      ∫ x, lineDeriv ℝ φ x (EuclideanSpace.single k 1) • u x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [partialDerivReal_apply, fderiv_of_notMem_tsupport ℝ fun hm ↦ hx (hφs hm)]]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [hline x, smul_eq_mul, mul_comm]
  have hset2 : (∫ x in Ω, g x k * φ x) = ∫ x, φ x • g x k := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport (f := φ) fun hm ↦ hx (hφs hm)]]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [smul_eq_mul, mul_comm]
  rw [← hset1, ← hset2, hid]

/-- Convert `HasWeakGradScalarOn Ω p Dp` into real and imaginary `HasWeakFDerivOn`. -/
public theorem hasWeakFDerivOn_re_im_of_hasWeakGradScalarOn {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    {p : Euclid3 → ℂ} {Dp : Euclid3 → Vec3C} (hp : HasWeakGradScalarOn Ω p Dp) :
    HasWeakFDerivOn volume ⟨Ω, hΩ⟩ (fun x ↦ (p x).re) (fun x ↦ innerSL ℝ (reVecC (Dp x))) ∧
    HasWeakFDerivOn volume ⟨Ω, hΩ⟩ (fun x ↦ (p x).im) (fun x ↦ innerSL ℝ (imVecC (Dp x))) :=
  ⟨hasWeakFDerivOn_of_hasMultiIndexWeakDeriv hΩ fun k ↦ by simpa [reVecC_apply] using (hp k).1,
   hasWeakFDerivOn_of_hasMultiIndexWeakDeriv hΩ fun k ↦ by simpa [imVecC_apply] using (hp k).2⟩

/-- On any nonempty bounded convex open set $Q$ in a finite-dimensional real inner product space
$E$ equipped with an additive Haar measure $\mu$, a weakly differentiable function $u$ with weak
gradient $g \in L^q(Q; \mu)$ ($1 \le q < \infty$) belongs to $L^q(Q; \mu)$. -/
public theorem memLp_of_hasWeakFDerivOn_convex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {Q : Opens E}
    (hQne : (Q : Set E).Nonempty) (hQconv : Convex ℝ (Q : Set E))
    (hQb : Bornology.IsBounded (Q : Set E))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ (∞ : ℝ≥0∞))
    {u : E → ℝ} {g : E → E}
    (hu : HasWeakFDerivOn μ Q u (fun x ↦ innerSL ℝ (g x)))
    (hg : MemLp g q (μ.restrict (Q : Set E))) :
    MemLp u q (μ.restrict (Q : Set E)) := by
  obtain ⟨x₀, hx₀⟩ := hQne
  obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.1 Q.isOpen x₀ hx₀
  let S : Set E := ball x₀ (δ / 2)
  have hSc : IsCompact (closure S) :=
    (isCompact_closedBall x₀ (δ / 2)).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  have hSQ : closure S ⊆ (Q : Set E) :=
    closure_ball_subset_closedBall.trans ((closedBall_subset_ball (by linarith)).trans hBδ)
  have hSpos : μ S ≠ 0 :=
    (isOpen_ball.measure_pos μ ⟨x₀, mem_ball_self (half_pos hδ)⟩).ne'
  have hSfin : μ S ≠ (∞ : ℝ≥0∞) := measure_ball_lt_top.ne
  have hSRpos : 0 < μ.real S := ENNReal.toReal_pos hSpos hSfin
  let Kconst : ℝ := μ.real (ball (0 : E) 1) * diam (Q : Set E) ^ (Module.finrank ℝ E + 1) /
    μ.real S
  have hKconst0 : 0 ≤ Kconst := by positivity
  -- Helper: uniform `L^q` Poincaré bound on any convex open `V ⋐ Q` containing `S`.
  have hbound_sub : ∀ (V : Opens E), Convex ℝ (V : Set E) →
      IsCompact (closure (V : Set E)) → closure (V : Set E) ⊆ (Q : Set E) →
      S ⊆ (V : Set E) →
      eLpNorm (fun x ↦ u x - ⨍ y in S, u y ∂μ) q (μ.restrict (V : Set E)) ≤
        ENNReal.ofReal Kconst * eLpNorm g q (μ.restrict (Q : Set E)) := by
    intro V hVconv hVc hVQ hSV
    obtain ⟨W, hWo, hVW, hWQ, hWc⟩ :=
      exists_open_between_and_isCompact_closure hVc Q.isOpen hVQ
    let WO : Opens E := ⟨W, hWo⟩
    have hWOQ : WO ≤ Q := subset_closure.trans hWQ
    have hu1 : MemLp u 1 (μ.restrict W) := memLp_one_iff_integrable.2
      ((hu.locallyIntegrableOn.integrableOn_compact_subset hWQ hWc).mono_set subset_closure)
    have hg1 : MemLp g 1 (μ.restrict W) := by
      have : IsFiniteMeasure (μ.restrict W) :=
        ⟨by
          rw [Measure.restrict_apply_univ]
          exact (measure_mono subset_closure).trans_lt hWc.measure_lt_top⟩
      exact (hg.mono_measure (Measure.restrict_mono hWOQ le_rfl)).mono_exponent Fact.out
    let uW : W1p μ WO 1 := W1p.mk (hu1.toLp u) (hg1.toLp g)
      (((hu.mono hWOQ).congr_ae hu1.coeFn_toLp.symm).congr_ae_deriv
        (hg1.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx]))
    obtain ⟨χ, M, hχcd, -, hχ1, -, hχsupp, hM0, hχM, hχgM⟩ :=
      hVc.exists_contDiff_cutoff_with_bounds hWo hVW
    let w : W1p μ (⊤ : Opens E) 1 :=
      W1p.localizeL (le_top : WO ≤ ⊤) χ hχcd hM0 (fun x _ ↦ hχM x) (fun x _ ↦ hχgM x)
        (fun x hx ↦ hχsupp hx.2) uW
    let N : Set E := interior (χ ⁻¹' {1}) ∩ W
    have hNo : IsOpen N := isOpen_interior.inter hWo
    have hVN : closure (V : Set E) ⊆ N := fun x hx ↦ ⟨hχ1 hx, hVW hx⟩
    have hdist_pos : ∃ ρ > 0, ∀ x ∈ (V : Set E), ball x ρ ⊆ N := by
      rcases (closure (V : Set E)).eq_empty_or_nonempty with hemp | hne
      · refine ⟨1, zero_lt_one, fun x hx ↦ absurd (subset_closure hx) (by simp [hemp])⟩
      · obtain ⟨ρ, hρ, hthick⟩ := hVc.exists_thickening_subset_open hNo hVN
        refine ⟨ρ, hρ, fun x hx y hy ↦ hthick ?_⟩
        rw [Metric.mem_thickening_iff]
        exact ⟨x, subset_closure hx, by simpa [dist_comm] using mem_ball.1 hy⟩
    obtain ⟨ρ, hρ, hVball⟩ := hdist_pos
    let rseq : ℕ → ℝ := fun n ↦ min (ρ / 2) (1 / ((n : ℝ) + 2))
    have hrseq_pos : ∀ n, 0 < rseq n := fun n ↦ lt_min (half_pos hρ) (by positivity)
    let φseq : ℕ → ContDiffBump (0 : E) := fun n ↦
      ⟨rseq n / 2, rseq n, half_pos (hrseq_pos n), half_lt_self (hrseq_pos n)⟩
    have hφ_tend : Tendsto (fun n ↦ (φseq n).rOut) atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦ (hrseq_pos n).le) (fun n ↦ min_le_right _ _) ?_
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := h1.comp (tendsto_add_atTop_nat 1)
      refine h2.congr fun n ↦ ?_
      simp [Function.comp_apply, Nat.cast_add]; ring
    have hwcpt : ∀ᵐ x ∂(μ.restrict ((⊤ : Opens E) : Set E)),
        x ∉ tsupport χ → (w : Sobolev1JetLp μ ⊤ 1) x = 0 := by
      have hsupp_ae : W1p.value w =ᵐ[μ.restrict ((⊤ : Opens E) : Set E)]
          W.indicator (fun x ↦ χ x * u x) := by
        have hu1_all : ∀ᵐ x ∂(μ.restrict ((⊤ : Opens E) : Set E)),
            x ∈ W → (hu1.toLp u) x = u x := by
          rw [Opens.coe_top, Measure.restrict_univ]
          exact (ae_restrict_iff' hWo.measurableSet).1 hu1.coeFn_toLp
        filter_upwards [W1p.value_localizeL_ae (le_top : WO ≤ ⊤) hχcd hM0
            (fun x _ ↦ hχM x) (fun x _ ↦ hχgM x) (fun x hx ↦ hχsupp hx.2) uW,
          hu1_all] with x hx1 hx2
        rw [hx1]
        change W.indicator (fun x ↦ χ x • W1p.value uW x) x = W.indicator (fun x ↦ χ x * u x) x
        by_cases hxW : x ∈ W
        · simp only [indicator_of_mem hxW, smul_eq_mul, uW, W1p.value_mk]
          rw [hx2 hxW]
        · rw [indicator_of_notMem hxW, indicator_of_notMem hxW]
      refine (W1p.coe_ae_eq_zero_of_not_mem_tsupport hsupp_ae).mono fun x hx hxt ↦ hx ?_
      intro hmem
      have hts : tsupport (W.indicator (fun y ↦ χ y * u y)) ⊆ tsupport χ := by
        refine closure_minimal ?_ (isClosed_tsupport χ)
        intro y hy
        rw [Function.mem_support] at hy
        apply subset_tsupport χ
        rw [Function.mem_support]
        intro hχ0
        apply hy
        by_cases hyW : y ∈ W <;> simp [hyW, hχ0]
      exact hxt (hts hmem)
    have hχ_cpt : IsCompact (tsupport χ) :=
      hWc.of_isClosed_subset (isClosed_tsupport χ) (hχsupp.trans subset_closure)
    -- Extract smooth compactly supported representatives `Φ n` for the mollifications of `w`.
    have hΦ_ex : ∀ n, ∃ Φ : 𝓓((⊤ : Opens E), ℝ),
        W1p.ofTestFunctionₗ μ ⊤ 1 Φ = W1p.normedBumpL ENNReal.one_ne_top (φseq n) w := fun n ↦
      W1p.normedBumpL_mem_range_of_ae_eq_zero ENNReal.one_ne_top (φseq n) hχ_cpt hwcpt
    choose Φ hΦ using hΦ_ex
    -- Uniform `L^q` bound on `fderiv ℝ (Φ n)` over `V`.
    let gQ : E → E := (Q : Set E).indicator g
    have hgQ : MemLp gQ q μ :=
      (memLp_indicator_iff_restrict Q.isOpen.measurableSet.nullMeasurableSet).2 hg
    have hΦ_grad_le : ∀ n,
        eLpNorm (fderiv ℝ (Φ n : E → ℝ)) q (μ.restrict (V : Set E)) ≤
          eLpNorm g q (μ.restrict (Q : Set E)) := by
      intro n
      have hgrad_eq : ∀ᵐ x ∂μ, x ∈ (V : Set E) →
          ∇ (Φ n : E → ℝ) x =
            ((φseq n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] gQ) x := by
        have h1 : W1p.gradient (W1p.ofTestFunctionₗ μ ⊤ 1 (Φ n)) =ᵐ[μ]
            fun x ↦ ∇ (Φ n : E → ℝ) x :=
          W1p.gradient_ofTestFunctionₗ_top_ae (mu := μ) (p := 1) (Φ n)
        have h2 : W1p.gradient (W1p.normedBumpL ENNReal.one_ne_top (φseq n) w) =ᵐ[μ]
            ((φseq n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ]
              (W1p.gradient w : E → E)) := by
          rw [W1p.gradient_normedBumpL]
          have hconv := normedBumpLp_ae_eq_convolution ENNReal.one_ne_top (φseq n)
            (Lp.memLp (W1p.gradient w))
          have htoLp : (Lp.memLp (W1p.gradient w)).toLp (W1p.gradient w : E → E) =
              W1p.gradient w := Lp.ext (Lp.memLp (W1p.gradient w)).coeFn_toLp
          rw [htoLp] at hconv
          simpa only [Opens.coe_top, Measure.restrict_univ] using hconv
        have hgw_N : ∀ᵐ y ∂μ, y ∈ N → W1p.gradient w y = gQ y := by
          have hloc : W1p.gradient w =ᵐ[μ]
              (WO : Set E).indicator
                (fun x ↦ χ x • W1p.gradient uW x + W1p.value uW x • ∇ χ x) := by
            simpa only [Opens.coe_top, Measure.restrict_univ] using
              W1p.gradient_localizeL_ae (le_top : WO ≤ ⊤) hχcd hM0
                (fun x _ ↦ hχM x) (fun x _ ↦ hχgM x) (fun x hx ↦ hχsupp hx.2) uW
          have hg1_ae := (ae_restrict_iff' hWo.measurableSet).1 hg1.coeFn_toLp
          filter_upwards [hloc, hg1_ae] with y hy1 hy2 hyN
          have hχy1 : χ y = 1 := interior_subset hyN.1
          have hgχy : ∇ χ y = 0 := by
            have hev : χ =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) :=
              Filter.eventually_of_mem (isOpen_interior.mem_nhds hyN.1) fun z hz ↦
                interior_subset hz
            have hfd : fderiv ℝ χ y = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
            simpa [hfd] using
              (show ∇ χ y = (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ χ y) from rfl)
          rw [hy1]
          change W.indicator (fun x ↦ χ x • W1p.gradient uW x + W1p.value uW x • ∇ χ x) y = gQ y
          rw [indicator_of_mem hyN.2, hχy1, one_smul, hgχy, smul_zero, add_zero]
          simp only [uW, W1p.gradient_mk, gQ, indicator_of_mem (hWOQ hyN.2)]
          exact hy2 hyN.2
        filter_upwards [h1, h2] with x hx1 hx2 hxV
        rw [← hx1, hΦ n, hx2]
        simp only [MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply]
        refine integral_congr_ae ?_
        have htrans : ∀ᵐ t ∂μ, (x - t) ∈ N → W1p.gradient w (x - t) = gQ (x - t) :=
          (Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving.ae hgw_N
        filter_upwards [htrans] with t ht
        by_cases hlt : ‖t‖ < (φseq n).rOut
        · have hxmt : x - t ∈ N := hVball x hxV (by
            rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
            exact hlt.trans_le ((min_le_left _ _).trans (by linarith)))
          rw [ht hxmt]
        · have hφ0 : (φseq n).normed μ t = 0 := by
            rw [ContDiffBump.normed_def]
            have : (φseq n) t = 0 :=
              (φseq n).zero_of_le_dist (by simpa [dist_zero_right] using not_lt.1 hlt)
            simp [this]
          simp [hφ0]
      have hconv_ae := normedBumpLp_ae_eq_convolution (p := q) hq (φseq n) hgQ
      have hconv_meas : AEStronglyMeasurable
          (fun x ↦ ((φseq n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] gQ) x)
          (μ.restrict (V : Set E)) :=
        ((Lp.aestronglyMeasurable (normedBumpLp hq (φseq n) μ (hgQ.toLp gQ))).congr
          hconv_ae).mono_measure Measure.restrict_le_self
      have hnorm_eq : eLpNorm (fderiv ℝ (Φ n : E → ℝ)) q (μ.restrict (V : Set E)) =
          eLpNorm (fun x ↦ ((φseq n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] gQ) x) q
            (μ.restrict (V : Set E)) := by
        refine eLpNorm_congr_norm_ae
          ((Φ n).contDiff.continuous_fderiv (by simp)).aestronglyMeasurable hconv_meas ?_
        rw [ae_restrict_iff' V.isOpen.measurableSet]
        filter_upwards [hgrad_eq] with x hx hxV
        rw [← hx hxV]
        exact ((InnerProductSpace.toDual ℝ E).symm.norm_map
          (fderiv ℝ (Φ n : E → ℝ) x)).symm
      rw [hnorm_eq]
      let convFn : E → E :=
        fun x ↦ ((φseq n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] gQ) x
      calc eLpNorm convFn q (μ.restrict (V : Set E))
          ≤ eLpNorm convFn q μ := eLpNorm_mono_measure _ Measure.restrict_le_self
        _ = eLpNorm (normedBumpLp hq (φseq n) μ (hgQ.toLp gQ)) q μ :=
              (eLpNorm_congr_ae hconv_ae).symm
        _ = ‖normedBumpLp hq (φseq n) μ (hgQ.toLp gQ)‖ₑ := (MeasureTheory.Lp.eNorm_def _).symm
        _ ≤ ‖hgQ.toLp gQ‖ₑ := by
              rw [← ofReal_norm, ← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal
                ((ContinuousLinearMap.le_of_opNorm_le _
                  (norm_normedBumpLp_le_one hq (φseq n)) _).trans (by simp))
        _ = eLpNorm gQ q μ := by
          rw [MeasureTheory.Lp.eNorm_def]; exact eLpNorm_congr_ae hgQ.coeFn_toLp
        _ = eLpNorm g q (μ.restrict (Q : Set E)) :=
              eLpNorm_indicator_eq_eLpNorm_restrict Q.isOpen.measurableSet.nullMeasurableSet
    -- Apply `C¹` convex Poincaré--Wirtinger to each `Φ n` on `V` with averaging set `S ⊆ V`.
    have hΦ_pw : ∀ n, eLpNorm (fun x ↦ (Φ n : E → ℝ) x - ⨍ y in S, (Φ n : E → ℝ) y ∂μ) q
        (μ.restrict (V : Set E)) ≤
        ENNReal.ofReal Kconst * eLpNorm g q (μ.restrict (Q : Set E)) := by
      intro n
      have h1 := eLpNorm_sub_setAverage_le_of_convex (μ := μ) hVconv
        (hQb.subset (subset_closure.trans hVQ)) ((Φ n).contDiff.of_le (by simp)).contDiffOn
        hSV hSpos Fact.out hq
      have hdiam : diam (V : Set E) ≤ diam (Q : Set E) :=
        Metric.diam_mono (subset_closure.trans hVQ) hQb
      refine h1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (hΦ_grad_le n))
      dsimp only [Kconst]
      gcongr
    -- `Φ n → u` in `L¹(V)`, so averages over `S` converge and a subsequence converges a.e. on `V`.
    have hΦ_L1 : Tendsto (fun n ↦ eLpNorm (fun x ↦ (Φ n : E → ℝ) x - u x) 1
        (μ.restrict (V : Set E))) atTop (𝓝 0) := by
      have hw_tend := (W1p.valueL.continuous.tendsto w).comp
        (W1p.tendsto_normedBumpL ENNReal.one_ne_top hφ_tend w)
      rw [tendsto_iff_norm_sub_tendsto_zero] at hw_tend
      have hw_val_V : W1p.value w =ᵐ[μ.restrict (V : Set E)] u := by
        have hloc : W1p.value w =ᵐ[μ]
            (WO : Set E).indicator (fun x ↦ χ x • W1p.value uW x) := by
          simpa only [Opens.coe_top, Measure.restrict_univ] using
            W1p.value_localizeL_ae (le_top : WO ≤ ⊤) hχcd hM0
              (fun x _ ↦ hχM x) (fun x _ ↦ hχgM x) (fun x hx ↦ hχsupp hx.2) uW
        filter_upwards [ae_restrict_of_ae hloc,
          ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hVW) hu1.coeFn_toLp,
          ae_restrict_mem V.isOpen.measurableSet] with x hx1 hx2 hxV
        have hxN : x ∈ N := hVN (subset_closure hxV)
        have hχx : χ x = 1 := interior_subset hxN.1
        rw [hx1]
        change W.indicator (fun x ↦ χ x • W1p.value uW x) x = u x
        rw [indicator_of_mem hxN.2, hχx, one_smul]
        simp only [uW, W1p.value_mk]; exact hx2
      have hle_n : ∀ n, eLpNorm (fun x ↦ (Φ n : E → ℝ) x - u x) 1
          (μ.restrict (V : Set E)) ≤
          ‖W1p.valueL (W1p.normedBumpL ENNReal.one_ne_top (φseq n) w) -
            W1p.valueL w‖ₑ := by
        intro n
        have hΦn_val : W1p.value (W1p.normedBumpL ENNReal.one_ne_top (φseq n) w) =ᵐ[μ]
            (Φ n : E → ℝ) := by
          rw [← hΦ n]
          exact W1p.value_ofTestFunctionₗ_top_ae (mu := μ) (p := 1) (Φ n)
        have hsub_ae : (W1p.value (W1p.normedBumpL ENNReal.one_ne_top (φseq n) w) -
            W1p.value w : Lp ℝ 1 (μ.restrict ((⊤ : Opens E) : Set E))) =ᵐ[μ]
            fun x ↦ W1p.value (W1p.normedBumpL ENNReal.one_ne_top (φseq n) w) x -
              W1p.value w x := by
          have h0 := Lp.coeFn_sub
            (W1p.value (W1p.normedBumpL ENNReal.one_ne_top (φseq n) w)) (W1p.value w)
          simp only [Opens.coe_top, Measure.restrict_univ] at h0
          exact h0.mono fun x hx ↦ by simpa only [Pi.sub_apply] using hx
        have hdiff_V : (fun x ↦ (Φ n : E → ℝ) x - u x) =ᵐ[μ.restrict (V : Set E)]
            fun x ↦ (W1p.value (W1p.normedBumpL ENNReal.one_ne_top (φseq n) w) -
              W1p.value w) x := by
          filter_upwards [ae_restrict_of_ae hΦn_val, hw_val_V, ae_restrict_of_ae hsub_ae]
            with x h1 h2 h3
          rw [h3, h1, h2]
        rw [eLpNorm_congr_ae hdiff_V]
        calc eLpNorm (fun x ↦ (W1p.value (W1p.normedBumpL ENNReal.one_ne_top (φseq n) w) -
                W1p.value w) x) 1 (μ.restrict (V : Set E))
            ≤ eLpNorm (W1p.value (W1p.normedBumpL ENNReal.one_ne_top (φseq n) w) -
                W1p.value w) 1 (μ.restrict ((⊤ : Opens E) : Set E)) :=
              eLpNorm_mono_measure _ (Measure.restrict_mono (by simp) le_rfl)
          _ = ‖W1p.value (W1p.normedBumpL ENNReal.one_ne_top (φseq n) w) - W1p.value w‖ₑ :=
              (MeasureTheory.Lp.eNorm_def _).symm
          _ = ‖W1p.valueL (W1p.normedBumpL ENNReal.one_ne_top (φseq n) w) - W1p.valueL w‖ₑ := by
              simp only [W1p.valueL_apply]
      have hw_tend' : Tendsto
          (fun n ↦ ‖W1p.valueL (W1p.normedBumpL ENNReal.one_ne_top (φseq n) w) -
            W1p.valueL w‖ₑ) atTop (𝓝 0) := by
        simpa [Function.comp_apply, ofReal_norm] using ENNReal.tendsto_ofReal hw_tend
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw_tend'
        (fun _ ↦ bot_le) hle_n
    have havg_tend :
        Tendsto (fun n ↦ ⨍ y in S, (Φ n : E → ℝ) y ∂μ) atTop (𝓝 (⨍ y in S, u y ∂μ)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hL1_S : Tendsto (fun n ↦ (eLpNorm (fun x ↦ (Φ n : E → ℝ) x - u x) 1
          (μ.restrict S)).toReal) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_)
          (by simpa using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hΦ_L1)
        have hVfin : eLpNorm (fun x ↦ (Φ n : E → ℝ) x - u x) 1
            (μ.restrict (V : Set E)) ≠ (∞ : ℝ≥0∞) :=
          ((((Φ n).contDiff.continuous.memLp_of_hasCompactSupport
              (Φ n).hasCompactSupport).restrict (V : Set E)).sub
            (hu1.mono_measure (Measure.restrict_mono
              (subset_closure.trans hVW) le_rfl))).eLpNorm_ne_top
        exact ENNReal.toReal_mono hVfin (eLpNorm_mono_measure _ (Measure.restrict_mono hSV le_rfl))
      obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 hL1_S) (ε * μ.real S) (mul_pos hε hSRpos)
      refine ⟨N₀, fun n hn ↦ ?_⟩
      have : IsFiniteMeasure (μ.restrict S) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hSfin.lt_top⟩
      have hΦint : IntegrableOn (Φ n : E → ℝ) S μ :=
        ((Φ n).contDiff.continuous.integrable_of_hasCompactSupport
          (Φ n).hasCompactSupport).integrableOn
      have huint : IntegrableOn u S μ :=
        (hu1.mono_measure (Measure.restrict_mono
          (hSV.trans (subset_closure.trans hVW)) le_rfl)).integrable le_rfl
      rw [Real.dist_eq, setAverage_eq, setAverage_eq, ← smul_sub, ← integral_sub hΦint huint,
        smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hSRpos)]
      have hint_le : |∫ y in S, ((Φ n : E → ℝ) y - u y) ∂μ| ≤
          (eLpNorm (fun x ↦ (Φ n : E → ℝ) x - u x) 1 (μ.restrict S)).toReal := by
        have hmeas :
            AEStronglyMeasurable (fun x ↦ (Φ n : E → ℝ) x - u x) (μ.restrict S) :=
          hΦint.aestronglyMeasurable.sub huint.aestronglyMeasurable
        rw [← Real.norm_eq_abs, eLpNorm_one_eq_lintegral_eNorm hmeas]
        calc ‖∫ y in S, ((Φ n : E → ℝ) y - u y) ∂μ‖
            ≤ ∫ y in S, ‖(Φ n : E → ℝ) y - u y‖ ∂μ := norm_integral_le_integral_norm _
          _ = (∫⁻ y in S, ‖(Φ n : E → ℝ) y - u y‖ₑ ∂μ).toReal := by
              simpa only [ofReal_norm] using
                integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ norm_nonneg _) hmeas.norm
      have hspec := hN₀ n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hspec
      rw [inv_mul_lt_iff₀ hSRpos]
      exact hint_le.trans_lt (by linarith)
    have htm : TendstoInMeasure (μ.restrict (V : Set E))
        (fun n ↦ (Φ n : E → ℝ)) atTop u :=
      tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero hΦ_L1
    obtain ⟨ns, hns_mono, hns_ae⟩ := htm.exists_seq_tendsto_ae
    have hmeas_sub : ∀ k, AEStronglyMeasurable
        (fun x ↦ (Φ (ns k) : E → ℝ) x - ⨍ y in S, (Φ (ns k) : E → ℝ) y ∂μ)
        (μ.restrict (V : Set E)) := fun k ↦
      (Φ (ns k)).contDiff.continuous.aestronglyMeasurable.sub aestronglyMeasurable_const
    have hptw : ∀ᵐ x ∂(μ.restrict (V : Set E)),
        Tendsto (fun k ↦ (Φ (ns k) : E → ℝ) x - ⨍ y in S, (Φ (ns k) : E → ℝ) y ∂μ)
          atTop (𝓝 (u x - ⨍ y in S, u y ∂μ)) := by
      filter_upwards [hns_ae] with x hx
      exact hx.sub (havg_tend.comp hns_mono.tendsto_atTop)
    have hfatou := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := q) hmeas_sub
      (fun x ↦ u x - ⨍ y in S, u y ∂μ)
      ((hu1.mono_measure (Measure.restrict_mono
        (subset_closure.trans hVW) le_rfl)).aestronglyMeasurable.sub
        aestronglyMeasurable_const) hptw
    exact hfatou.trans (Filter.liminf_le_of_le (by isBoundedDefault) fun b hb ↦
      by
        obtain ⟨k, hk⟩ := hb.exists
        exact hk.trans (hΦ_pw (ns k)))
  -- Exhaust `Q` by convex open sets `V n ⋐ Q`, containing `S` eventually, and apply Fatou.
  obtain ⟨V, hVmono, hVopen, hVconv, hVc, -, hVQ, hVunion⟩ :=
    exists_seq_isOpen_convex_isCompact_closure_subset_iUnion_eq Q.isOpen hQconv
  have hS_eventually : ∃ N₀ : ℕ, ∀ n ≥ N₀, S ⊆ V n := by
    have hcov : closure S ⊆ ⋃ n, V n := hVunion ▸ hSQ
    obtain ⟨t, ht⟩ := hSc.elim_finite_subcover V hVopen hcov
    refine ⟨t.sup id, fun n hn ↦ subset_closure.trans (ht.trans ?_)⟩
    intro x hx
    obtain ⟨m, hm, hxm⟩ := mem_iUnion₂.1 hx
    exact hVmono ((Finset.le_sup (f := id) hm).trans hn) hxm
  obtain ⟨N₀, hN₀⟩ := hS_eventually
  have hu_meas : AEStronglyMeasurable u (μ.restrict (Q : Set E)) :=
    hu.locallyIntegrableOn.aestronglyMeasurable
  have hlim := eLpNorm_sub_const_restrict_le_liminf (μ := μ) (p := q) hu_meas
    (fun n ↦ (hVopen n).measurableSet) hVmono hVunion
    (tendsto_const_nhds (x := ⨍ y in S, u y ∂μ))
  have hdev : eLpNorm (fun x ↦ u x - ⨍ y in S, u y ∂μ) q (μ.restrict (Q : Set E)) ≤
      ENNReal.ofReal Kconst * eLpNorm g q (μ.restrict (Q : Set E)) := by
    refine hlim.trans ?_
    refine Filter.liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
    obtain ⟨n, hbn, hn⟩ := (hb.and (Filter.eventually_ge_atTop N₀)).exists
    exact hbn.trans (hbound_sub ⟨V n, hVopen n⟩ (hVconv n) (hVc n) (hVQ n) (hN₀ n hn))
  have hdev_mem : MemLp (fun x ↦ u x - ⨍ y in S, u y ∂μ) q (μ.restrict (Q : Set E)) :=
    hdev.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top)
  have hconst_mem :
      MemLp (fun _ : E ↦ ⨍ y in S, u y ∂μ) q (μ.restrict (Q : Set E)) := by
    have : IsFiniteMeasure (μ.restrict (Q : Set E)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hQb.measure_lt_top⟩
    exact memLp_const _
  exact (hdev_mem.add hconst_mem).ae_eq (ae_of_all _ fun x ↦ by simp)

private lemma det_fderiv_graphFlatten {n : ℕ} (hn : 0 < n)
    {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (y : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦
      z + ψ (tangentialCoord z) •
        EuclideanSpace.single ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ (1 : ℝ)) y).det = 1 := by
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let eLast : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single lastIdx (1 : ℝ)
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
    LinearMap.toContinuousLinearMap
      { toFun := tangentialCoord
        map_add' := tangentialCoord_add
        map_smul' := fun c z ↦ by ext i; simp [tangentialCoord_apply] }
  let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z ↦ z + ψ (T z) • eLast
  have hT_last : T eLast = 0 := by
    ext i
    simp [T, eLast, lastIdx, tangentialCoord_apply, Fin.ext_iff, Nat.ne_of_lt i.isLt]
  have hd : HasFDerivAt Φ
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) +
        ((fderiv ℝ ψ (T y)).comp T).smulRight eLast) y :=
    (hasFDerivAt_id y).add
      (((hψ.differentiable one_ne_zero (T y)).hasFDerivAt.comp y T.hasFDerivAt).smul_const eLast)
  change (fderiv ℝ Φ y).det = 1
  rw [hd.fderiv]
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  change LinearMap.det ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) +
    ((fderiv ℝ ψ (T y)).comp T).smulRight eLast :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = 1
  rw [← LinearMap.det_toMatrix b]
  set M := LinearMap.toMatrix b b
    ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) +
      ((fderiv ℝ ψ (T y)).comp T).smulRight eLast :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
  have hM : ∀ i j : Fin n,
      M i j = (if i = j then (1 : ℝ) else 0) +
        (if i = lastIdx then fderiv ℝ ψ (T y) (T (b j)) else 0) := by
    intro i j
    have hMij : M i j = b.repr (b j + (fderiv ℝ ψ (T y) (T (b j))) • eLast) i := by
      dsimp only [M]
      rw [LinearMap.toMatrix_apply]
      rfl
    rw [hMij]
    have heval : ∀ v : EuclideanSpace ℝ (Fin n), b.repr v i = v i := fun _ ↦ rfl
    rw [heval, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hbj : (b j) i = if i = j then 1 else 0 := by
      rw [show b j = EuclideanSpace.single j (1 : ℝ) from EuclideanSpace.basisFun_apply _ _ j,
        PiLp.single_apply]
    have helast_i : eLast i = if i = lastIdx then 1 else 0 := by
      simp [eLast, PiLp.single_apply]
    rw [hbj, helast_i]
    split_ifs <;> ring
  have hblast : T (b lastIdx) = 0 := by
    simpa [b, EuclideanSpace.basisFun_apply, eLast] using hT_last
  have htri : M.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hlt : i < j := hij
    have hne : i ≠ j := ne_of_lt hlt
    have hne_last : i ≠ lastIdx := by
      intro heq
      have h1 : i.1 < j.1 := hlt
      have h2 : j.1 < n := j.isLt
      have h3 : i.1 = n - 1 := congrArg Fin.val heq
      omega
    simp [hM i j, hne, hne_last]
  rw [Matrix.det_of_isLowerTriangular M htri]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [hM i i]
  simp only [↓reduceIte]
  split_ifs with hi
  · subst hi; simp [hblast]
  · ring

/-- On any domain $\Omega \subseteq \mathbb{R}^n$ with a uniformly $C^{k,\gamma}$ boundary
($k \ge 1$), any weakly differentiable real function $u$ whose weak gradient $g$ belongs to
$L^q(\Omega; \mathbb{R}^n)$ ($1 \le q < \infty$) belongs to $L^q(\Omega_R)$ on every truncated
domain $\Omega_R = \Omega \cap B(0, R)$. -/
public theorem memLp_truncatedDomain_of_hasWeakFDerivOn {n k : ℕ} {γ r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : HasCkHolderBoundary k γ r₀ M Ω)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ (∞ : ℝ≥0∞))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : HasWeakFDerivOn volume ⟨Ω, hΩ.isOpen⟩ u (fun x ↦ innerSL ℝ (g x)))
    (hg : MemLp g q (volume.restrict Ω)) (R : ℝ) :
    MemLp u q (volume.restrict (truncatedDomain Ω R)) := by
  rcases hasCkHolderBoundary_iff.mp hΩ with ⟨hn, hk1, _, _, hr₀, hM, hopen, hcharts⟩
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let eLast : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single lastIdx (1 : ℝ)
  have hT_eLast : tangentialCoord eLast = 0 := by
    ext i
    simp [eLast, lastIdx, tangentialCoord_apply, Fin.ext_iff, Nat.ne_of_lt i.isLt]
  have hV_eLast : verticalCoord eLast = 1 := by
    simp [verticalCoord_apply_of_pos hn, eLast, lastIdx]
  -- For every point `x ∈ closure (truncatedDomain Ω R)`, find an open neighborhood `U x` with
  -- `MemLp u q (volume.restrict (U x ∩ Ω))`.
  have hlocal : ∀ x ∈ closure (truncatedDomain Ω R),
      ∃ U : Set (EuclideanSpace ℝ (Fin n)),
        IsOpen U ∧ x ∈ U ∧ MemLp u q (volume.restrict (U ∩ Ω)) := by
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.1 hopen x hxΩ
      refine ⟨ball x ε, isOpen_ball, mem_ball_self hε, ?_⟩
      rw [inter_eq_left.2 hB]
      exact memLp_of_hasWeakFDerivOn_convex (Q := ⟨ball x ε, isOpen_ball⟩)
        ⟨x, mem_ball_self hε⟩ (convex_ball x ε) isBounded_ball hq
        (hu.mono hB) (hg.mono_measure (Measure.restrict_mono hB le_rfl))
    · have hxf : x ∈ frontier Ω := by
        refine ⟨(closure_mono (truncatedDomain_subset Ω R)) hx, ?_⟩
        rwa [hopen.interior_eq]
      obtain ⟨C, hcent, h0, hcd, hbd, _, hmatch⟩ := hcharts x hxf
      have hcd1 : ContDiff ℝ 1 C.profile := hcd.of_le (by exact_mod_cast hk1)
      have hfd_le : ∀ y', ‖fderiv ℝ C.profile y'‖ ≤ M := fun y' ↦ by
        rw [← norm_iteratedFDeriv_one]; exact hbd 1 hk1 y'
      have hlip : ∀ a b, |C.profile a - C.profile b| ≤ M * ‖a - b‖ := fun a b ↦ by
        simpa only [Real.norm_eq_abs] using
          convex_univ.norm_image_sub_le_of_norm_fderiv_le
            (fun y' _ ↦ hcd1.differentiable one_ne_zero y') (fun y' _ ↦ hfd_le y')
            (mem_univ b) (mem_univ a)
      let Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
        fun y ↦ y + C.profile (tangentialCoord y) • eLast
      let Ψinv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
        fun z ↦ z - C.profile (tangentialCoord z) • eLast
      have hT_smul : ∀ (c : ℝ) (v : EuclideanSpace ℝ (Fin n)),
          tangentialCoord (c • v) = c • tangentialCoord v := fun c v ↦ by
        ext i; simp [tangentialCoord_apply]
      have hT_Ψ : ∀ y, tangentialCoord (Ψ y) = tangentialCoord y := fun y ↦ by
        simp [Ψ, tangentialCoord_add, hT_smul, hT_eLast]
      have hV_Ψ : ∀ y,
          verticalCoord (Ψ y) = verticalCoord y + C.profile (tangentialCoord y) := fun y ↦ by
        simp [Ψ, verticalCoord_apply_of_pos hn, eLast, lastIdx]
      have hΨ_inv : ∀ y, Ψinv (Ψ y) = y := fun y ↦ by simp [Ψinv, hT_Ψ, Ψ]
      have hΨ_inv' : ∀ z, Ψ (Ψinv z) = z := fun z ↦ by
        have hT' : tangentialCoord (Ψinv z) = tangentialCoord z := by
          simp [Ψinv, sub_eq_add_neg, tangentialCoord_add,
            show tangentialCoord (- (C.profile (tangentialCoord z) • eLast)) = 0 by
              rw [← neg_one_smul ℝ, hT_smul, hT_smul, hT_eLast, smul_zero, smul_zero]]
        simp [Ψ, hT', Ψinv]
      have hΨ_inj : Function.Injective Ψ := Function.LeftInverse.injective hΨ_inv
      have hT_clm : ContDiff ℝ ∞
          (tangentialCoord : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n - 1))) :=
        (LinearMap.toContinuousLinearMap
          { toFun := tangentialCoord
            map_add' := tangentialCoord_add
            map_smul' := hT_smul }).contDiff
      have hΨ_cd : ContDiff ℝ 1 Ψ :=
        contDiff_id.add ((hcd1.comp (hT_clm.of_le (by simp))).smul contDiff_const)
      have hΨinv_cd : ContDiff ℝ 1 Ψinv :=
        contDiff_id.sub ((hcd1.comp (hT_clm.of_le (by simp))).smul contDiff_const)
      have hΨ_det : ∀ y, (fderiv ℝ Ψ y).det = 1 := det_fderiv_graphFlatten hn hcd1
      have hΨinv_det : ∀ z, (fderiv ℝ Ψinv z).det = 1 := by
        intro z
        simpa [Ψinv, sub_eq_add_neg, neg_smul] using
          det_fderiv_graphFlatten hn hcd1.neg z
      -- Measure-preserving pullback/pushforward via `|det| = 1`.
      have hΨ_fderiv_le : ∀ y, ‖fderiv ℝ Ψ y‖ ≤ 1 + M := by
        intro y
        let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
          LinearMap.toContinuousLinearMap
            { toFun := tangentialCoord
              map_add' := tangentialCoord_add
              map_smul' := hT_smul }
        have hTnorm : ‖T‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
          simpa [T] using norm_tangentialCoord_le z
        have hd : HasFDerivAt Ψ
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) +
              ((fderiv ℝ C.profile (T y)).comp T).smulRight eLast) y :=
          (hasFDerivAt_id y).add
            (((hcd1.differentiable one_ne_zero (T y)).hasFDerivAt.comp
              y T.hasFDerivAt).smul_const eLast)
        rw [hd.fderiv]
        have heLast : ‖eLast‖ = 1 :=
          (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 lastIdx
        refine (norm_add_le _ _).trans ?_
        have h1 : ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤ 1 :=
          ContinuousLinearMap.norm_id_le
        have h2 : ‖((fderiv ℝ C.profile (T y)).comp T).smulRight eLast‖ ≤ M := by
          rw [ContinuousLinearMap.norm_smulRight_apply, heLast, mul_one]
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            ((mul_le_mul_of_nonneg_right (hfd_le (T y)) (norm_nonneg T)).trans
              (by nlinarith))
        linarith
      let Qset : Set (EuclideanSpace ℝ (Fin n)) :=
        {y | ‖tangentialCoord y‖ < r₀ / 2 ∧ 0 < verticalCoord y ∧ verticalCoord y < r₀}
      let Box : Set (EuclideanSpace ℝ (Fin n)) :=
        {y | ‖tangentialCoord y‖ < r₀ / 2 ∧ -r₀ < verticalCoord y ∧ verticalCoord y < r₀}
      have hQo : IsOpen Qset :=
        (isOpen_lt hT_clm.continuous.norm continuous_const).inter
          ((isOpen_lt continuous_const (continuous_verticalCoord n)).inter
            (isOpen_lt (continuous_verticalCoord n) continuous_const))
      have hBoxo : IsOpen Box :=
        (isOpen_lt hT_clm.continuous.norm continuous_const).inter
          ((isOpen_lt continuous_const (continuous_verticalCoord n)).inter
            (isOpen_lt (continuous_verticalCoord n) continuous_const))
      have hQconv : Convex ℝ Qset := by
        intro y₁ hy₁ y₂ hy₂ a b ha hb hab
        refine ⟨?_, ?_, ?_⟩
        · have hsm : tangentialCoord (a • y₁ + b • y₂) =
              a • tangentialCoord y₁ + b • tangentialCoord y₂ := by
            rw [tangentialCoord_add, hT_smul, hT_smul]
          rw [hsm]
          calc ‖a • tangentialCoord y₁ + b • tangentialCoord y₂‖
              ≤ ‖a • tangentialCoord y₁‖ + ‖b • tangentialCoord y₂‖ := norm_add_le _ _
            _ = a * ‖tangentialCoord y₁‖ + b * ‖tangentialCoord y₂‖ := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                  abs_of_nonneg ha, abs_of_nonneg hb]
            _ < a * (r₀ / 2) + b * (r₀ / 2) := by
                rcases eq_or_lt_of_le ha with rfl | ha'
                · have hb1 : b = 1 := by linarith
                  rw [hb1]; linarith [hy₂.1]
                · nlinarith [hy₁.1, hy₂.1]
            _ = r₀ / 2 := by nlinarith
        · have hv : verticalCoord (a • y₁ + b • y₂) =
              a * verticalCoord y₁ + b * verticalCoord y₂ := by
            simp [verticalCoord_apply_of_pos hn]
          rw [hv]
          rcases eq_or_lt_of_le ha with rfl | ha'
          · have hb1 : b = 1 := by linarith
            rw [hb1]; linarith [hy₂.2.1]
          · nlinarith [hy₁.2.1, hy₂.2.1]
        · have hv : verticalCoord (a • y₁ + b • y₂) =
              a * verticalCoord y₁ + b * verticalCoord y₂ := by
            simp [verticalCoord_apply_of_pos hn]
          rw [hv]
          rcases eq_or_lt_of_le ha with rfl | ha'
          · have hb1 : b = 1 := by linarith
            rw [hb1]; linarith [hy₂.2.2]
          · nlinarith [hy₁.2.2, hy₂.2.2]
      have hQb : Bornology.IsBounded Qset := by
        refine (isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin n))) (r := 2 * r₀)).subset
          fun y hy ↦ ?_
        rw [mem_ball, dist_zero_right]
        have hsq := norm_sq_euclideanSplitJoin hn (tangentialCoord y) (verticalCoord y)
        rw [euclideanSplitJoin_tangentialCoord_verticalCoord] at hsq
        have hlt : ‖y‖ ^ 2 < (2 * r₀) ^ 2 := by
          rw [hsq]
          have h1 : ‖tangentialCoord y‖ ^ 2 < (r₀ / 2) ^ 2 :=
            sq_lt_sq' (by linarith [norm_nonneg (tangentialCoord y)]) hy.1
          have h2 : verticalCoord y ^ 2 < r₀ ^ 2 :=
            sq_lt_sq' (by linarith [hy.2.1]) hy.2.2
          nlinarith
        nlinarith [norm_nonneg y]
      have hQne : Qset.Nonempty := by
        refine ⟨@euclideanSplitJoin n 0 (r₀ / 2), ?_, ?_, ?_⟩
        · simp [hr₀]
        · simp [verticalCoord_euclideanSplitJoin hn, half_pos hr₀]
        · simp [verticalCoord_euclideanSplitJoin hn]; linarith
      have hBox_cyl : ∀ y ∈ Box, Ψ y ∈ boundaryCylinder n r₀ M := fun y hy ↦ by
        rw [mem_boundaryCylinder, hT_Ψ, hV_Ψ]
        have hprof : |C.profile (tangentialCoord y)| ≤ M * ‖tangentialCoord y‖ := by
          simpa [h0] using hlip (tangentialCoord y) 0
        have hprof2 : |C.profile (tangentialCoord y)| ≤ M * (r₀ / 2) :=
          hprof.trans (mul_le_mul_of_nonneg_left hy.1.le hM.le)
        refine ⟨by linarith [hy.1], ?_⟩
        rw [abs_le] at hprof2
        rw [abs_lt]
        constructor <;> linarith [hy.2.1, hy.2.2, hprof2.1, hprof2.2]
      have hBox_mem_iff : ∀ y ∈ Box, C.fromCoord (Ψ y) ∈ Ω ↔ y ∈ Qset := fun y hy ↦ by
        have hcyl := hBox_cyl y hy
        have hmem := Set.ext_iff.mp (BoundaryGraphChart.matchesCylinder_iff.1 hmatch).1 (Ψ y)
        simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq, hcyl, and_true,
          true_and] at hmem
        rw [hmem, hT_Ψ, hV_Ψ]
        constructor
        · intro hlt; exact ⟨hy.1, by linarith, hy.2.2⟩
        · intro hq'; linarith [hq'.2.1]
      -- Pull back `u` via `C.fromCoord ∘ Ψ` onto `Qset`.
      have htoCoord_open : IsOpen (C.toCoord '' Ω) := by
        have heq : C.toCoord '' Ω =
            C.rotation.toHomeomorph '' ((Homeomorph.subRight C.center) '' Ω) := by
          ext z
          simp only [mem_image, BoundaryGraphChart.toCoord_apply,
            LinearIsometryEquiv.coe_toHomeomorph, Homeomorph.subRight_apply]
          constructor
          · rintro ⟨w, hw, rfl⟩; exact ⟨w - C.center, ⟨w, hw, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, rfl⟩
        rw [heq]
        exact C.rotation.toHomeomorph.isOpenMap _
          ((Homeomorph.subRight C.center).isOpenMap _ hopen)
      let Ω_rot : Opens (EuclideanSpace ℝ (Fin n)) := ⟨C.toCoord '' Ω, htoCoord_open⟩
      have hfrom_maps : MapsTo (fun z ↦ C.rotation.symm z + C.center)
          (Ω_rot : Set (EuclideanSpace ℝ (Fin n))) Ω := fun z hz ↦ by
        have : C.fromCoord z ∈ Ω := (C.mem_image_toCoord).1 hz
        simpa [BoundaryGraphChart.fromCoord_apply, add_comm] using this
      have hu1 : HasWeakFDerivOn volume Ω_rot (fun z ↦ u (C.fromCoord z))
          (fun z ↦ (innerSL ℝ (g (C.fromCoord z))).comp
            (C.rotation.symm :
              EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) := by
        simpa [BoundaryGraphChart.fromCoord_apply, add_comm] using
          hu.comp_continuousLinearEquiv_add C.rotation.symm.toContinuousLinearEquiv
            C.center hfrom_maps
      have hΨ_maps : MapsTo Ψ Qset (Ω_rot : Set (EuclideanSpace ℝ (Fin n))) := fun y hy ↦ by
        rw [show (Ω_rot : Set (EuclideanSpace ℝ (Fin n))) = C.toCoord '' Ω from rfl,
          C.mem_image_toCoord]
        exact (hBox_mem_iff y ⟨hy.1, by linarith [hy.2.1], hy.2.2⟩).2 hy
      have hu2_raw := hu1.comp_contDiffOn_diffeo (U := ⟨Qset, hQo⟩) hΨ_cd.contDiffOn hΨ_inj.injOn
        (fun y _ ↦ by rw [hΨ_det y]; exact one_ne_zero) hΨ_maps
      let g₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
          (((innerSL ℝ (g (C.fromCoord (Ψ y)))).comp
            (C.rotation.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))).comp
            (fderiv ℝ Ψ y))
      have hu2 : HasWeakFDerivOn volume ⟨Qset, hQo⟩ (fun y ↦ u (C.fromCoord (Ψ y)))
          (fun y ↦ innerSL ℝ (g₂ y)) := by
        refine hu2_raw.congr_ae_deriv (ae_of_all _ fun y ↦ ?_)
        ext v; simp [g₂, InnerProductSpace.toDual_symm_apply]
      -- `g₂ ∈ L^q(Qset)` because `|det DΨ| = 1`, `C.fromCoord` is an isometry, and `‖DΨ‖ ≤ 1 + M`.
      have hΦ_mp_lintegral : ∀ {S₀ : Set (EuclideanSpace ℝ (Fin n))} (hS₀ : MeasurableSet S₀)
          (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞),
          ∫⁻ y in S₀, f (C.fromCoord (Ψ y)) = ∫⁻ w in C.fromCoord '' (Ψ '' S₀), f w := by
        intro S₀ hS₀ f
        let aff : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n) :=
          C.rotation.symm.toAffineIsometryEquiv.trans
            (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin n)) C.center)
        have haff_eq : ∀ z, aff z = C.fromCoord z := fun z ↦ by
          simp [aff, BoundaryGraphChart.fromCoord_apply, vadd_eq_add]
        have h1 : ∫⁻ y in S₀, f (C.fromCoord (Ψ y)) = ∫⁻ z in Ψ '' S₀, f (C.fromCoord z) := by
          have hjac := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS₀
            (fun y _ ↦ (hΨ_cd.differentiable one_ne_zero y).hasFDerivAt.hasFDerivWithinAt)
            hΨ_inj.injOn (fun z ↦ f (C.fromCoord z))
          rw [hjac]
          refine setLIntegral_congr_fun hS₀ fun y _ ↦ ?_
          rw [hΨ_det y, abs_one, ENNReal.ofReal_one, one_mul]
        have hΨS_meas : MeasurableSet (Ψ '' S₀) := by
          have hpre : Ψ '' S₀ = Ψinv ⁻¹' S₀ := by
            ext z; constructor
            · rintro ⟨y, hy, rfl⟩; simpa [hΨ_inv] using hy
            · intro hz; exact ⟨Ψinv z, hz, hΨ_inv' z⟩
          rw [hpre]; exact hΨinv_cd.continuous.measurable hS₀
        have h2 : ∫⁻ z in Ψ '' S₀, f (C.fromCoord z) =
            ∫⁻ w in C.fromCoord '' (Ψ '' S₀), f w := by
          have hpre : aff '' (Ψ '' S₀) = C.fromCoord '' (Ψ '' S₀) := by
            ext w; simp [haff_eq]
          rw [← hpre]
          have hmp := aff.measurePreserving
          have := hmp.setLIntegral_comp_preimage_emb
            aff.toHomeomorph.measurableEmbedding f (aff '' (Ψ '' S₀))
          rw [Set.preimage_image_eq _ aff.injective] at this
          simpa [haff_eq] using this
        exact h1.trans h2
      have hQimg_sub : C.fromCoord '' (Ψ '' Qset) ⊆ Ω := by
        rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact (hBox_mem_iff y ⟨hy.1, by linarith [hy.2.1], hy.2.2⟩).2 hy
      have hg₂_mem : MemLp g₂ q (volume.restrict Qset) := by
        have hq0 : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq
        have hmeas : AEStronglyMeasurable g₂ (volume.restrict Qset) := by
          have hDloc := hu2.locallyIntegrableOn_deriv
          have hcont : Continuous
              (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦
                (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm L) :=
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous
          have hsm : AEStronglyMeasurable (fun y ↦ innerSL ℝ (g₂ y)) (volume.restrict Qset) :=
            hDloc.aestronglyMeasurable
          have heq : g₂ = fun y ↦
              (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
                (innerSL ℝ (g₂ y)) :=
            funext fun y ↦
              ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm_apply_apply _).symm
          rw [heq]
          exact hcont.comp_aestronglyMeasurable hsm
        rw [memLp_iff,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans_le Fact.out).ne' hq hmeas]
        have hpt : ∀ y, ‖g₂ y‖ₑ ≤ ENNReal.ofReal (1 + M) * ‖g (C.fromCoord (Ψ y))‖ₑ := fun y ↦ by
          rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [g₂, LinearIsometryEquiv.norm_map]
          let Rclm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := C.rotation.symm
          calc ‖((innerSL ℝ (g (C.fromCoord (Ψ y)))).comp Rclm).comp (fderiv ℝ Ψ y)‖
              ≤ ‖(innerSL ℝ (g (C.fromCoord (Ψ y)))).comp Rclm‖ *
                  ‖fderiv ℝ Ψ y‖ := ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ (‖innerSL ℝ (g (C.fromCoord (Ψ y)))‖ * ‖Rclm‖) *
                  (1 + M) := mul_le_mul (ContinuousLinearMap.opNorm_comp_le _ _) (hΨ_fderiv_le y)
                    (norm_nonneg _) (by positivity)
            _ ≤ (‖g (C.fromCoord (Ψ y))‖ * 1) * (1 + M) := by
                gcongr
                · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ by
                    simpa [innerSL_apply_apply] using
                      abs_real_inner_le_norm (g (C.fromCoord (Ψ y))) w
                · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by simp [Rclm]
            _ = (1 + M) * ‖g (C.fromCoord (Ψ y))‖ := by ring
        have hlint : ∫⁻ y in Qset, ‖g₂ y‖ₑ ^ q.toReal ≤
            ENNReal.ofReal (1 + M) ^ q.toReal * ∫⁻ w in Ω, ‖g w‖ₑ ^ q.toReal := by
          calc ∫⁻ y in Qset, ‖g₂ y‖ₑ ^ q.toReal
              ≤ ∫⁻ y in Qset, (ENNReal.ofReal (1 + M) * ‖g (C.fromCoord (Ψ y))‖ₑ) ^ q.toReal :=
                  setLIntegral_mono' hQo.measurableSet fun y _ ↦
                    ENNReal.rpow_le_rpow (hpt y) hq0.le
            _ = ENNReal.ofReal (1 + M) ^ q.toReal *
                  ∫⁻ y in Qset, ‖g (C.fromCoord (Ψ y))‖ₑ ^ q.toReal := by
                  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
                  rw [lintegral_const_mul' _ _
                    (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top)]
            _ = ENNReal.ofReal (1 + M) ^ q.toReal *
                  ∫⁻ w in C.fromCoord '' (Ψ '' Qset), ‖g w‖ₑ ^ q.toReal := by
                  rw [hΦ_mp_lintegral hQo.measurableSet (fun w ↦ ‖g w‖ₑ ^ q.toReal)]
            _ ≤ ENNReal.ofReal (1 + M) ^ q.toReal * ∫⁻ w in Ω, ‖g w‖ₑ ^ q.toReal := by
                  gcongr
        have hg_lt : ∫⁻ w in Ω, ‖g w‖ₑ ^ q.toReal < ⊤ := by
          have := hg.eLpNorm_lt_top
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans_le Fact.out).ne' hq
            hg.aestronglyMeasurable] at this
          exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.2 hq0)).1 this
        exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hq0.le)
          (hlint.trans_lt (ENNReal.mul_lt_top
            (ENNReal.rpow_lt_top_of_nonneg hq0.le ENNReal.ofReal_ne_top) hg_lt)).ne
      have hu2_mem :=
        memLp_of_hasWeakFDerivOn_convex (Q := ⟨Qset, hQo⟩) hQne hQconv hQb hq hu2 hg₂_mem
      -- Push `MemLp` back to `U := C.fromCoord '' (Ψ '' Box)`.
      let U : Set (EuclideanSpace ℝ (Fin n)) := C.fromCoord '' (Ψ '' Box)
      have hΨ_open : IsOpen (Ψ '' Box) := by
        have hpre : Ψ '' Box = Ψinv ⁻¹' Box := by
          ext z; constructor
          · rintro ⟨y, hy, rfl⟩; simpa [hΨ_inv] using hy
          · intro hz; exact ⟨Ψinv z, hz, hΨ_inv' z⟩
        rw [hpre]; exact hBoxo.preimage hΨinv_cd.continuous
      have hUo : IsOpen U := by
        have hpre : U = C.toCoord ⁻¹' (Ψ '' Box) := by
          ext w
          simp only [U, mem_image, mem_preimage]
          constructor
          · rintro ⟨z, hz, rfl⟩; simpa [C.toCoord_fromCoord] using hz
          · intro hw; exact ⟨C.toCoord w, hw, C.fromCoord_toCoord w⟩
        rw [hpre]
        have hcont : Continuous C.toCoord := by
          have : C.toCoord = fun w ↦ C.rotation (w - C.center) := funext C.toCoord_apply
          rw [this]
          exact C.rotation.continuous.comp (continuous_id.sub continuous_const)
        exact hΨ_open.preimage hcont
      have hxU : x ∈ U := by
        have hT0 : tangentialCoord (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
          ext i; simp [tangentialCoord_apply]
        refine ⟨0, ⟨0, ?_, ?_⟩, ?_⟩
        · exact ⟨by simpa [hT0] using half_pos hr₀,
            by simp [verticalCoord_apply_of_pos hn, hr₀],
            by simp [verticalCoord_apply_of_pos hn, hr₀]⟩
        · simp [Ψ, hT0, h0]
        · simp [BoundaryGraphChart.fromCoord_apply, hcent]
      have hUΩ : U ∩ Ω = C.fromCoord '' (Ψ '' Qset) := by
        ext w
        simp only [mem_inter_iff, U, mem_image]
        constructor
        · rintro ⟨⟨z, ⟨y, hy, rfl⟩, rfl⟩, hwΩ⟩
          exact ⟨Ψ y, ⟨y, (hBox_mem_iff y hy).1 hwΩ, rfl⟩, rfl⟩
        · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
          have hyB : y ∈ Box := ⟨hy.1, by linarith [hy.2.1], hy.2.2⟩
          exact ⟨⟨Ψ y, ⟨y, hyB, rfl⟩, rfl⟩, (hBox_mem_iff y hyB).2 hy⟩
      refine ⟨U, hUo, hxU, ?_⟩
      rw [hUΩ]
      have hq0 : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq
      have hmeas_u : AEStronglyMeasurable u (volume.restrict (C.fromCoord '' (Ψ '' Qset))) :=
        (hu.locallyIntegrableOn.mono_set hQimg_sub).aestronglyMeasurable
      rw [memLp_iff,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans_le Fact.out).ne' hq hmeas_u,
        ← hΦ_mp_lintegral hQo.measurableSet (fun w ↦ ‖u w‖ₑ ^ q.toReal)]
      have := hu2_mem.eLpNorm_lt_top
      rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans_le Fact.out).ne' hq
        hu2_mem.aestronglyMeasurable] at this
  -- Compactness of `closure (truncatedDomain Ω R)` extracts a finite cover.
  have hK : IsCompact (closure (truncatedDomain Ω R)) :=
    (isBounded_truncatedDomain Ω R).isCompact_closure
  choose U hU using fun x : closure (truncatedDomain Ω R) ↦ hlocal x.1 x.2
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : closure (truncatedDomain Ω R) ↦ U x)
    (fun x ↦ (hU x).1) fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, (hU ⟨x, hx⟩).2.1⟩
  have hsub_fin : truncatedDomain Ω R ⊆ ⋃ i ∈ t, (U i ∩ Ω) := fun x hx ↦ by
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht (subset_closure hx))
    exact mem_iUnion₂.2 ⟨i, hi, hxi, (mem_truncatedDomain.1 hx).1⟩
  have hunion : ∀ s : Finset (closure (truncatedDomain Ω R)),
      MemLp u q (volume.restrict (⋃ i ∈ s, (U i ∩ Ω))) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact ((hU a).2.2.add_measure ih).mono_measure (Measure.restrict_union_le _ _)
  exact (hunion t).mono_measure (Measure.restrict_mono hsub_fin le_rfl)

end WeakGradBridge

end PaperLib.Analysis.StokesOseenExterior
