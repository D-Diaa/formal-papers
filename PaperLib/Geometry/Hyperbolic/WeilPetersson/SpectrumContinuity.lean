/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import PaperLib.Geometry.Hyperbolic.WeilPetersson.FrickeContinuity

import Mathlib.Geometry.Manifold.LocalDiffeomorph
import PaperLib.Geometry.Hyperbolic.WeilPetersson.HyperbolicConeAveraging
import TauCeti.Analysis.Complex.UpperHalfPlane.Displacement
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic
import TauCeti.Analysis.Complex.UpperHalfPlane.ProperAction
import TauCeti.Analysis.Complex.UpperHalfPlane.Translation
import TauCeti.MeasureTheory.Group.DirichletDomain.Compact

/-!
# Fricke-Topology Equivariant Diffeomorphisms and Spectral Continuity

Standard-Lean-axiom construction of smooth `(Γ₀, Γ_S)`-equivariant diffeomorphisms on `ℍ` for
marked closed hyperbolic surfaces `S` in small Fricke neighborhoods of a base surface `S₀`,
descending to `(1 ± δ)`-bi-Lipschitz diffeomorphisms between the closed Riemannian quotient
surfaces `M₀ = Γ₀ \ ℍ` and `M_S = Γ_S \ ℍ`. The symmetric `2 × 2` matrix cone model,
partition-of-unity averaging, and smooth descent live in
`PaperLib.Geometry.Hyperbolic.WeilPetersson.HyperbolicConeAveraging`.

## Main results

* `PaperLib.WeilPetersson.exists_fricke_nhds_diffeomorph`: existence of Fricke neighborhoods of `S₀`
  carrying smooth diffeomorphisms `RiemannianQuotientSurface S₀.isClosed ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯`
  `RiemannianQuotientSurface S.isClosed` with uniform derivative distortion `(1 ± δ)`.
* `PaperLib.WeilPetersson.eventually_moduli_of_fricke_open_lift`: Teichmüller-to-moduli
  neighborhood lift from Fricke-open representation neighborhoods.

## References

* P. Buser, *Geometry and Spectra of Compact Riemann Surfaces*, Progr. Math. **106**, Birkhäuser,
  1992 (`doi:10.1007/978-0-8176-4992-0`).
* Y. Imayoshi and M. Taniguchi, *An Introduction to Teichmüller Spaces*, Springer, 1992
  (`doi:10.1007/978-4-431-68174-8`).
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Metric MulAction Set TopologicalSpace Topology
  UpperHalfPlane Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup
  TauCeti.SurfaceGroup TauCeti.UpperHalfPlane WeilPetersson
open TauCeti (dirichletDomain exists_smul_mem_dirichletDomain freeLocus
  isCompact_dirichletDomain_of_compactSpace mem_dirichletDomain mem_freeLocus pslS pslS_inv)
open scoped ContDiff ENNReal InnerProductSpace Manifold MatrixGroups Pointwise

namespace PaperLib.WeilPetersson

/-! ### 1. Fricke-Neighborhood Word-Length Finiteness -/

private lemma uhp_ofComplex_coe {c : ℂ} (hc : 0 < c.im) : (ofComplex c : ℂ) = c :=
  congrArg UpperHalfPlane.coe (ofComplex_apply_of_im_pos hc)

private lemma uhp_ofComplex_self (z : ℍ) : ofComplex (z : ℂ) = z :=
  UpperHalfPlane.ext (uhp_ofComplex_coe z.im_pos)

private lemma contMDiffAt_ofComplex (z : ℍ) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ofComplex (z : ℂ) := by
  rw [_root_.contMDiffAt_iff (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ))]
  have ho : IsOpen {c : ℂ | 0 < c.im} := isOpen_lt continuous_const Complex.continuous_im
  refine ⟨by rw [UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuousAt_iff]
             have hev : (fun c : ℂ ↦ (ofComplex c : ℂ)) =ᶠ[𝓝 (z : ℂ)] id := by
               filter_upwards [ho.mem_nhds z.im_pos] with c hc; exact uhp_ofComplex_coe hc
             exact continuousAt_id.congr hev.symm, ?_⟩
  have hloc : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (z : ℂ) ofComplex =ᶠ[𝓝 (z : ℂ)] id := by
    filter_upwards [ho.mem_nhds z.im_pos] with c hc
    simp only [writtenInExtChartAt, Function.comp_apply, id_eq]; exact uhp_ofComplex_coe hc
  exact contDiffWithinAt_id.congr_of_eventuallyEq (hloc.filter_mono nhdsWithin_le_nhds)
    hloc.self_of_nhds


private abbrev i₀ : ℍ := UpperHalfPlane.I

private lemma continuous_finset_inf' {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.inf' hs (fun i ↦ f i x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    rw [show (fun x ↦ (Finset.cons a t hat).inf' (Finset.cons_nonempty hat) (fun i ↦ f i x)) =
        fun x ↦ min (f a x) (t.inf' hne (fun i ↦ f i x)) from funext fun x ↦ Finset.inf'_cons hne _]
    exact (hf a (Finset.mem_cons_self a t)).min
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma dist_geodesicLine_le_of_dist_end_le {z p : ℍ} {σ : PSL(2, ℝ)} {r : ℝ}
    (hσ0 : geodesicLine σ 0 = i₀) (hσd : geodesicLine σ (dist i₀ z) = z)
    (hr0 : 0 ≤ r) (hrd : r ≤ dist i₀ z) (hend : dist z i₀ ≤ dist z p) :
    dist (geodesicLine σ r) i₀ ≤ dist (geodesicLine σ r) p := by
  set d := dist i₀ z; set tp := (fermiCoordInv (σ⁻¹ • p)).fst
  set up := (fermiCoordInv (σ⁻¹ • p)).snd
  have hp_eq : σ⁻¹ • p = fermiCoord tp up := (fermiCoord_fermiCoordInv (σ⁻¹ • p)).symm
  have h_cosh (t : ℝ) : Real.cosh (dist (geodesicLine σ t) p) =
      Real.cosh (t - tp) * Real.cosh up := by
    rw [show geodesicLine σ t = σ • fermiCoord t 0 by
        simp [geodesicLine_def, fermiCoord_zero_right],
      ← smul_inv_smul σ p, dist_smul, hp_eq, cosh_dist_fermiCoord]; simp
  have h_end_cosh : Real.cosh d ≤ Real.cosh (d - tp) * Real.cosh up := by
    have h1 := (Real.cosh_strictMonoOn.le_iff_le dist_nonneg dist_nonneg).mpr hend
    rw [dist_comm z i₀] at h1; change Real.cosh d ≤ Real.cosh (dist z p) at h1
    rwa [← hσd, h_cosh d] at h1
  set A := Real.exp (-tp) * Real.cosh up - 1; set B := Real.exp tp * Real.cosh up - 1
  have hid (t : ℝ) : 2 * (Real.cosh (t - tp) * Real.cosh up - Real.cosh t) =
      A * Real.exp t + B * Real.exp (-t) := by
    rw [Real.cosh_sub, Real.cosh_eq t, Real.sinh_eq t, Real.cosh_eq tp, Real.sinh_eq tp]
    dsimp only [A, B]; ring
  have hAB : 0 ≤ A + B := by
    have h0 := hid 0; simp only [zero_sub, Real.cosh_neg, Real.cosh_zero, Real.exp_zero, neg_zero,
      mul_one] at h0; nlinarith [Real.one_le_cosh tp, Real.one_le_cosh up]
  have hd_ineq : 0 ≤ A * Real.exp (2 * d) + B := by
    have hmul := mul_nonneg (show 0 ≤ A * Real.exp d + B * Real.exp (-d) by linarith [hid d])
      (Real.exp_pos d).le
    rwa [show (A * Real.exp d + B * Real.exp (-d)) * Real.exp d = A * Real.exp (2 * d) + B by
      rw [add_mul, mul_assoc, ← Real.exp_add, ← two_mul, mul_assoc, ← Real.exp_add,
        neg_add_cancel, Real.exp_zero, mul_one]] at hmul
  have hr_ineq : 0 ≤ A * Real.exp (2 * r) + B := by
    rcases le_or_gt 0 A with hA | hA
    · nlinarith [Real.one_le_exp (show 0 ≤ 2 * r by positivity)]
    · nlinarith [Real.exp_le_exp.mpr (show 2 * r ≤ 2 * d by linarith)]
  have hr_cosh : Real.cosh r ≤ Real.cosh (r - tp) * Real.cosh up := by
    have hr1 := mul_nonneg hr_ineq (Real.exp_pos (-r)).le
    rw [show (A * Real.exp (2 * r) + B) * Real.exp (-r) = A * Real.exp r + B * Real.exp (-r) by
      rw [add_mul, mul_assoc, ← Real.exp_add, show 2 * r + -r = r by ring], ← hid r] at hr1
    linarith
  rw [show dist (geodesicLine σ r) i₀ = r by
    rw [← hσ0, dist_geodesicLine, sub_zero, abs_of_nonneg hr0]]
  exact (Real.cosh_strictMonoOn.le_iff_le hr0 dist_nonneg).mp (hr_cosh.trans_eq (h_cosh r).symm)

private lemma pslS_smul_fermiCoord (t u : ℝ) : pslS • fermiCoord t u = fermiCoord (-t) (-u) := by
  have hcoe : ((pslS • fermiCoord t u : ℍ) : ℂ) = (-1 : ℂ) / (fermiCoord t u : ℂ) := by
    rw [TauCeti.UpperHalfPlane.pslS_smul, UpperHalfPlane.specialLinearGroup_apply]; simp
  have hns : Complex.normSq (fermiCoord t u : ℂ) = Real.exp (2 * t) := normSq_coe_fermiCoord t u
  have he2 : Real.exp t / Real.exp (2 * t) = Real.exp (-t) := by rw [← Real.exp_sub]; congr 1; ring
  apply UpperHalfPlane.ext_re_im
  · change ((pslS • fermiCoord t u : ℍ) : ℂ).re = _; rw [hcoe, Complex.div_re, hns]
    simp only [Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im,
      UpperHalfPlane.coe_re, fermiCoord_re, Real.tanh_neg]; rw [← he2]; ring
  · change ((pslS • fermiCoord t u : ℍ) : ℂ).im = _; rw [hcoe, Complex.div_im, hns]
    simp only [Complex.neg_im, Complex.one_im, Complex.neg_re, Complex.one_re,
      UpperHalfPlane.coe_im, fermiCoord_im, Real.cosh_neg]; rw [← he2]; ring

private lemma two_mul_volume_half_ball_midpoint {z : ℍ} {σ₀ : PSL(2, ℝ)}
    (hL_pos : 0 < dist i₀ z) (h0 : geodesicLine σ₀ 0 = i₀)
    (hd : geodesicLine σ₀ (dist i₀ z) = z) {rad : ℝ} :
    let m := geodesicLine σ₀ (dist i₀ z / 2)
    2 * volume {w ∈ ball m rad | dist w z < dist w i₀} = volume (ball i₀ rad) := by
  set L := dist i₀ z; set m := geodesicLine σ₀ (L / 2)
  set τ : PSL(2, ℝ) := (σ₀ * ↑(dilation (L / 2))) * pslS * (σ₀ * ↑(dilation (L / 2)))⁻¹
  have hm_eq : (σ₀ * ↑(dilation (L / 2))) • i₀ = m := by
    rw [mul_smul, pslMk_smul, ← geodesicLine_one_eq_dilation_smul_I, smul_geodesicLine, mul_one]
  have hpslS_I : pslS • i₀ = i₀ := by
    rw [show i₀ = fermiCoord 0 0 by apply UpperHalfPlane.ext_re_im <;> simp [i₀],
      pslS_smul_fermiCoord, neg_zero]
  have hS2 : pslS * pslS = 1 := by rw [← eq_inv_iff_mul_eq_one, pslS_inv]
  have hτ_m : τ • m = m := by
    dsimp only [τ]; rw [mul_smul, mul_smul, ← hm_eq, inv_smul_smul, hpslS_I]
  have hτ_I : τ • i₀ = z := by
    have hi0 : (σ₀ * ↑(dilation (L / 2)))⁻¹ • i₀ = dilation (-(L / 2)) • i₀ := by
      rw [mul_inv_rev, mul_smul, show σ₀⁻¹ • i₀ = i₀ by
        have h := congrArg (σ₀⁻¹ • ·) h0; simpa [geodesicLine_zero] using h.symm,
        ← QuotientGroup.mk_inv, dilation_inv, pslMk_smul]
    have hpslS_dil (s : ℝ) : pslS • ((dilation s : PSL(2, ℝ)) • i₀) = dilation (-s) • i₀ := by
      have hp : pslS * ↑(dilation s) = (pslS * ↑(dilation s) * pslS) * pslS := by
        rw [mul_assoc, hS2, mul_one]
      rw [← mul_smul, hp, mul_smul, hpslS_I, pslS_mul_dilation_mul_pslS, pslMk_smul]
    calc τ • i₀
        = (σ₀ * ↑(dilation (L / 2))) • (pslS • ((σ₀ * ↑(dilation (L / 2)))⁻¹ • i₀)) := by
            simp only [τ, mul_smul]
      _ = (σ₀ * ↑(dilation (L / 2))) • (dilation (L / 2) • i₀) := by
            rw [hi0, ← pslMk_smul, hpslS_dil, neg_neg]
      _ = σ₀ • (dilation L • i₀) := by
            rw [mul_smul, pslMk_smul, ← mul_smul, ← dilation_add, add_halves]
      _ = z := by rw [← geodesicLine_one_eq_dilation_smul_I, smul_geodesicLine, mul_one, hd]
  have hτ_sq : τ * τ = 1 := by
    dsimp only [τ]
    calc σ₀ * ↑(dilation (L / 2)) * pslS * (σ₀ * ↑(dilation (L / 2)))⁻¹ *
          (σ₀ * ↑(dilation (L / 2)) * pslS * (σ₀ * ↑(dilation (L / 2)))⁻¹)
        = σ₀ * ↑(dilation (L / 2)) * (pslS * pslS) * (σ₀ * ↑(dilation (L / 2)))⁻¹ := by group
      _ = 1 := by rw [hS2]; group
  have hτ_z : τ • z = i₀ := by rw [← hτ_I, ← mul_smul, hτ_sq, one_smul]
  set H₁ := {w ∈ ball m rad | dist w z < dist w i₀}
  set H₂ := {w ∈ ball m rad | dist w i₀ < dist w z}
  set E₀ := {w ∈ ball m rad | dist w z = dist w i₀}
  have hH₂_pre : H₂ = (τ • ·) ⁻¹' H₁ := by
    have hdm (w : ℍ) : dist (τ • w) m = dist w m := by
      conv_lhs => rw [← hτ_m]; exact dist_smul τ w m
    have hdz (w : ℍ) : dist (τ • w) z = dist w i₀ := by
      conv_lhs => rw [← hτ_I]; exact dist_smul τ w i₀
    have hdi (w : ℍ) : dist (τ • w) i₀ = dist w z := by
      conv_lhs => rw [← hτ_z]; exact dist_smul τ w z
    ext w; simp only [H₁, H₂, mem_preimage, mem_ball, Set.mem_ofPred_eq, hdm, hdz, hdi]
  have hE₀_null : volume E₀ = 0 := by
    have hline_null (t₀ : ℝ) (n : ℕ) : volume (fermiSubgraph t₀ t₀ (fun _ ↦ (n : ℝ))) = 0 := by
      rw [UpperHalfPlane.volume_fermiSubgraph le_rfl continuousOn_const
        (fun _ _ ↦ Nat.cast_nonneg n), intervalIntegral.integral_same, ENNReal.ofReal_zero]
    have hcov : E₀ ⊆ (⋃ n : ℕ, σ₀ • fermiSubgraph (L / 2) (L / 2) (fun _ ↦ (n : ℝ))) ∪
        ⋃ n : ℕ, (σ₀ * pslS) • fermiSubgraph (-(L / 2)) (-(L / 2)) (fun _ ↦ (n : ℝ)) := by
      rintro w ⟨-, hw_eq⟩
      set tw := (fermiCoordInv (σ₀⁻¹ • w)).fst; set uw := (fermiCoordInv (σ₀⁻¹ • w)).snd
      have hw_f : w = σ₀ • fermiCoord tw uw := by
        dsimp only [tw, uw]; rw [fermiCoord_fermiCoordInv, smul_inv_smul]
      have h0_f : i₀ = σ₀ • fermiCoord 0 0 := by
        simpa [geodesicLine_def, fermiCoord_zero_right] using h0.symm
      have hd_f : z = σ₀ • fermiCoord L 0 := by
        simpa [geodesicLine_def, fermiCoord_zero_right] using hd.symm
      have hch_eq : Real.cosh tw = Real.cosh (tw - L) := by
        have hc := congrArg Real.cosh hw_eq
        rw [hw_f, hd_f, dist_smul, cosh_dist_fermiCoord, h0_f, dist_smul,
          cosh_dist_fermiCoord] at hc
        simp only [sub_zero, Real.cosh_zero, Real.sinh_zero, mul_one, mul_zero] at hc
        exact mul_right_cancel₀ (Real.cosh_pos uw).ne' hc.symm
      have htw : tw = L / 2 := by
        have habs : |tw| = |tw - L| := Real.cosh_strictMonoOn.injOn (abs_nonneg _) (abs_nonneg _)
          (by rw [Real.cosh_abs, Real.cosh_abs, hch_eq])
        nlinarith [show tw ^ 2 = (tw - L) ^ 2 by rw [← sq_abs, ← sq_abs (tw - L), habs]]
      rcases le_or_gt 0 uw with huw | huw
      · obtain ⟨n, hn⟩ := exists_nat_ge uw
        refine Or.inl (mem_iUnion.mpr ⟨n, fermiCoord (L / 2) uw, ?_, htw ▸ hw_f.symm⟩)
        rw [mem_fermiSubgraph_iff, fermiCoordInv_fermiCoord]; exact ⟨⟨le_rfl, le_rfl⟩, ⟨huw, hn⟩⟩
      · obtain ⟨n, hn⟩ := exists_nat_ge (-uw)
        refine Or.inr (mem_iUnion.mpr ⟨n, fermiCoord (-(L / 2)) (-uw), ?_, ?_⟩)
        · rw [mem_fermiSubgraph_iff, fermiCoordInv_fermiCoord]
          exact ⟨⟨le_rfl, le_rfl⟩, ⟨by linarith, hn⟩⟩
        · dsimp only; rw [mul_smul, pslS_smul_fermiCoord, neg_neg, neg_neg, ← htw, ← hw_f]
    have hsmul_pre (g₀ : PSL(2, ℝ)) (S : Set ℍ) : g₀ • S = (g₀⁻¹ • ·) ⁻¹' S := by
      ext x; refine ⟨fun ⟨y, hy, hxy⟩ ↦ ?_, fun hx ↦ ⟨g₀⁻¹ • x, hx, smul_inv_smul g₀ x⟩⟩
      dsimp only at hxy; rw [← hxy]; change g₀⁻¹ • (g₀ • y) ∈ S; rwa [inv_smul_smul]
    refine measure_mono_null hcov (measure_union_null (measure_iUnion_null fun n ↦ ?_)
      (measure_iUnion_null fun n ↦ ?_)) <;> rw [hsmul_pre, measure_preimage_smul, hline_null]
  have hpart : ball m rad = (H₁ ∪ H₂) ∪ E₀ := by
    ext w; simp only [H₁, H₂, E₀, mem_union]; refine ⟨fun hw ↦ ?_, ?_⟩
    · rcases lt_trichotomy (dist w z) (dist w i₀) with h | h | h
      · exact Or.inl (Or.inl ⟨hw, h⟩)
      · exact Or.inr ⟨hw, h⟩
      · exact Or.inl (Or.inr ⟨hw, h⟩)
    · rintro ((⟨hw, -⟩ | ⟨hw, -⟩) | ⟨hw, -⟩) <;> exact hw
  have hball_vol : volume (ball m rad) = volume (ball i₀ rad) := by
    let g₀ : PSL(2, ℝ) := σ₀ * ↑(dilation (L / 2))
    rw [← measure_preimage_smul volume g₀ (ball m rad), show (g₀ • ·) ⁻¹' ball m rad =
      ball i₀ rad by ext w; simp only [mem_preimage, mem_ball, ← hm_eq, g₀, dist_smul]]
  have hdrop : volume ((H₁ ∪ H₂) ∪ E₀) = volume (H₁ ∪ H₂) :=
    le_antisymm ((measure_union_le _ _).trans_eq (by rw [hE₀_null, add_zero]))
      (measure_mono subset_union_left)
  have hm₂ : MeasurableSet H₂ := measurableSet_ball.inter (isOpen_lt
    (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)).measurableSet
  have hd12 : Disjoint H₁ H₂ := disjoint_left.mpr fun w hw₁ hw₂ ↦ hw₁.2.not_gt hw₂.2
  change 2 * volume H₁ = volume (ball i₀ rad)
  rw [← hball_vol, hpart, hdrop, measure_union hd12 hm₂, hH₂_pre, measure_preimage_smul, ← two_mul]

private lemma cosh_dist_midpoint_identity {q : ℍ} {σ₀ : PSL(2, ℝ)}
    (h0 : geodesicLine σ₀ 0 = i₀) (hd : geodesicLine σ₀ (dist i₀ q) = q) (p : ℍ) :
    Real.cosh (dist i₀ p) + Real.cosh (dist q p) =
      2 * Real.cosh (dist i₀ q / 2) * Real.cosh (dist (geodesicLine σ₀ (dist i₀ q / 2)) p) := by
  set L := dist i₀ q; set tp := (fermiCoordInv (σ₀⁻¹ • p)).fst
  set up := (fermiCoordInv (σ₀⁻¹ • p)).snd
  have hp_eq : σ₀⁻¹ • p = fermiCoord tp up := (fermiCoord_fermiCoordInv (σ₀⁻¹ • p)).symm
  have h_cosh (t : ℝ) : Real.cosh (dist (geodesicLine σ₀ t) p) =
      Real.cosh (t - tp) * Real.cosh up := by
    rw [show geodesicLine σ₀ t = σ₀ • fermiCoord t 0 by
        simp [geodesicLine_def, fermiCoord_zero_right],
      ← smul_inv_smul σ₀ p, dist_smul, hp_eq, cosh_dist_fermiCoord]; simp
  rw [← h0, ← hd, h_cosh 0, h_cosh L, h_cosh (L / 2)]
  have hc2 : Real.cosh L = 2 * Real.cosh (L / 2) ^ 2 - 1 := by
    have h1 := Real.cosh_two_mul (L / 2); rw [show 2 * (L / 2) = L by ring] at h1
    linear_combination h1 - Real.cosh_sq_sub_sinh_sq (L / 2)
  have hs2 : Real.sinh L = 2 * Real.sinh (L / 2) * Real.cosh (L / 2) := by
    have h := Real.sinh_two_mul (L / 2); rwa [show 2 * (L / 2) = L by ring] at h
  rw [zero_sub, Real.cosh_neg, Real.cosh_sub L tp, Real.cosh_sub (L / 2) tp, hc2, hs2]; ring

private lemma exists_fricke_nhds_words {g : ℕ} (S₀ : MarkedClosedSurface g) (B_bound : ℝ) :
    ∃ (R : ℝ) (W_fin : Finset (Orientable g 0)) (U_rep : Set (Orientable g 0 → PSL(2, ℝ))),
      0 < R ∧ 1 ∈ W_fin ∧ IsOpen U_rep ∧ (fun x ↦ (S₀.marking x).val) ∈ U_rep ∧
      dirichletDomain S₀.group i₀ ⊆ ball i₀ R ∧
      ∀ S : MarkedClosedSurface g, (fun x ↦ (S.marking x).val) ∈ U_rep →
        ∀ y : Orientable g 0, dist ((S.marking y).val • i₀) i₀ ≤ B_bound → y ∈ W_fin := by
  classical
  set Γ₀ := S₀.group; have hΓ₀ := S₀.isClosed; have := hΓ₀.discrete; have := hΓ₀.cancelSMul
  set ρ₀ : Orientable g 0 → PSL(2, ℝ) := fun x ↦ (S₀.marking x).val
  set D₀ := dirichletDomain Γ₀ i₀
  have : CompactSpace (orbitRel.Quotient Γ₀ ℍ) := hΓ₀.compactQuotient
  have hD₀_comp : IsCompact D₀ := isCompact_dirichletDomain_of_compactSpace i₀
  obtain ⟨D_max, hD_max⟩ := hD₀_comp.isBounded.subset_closedBall i₀
  set R : ℝ := max D_max 0 + 2; have hR_pos : 2 ≤ R := by linarith [le_max_right D_max 0]
  have hD₀_ball : D₀ ⊆ ball i₀ (R - 1) := fun z hz ↦
    mem_ball.mpr ((mem_closedBall.mp (hD_max hz)).trans_lt (by linarith [le_max_left D_max 0]))
  set K_sph : Set ℍ := sphere i₀ (R - 1)
  have hK_sph_comp : IsCompact K_sph := isCompact_sphere i₀ (R - 1)
  have hK_sph_ne : K_sph.Nonempty := ⟨geodesicLine 1 (R - 1), by
    rw [mem_sphere, ← show geodesicLine 1 0 = i₀ by simp [geodesicLine_zero], dist_geodesicLine,
      sub_zero, abs_of_pos (by linarith)]⟩
  obtain ⟨F₀, hF₀_cov⟩ := hK_sph_comp.elim_finite_subcover _
    (fun _ ↦ isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const))
    (fun z hz ↦ by
      have hz_not : z ∉ D₀ := fun hzd ↦ by
        have hlt := mem_ball.mp (hD₀_ball hzd); rw [mem_sphere.mp hz] at hlt; linarith
      simp only [D₀, mem_dirichletDomain, not_forall, not_le] at hz_not
      obtain ⟨γ, hγ⟩ := hz_not; have hγ1 : γ ≠ 1 := fun h1 ↦ by subst h1; simp at hγ
      refine mem_iUnion.mpr ⟨⟨S₀.marking.symm γ, fun h1 ↦ hγ1
        (S₀.marking.symm.injective (h1.trans (map_one _).symm))⟩, ?_⟩
      change dist z (ρ₀ (S₀.marking.symm γ) • i₀) < dist z i₀
      dsimp only [ρ₀]; rw [MulEquiv.apply_symm_apply]; exact hγ : K_sph ⊆
        ⋃ x : {x : Orientable g 0 // x ≠ 1}, {z : ℍ | dist z (ρ₀ x.val • i₀) < dist z i₀})
  have hF₀_ne : F₀.Nonempty := by
    obtain ⟨z, hz⟩ := hK_sph_ne; obtain ⟨x, hx⟩ := mem_iUnion.mp (hF₀_cov hz)
    exact ⟨x, (mem_iUnion.mp hx).choose⟩
  obtain ⟨z_sp, hz_sp, hmax_sp⟩ := hK_sph_comp.exists_isMaxOn hK_sph_ne
    ((continuous_finset_inf' F₀ hF₀_ne (fun x z ↦ dist z (ρ₀ x.val • i₀) - dist z i₀)
      fun _ _ ↦ (continuous_id.dist continuous_const).sub
        (continuous_id.dist continuous_const)).continuousOn)
  obtain ⟨x_sp, hx_sp, hlt_sp⟩ := mem_iUnion₂.mp (hF₀_cov hz_sp)
  set gap_sph := -(F₀.inf' hF₀_ne fun x ↦ dist z_sp (ρ₀ x.val • i₀) - dist z_sp i₀)
  have hgap_sph_pos : 0 < gap_sph := by
    have := Finset.inf'_le (fun x : {x : Orientable g 0 // x ≠ 1} ↦
      dist z_sp (ρ₀ x.val • i₀) - dist z_sp i₀) hx_sp
    have hlt' : dist z_sp (ρ₀ x_sp.val • i₀) < dist z_sp i₀ := hlt_sp
    dsimp only [gap_sph]; linarith
  set η₀ : ℝ := gap_sph / 2; have hη₀_pos : 0 < η₀ := half_pos hgap_sph_pos
  have hfin_2R : {γ : Γ₀ | ((γ • ·) '' ({i₀} : Set ℍ) ∩ closedBall i₀ (2 * R)).Nonempty}.Finite :=
    ProperlyDiscontinuousSMul.finite_disjoint_inter_image isCompact_singleton
      (isCompact_closedBall i₀ (2 * R))
  set S_2R : Finset Γ₀ := hfin_2R.toFinset.filter (fun γ : Γ₀ ↦ γ ≠ 1)
  have hS2R_ne (γ : {γ // γ ∈ S_2R}) : γ.val ≠ 1 :=
    (Finset.mem_filter.mp (show γ.val ∈ hfin_2R.toFinset.filter _ from γ.property)).2
  set F₁ : Finset {x : Orientable g 0 // x ≠ 1} := F₀ ∪ S_2R.attach.image fun γ ↦
    ⟨S₀.marking.symm γ.val,
      fun h1 ↦ hS2R_ne γ (S₀.marking.symm.injective (h1.trans (map_one _).symm))⟩
  have hP₀_eq_D₀ : {z : ℍ | ∀ x ∈ F₁, dist z i₀ ≤ dist z (ρ₀ x.val • i₀)} = D₀ := by
    ext z; refine ⟨fun hz ↦ mem_dirichletDomain.mpr fun γ ↦ ?_,
      fun hz x _ ↦ mem_dirichletDomain.mp hz (S₀.marking x.val)⟩
    have hz_lt : dist z i₀ < R - 1 := by
      by_contra hge; push Not at hge
      obtain ⟨σ, hσ0, hσd⟩ := exists_geodesicLine_zero_eq_and_dist_eq i₀ z
      obtain ⟨x, hxF₀, hwx⟩ := mem_iUnion₂.mp (hF₀_cov (show geodesicLine σ (R - 1) ∈ K_sph by
        rw [mem_sphere, ← hσ0, dist_geodesicLine, sub_zero, abs_of_pos (by linarith)]))
      exact (dist_geodesicLine_le_of_dist_end_le hσ0 hσd (by linarith) (by rwa [dist_comm])
        (hz x (Finset.mem_union_left _ hxF₀))).not_gt hwx
    by_cases hγ1 : γ = 1; · simp [hγ1]
    by_cases hγ2R : dist (γ.val • i₀) i₀ ≤ 2 * R
    · have hmem : γ ∈ S_2R := Finset.mem_filter.mpr
        ⟨hfin_2R.mem_toFinset.mpr ⟨γ.val • i₀, ⟨i₀, rfl, rfl⟩, mem_closedBall.mpr hγ2R⟩, hγ1⟩
      have hxF₁ : ⟨S₀.marking.symm γ, _⟩ ∈ F₁ := Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨⟨γ, hmem⟩, Finset.mem_attach _ _, rfl⟩)
      change dist z i₀ ≤ dist z (γ.val • i₀); simpa [ρ₀] using hz _ hxF₁
    · push Not at hγ2R; change dist z i₀ ≤ dist z (γ.val • i₀)
      linarith [dist_triangle_left (γ.val • i₀) i₀ z]
  set r₀ : ℝ := min (systole (mkModuli S₀) / 4) 1
  have hr₀_pos : 0 < r₀ := lt_min (by linarith [systole_pos (mkModuli S₀)]) zero_lt_one
  obtain ⟨δ_r₁, hδ_r₁, hr₁_spec⟩ := Metric.tendsto_nhds_nhds.mp
    (by simpa using (show Continuous (fun t : ℝ ↦ 2 * Real.cosh R * Real.sinh (2 * t) +
      Real.cosh (2 * t)) by fun_prop).tendsto 0) (Real.cosh r₀ - 1)
    (sub_pos.mpr (Real.one_lt_cosh.mpr hr₀_pos.ne'))
  set r₁ : ℝ := min (r₀ / 4) (δ_r₁ / 2)
  have hr₁_pos : 0 < r₁ := lt_min (by linarith) (half_pos hδ_r₁)
  have hr₁_cosh : 2 * Real.cosh R * Real.sinh (2 * r₁) + Real.cosh (2 * r₁) < Real.cosh r₀ := by
    have hd := @hr₁_spec r₁ (by rw [Real.dist_eq, sub_zero, abs_of_pos hr₁_pos]
                                exact (min_le_right _ _).trans_lt (half_lt_self hδ_r₁))
    rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).2]
  set δ_vol : ℝ := (1 / 3) * (2 * Real.pi * (Real.cosh r₁ - 1))
  have hδ_vol_pos : 0 < δ_vol := mul_pos (by norm_num) (mul_pos (by positivity)
    (sub_pos.mpr (Real.one_lt_cosh.mpr hr₁_pos.ne')))
  have hD₀_fin : volume D₀ ≠ ⊤ := hD₀_comp.measure_lt_top.ne
  let T_seq : ℕ → Set ℍ := fun n ↦ thickening (1 / ((n : ℝ) + 1)) D₀
  have hT_inter : (⋂ n : ℕ, T_seq n) = D₀ := by
    refine Subset.antisymm (fun z hz ↦ ?_)
      (subset_iInter fun _ ↦ self_subset_thickening (by positivity) D₀)
    rw [← hD₀_comp.isClosed.closure_eq, Metric.mem_closure_iff]; intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨w, hwD, hzw⟩ := mem_thickening_iff.mp (mem_iInter.mp hz n)
    exact ⟨w, hwD, hzw.trans_le hn.le⟩
  have hT_tend : Tendsto (fun n : ℕ ↦ volume (T_seq n)) atTop (𝓝 (volume D₀)) := by
    rw [← hT_inter]; refine MeasureTheory.tendsto_measure_iInter_atTop
      (fun _ ↦ isOpen_thickening.measurableSet.nullMeasurableSet)
      (fun _ _ hmn ↦ thickening_mono (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hmn 1)) D₀)
      ⟨0, ne_top_of_le_ne_top (by rw [volume_ball_eq i₀ (show 0 ≤ R + 1 by linarith)]
                                  exact ENNReal.ofReal_ne_top)
        (measure_mono fun z hz ↦ by
          obtain ⟨w, hwD, hzw⟩ := mem_thickening_iff.mp hz
          norm_num at hzw; rw [mem_ball]
          linarith [mem_ball.mp (hD₀_ball hwD), dist_triangle z w i₀])⟩
  obtain ⟨n₀, hn₀⟩ := (hT_tend.eventually (isOpen_Iio.mem_nhds
    (ENNReal.lt_add_right hD₀_fin (ENNReal.ofReal_pos.mpr hδ_vol_pos).ne'))).exists
  set U_open : Set ℍ := T_seq n₀; have hU_open : IsOpen U_open := isOpen_thickening
  have hD₀_sub_U : D₀ ⊆ U_open := self_subset_thickening (by positivity) D₀
  have hη₁_ex : ∃ η₁ > 0, ∀ z ∈ closedBall i₀ R \ U_open,
      ∃ x ∈ F₁, dist z (ρ₀ x.val • i₀) + η₁ < dist z i₀ := by
    by_cases hKne : (closedBall i₀ R \ U_open).Nonempty
    · have hF₁_ne : F₁.Nonempty := hF₀_ne.mono Finset.subset_union_left
      obtain ⟨z_m, hz_m, hmax_m⟩ := ((isCompact_closedBall i₀ R).diff hU_open).exists_isMaxOn hKne
        ((continuous_finset_inf' F₁ hF₁_ne (fun x z ↦ dist z (ρ₀ x.val • i₀) - dist z i₀)
          fun _ _ ↦ (continuous_id.dist continuous_const).sub
            (continuous_id.dist continuous_const)).continuousOn)
      have hzm_not : z_m ∉ D₀ := fun hzd ↦ hz_m.2 (hD₀_sub_U hzd)
      rw [← hP₀_eq_D₀] at hzm_not; simp only [Set.mem_ofPred_eq, not_forall, not_le] at hzm_not
      obtain ⟨x_m, hx_m, hlt_m⟩ := hzm_not
      set gap₁ := -(F₁.inf' hF₁_ne fun x ↦ dist z_m (ρ₀ x.val • i₀) - dist z_m i₀)
      have hgap₁_pos : 0 < gap₁ := by
        have := Finset.inf'_le (fun x : {x : Orientable g 0 // x ≠ 1} ↦
          dist z_m (ρ₀ x.val • i₀) - dist z_m i₀) hx_m
        dsimp only [gap₁]; linarith [sub_neg.mpr hlt_m]
      refine ⟨gap₁ / 2, half_pos hgap₁_pos, fun z hz ↦ ?_⟩
      obtain ⟨x, hx, hinf_z⟩ := Finset.exists_mem_eq_inf' hF₁_ne
        (fun x : {x : Orientable g 0 // x ≠ 1} ↦ dist z (ρ₀ x.val • i₀) - dist z i₀)
      exact ⟨x, hx, by
        dsimp only [gap₁] at hgap₁_pos ⊢; linarith [hinf_z, isMaxOn_iff.mp hmax_m z hz]⟩
    · exact ⟨1, zero_lt_one, fun z hz ↦ False.elim (hKne ⟨z, hz⟩)⟩
  obtain ⟨η₁, hη₁_pos, hη₁_spec⟩ := hη₁_ex
  set η_pert : ℝ := min (min η₀ η₁) r₀
  have hη_pert_pos : 0 < η_pert := lt_min (lt_min hη₀_pos hη₁_pos) hr₀_pos
  set η_step : ℝ := min η₀ (2 * r₁)
  have hη_step_pos : 0 < η_step := lt_min hη₀_pos (by positivity)
  set N_len : ℕ := Nat.floor (max B_bound 0 / η_step) + 1
  let F₁_base : Finset (Orientable g 0) := insert 1 (F₁.image Subtype.val)
  let W_step : ℕ → Finset (Orientable g 0) :=
    Nat.rec {1} fun _ s ↦ s.biUnion fun a ↦ F₁_base.image (· * a)
  have h1_mem_W (k : ℕ) : (1 : Orientable g 0) ∈ W_step k := by
    induction k with
    | zero => exact Finset.mem_singleton_self 1
    | succ _ ihm => exact Finset.mem_biUnion.mpr ⟨1, ihm, Finset.mem_image.mpr
        ⟨1, Finset.mem_insert_self _ _, mul_one 1⟩⟩
  set U_rep : Set (Orientable g 0 → PSL(2, ℝ)) :=
    ⋂ x ∈ F₁, {ρ | dist (ρ x.val • i₀) (ρ₀ x.val • i₀) < η_pert}
  refine ⟨R, W_step N_len, U_rep, by linarith, h1_mem_W N_len,
    F₁.finite_toSet.isOpen_biInter fun x _ ↦ isOpen_lt
      (((_root_.continuous_apply x.val).smul continuous_const).dist continuous_const)
        continuous_const,
    mem_iInter₂.mpr fun x _ ↦ by simpa using hη_pert_pos,
    hD₀_ball.trans (ball_subset_ball (by linarith)), fun S hS_mem ↦ ?_⟩
  set ρ_S : Orientable g 0 → PSL(2, ℝ) := fun x ↦ (S.marking x).val
  have hpert (x : {x : Orientable g 0 // x ≠ 1}) (hx : x ∈ F₁) :
      dist (ρ_S x.val • i₀) (ρ₀ x.val • i₀) < η_pert := mem_iInter₂.mp hS_mem x hx
  set P_S : Set ℍ := {z : ℍ | ∀ x ∈ F₁, dist z i₀ ≤ dist z (ρ_S x.val • i₀)}
  have hDS_sub_PS : dirichletDomain S.group i₀ ⊆ P_S := fun z hz x _ ↦
    mem_dirichletDomain.mp hz (S.marking x.val)
  have hPS_sph : ∀ z ∈ K_sph, ∃ x ∈ F₀, dist z (ρ_S x.val • i₀) ≤ dist z i₀ - η₀ := fun z hz ↦ by
    obtain ⟨x, hx, hinf_z⟩ := Finset.exists_mem_eq_inf' hF₀_ne
      (fun x : {x : Orientable g 0 // x ≠ 1} ↦ dist z (ρ₀ x.val • i₀) - dist z i₀)
    have hpx := (hpert x (Finset.mem_union_left _ hx)).trans_le
      ((min_le_left _ _).trans (min_le_left _ _))
    refine ⟨x, hx, ?_⟩; dsimp only [η₀, gap_sph] at hpx hη₀_pos ⊢
    linarith [hinf_z, isMaxOn_iff.mp hmax_sp z hz, dist_triangle z (ρ₀ x.val • i₀) (ρ_S x.val • i₀),
      dist_comm (ρ_S x.val • i₀) (ρ₀ x.val • i₀)]
  have hPS_ball : P_S ⊆ ball i₀ (R - 1) := fun z hz ↦ by
    rw [mem_ball]; by_contra hge; push Not at hge
    obtain ⟨σ, hσ0, hσd⟩ := exists_geodesicLine_zero_eq_and_dist_eq i₀ z
    obtain ⟨x, hxF₀, hwx⟩ := hPS_sph (geodesicLine σ (R - 1)) (by
      rw [mem_sphere, ← hσ0, dist_geodesicLine, sub_zero, abs_of_pos (by linarith)])
    have hw_le := dist_geodesicLine_le_of_dist_end_le (r := R - 1) hσ0 hσd (by linarith)
      (by rw [dist_comm] at hge; exact hge) (hz x (Finset.mem_union_left _ hxF₀))
    linarith
  have hPS_Uopen : P_S ⊆ U_open := fun z hz ↦ by
    by_contra hnotU; obtain ⟨x, hxF₁, hgap⟩ := hη₁_spec z
      ⟨mem_closedBall.mpr ((mem_ball.mp (hPS_ball hz)).le.trans (by linarith)), hnotU⟩
    have hpx := (hpert x hxF₁).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    linarith [hz x hxF₁, dist_triangle z (ρ₀ x.val • i₀) (ρ_S x.val • i₀),
      dist_comm (ρ_S x.val • i₀) (ρ₀ x.val • i₀)]
  have := S.isClosed.discrete; have := S.isClosed.cancelSMul; set D_S := dirichletDomain S.group i₀
  have hvol_DS_eq_D₀ : volume D_S = volume D₀ := by
    rw [← (Subgroup.isFundamentalDomain_dirichletDomain S.group ((mem_freeLocus S.group ℍ
        (x := i₀)).mpr
          ((isCancelSMul_iff_stabilizer_eq_bot.mp S.isClosed.cancelSMul) i₀))).covolume_eq_volume,
      S.isClosed.covolume_eq, ← hΓ₀.covolume_eq, (Subgroup.isFundamentalDomain_dirichletDomain Γ₀
        ((mem_freeLocus Γ₀ ℍ (x := i₀)).mpr ((isCancelSMul_iff_stabilizer_eq_bot.mp
          hΓ₀.cancelSMul) i₀))).covolume_eq_volume]
  have hPS_diff_vol : volume (P_S \ D_S) ≤ ENNReal.ofReal δ_vol := by
    have heq := measure_sdiff hDS_sub_PS
      (TauCeti.isClosed_dirichletDomain S.group i₀).measurableSet.nullMeasurableSet
      (hvol_DS_eq_D₀ ▸ hD₀_fin)
    have hadd : volume (P_S \ D_S) + volume D₀ ≤ ENNReal.ofReal δ_vol + volume D₀ := by
      rw [heq, ← hvol_DS_eq_D₀, tsub_add_cancel_of_le (measure_mono hDS_sub_PS),
        hvol_DS_eq_D₀, add_comm (ENNReal.ofReal δ_vol)]
      exact (measure_mono hPS_Uopen).trans hn₀.le
    exact (ENNReal.add_le_add_iff_right hD₀_fin).mp hadd
  have hvol_absurd (q : ℍ) (hq : 0 < dist i₀ q) {σ₀ : PSL(2, ℝ)}
      (h0 : geodesicLine σ₀ 0 = i₀) (hd : geodesicLine σ₀ (dist i₀ q) = q)
      (hsub : {w ∈ ball (geodesicLine σ₀ (dist i₀ q / 2)) r₁ | dist w q < dist w i₀} ⊆
        P_S \ D_S) : False := by
    have hvol2 := two_mul_volume_half_ball_midpoint hq h0 hd (rad := r₁)
    rw [volume_ball_eq i₀ hr₁_pos.le] at hvol2
    have hle2 : 2 * volume {w ∈ ball (geodesicLine σ₀ (dist i₀ q / 2)) r₁ |
        dist w q < dist w i₀} ≤ 2 * ENNReal.ofReal δ_vol :=
      by gcongr; exact (measure_mono hsub).trans hPS_diff_vol
    rw [hvol2, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul zero_le_two] at hle2
    have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two hδ_vol_pos.le)).mp hle2
    dsimp only [δ_vol] at hreal
    nlinarith [mul_pos (by positivity : (0 : ℝ) < 2 * Real.pi)
      (sub_pos.mpr (Real.one_lt_cosh.mpr hr₁_pos.ne'))]
  have hy_ge_r₀ (y : Orientable g 0) (hy : y ≠ 1) : r₀ ≤ dist (ρ_S y • i₀) i₀ := by
    by_contra hlt; push Not at hlt; set q := ρ_S y • i₀
    have hq_pos : 0 < dist i₀ q := dist_pos.mpr fun hfix ↦ hy <| S.marking.injective <| by
      have hs : S.marking y ∈ stabilizer S.group i₀ :=
        mem_stabilizer_iff.mpr (by simpa [Subgroup.smul_def, ρ_S, q] using hfix.symm)
      rw [isCancelSMul_iff_stabilizer_eq_bot.mp S.isClosed.cancelSMul i₀, Subgroup.mem_bot] at hs
      exact hs.trans (map_one S.marking).symm
    obtain ⟨σ₀, hσ₀0, hσ₀d⟩ := exists_geodesicLine_zero_eq_and_dist_eq i₀ q
    refine hvol_absurd q hq_pos hσ₀0 hσ₀d fun w ⟨hw_ball, hw_lt⟩ ↦
      ⟨fun x hxF₁ ↦ ?_, fun hwD ↦ hw_lt.not_ge (mem_dirichletDomain.mp hwD (S.marking y))⟩
    have hdm : dist (geodesicLine σ₀ (dist i₀ q / 2)) i₀ = dist i₀ q / 2 := by
      conv_lhs => rhs; rw [← hσ₀0]
      rw [dist_geodesicLine, sub_zero, abs_of_pos (half_pos hq_pos)]
    have hwI : dist w i₀ < r₀ := by
      have := min_le_left (r₀ / 4) (δ_r₁ / 2)
      linarith [mem_ball.mp hw_ball, dist_triangle w (geodesicLine σ₀ (dist i₀ q / 2)) i₀,
        dist_comm i₀ q]
    have hx0 : 4 * r₀ ≤ dist (ρ₀ x.val • i₀) i₀ := by
      have h1 : S₀.marking x.val ≠ 1 :=
        fun h ↦ x.2 (S₀.marking.injective (h.trans (map_one _).symm))
      have h2 : systole (mkModuli S₀) ≤ pslTranslationLength (ρ₀ x.val) := by
        rw [systole_mkModuli]
        exact ciInf_le (f := fun γ : {γ : S₀.group // γ ≠ 1} ↦ pslTranslationLength γ.val.val)
          ⟨0, by rintro _ ⟨_, rfl⟩; exact pslTranslationLength_nonneg _⟩ ⟨S₀.marking x.val, h1⟩
      have := h2.trans (pslTranslationLength_le_dist _ i₀)
      have := min_le_left (systole (mkModuli S₀) / 4) 1; linarith
    have hpx := (hpert x hxF₁).trans_le (min_le_right _ _)
    have hxS : 3 * r₀ < dist (ρ_S x.val • i₀) i₀ := by
      linarith [dist_triangle (ρ₀ x.val • i₀) (ρ_S x.val • i₀) i₀,
        dist_comm (ρ_S x.val • i₀) (ρ₀ x.val • i₀)]
    linarith [dist_triangle (ρ_S x.val • i₀) w i₀, dist_comm w (ρ_S x.val • i₀)]
  have hword_step (y : Orientable g 0) (hy : y ≠ 1) :
      ∃ x ∈ F₁, dist (ρ_S (x.val⁻¹ * y) • i₀) i₀ ≤ dist (ρ_S y • i₀) i₀ - η_step := by
    set q := ρ_S y • i₀; set L := dist i₀ q
    have hL_ge : r₀ ≤ L := by dsimp only [L, q]; rw [dist_comm]; exact hy_ge_r₀ y hy
    obtain ⟨σ₀, hσ₀0, hσ₀d⟩ := exists_geodesicLine_zero_eq_and_dist_eq i₀ q
    by_cases hL_big : R - 1 < L
    · let w' := geodesicLine σ₀ (R - 1)
      have hw'_sph : w' ∈ K_sph := by
        rw [mem_sphere, ← hσ₀0, dist_geodesicLine, sub_zero, abs_of_pos (by linarith)]
      obtain ⟨x, hxF₀, hwx⟩ := hPS_sph w' hw'_sph; refine ⟨x, Finset.mem_union_left _ hxF₀, ?_⟩
      have hd_wq : dist w' q = L - (R - 1) := by
        rw [← hσ₀d, dist_geodesicLine, abs_sub_comm, abs_of_pos (by linarith)]
      have h_id : dist (ρ_S (x.val⁻¹ * y) • i₀) i₀ = dist q (ρ_S x.val • i₀) := by
        simp only [ρ_S, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul]
        rw [← dist_smul (S.marking x.val).val, smul_inv_smul, dist_comm]
      rw [h_id, show dist (ρ_S y • i₀) i₀ = L from dist_comm q i₀]
      have hwI : dist w' i₀ = R - 1 := mem_sphere.mp hw'_sph
      linarith [min_le_left η₀ (2 * r₁), dist_triangle q w' (ρ_S x.val • i₀), dist_comm w' q]
    · push Not at hL_big; set m := geodesicLine σ₀ (L / 2)
      have hex_x : ∃ x ∈ F₁, dist m (ρ_S x.val • i₀) < L / 2 + 2 * r₁ := by
        by_contra hall; push Not at hall
        refine hvol_absurd q (hr₀_pos.trans_le hL_ge) hσ₀0 hσ₀d fun w ⟨hw_ball, hw_lt⟩ ↦
          ⟨fun x hxF₁ ↦ ?_, fun hwD ↦ hw_lt.not_ge (mem_dirichletDomain.mp hwD (S.marking y))⟩
        have hdm : dist m i₀ = L / 2 := by
          conv_lhs => rw [← hσ₀0]
          rw [dist_geodesicLine, sub_zero, abs_of_pos (by linarith)]
        linarith [hall x hxF₁, mem_ball.mp hw_ball, dist_triangle m w (ρ_S x.val • i₀),
          dist_triangle w m i₀, dist_comm m w]
      obtain ⟨x, hxF₁, hmx⟩ := hex_x; refine ⟨x, hxF₁, ?_⟩; set p := ρ_S x.val • i₀
      have h_id : dist (ρ_S (x.val⁻¹ * y) • i₀) i₀ = dist q p := by
        simp only [ρ_S, p, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul]
        rw [← dist_smul (S.marking x.val).val, smul_inv_smul, dist_comm]
      rw [h_id, show dist (ρ_S y • i₀) i₀ = L from dist_comm q i₀]
      have hmid := cosh_dist_midpoint_identity hσ₀0 hσ₀d p
      have hIp : r₀ ≤ dist i₀ p := by rw [dist_comm]; exact hy_ge_r₀ x.val x.2
      have h_trig : 2 * Real.cosh (L / 2) * Real.cosh (L / 2 + 2 * r₁) - Real.cosh (L - 2 * r₁) =
          2 * Real.sinh L * Real.sinh (2 * r₁) + Real.cosh (2 * r₁) := by
        have hc2 : Real.cosh L = 2 * Real.cosh (L / 2) ^ 2 - 1 := by
          have h1 := Real.cosh_two_mul (L / 2); rw [show 2 * (L / 2) = L by ring] at h1
          linear_combination h1 - Real.cosh_sq_sub_sinh_sq (L / 2)
        have hs2 : Real.sinh L = 2 * Real.sinh (L / 2) * Real.cosh (L / 2) := by
          have h := Real.sinh_two_mul (L / 2); rwa [show 2 * (L / 2) = L by ring] at h
        rw [Real.cosh_add (L / 2) (2 * r₁), Real.cosh_sub L (2 * r₁), hc2, hs2]; ring
      have hsinh_L_le : Real.sinh L ≤ Real.cosh L := (le_abs_self _).trans <|
        (sq_le_sq₀ (abs_nonneg _) (Real.cosh_pos L).le).mp
          (by rw [sq_abs]; linarith [Real.cosh_sq_sub_sinh_sq L])
      have hsinh_le : Real.sinh L ≤ Real.cosh R := hsinh_L_le.trans
        ((Real.cosh_strictMonoOn.le_iff_le (Set.mem_Ici.mpr (hr₀_pos.trans_le hL_ge).le)
          (Set.mem_Ici.mpr (by linarith [hR_pos]))).mpr (hL_big.trans (by linarith)))
      have hcosh_qp : Real.cosh (dist q p) < Real.cosh (L - 2 * r₁) := by
        have hcm := (Real.cosh_strictMonoOn.le_iff_le (Set.mem_Ici.mpr dist_nonneg)
          (Set.mem_Ici.mpr (show 0 ≤ L / 2 + 2 * r₁ by positivity))).mpr hmx.le
        have hcI := (Real.cosh_strictMonoOn.le_iff_le hr₀_pos.le dist_nonneg).mpr hIp
        have hsh2 : 0 < Real.sinh (2 * r₁) := Real.sinh_pos_iff.mpr (by positivity)
        nlinarith [Real.cosh_pos (L / 2)]
      have hL_sub_pos : 0 ≤ L - 2 * r₁ := by have := min_le_left (r₀ / 4) (δ_r₁ / 2); linarith
      have hqp_lt : dist q p < L - 2 * r₁ :=
        (Real.cosh_strictMonoOn.lt_iff_lt dist_nonneg hL_sub_pos).mp hcosh_qp
      linarith [min_le_right η₀ (2 * r₁)]
  have hword_gen : ∀ (k : ℕ) (y : Orientable g 0),
      dist (ρ_S y • i₀) i₀ < (k : ℝ) * η_step → y ∈ W_step k := by
    intro k; induction k with
    | zero =>
      intro y hy; rw [Nat.cast_zero, zero_mul] at hy; exact False.elim (dist_nonneg.not_gt hy)
    | succ k ih =>
      intro y hy; by_cases hy1 : y = 1
      · subst hy1; exact h1_mem_W (k + 1)
      · obtain ⟨x, hxF₁, hstep⟩ := hword_step y hy1
        exact Finset.mem_biUnion.mpr ⟨x.val⁻¹ * y, ih (x.val⁻¹ * y) (by push_cast at hy; linarith),
          Finset.mem_image.mpr ⟨x.val, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hxF₁),
            by group⟩⟩
  refine fun y hy ↦ hword_gen N_len y ?_
  have hlt_fl : max B_bound 0 / η_step < (N_len : ℝ) := by
    dsimp only [N_len]; push_cast; exact Nat.lt_floor_add_one _
  have := (div_lt_iff₀ hη_step_pos).mp hlt_fl; linarith [le_max_left B_bound 0]


/-! ### 2. Equivariant Diffeomorphisms on Fricke Neighborhoods -/

private local instance instContMDiffConstSMulRealPSL2 :
    ContMDiffConstSMul 𝓘(ℝ, ℂ) ∞ PSL(2, ℝ) ℍ :=
  ContMDiffConstSMul.restrictScalars ℝ UpperHalfPlane.instContMDiffConstSMulPSL2


private lemma exists_closedBall_subset_rect (R : ℝ) :
    ∃ x_min x_max y_min y_max : ℝ, x_min ≤ x_max ∧ 0 < y_min ∧ y_min ≤ y_max ∧
      ∀ z ∈ closedBall i₀ R, x_min ≤ z.re ∧ z.re ≤ x_max ∧ y_min ≤ z.im ∧ z.im ≤ y_max := by
  by_cases hR : R < 0
  · exact ⟨0, 0, 1, 1, le_rfl, zero_lt_one, le_rfl, fun z hz ↦
      False.elim (dist_nonneg.not_gt ((mem_closedBall.mp hz).trans_lt hR))⟩
  · push Not at hR; have hK := isCompact_closedBall i₀ R
    have hne : (closedBall i₀ R).Nonempty := ⟨i₀, mem_closedBall_self hR⟩
    obtain ⟨zx1, _, hmin_x⟩ := hK.exists_isMinOn hne
      (Complex.continuous_re.comp UpperHalfPlane.continuous_coe).continuousOn
    obtain ⟨zx2, hzx2, hmax_x⟩ := hK.exists_isMaxOn hne
      (Complex.continuous_re.comp UpperHalfPlane.continuous_coe).continuousOn
    obtain ⟨zy1, _, hmin_y⟩ := hK.exists_isMinOn hne
      (Complex.continuous_im.comp UpperHalfPlane.continuous_coe).continuousOn
    obtain ⟨zy2, hzy2, hmax_y⟩ := hK.exists_isMaxOn hne
      (Complex.continuous_im.comp UpperHalfPlane.continuous_coe).continuousOn
    exact ⟨zx1.re, zx2.re, zy1.im, zy2.im, isMinOn_iff.mp hmin_x zx2 hzx2, zy1.im_pos,
      isMinOn_iff.mp hmin_y zy2 hzy2, fun z hz ↦ ⟨isMinOn_iff.mp hmin_x z hz,
        isMaxOn_iff.mp hmax_x z hz, isMinOn_iff.mp hmin_y z hz, isMaxOn_iff.mp hmax_y z hz⟩⟩


/-- For every marked closed hyperbolic surface `S₀` and `δ ∈ (0, 1)`, there is an open Fricke
neighborhood `U_rep` of `S₀` such that every marked closed surface `S` in `U_rep` admits a
smooth diffeomorphism `RiemannianQuotientSurface S₀.isClosed ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯`
`RiemannianQuotientSurface S.isClosed` with uniform pointwise derivative distortion `(1 ± δ)`. -/
theorem exists_fricke_nhds_diffeomorph {g : ℕ} (S₀ : MarkedClosedSurface g) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ U_rep : Set (Orientable g 0 → PSL(2, ℝ)),
      IsOpen U_rep ∧ (fun x ↦ (S₀.marking x).val) ∈ U_rep ∧
      ∀ S : MarkedClosedSurface g, (fun x ↦ (S.marking x).val) ∈ U_rep →
        ∃ Φ : RiemannianQuotientSurface S₀.isClosed ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯
            RiemannianQuotientSurface S.isClosed,
          ∀ (x : RiemannianQuotientSurface S₀.isClosed) (v : TangentSpace 𝓘(ℝ, ℂ) x),
            (1 - δ) ^ 2 * ‖v‖ ^ 2 ≤ ‖mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ x v‖ ^ 2 ∧
            ‖mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ x v‖ ^ 2 ≤ (1 + δ) ^ 2 * ‖v‖ ^ 2 := by
  classical
  set Γ₀ := S₀.group; have := S₀.isClosed.discrete; have := S₀.isClosed.cancelSMul
  set ρ₀ : Orientable g 0 → PSL(2, ℝ) := fun x ↦ (S₀.marking x).val
  let idℂ := ContinuousLinearMap.id ℝ ℂ
  obtain ⟨G_ρ, hG_base, hG_equiv, hG_smooth, hG_cont, hG_fderiv_cont⟩ :=
    exists_cone_tube_map S₀
  have : CompactSpace (orbitRel.Quotient Γ₀ ℍ) := S₀.isClosed.compactQuotient
  obtain ⟨D_max, hD_max⟩ :=
    (isCompact_dirichletDomain_of_compactSpace (G := Γ₀) i₀).isBounded.subset_closedBall i₀
  set R₀ : ℝ := max D_max 0 + 1; have hR₀_pos : 0 < R₀ := by positivity
  have hD₀_ball : dirichletDomain Γ₀ i₀ ⊆ ball i₀ R₀ := fun z hz ↦
    mem_ball.mpr ((mem_closedBall.mp (hD_max hz)).trans_lt (by linarith [le_max_left D_max 0]))
  obtain ⟨_, W_fin, U_words, _, h1_W, hU_words_open, hρ₀_words, _, hwords_spec⟩ :=
    exists_fricke_nhds_words S₀ (2 * R₀ + 1)
  set M_W : ℝ := W_fin.sup' ⟨1, h1_W⟩ (fun y ↦ dist (ρ₀ y • i₀) i₀)
  have hM_W_nn : 0 ≤ M_W := le_trans dist_nonneg (Finset.le_sup' (fun y ↦ dist (ρ₀ y • i₀) i₀) h1_W)
  obtain ⟨x_min, x_max, y_min, y_max, _, hy_pos, _, hRQ_rect⟩ :=
    exists_closedBall_subset_rect (R₀ + M_W + 1)
  let Q_rect : Set ℂ := {c : ℂ | x_min ≤ c.re ∧ c.re ≤ x_max ∧ y_min ≤ c.im ∧ c.im ≤ y_max}
  have hQ_eq : Q_rect = Complex.equivRealProdCLM ⁻¹' (Icc x_min x_max ×ˢ Icc y_min y_max) := by
    ext c; simp [Q_rect, Complex.equivRealProdCLM_apply]; tauto
  have hQ_convex : Convex ℝ Q_rect := by
    rw [hQ_eq]; exact ((convex_Icc _ _).prod (convex_Icc _ _)).linear_preimage
      Complex.equivRealProdCLM.toLinearMap
  have hQ_comp : IsCompact Q_rect := by
    rw [hQ_eq]; exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
      (isCompact_Icc.prod isCompact_Icc)
  let K_Q : Set ℍ := ofComplex '' Q_rect
  have hK_Q_comp : IsCompact K_Q := hQ_comp.image_of_continuousOn <| by
    rw [continuousOn_iff_continuous_domRestrict,
      UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuous_iff]
    exact continuous_iff_continuousAt.mpr fun p ↦ continuous_subtype_val.continuousAt.congr <| by
      filter_upwards [((isOpen_lt continuous_const Complex.continuous_im).preimage
        continuous_subtype_val).mem_nhds (lt_of_lt_of_le hy_pos p.property.2.2.1)] with _ hq
      exact (uhp_ofComplex_coe hq).symm
  have hclosedBall_sub_KQ : closedBall i₀ (R₀ + M_W + 1) ⊆ K_Q := fun z hz ↦
    ⟨(z : ℂ), hRQ_rect z hz, uhp_ofComplex_self z⟩
  obtain ⟨U₁, V₁, hU₁_open, hV₁_open, hρ₀_U₁, hKQ_V₁, hU₁V₁⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := ρ₀)) hK_Q_comp
      (isOpen_inCone.preimage hG_cont) <| by
      rintro ⟨ρ, w⟩ ⟨rfl, hw⟩; change InCone (G_ρ ρ₀ w); rw [hG_base w]; exact inCone_uhpToCone w
  let d_cone_c : (Orientable g 0 → PSL(2, ℝ)) × ℍ → ℂ →L[ℝ] ℂ := fun p ↦
    (fderiv ℝ coneToComplex (G_ρ p.fst p.snd)).comp
      (fderiv ℝ (fun c : ℂ ↦ G_ρ p.fst (ofComplex c)) (p.snd : ℂ))
  let L_op : (Orientable g 0 → PSL(2, ℝ)) × ℍ → ℂ →L[ℝ] ℂ := fun p ↦
    (p.snd.im / (coneToComplex (G_ρ p.fst p.snd)).im) • d_cone_c p
  have hd_cone_eq : ∀ p ∈ U₁ ×ˢ V₁,
      fderiv ℝ (fun c : ℂ ↦ coneToComplex (G_ρ p.fst (ofComplex c))) (p.snd : ℂ) =
        d_cone_c p := fun p hp ↦ by
    have hfd_G := (contMDiffAt_iff_contDiffAt.mp ((hG_smooth p.fst p.snd).comp_of_eq
      (contMDiffAt_ofComplex p.snd) (uhp_ofComplex_self p.snd))).differentiableAt (by simp)
    have hfd_c : DifferentiableAt ℝ coneToComplex (G_ρ p.fst (ofComplex (p.snd : ℂ))) := by
      rw [uhp_ofComplex_self p.snd]
      exact (contDiffAt_coneToComplex (hU₁V₁ hp)).differentiableAt (by simp)
    have hc := (hfd_c.hasFDerivAt.comp (p.snd : ℂ) hfd_G.hasFDerivAt).fderiv
    dsimp only [Function.comp_def] at hc
    simpa [d_cone_c, uhp_ofComplex_self p.snd] using hc
  have hcone_im_pos : ∀ p ∈ U₁ ×ˢ V₁, 0 < (coneToComplex (G_ρ p.fst p.snd)).im := fun p hp ↦ by
    rw [coneToComplex_eq_coneToUHP (hU₁V₁ hp)]; exact (coneToUHP _ (hU₁V₁ hp)).im_pos
  have hcone_cont_at : ∀ p ∈ U₁ ×ˢ V₁, ContinuousAt
      (fun q : (Orientable g 0 → PSL(2, ℝ)) × ℍ ↦ coneToComplex (G_ρ q.fst q.snd)) p :=
    fun p hp ↦ ContinuousAt.comp (g := coneToComplex)
      (f := fun q : (Orientable g 0 → PSL(2, ℝ)) × ℍ ↦ G_ρ q.fst q.snd)
      (contDiffAt_coneToComplex (hU₁V₁ hp)).continuousAt hG_cont.continuousAt
  have hd_cone_cont_at : ∀ p ∈ U₁ ×ˢ V₁, ContinuousAt d_cone_c p := fun p hp ↦
    (ContinuousAt.comp (g := fderiv ℝ coneToComplex)
      (f := fun q : (Orientable g 0 → PSL(2, ℝ)) × ℍ ↦ G_ρ q.fst q.snd)
      ((contDiffAt_coneToComplex (hU₁V₁ hp)).continuousAt_fderiv (by simp))
      hG_cont.continuousAt).clm_comp hG_fderiv_cont.continuousAt
  have hbase_d_cone_all (w : ℍ) : d_cone_c (ρ₀, w) = idℂ := by
    have hloc_c : (fun c : ℂ ↦ coneToComplex (G_ρ ρ₀ (ofComplex c))) =ᶠ[𝓝 (w : ℂ)] fun c ↦ c := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds w.im_pos]
        with c hc
      rw [hG_base (ofComplex c), coneToComplex_eq_coneToUHP (inCone_uhpToCone _),
        coneToUHP_uhpToCone]; exact uhp_ofComplex_coe hc
    have hfd_G := (contMDiffAt_iff_contDiffAt.mp ((hG_smooth ρ₀ w).comp_of_eq
      (contMDiffAt_ofComplex w) (uhp_ofComplex_self w))).differentiableAt (by simp)
    have hfd_c : DifferentiableAt ℝ coneToComplex (G_ρ ρ₀ (ofComplex (w : ℂ))) := by
      rw [uhp_ofComplex_self w]
      exact (contDiffAt_coneToComplex
        (by rw [hG_base w]; exact inCone_uhpToCone w)).differentiableAt
        (by simp)
    have hcomp := (hfd_c.hasFDerivAt.comp (w : ℂ) hfd_G.hasFDerivAt).fderiv
    dsimp only [Function.comp_def] at hcomp
    rw [← show fderiv ℝ (fun c : ℂ ↦ coneToComplex (G_ρ ρ₀ (ofComplex c))) (w : ℂ) = idℂ by
      rw [hloc_c.fderiv_eq, fderiv_fun_id], hcomp]
    dsimp only [d_cone_c]; rw [uhp_ofComplex_self w]
  have hbase_L_op (w : ℍ) : L_op (ρ₀, w) = idℂ := by
    dsimp only [L_op]; rw [hG_base w, coneToComplex_eq_coneToUHP (inCone_uhpToCone w),
      coneToUHP_uhpToCone, UpperHalfPlane.coe_im, div_self w.im_ne_zero, one_smul,
      hbase_d_cone_all w]
  let N_tube : Set ((Orientable g 0 → PSL(2, ℝ)) × ℍ) :=
    {p ∈ U₁ ×ˢ V₁ | dist (ofComplex (coneToComplex (G_ρ p.fst p.snd))) p.snd < 1 / 2 ∧
      ‖d_cone_c p - idℂ‖ < 1 / 2 ∧ ‖L_op p - idℂ‖ < δ}
  have hN_tube_open : IsOpen N_tube := by
    rw [isOpen_iff_mem_nhds]; rintro p ⟨hp, h1, h2, h3⟩
    have hof_c : ContinuousAt ofComplex (coneToComplex (G_ρ p.fst p.snd)) := by
      rw [UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuousAt_iff]
      have hev : (fun c : ℂ ↦ (ofComplex c : ℂ)) =ᶠ[𝓝 (coneToComplex (G_ρ p.fst p.snd))] id := by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds
          (hcone_im_pos p hp)] with _ hc; exact uhp_ofComplex_coe hc
      exact continuousAt_id.congr hev.symm
    have hcc_c : ContinuousAt (fun q : (Orientable g 0 → PSL(2, ℝ)) × ℍ ↦
        ofComplex (coneToComplex (G_ρ q.fst q.snd))) p := by
      have hc := ContinuousAt.comp (g := ofComplex)
        (f := fun q : (Orientable g 0 → PSL(2, ℝ)) × ℍ ↦ coneToComplex (G_ρ q.fst q.snd))
        hof_c (hcone_cont_at p hp)
      exact hc
    have hL_c : ContinuousAt L_op p :=
      (((Complex.continuous_im.comp UpperHalfPlane.continuous_coe).continuousAt.comp
        continuous_snd.continuousAt).div
        (Complex.continuous_im.continuousAt.comp (hcone_cont_at p hp))
        (hcone_im_pos p hp).ne').smul (hd_cone_cont_at p hp)
    filter_upwards [(hU₁_open.prod hV₁_open).mem_nhds hp,
      (hcc_c.dist continuous_snd.continuousAt).eventually (isOpen_Iio.mem_nhds h1),
      ((hd_cone_cont_at p hp).sub continuousAt_const).norm.eventually (isOpen_Iio.mem_nhds h2),
      (hL_c.sub continuousAt_const).norm.eventually (isOpen_Iio.mem_nhds h3)]
    exact fun _ hq1 hq2 hq3 hq4 ↦ ⟨hq1, hq2, hq3, hq4⟩
  obtain ⟨U_tube, V_tube, hU_tube_open, _, hρ₀_U_tube, hKQ_V_tube, hU_tube_sub⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := ρ₀)) hK_Q_comp hN_tube_open <| by
      rintro ⟨ρ, w⟩ ⟨rfl, hw⟩; refine ⟨⟨hρ₀_U₁ rfl, hKQ_V₁ hw⟩, ?_, ?_, ?_⟩
      · rw [hG_base w, coneToComplex_eq_coneToUHP (inCone_uhpToCone w), coneToUHP_uhpToCone,
          uhp_ofComplex_self w, dist_self]; norm_num
      · rw [hbase_d_cone_all w, sub_self, norm_zero]; norm_num
      · rw [hbase_L_op w, sub_self, norm_zero]; exact hδ0
  refine ⟨U_words ∩ U_tube, hU_words_open.inter hU_tube_open, ⟨hρ₀_words, hρ₀_U_tube rfl⟩,
    fun S ⟨hS_words, hS_tube⟩ ↦ ?_⟩
  have := S.isClosed.discrete; have := S.isClosed.cancelSMul
  set ρ_S : Orientable g 0 → PSL(2, ℝ) := fun x ↦ (S.marking x).val
  set φ := S₀.marking.symm.trans S.marking
  have hS_inCone : ∀ z : ℍ, InCone (G_ρ ρ_S z) := fun z ↦ by
    obtain ⟨α, hα⟩ := exists_smul_mem_dirichletDomain (G := Γ₀) i₀ z
    have hin : InCone (G_ρ ρ_S (α.val • z)) := hU₁V₁ (hU_tube_sub (Set.mk_mem_prod hS_tube
      (hKQ_V_tube (hclosedBall_sub_KQ (mem_closedBall.mpr
        ((mem_ball.mp (hD₀_ball hα)).le.trans (by linarith [hM_W_nn]))))))).1
    rw [hG_equiv S α z] at hin
    have hinv := inCone_pslConeAction (φ α).val⁻¹ hin
    dsimp only [φ, ρ_S] at hinv ⊢; rwa [pslConeAction_inv_apply] at hinv
  let F_S : ℍ → ℍ := fun z ↦ coneToUHP (G_ρ ρ_S z) (hS_inCone z)
  have hF_coe (z : ℍ) : (F_S z : ℂ) = coneToComplex (G_ρ ρ_S z) :=
    (coneToComplex_eq_coneToUHP (hS_inCone z)).symm
  have hF_smooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F_S := fun z ↦ by
    rw [show F_S = fun w ↦ ofComplex (coneToComplex (G_ρ ρ_S w)) from funext fun w ↦
      UpperHalfPlane.ext ((hF_coe w).symm ▸ (uhp_ofComplex_coe (F_S w).im_pos).symm)]
    exact (contMDiffAt_ofComplex (F_S z)).comp_of_eq
      ((contDiffAt_coneToComplex (hS_inCone z)).contMDiffAt.comp z (hG_smooth ρ_S z))
      (hF_coe z).symm
  have hF_eq (α : Γ₀) (z : ℍ) : F_S (α.val • z) = (φ α).val • F_S z := by
    dsimp only [F_S]; have h1 := hG_equiv S α z
    calc coneToUHP (G_ρ ρ_S (α.val • z)) (hS_inCone (α.val • z))
        = coneToUHP (pslConeAction (φ α).val (G_ρ ρ_S z)) (h1 ▸ hS_inCone _) := by congr 1
      _ = (φ α).val • coneToUHP (G_ρ ρ_S z) (hS_inCone z) :=
          coneToUHP_pslConeAction (φ α).val (hS_inCone z) _
  have hF_dist_KQ : ∀ w ∈ K_Q, ∀ v : TangentSpace 𝓘(ℝ, ℂ) w,
      (1 - δ) * ‖v‖ ≤ ‖mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F_S w v‖ ∧
      ‖mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F_S w v‖ ≤ (1 + δ) * ‖v‖ := fun w hw v ↦ by
    have hmem := hU_tube_sub (Set.mk_mem_prod hS_tube (hKQ_V_tube hw))
    let u : ℂ := tangentSpaceCastModel 𝓘(ℝ, ℂ) w v
    have hloc_F : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) w F_S =ᶠ[𝓝 (w : ℂ)]
        fun c : ℂ ↦ coneToComplex (G_ρ ρ_S (ofComplex c)) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds w.im_pos]
        with c hc
      have hs : (extChartAt 𝓘(ℝ, ℂ) w).symm c = ofComplex c := UpperHalfPlane.ext <|
        ((extChartAt 𝓘(ℝ, ℂ) w).right_inv (by simpa using hc)).trans (uhp_ofComplex_coe hc).symm
      simp only [writtenInExtChartAt, Function.comp_apply, hs]; exact hF_coe (ofComplex c)
    have hmf_u : tangentSpaceCastModel 𝓘(ℝ, ℂ) (F_S w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F_S w v) =
        d_cone_c (ρ_S, w) u := by
      rw [((hF_smooth w).mdifferentiableAt (by simp)).tangentSpaceCastModel_mfderiv_apply,
        show (extChartAt 𝓘(ℝ, ℂ) w) w = (w : ℂ) from by simp, hloc_F.fderiv_eq,
        hd_cone_eq (ρ_S, w) hmem.1]
    have hnF : ‖mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F_S w v‖ = ‖L_op (ρ_S, w) u‖ / w.im := by
      rw [UpperHalfPlane.norm_tangentSpace (F_S w), hmf_u]; dsimp only [L_op]
      rw [← hF_coe w, smul_apply, norm_smul, UpperHalfPlane.coe_im,
        Real.norm_of_nonneg (div_pos w.im_pos (F_S w).im_pos).le]
      have hwim := w.im_pos; have hFim := (F_S w).im_pos; field_simp
    have hdiff : ‖L_op (ρ_S, w) u - u‖ ≤ δ * ‖u‖ :=
      (ContinuousLinearMap.le_opNorm (L_op (ρ_S, w) - idℂ) u).trans
        (mul_le_mul_of_nonneg_right hmem.2.2.2.le (norm_nonneg u))
    have hlo_u : (1 - δ) * ‖u‖ ≤ ‖L_op (ρ_S, w) u‖ := by
      linarith [norm_sub_norm_le u (L_op (ρ_S, w) u), norm_sub_rev (L_op (ρ_S, w) u) u]
    have hhi_u : ‖L_op (ρ_S, w) u‖ ≤ (1 + δ) * ‖u‖ := by
      have hle := norm_add_le (L_op (ρ_S, w) u - u) u; rw [sub_add_cancel] at hle; linarith
    rw [UpperHalfPlane.norm_tangentSpace w v, hnF]
    exact ⟨by rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hlo_u w.im_pos.le,
      by rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hhi_u w.im_pos.le⟩
  have hF_dist : ∀ (z : ℍ) (v : TangentSpace 𝓘(ℝ, ℂ) z),
      (1 - δ) * ‖v‖ ≤ ‖mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F_S z v‖ ∧
      ‖mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F_S z v‖ ≤ (1 + δ) * ‖v‖ := fun z v ↦ by
    obtain ⟨α, hα⟩ := exists_smul_mem_dirichletDomain (G := Γ₀) i₀ z
    let gα := pslRiemannianIsometry α.val
    have hd_comp := ((((pslRiemannianIsometry (φ α).val⁻¹).mdifferentiableAt _).hasMFDerivAt).comp
      (gα z) ((hF_smooth (gα z)).mdifferentiableAt (by simp)).hasMFDerivAt).comp z
      (gα.mdifferentiableAt z).hasMFDerivAt
    rw [show (⇑(pslRiemannianIsometry (φ α).val⁻¹) ∘ F_S) ∘ ⇑gα = F_S from
      funext fun w ↦ by change (φ α).val⁻¹ • F_S (α.val • w) = F_S w; rw [hF_eq α w, inv_smul_smul]]
      at hd_comp
    have hisom (q : PSL(2, ℝ)) (w : ℍ) (u : TangentSpace 𝓘(ℝ, ℂ) w) :
        ‖mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (pslRiemannianIsometry q) w u‖ = ‖u‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq]
      exact (pslRiemannianIsometry q).inner_mfderiv w u u
    have heq_pt : (pslRiemannianIsometry (φ α).val⁻¹) (F_S (gα z)) = F_S z := by
      change (φ α).val⁻¹ • F_S (α.val • z) = F_S z; rw [hF_eq α z, inv_smul_smul]
    have hnorm_F : ‖mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F_S z v‖ =
        ‖mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F_S (gα z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) gα z v)‖ := by
      have hn1 : ‖mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F_S z v‖ =
          ‖mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (pslRiemannianIsometry (φ α).val⁻¹) (F_S (gα z))
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F_S (gα z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) gα z v))‖ := by
        have hm : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F_S z v =
            mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (pslRiemannianIsometry (φ α).val⁻¹) (F_S (gα z))
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F_S (gα z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) gα z v)) :=
          congrArg (· v) hd_comp.mfderiv
        rw [UpperHalfPlane.norm_tangentSpace (F_S z),
          UpperHalfPlane.norm_tangentSpace ((pslRiemannianIsometry (φ α).val⁻¹) (F_S (gα z))),
          heq_pt, hm]
        rfl
      exact hn1.trans (hisom (φ α).val⁻¹ (F_S (gα z)) _)
    rw [hnorm_F, ← hisom α.val z v]
    exact hF_dist_KQ (gα z) (hclosedBall_sub_KQ (mem_closedBall.mpr
      ((mem_ball.mp (hD₀_ball hα)).le.trans (by linarith [hM_W_nn])))) _
  have hF_inj : ∀ z₁ z₂ : ℍ,
      QuotientSurface.mk S.group (F_S z₁) = QuotientSurface.mk S.group (F_S z₂) →
      QuotientSurface.mk Γ₀ z₁ = QuotientSurface.mk Γ₀ z₂ := fun z₁ z₂ heq ↦ by
    obtain ⟨α₁, hα₁⟩ := exists_smul_mem_dirichletDomain (G := Γ₀) i₀ z₁
    obtain ⟨α₂, hα₂⟩ := exists_smul_mem_dirichletDomain (G := Γ₀) i₀ z₂
    set z₁' := α₁.val • z₁; set z₂' := α₂.val • z₂
    have hz₁'_ball : dist z₁' i₀ < R₀ := by
      simpa [z₁', Subgroup.smul_def] using mem_ball.mp (hD₀_ball hα₁)
    have hz₂'_ball : dist z₂' i₀ < R₀ := by
      simpa [z₂', Subgroup.smul_def] using mem_ball.mp (hD₀_ball hα₂)
    have hz₁'_KQ : z₁' ∈ K_Q := hclosedBall_sub_KQ (mem_closedBall.mpr
      (hz₁'_ball.le.trans (by linarith [hM_W_nn])))
    have hz₂'_KQ : z₂' ∈ K_Q := hclosedBall_sub_KQ (mem_closedBall.mpr
      (hz₂'_ball.le.trans (by linarith [hM_W_nn])))
    have hπ_eq : QuotientSurface.mk S.group (F_S z₁') = QuotientSurface.mk S.group (F_S z₂') := by
      calc QuotientSurface.mk S.group (F_S z₁')
          = QuotientSurface.mk S.group ((φ α₁).val • F_S z₁) := by rw [hF_eq α₁ z₁]
        _ = QuotientSurface.mk S.group (F_S z₁) := Quotient.sound ⟨φ α₁, rfl⟩
        _ = QuotientSurface.mk S.group (F_S z₂) := heq
        _ = QuotientSurface.mk S.group ((φ α₂).val • F_S z₂) :=
            Quotient.sound ⟨(φ α₂)⁻¹, by simp [Subgroup.smul_def]⟩
        _ = QuotientSurface.mk S.group (F_S z₂') := by rw [hF_eq α₂ z₂]
    obtain ⟨γ_S, hγ_S⟩ := Quotient.exact hπ_eq; set γ : Γ₀ := φ.symm γ_S⁻¹
    have hγ_eq : (φ γ).val • F_S z₁' = F_S z₂' := by
      dsimp only [γ, φ]; rw [MulEquiv.apply_symm_apply]; change γ_S⁻¹.val • F_S z₁' = F_S z₂'
      rw [show F_S z₁' = γ_S.val • F_S z₂' from hγ_S.symm]; simp [inv_smul_smul]
    have hF_γ : F_S (γ.val • z₁') = F_S z₂' := by rw [hF_eq γ z₁', hγ_eq]
    have hd_sub (w : ℍ) (hw : w ∈ K_Q) : dist (F_S w) w < 1 / 2 := by
      have him : 0 < (coneToComplex (G_ρ ρ_S w)).im := by rw [← hF_coe w]; exact (F_S w).im_pos
      simpa [show ofComplex (coneToComplex (G_ρ ρ_S w)) = F_S w from UpperHalfPlane.ext
        ((uhp_ofComplex_coe him).trans (hF_coe w).symm)] using
        (hU_tube_sub (Set.mk_mem_prod hS_tube (hKQ_V_tube hw))).2.1
    have hdisp : dist ((φ γ).val • i₀) i₀ ≤ 2 * R₀ + 1 := by
      have h1 : dist ((φ γ).val • i₀) ((φ γ).val • F_S z₁') = dist i₀ (F_S z₁') := dist_smul _ _ _
      have h2 : dist i₀ (F_S z₁') < R₀ + 1 / 2 := by
        linarith [dist_triangle i₀ z₁' (F_S z₁'), dist_comm (F_S z₁') z₁', dist_comm z₁' i₀,
          hz₁'_ball, hd_sub z₁' hz₁'_KQ]
      calc dist ((φ γ).val • i₀) i₀ ≤ dist ((φ γ).val • i₀) ((φ γ).val • F_S z₁') +
            dist ((φ γ).val • F_S z₁') z₂' + dist z₂' i₀ := dist_triangle4 _ _ _ _
        _ = dist i₀ (F_S z₁') + dist (F_S z₂') z₂' + dist z₂' i₀ := by rw [h1, hγ_eq]
        _ ≤ 2 * R₀ + 1 := by linarith [hz₂'_ball, hd_sub z₂' hz₂'_KQ]
    have hγ_I : dist (γ.val • i₀) i₀ ≤ M_W := by
      have h0 : ρ₀ (S₀.marking.symm γ) = γ.val := by dsimp only [ρ₀]; rw [MulEquiv.apply_symm_apply]
      rw [← h0]; exact Finset.le_sup' (fun u ↦ dist (ρ₀ u • i₀) i₀)
        (hwords_spec S hS_words (S₀.marking.symm γ) hdisp)
    have hγz₁_KQ : γ.val • z₁' ∈ K_Q := hclosedBall_sub_KQ (mem_closedBall.mpr <| by
      linarith [dist_triangle (γ.val • z₁') (γ.val • i₀) i₀, dist_smul γ.val z₁' i₀,
        hz₁'_ball, hγ_I])
    have hKQ_rect (w : ℍ) (hw : w ∈ K_Q) : (w : ℂ) ∈ Q_rect := by
      obtain ⟨c, hc, hce⟩ := hw; rwa [show (w : ℂ) = c from
        by rw [← hce]; exact uhp_ofComplex_coe (lt_of_lt_of_le hy_pos hc.2.2.1)]
    let g_c : ℂ → ℂ := fun c ↦ coneToComplex (G_ρ ρ_S (ofComplex c)) - c
    have hg_diff_pt : ∀ c ∈ Q_rect, DifferentiableAt ℝ g_c c ∧ ‖fderiv ℝ g_c c‖ ≤ 1 / 2 :=
      fun c hc ↦ by
      set w := ofComplex c
      have hw_c : (w : ℂ) = c := uhp_ofComplex_coe (lt_of_lt_of_le hy_pos hc.2.2.1)
      have hm := hU_tube_sub (Set.mk_mem_prod hS_tube (hKQ_V_tube ⟨c, hc, rfl⟩))
      have hfd_G : DifferentiableAt ℝ (fun u : ℂ ↦ G_ρ ρ_S (ofComplex u)) c := by
        have hcd := contMDiffAt_iff_contDiffAt.mp ((hG_smooth ρ_S w).comp_of_eq
          (contMDiffAt_ofComplex w) (uhp_ofComplex_self w))
        rw [hw_c] at hcd; exact hcd.differentiableAt (by simp)
      have hfd_cc : DifferentiableAt ℝ (fun u : ℂ ↦ coneToComplex (G_ρ ρ_S (ofComplex u))) c :=
        ((contDiffAt_coneToComplex (by simpa [w] using hU₁V₁ hm.1)).differentiableAt (by simp)).comp
          c hfd_G
      refine ⟨hfd_cc.sub differentiableAt_id, ?_⟩
      rw [show g_c = (fun u ↦ coneToComplex (G_ρ ρ_S (ofComplex u))) - id from rfl,
        fderiv_sub hfd_cc differentiableAt_id, fderiv_id,
        show fderiv ℝ (fun u : ℂ ↦ coneToComplex (G_ρ ρ_S (ofComplex u))) c = d_cone_c (ρ_S, w) by
          rw [← hw_c]; exact hd_cone_eq (ρ_S, w) hm.1]
      exact hm.2.2.1.le
    have hmvt := hQ_convex.norm_image_sub_le_of_norm_fderiv_le
      (fun c hc ↦ (hg_diff_pt c hc).1) (fun c hc ↦ (hg_diff_pt c hc).2)
      (hKQ_rect z₂' hz₂'_KQ) (hKQ_rect (γ.val • z₁') hγz₁_KQ)
    simp only [g_c, uhp_ofComplex_self] at hmvt
    rw [← hF_coe (γ.val • z₁'), ← hF_coe z₂', hF_γ,
      show ((F_S z₂' : ℂ) - ((γ.val • z₁' : ℍ) : ℂ)) -
        ((F_S z₂' : ℂ) - (z₂' : ℂ)) = (z₂' : ℂ) - ((γ.val • z₁' : ℍ) : ℂ) by ring,
      norm_sub_rev ((γ.val • z₁' : ℍ) : ℂ) (z₂' : ℂ)] at hmvt
    have heq_uhp : γ.val • z₁' = z₂' :=
      UpperHalfPlane.ext (sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))).symm
    calc QuotientSurface.mk Γ₀ z₁
        = QuotientSurface.mk Γ₀ z₁' := Quotient.sound ⟨α₁⁻¹, by simp [z₁', Subgroup.smul_def]⟩
      _ = QuotientSurface.mk Γ₀ (γ.val • z₁') := Quotient.sound ⟨γ⁻¹, by simp [Subgroup.smul_def]⟩
      _ = QuotientSurface.mk Γ₀ z₂' := by rw [heq_uhp]
      _ = QuotientSurface.mk Γ₀ z₂ := Quotient.sound ⟨α₂, rfl⟩
  exact descendEquivariantDiffeo S₀ S hδ1 F_S hF_smooth hF_eq hF_dist hF_inj

/-! ### 3. Fricke-Quotient Openness Lift to Moduli Space -/

/-- Openness of the Fricke conjugation quotient lifts representation neighborhoods to
Teichmüller-to-moduli neighborhoods. -/
theorem eventually_moduli_of_fricke_open_lift {g : ℕ} (S₀ : MarkedClosedSurface g)
    {P : ModuliSpace g → Prop} {U_rep : Set (Orientable g 0 → PSL(2, ℝ))}
    (hU_open : IsOpen U_rep) (hρ₀ : (fun x ↦ (S₀.marking x).val) ∈ U_rep)
    (hP : ∀ S : MarkedClosedSurface g, (fun x ↦ (S.marking x).val) ∈ U_rep → P (mkModuli S)) :
    ∀ᶠ T in 𝓝 (mkTeichmuller S₀), P (Quotient.mk _ T) := by
  set π_F : (Orientable g 0 → PSL(2, ℝ)) → Quotient (frickeSetoid g 0) :=
    Quotient.mk (frickeSetoid g 0)
  let frickeMap : TeichmullerSpace g → Quotient (frickeSetoid g 0) :=
    Quotient.lift (fun S ↦ π_F fun x ↦ (S.marking x).val) fun _ _ ⟨σ, _, hm⟩ ↦
      Quotient.sound ⟨σ, hm⟩
  have hπU_open : IsOpen (π_F '' U_rep) := by
    rw [isOpen_coinduced]
    have hpre : π_F ⁻¹' (π_F '' U_rep) =
        ⋃ σ : PSL(2, ℝ), (fun (ρ : Orientable g 0 → PSL(2, ℝ)) x ↦ σ * ρ x * σ⁻¹) ⁻¹' U_rep := by
      ext ρ; simp only [mem_preimage, mem_image, mem_iUnion]
      refine ⟨fun ⟨ρ', hρ', heq⟩ ↦ ?_, fun ⟨σ, hσ⟩ ↦ ?_⟩
      · obtain ⟨σ, hσ⟩ := Quotient.exact heq
        exact ⟨σ⁻¹, by convert hρ' using 1; ext x; rw [hσ x]; group⟩
      · exact ⟨fun x ↦ σ * ρ x * σ⁻¹, hσ, Quotient.sound ⟨σ⁻¹, fun x ↦ by group⟩⟩
    change IsOpen (π_F ⁻¹' (π_F '' U_rep)); rw [hpre]
    exact isOpen_iUnion fun σ ↦ hU_open.preimage <| continuous_pi fun x ↦
      (continuous_const.mul (_root_.continuous_apply x)).mul continuous_const
  filter_upwards [(isOpen_induced hπU_open).mem_nhds
    (show mkTeichmuller S₀ ∈ frickeMap ⁻¹' (π_F '' U_rep) from
      ⟨fun x ↦ (S₀.marking x).val, hρ₀, rfl⟩)] with T hT
  induction T using Quotient.inductionOn with | h S =>
  obtain ⟨ρ', hρ', heq⟩ := hT; obtain ⟨σ, hσ⟩ := Quotient.exact heq
  rcases S.orient with ⟨hg, f, hf, he⟩
  let S' : MarkedClosedSurface g :=
    { group := S.group.map (MulAut.conj σ⁻¹).toMonoidHom
      isClosed := isClosedFuchsianGroup_conj S.isClosed σ⁻¹
      marking := S.marking.trans (conjSubgroupMulEquiv S.group σ⁻¹)
      orient := ⟨hg, f.trans (Homeomorph.smul σ⁻¹),
        hf.trans (isOrientationPreservingHomeomorph_smul σ⁻¹), fun γ₀ z ↦ by
          change σ⁻¹ • f ((γ₀ : PSL(2, ℝ)) • z) =
            (σ⁻¹ * (S.marking (hyperbolicSurfaceGroupMulEquiv hg γ₀) : PSL(2, ℝ)) * (σ⁻¹)⁻¹) •
              (σ⁻¹ • f z)
          rw [he γ₀ z, mul_smul, mul_smul, inv_smul_smul]⟩ }
  have hS'_rep : (fun x ↦ (S'.marking x).val) = ρ' := by
    ext x; have hSx : (S.marking x).val = σ * ρ' x * σ⁻¹ := hσ x
    change σ⁻¹ * (S.marking x).val * (σ⁻¹)⁻¹ = ρ' x; rw [hSx]; group
  have hp : P (mkModuli S') := hP S' (hS'_rep ▸ hρ')
  rwa [← (mkModuli_eq_mkModuli_iff S S').mpr ⟨σ⁻¹, rfl⟩] at hp

end PaperLib.WeilPetersson
