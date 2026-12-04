module

public import PaperLib.Geometry.Hyperbolic.WeilPetersson.FenchelNielsen

import TauCeti.Analysis.Complex.UpperHalfPlane.Displacement
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic
import TauCeti.Analysis.Complex.UpperHalfPlane.ProperAction
import TauCeti.Analysis.Complex.UpperHalfPlane.Translation
import TauCeti.MeasureTheory.Group.DirichletDomain.Compact

/-!
# Fricke-Quotient Continuity of Systole and Diameter on Moduli Space

Standard-Lean-axiom proof of global continuity of `systole` and `surfaceDiam` on `ModuliSpace g`
(and Borel measurability of `ThickModuliSpace g` and `ThinModuliSpace g`):

1. **Geodesic star-shapedness, half-ball reflection, and midpoint cosine identity** in `ℍ`.
2. **Uniform Fricke-neighborhood Dirichlet-domain and word-length control**
   (`exists_fricke_nhds_dirichlet_and_words`): via monotone intersection of open thickenings of
   `dirichletDomain S₀.group I`, half-ball volume comparison across perpendicular bisectors, and the
   hyperbolic midpoint identity `cosh(dist I p) + cosh(dist q p) = 2 cosh(L/2) cosh(dist m p)`.
3. **Openness of the Fricke conjugation quotient** (`eventually_moduli_of_fricke_open`) and global
   continuity of `systole` (`continuous_systole`) and `surfaceDiam` (`continuous_surfaceDiam`).
4. **Borel measurability of thick/thin moduli strata** (`measurableSet_thickModuliSpace`,
   `measurableSet_thinModuliSpace`) and concrete genus-`2` witnesses.
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Metric MulAction Set TopologicalSpace Topology
  UpperHalfPlane Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup
  TauCeti.SurfaceGroup TauCeti.UpperHalfPlane
open TauCeti (dirichletDomain exists_smul_mem_dirichletDomain freeLocus
  isCompact_dirichletDomain_of_compactSpace mem_dirichletDomain mem_freeLocus pslS pslS_inv)
open scoped ContDiff ENNReal InnerProductSpace Manifold MatrixGroups Pointwise

namespace WeilPetersson

private abbrev i₀ : ℍ := UpperHalfPlane.I


private lemma continuous_finset_inf' {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.inf' hs (fun i ↦ f i x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_cons_self a t)
    have hft : Continuous (fun x ↦ t.inf' hne (fun i ↦ f i x)) :=
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have heq : (fun x ↦ (Finset.cons a t hat).inf' (Finset.cons_nonempty hat) (fun i ↦ f i x)) =
        fun x ↦ min (f a x) (t.inf' hne (fun i ↦ f i x)) :=
      funext fun x ↦ Finset.inf'_cons hne _
    rw [heq]
    exact hfa.min hft

/-- Geodesic star-shapedness of `{w : ℍ | dist w I ≤ dist w p}` along a geodesic ray `σ` from `I`
to `z` (`d = dist I z`). -/
private lemma dist_geodesicLine_le_of_dist_end_le {z p : ℍ} {σ : PSL(2, ℝ)} {r : ℝ}
    (hσ0 : geodesicLine σ 0 = i₀) (hσd : geodesicLine σ (dist i₀ z) = z)
    (hr0 : 0 ≤ r) (hrd : r ≤ dist i₀ z) (hend : dist z i₀ ≤ dist z p) :
    dist (geodesicLine σ r) i₀ ≤ dist (geodesicLine σ r) p := by
  set d := dist i₀ z
  have hw0 : dist (geodesicLine σ r) i₀ = r := by
    rw [← hσ0, dist_geodesicLine, sub_zero, abs_of_nonneg hr0]
  set tp := (fermiCoordInv (σ⁻¹ • p)).1
  set up := (fermiCoordInv (σ⁻¹ • p)).2
  have hp_eq : σ⁻¹ • p = fermiCoord tp up := (fermiCoord_fermiCoordInv (σ⁻¹ • p)).symm
  have h_cosh (t : ℝ) : Real.cosh (dist (geodesicLine σ t) p) =
      Real.cosh (t - tp) * Real.cosh up := by
    have hgl : geodesicLine σ t = σ • fermiCoord t 0 := by
      simp [geodesicLine_def, fermiCoord_zero_right]
    rw [hgl, ← smul_inv_smul σ p, dist_smul, hp_eq, cosh_dist_fermiCoord]
    simp
  have h_end_cosh : Real.cosh d ≤ Real.cosh (d - tp) * Real.cosh up := by
    have h1 : Real.cosh (dist z i₀) ≤ Real.cosh (dist z p) :=
      (Real.cosh_strictMonoOn.le_iff_le dist_nonneg dist_nonneg).mpr hend
    rw [dist_comm z i₀] at h1
    change Real.cosh d ≤ Real.cosh (dist z p) at h1
    rwa [← hσd, h_cosh d] at h1
  set A := Real.exp (-tp) * Real.cosh up - 1
  set B := Real.exp tp * Real.cosh up - 1
  have hid (t : ℝ) : 2 * (Real.cosh (t - tp) * Real.cosh up - Real.cosh t) =
      A * Real.exp t + B * Real.exp (-t) := by
    rw [Real.cosh_sub, Real.cosh_eq t, Real.sinh_eq t, Real.cosh_eq tp, Real.sinh_eq tp]
    dsimp only [A, B]
    ring
  have hAB : 0 ≤ A + B := by
    have h0 := hid 0
    simp only [zero_sub, Real.cosh_neg, Real.cosh_zero, Real.exp_zero, neg_zero, mul_one] at h0
    nlinarith [Real.one_le_cosh tp, Real.one_le_cosh up]
  have hd_ineq : 0 ≤ A * Real.exp (2 * d) + B := by
    have hd1 : 0 ≤ A * Real.exp d + B * Real.exp (-d) := by linarith [hid d]
    have hmul := mul_nonneg hd1 (Real.exp_pos d).le
    have he2 : (A * Real.exp d + B * Real.exp (-d)) * Real.exp d =
        A * Real.exp (2 * d) + B := by
      rw [add_mul, mul_assoc, ← Real.exp_add, ← two_mul, mul_assoc, ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, mul_one]
    rwa [he2] at hmul
  have hr_ineq : 0 ≤ A * Real.exp (2 * r) + B := by
    rcases le_or_gt 0 A with hA | hA
    · nlinarith [Real.one_le_exp (show 0 ≤ 2 * r by positivity)]
    · nlinarith [Real.exp_le_exp.mpr (show 2 * r ≤ 2 * d by linarith)]
  have hr_cosh : Real.cosh r ≤ Real.cosh (r - tp) * Real.cosh up := by
    have hr1 := mul_nonneg hr_ineq (Real.exp_pos (-r)).le
    have he2 : (A * Real.exp (2 * r) + B) * Real.exp (-r) =
        A * Real.exp r + B * Real.exp (-r) := by
      rw [add_mul, mul_assoc, ← Real.exp_add, show 2 * r + -r = r by ring]
    rw [he2, ← hid r] at hr1
    linarith
  rw [hw0]
  exact (Real.cosh_strictMonoOn.le_iff_le hr0 dist_nonneg).mp (hr_cosh.trans_eq (h_cosh r).symm)

private lemma pslS_smul_fermiCoord (t u : ℝ) :
    pslS • fermiCoord t u = fermiCoord (-t) (-u) := by
  have hcoe : ((pslS • fermiCoord t u : ℍ) : ℂ) = (-1 : ℂ) / (fermiCoord t u : ℂ) := by
    rw [TauCeti.UpperHalfPlane.pslS_smul, UpperHalfPlane.specialLinearGroup_apply]
    simp
  have hns : Complex.normSq (fermiCoord t u : ℂ) = Real.exp (2 * t) := normSq_coe_fermiCoord t u
  have he2 : Real.exp t / Real.exp (2 * t) = Real.exp (-t) := by
    rw [← Real.exp_sub]; congr 1; ring
  apply UpperHalfPlane.ext_re_im
  · change ((pslS • fermiCoord t u : ℍ) : ℂ).re = _
    rw [hcoe, Complex.div_re, hns]
    simp only [Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im,
      UpperHalfPlane.coe_re, fermiCoord_re, Real.tanh_neg]
    rw [← he2]; ring
  · change ((pslS • fermiCoord t u : ℍ) : ℂ).im = _
    rw [hcoe, Complex.div_im, hns]
    simp only [Complex.neg_im, Complex.one_im, Complex.neg_re, Complex.one_re,
      UpperHalfPlane.coe_im, fermiCoord_im, Real.cosh_neg]
    rw [← he2]; ring

/-- Half-ball volume identity across the perpendicular bisector of `[I, z]` at its midpoint `m`:
`2 * volume {w ∈ ball m rad | dist w z < dist w I} = volume (ball I rad)`. -/
private lemma two_mul_volume_half_ball_midpoint {z : ℍ} {σ₀ : PSL(2, ℝ)}
    (hL_pos : 0 < dist i₀ z)
    (h0 : geodesicLine σ₀ 0 = i₀) (hd : geodesicLine σ₀ (dist i₀ z) = z) {rad : ℝ} :
    let m := geodesicLine σ₀ (dist i₀ z / 2)
    2 * volume {w ∈ Metric.ball m rad | dist w z < dist w i₀} =
      volume (Metric.ball i₀ rad) := by
  set L := dist i₀ z
  set m := geodesicLine σ₀ (L / 2)
  set τ : PSL(2, ℝ) := (σ₀ * ↑(dilation (L / 2))) * pslS * (σ₀ * ↑(dilation (L / 2)))⁻¹
  have hm_eq : (σ₀ * ↑(dilation (L / 2))) • i₀ = m := by
    rw [mul_smul, pslMk_smul, ← geodesicLine_one_eq_dilation_smul_I, smul_geodesicLine, mul_one]
  have hpslS_I : pslS • i₀ = i₀ := by
    have hi : i₀ = fermiCoord 0 0 := by apply UpperHalfPlane.ext_re_im <;> simp [i₀]
    rw [hi, pslS_smul_fermiCoord, neg_zero]
  have hS2 : pslS * pslS = 1 := by rw [← eq_inv_iff_mul_eq_one, pslS_inv]
  have hτ_m : τ • m = m := by
    dsimp only [τ]
    rw [mul_smul, mul_smul, ← hm_eq, inv_smul_smul, hpslS_I]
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
      _ = z := by
            rw [← geodesicLine_one_eq_dilation_smul_I, smul_geodesicLine, mul_one, hd]
  have hτ_sq : τ * τ = 1 := by
    dsimp only [τ]
    calc σ₀ * ↑(dilation (L / 2)) * pslS * (σ₀ * ↑(dilation (L / 2)))⁻¹ *
          (σ₀ * ↑(dilation (L / 2)) * pslS * (σ₀ * ↑(dilation (L / 2)))⁻¹)
        = σ₀ * ↑(dilation (L / 2)) * (pslS * pslS) * (σ₀ * ↑(dilation (L / 2)))⁻¹ := by group
      _ = 1 := by rw [hS2]; group
  have hτ_z : τ • z = i₀ := by rw [← hτ_I, ← mul_smul, hτ_sq, one_smul]
  set H₁ := {w ∈ Metric.ball m rad | dist w z < dist w i₀}
  set H₂ := {w ∈ Metric.ball m rad | dist w i₀ < dist w z}
  set E₀ := {w ∈ Metric.ball m rad | dist w z = dist w i₀}
  have hH₂_pre : H₂ = (τ • ·) ⁻¹' H₁ := by
    have hdm (w : ℍ) : dist (τ • w) m = dist w m := by
      conv_lhs => rw [← hτ_m]
      exact dist_smul τ w m
    have hdz (w : ℍ) : dist (τ • w) z = dist w i₀ := by
      conv_lhs => rw [← hτ_I]
      exact dist_smul τ w i₀
    have hdi (w : ℍ) : dist (τ • w) i₀ = dist w z := by
      conv_lhs => rw [← hτ_z]
      exact dist_smul τ w z
    ext w; simp only [H₁, H₂, mem_preimage, mem_ball, Set.mem_ofPred_eq, hdm, hdz, hdi]
  have hvol_eq : volume H₂ = volume H₁ := by rw [hH₂_pre, measure_preimage_smul]
  have hE₀_null : volume E₀ = 0 := by
    have hline_null (t₀ : ℝ) (n : ℕ) : volume (fermiSubgraph t₀ t₀ (fun _ ↦ (n : ℝ))) = 0 := by
      rw [UpperHalfPlane.volume_fermiSubgraph le_rfl continuousOn_const
        (fun _ _ ↦ Nat.cast_nonneg n), intervalIntegral.integral_same, ENNReal.ofReal_zero]
    have hcov : E₀ ⊆ (⋃ n : ℕ, σ₀ • fermiSubgraph (L / 2) (L / 2) (fun _ ↦ (n : ℝ))) ∪
        ⋃ n : ℕ, (σ₀ * pslS) • fermiSubgraph (-(L / 2)) (-(L / 2)) (fun _ ↦ (n : ℝ)) := by
      rintro w ⟨-, hw_eq⟩
      set tw := (fermiCoordInv (σ₀⁻¹ • w)).1
      set uw := (fermiCoordInv (σ₀⁻¹ • w)).2
      have hw_f : w = σ₀ • fermiCoord tw uw := by
        dsimp only [tw, uw]
        rw [fermiCoord_fermiCoordInv, smul_inv_smul]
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
        have habs : |tw| = |tw - L| := by
          refine Real.cosh_strictMonoOn.injOn (abs_nonneg _) (abs_nonneg _) ?_
          rw [Real.cosh_abs, Real.cosh_abs, hch_eq]
        have hsq : tw ^ 2 = (tw - L) ^ 2 := by rw [← sq_abs, ← sq_abs (tw - L), habs]
        nlinarith
      rcases le_or_gt 0 uw with huw | huw
      · obtain ⟨n, hn⟩ := exists_nat_ge uw
        refine Or.inl (mem_iUnion.mpr ⟨n, fermiCoord (L / 2) uw, ?_, htw ▸ hw_f.symm⟩)
        rw [mem_fermiSubgraph_iff, fermiCoordInv_fermiCoord]
        exact ⟨⟨le_rfl, le_rfl⟩, ⟨huw, hn⟩⟩
      · obtain ⟨n, hn⟩ := exists_nat_ge (-uw)
        refine Or.inr (mem_iUnion.mpr ⟨n, fermiCoord (-(L / 2)) (-uw), ?_, ?_⟩)
        · rw [mem_fermiSubgraph_iff, fermiCoordInv_fermiCoord]
          exact ⟨⟨le_rfl, le_rfl⟩, ⟨by linarith, hn⟩⟩
        · dsimp only
          rw [mul_smul, pslS_smul_fermiCoord, neg_neg, neg_neg, ← htw, ← hw_f]
    have hsmul_pre (g₀ : PSL(2, ℝ)) (S : Set ℍ) : g₀ • S = (g₀⁻¹ • ·) ⁻¹' S := by
      ext x; refine ⟨fun ⟨y, hy, hxy⟩ ↦ ?_, fun hx ↦ ⟨g₀⁻¹ • x, hx, smul_inv_smul g₀ x⟩⟩
      dsimp only at hxy
      rw [← hxy]
      change g₀⁻¹ • (g₀ • y) ∈ S
      rwa [inv_smul_smul]
    refine measure_mono_null hcov ?_
    refine measure_union_null (measure_iUnion_null fun n ↦ ?_) (measure_iUnion_null fun n ↦ ?_)
    · rw [hsmul_pre, measure_preimage_smul, hline_null]
    · rw [hsmul_pre, measure_preimage_smul, hline_null]
  have hpart : Metric.ball m rad = (H₁ ∪ H₂) ∪ E₀ := by
    ext w; simp only [H₁, H₂, E₀, mem_union]
    refine ⟨fun hw ↦ ?_, ?_⟩
    · rcases lt_trichotomy (dist w z) (dist w i₀) with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨hw, hlt⟩)
      · exact Or.inr ⟨hw, heq⟩
      · exact Or.inl (Or.inr ⟨hw, hgt⟩)
    · rintro ((⟨hw, -⟩ | ⟨hw, -⟩) | ⟨hw, -⟩) <;> exact hw
  have hm₂ : MeasurableSet H₂ :=
    measurableSet_ball.inter (isOpen_lt (continuous_id.dist continuous_const)
      (continuous_id.dist continuous_const)).measurableSet
  have hd12 : Disjoint H₁ H₂ := disjoint_left.mpr fun w hw₁ hw₂ ↦ hw₁.2.not_gt hw₂.2
  have hball_vol : volume (Metric.ball m rad) = volume (Metric.ball i₀ rad) := by
    let g₀ : PSL(2, ℝ) := σ₀ * ↑(dilation (L / 2))
    have hpre_b : (g₀ • ·) ⁻¹' Metric.ball m rad = Metric.ball i₀ rad := by
      ext w; simp only [mem_preimage, mem_ball, ← hm_eq, g₀, dist_smul]
    rw [← measure_preimage_smul volume g₀ (Metric.ball m rad), hpre_b]
  have hdrop : volume ((H₁ ∪ H₂) ∪ E₀) = volume (H₁ ∪ H₂) :=
    le_antisymm ((measure_union_le _ _).trans_eq (by rw [hE₀_null, add_zero]))
      (measure_mono subset_union_left)
  rw [← hball_vol, hpart, hdrop, measure_union hd12 hm₂, hvol_eq, ← two_mul]

/-- Hyperbolic midpoint cosine identity: for the midpoint `m` of `[I, q]` (`L = dist I q`),
`cosh(dist I p) + cosh(dist q p) = 2 * cosh(L / 2) * cosh(dist m p)` for every `p : ℍ`. -/
private lemma cosh_dist_midpoint_identity {q : ℍ} {σ₀ : PSL(2, ℝ)}
    (h0 : geodesicLine σ₀ 0 = i₀) (hd : geodesicLine σ₀ (dist i₀ q) = q) (p : ℍ) :
    Real.cosh (dist i₀ p) + Real.cosh (dist q p) =
      2 * Real.cosh (dist i₀ q / 2) *
        Real.cosh (dist (geodesicLine σ₀ (dist i₀ q / 2)) p) := by
  set L := dist i₀ q
  set tp := (fermiCoordInv (σ₀⁻¹ • p)).1
  set up := (fermiCoordInv (σ₀⁻¹ • p)).2
  have hp_eq : σ₀⁻¹ • p = fermiCoord tp up := (fermiCoord_fermiCoordInv (σ₀⁻¹ • p)).symm
  have h_cosh (t : ℝ) : Real.cosh (dist (geodesicLine σ₀ t) p) =
      Real.cosh (t - tp) * Real.cosh up := by
    have hgl : geodesicLine σ₀ t = σ₀ • fermiCoord t 0 := by
      simp [geodesicLine_def, fermiCoord_zero_right]
    rw [hgl, ← smul_inv_smul σ₀ p, dist_smul, hp_eq, cosh_dist_fermiCoord]
    simp
  rw [← h0, ← hd, h_cosh 0, h_cosh L, h_cosh (L / 2)]
  have hc2 : Real.cosh L = 2 * Real.cosh (L / 2) ^ 2 - 1 := by
    have h1 := Real.cosh_two_mul (L / 2)
    rw [show 2 * (L / 2) = L by ring] at h1
    linear_combination h1 - Real.cosh_sq_sub_sinh_sq (L / 2)
  have hs2 : Real.sinh L = 2 * Real.sinh (L / 2) * Real.cosh (L / 2) := by
    have h := Real.sinh_two_mul (L / 2)
    rwa [show 2 * (L / 2) = L by ring] at h
  rw [zero_sub, Real.cosh_neg, Real.cosh_sub L tp, Real.cosh_sub (L / 2) tp, hc2, hs2]
  ring

/-- Core Fricke-neighborhood control lemma: around any `S₀ : MarkedClosedSurface g`, for every
`ε_th > 0` and `B_bound : ℝ`, there exist `R > 0`, a finite subset `W_fin : Finset (Orientable g 0)`
(`1 ∈ W_fin`), and an open neighborhood `U_rep` of `fun x ↦ (S₀.marking x).1` such that every
`S : MarkedClosedSurface g` with `(fun x ↦ (S.marking x).1) ∈ U_rep` satisfies:
1. `dirichletDomain S.group I ⊆ ball I R ∩ Metric.thickening ε_th (dirichletDomain S₀.group I)`, and
2. `{y : Orientable g 0 | dist ((S.marking y).1 • I) I ≤ B_bound} ⊆ W_fin`. -/
private lemma exists_fricke_nhds_dirichlet_and_words {g : ℕ} (S₀ : MarkedClosedSurface g)
    {ε_th : ℝ} (hε_th : 0 < ε_th) (B_bound : ℝ) :
    ∃ (R : ℝ) (W_fin : Finset (Orientable g 0)) (U_rep : Set (Orientable g 0 → PSL(2, ℝ))),
      0 < R ∧ 1 ∈ W_fin ∧ IsOpen U_rep ∧ (fun x ↦ (S₀.marking x).1) ∈ U_rep ∧
      dirichletDomain S₀.group i₀ ⊆ Metric.ball i₀ R ∧
      ∀ S : MarkedClosedSurface g, (fun x ↦ (S.marking x).1) ∈ U_rep →
        dirichletDomain S.group i₀ ⊆
          Metric.ball i₀ R ∩ Metric.thickening ε_th (dirichletDomain S₀.group i₀) ∧
        ∀ y : Orientable g 0, dist ((S.marking y).1 • i₀) i₀ ≤ B_bound → y ∈ W_fin := by
  classical
  set Γ₀ := S₀.group
  have hΓ₀ := S₀.isClosed
  have := hΓ₀.discrete
  have := hΓ₀.cancelSMul
  set ρ₀ : Orientable g 0 → PSL(2, ℝ) := fun x ↦ (S₀.marking x).1
  set D₀ := dirichletDomain Γ₀ i₀
  have : CompactSpace (orbitRel.Quotient Γ₀ ℍ) := hΓ₀.compactQuotient
  have hD₀_comp : IsCompact D₀ := isCompact_dirichletDomain_of_compactSpace i₀
  obtain ⟨D_max, hD_max⟩ := hD₀_comp.isBounded.subset_closedBall i₀
  set R : ℝ := max D_max 0 + 2
  have hR_pos : 2 ≤ R := by linarith [le_max_right D_max 0]
  have hD₀_ball : D₀ ⊆ Metric.ball i₀ (R - 1) := fun z hz ↦
    mem_ball.mpr ((mem_closedBall.mp (hD_max hz)).trans_lt (by linarith [le_max_left D_max 0]))
  -- Step 1: Finite set `F₀` cutting off `sphere I (R - 1)` with uniform gap `η₀ > 0`.
  set K_sph : Set ℍ := Metric.sphere i₀ (R - 1)
  have hK_sph_comp : IsCompact K_sph := isCompact_sphere i₀ (R - 1)
  have hK_sph_ne : K_sph.Nonempty := ⟨geodesicLine 1 (R - 1), by
    have h10 : geodesicLine 1 0 = i₀ := by simp [geodesicLine_zero]
    rw [mem_sphere, ← h10, dist_geodesicLine, sub_zero, abs_of_pos (by linarith)]⟩
  have hcov_sph : K_sph ⊆ ⋃ x : {x : Orientable g 0 // x ≠ 1},
      {z : ℍ | dist z (ρ₀ x.1 • i₀) < dist z i₀} := by
    intro z hz
    have hz_not : z ∉ D₀ := fun hzd ↦ by
      have hlt := mem_ball.mp (hD₀_ball hzd)
      rw [mem_sphere.mp hz] at hlt; linarith
    simp only [D₀, mem_dirichletDomain, not_forall, not_le] at hz_not
    obtain ⟨γ, hγ⟩ := hz_not
    have hγ1 : γ ≠ 1 := fun h1 ↦ by subst h1; simp at hγ
    refine mem_iUnion.mpr ⟨⟨S₀.marking.symm γ, fun h1 ↦ hγ1
      (S₀.marking.symm.injective (h1.trans (map_one _).symm))⟩, ?_⟩
    change dist z (ρ₀ (S₀.marking.symm γ) • i₀) < dist z i₀
    simp only [ρ₀, MulEquiv.apply_symm_apply]
    exact hγ
  obtain ⟨F₀, hF₀_cov⟩ := hK_sph_comp.elim_finite_subcover _
    (fun x ↦ isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const))
    hcov_sph
  have hF₀_ne : F₀.Nonempty := by
    obtain ⟨z, hz⟩ := hK_sph_ne
    obtain ⟨x, hx⟩ := mem_iUnion.mp (hF₀_cov hz)
    exact ⟨x, (mem_iUnion.mp hx).choose⟩
  obtain ⟨z_sp, hz_sp, hmax_sp⟩ := hK_sph_comp.exists_isMaxOn hK_sph_ne
    ((continuous_finset_inf' F₀ hF₀_ne (fun x z ↦ dist z (ρ₀ x.1 • i₀) - dist z i₀)
      fun x _ ↦ (continuous_id.dist continuous_const).sub
        (continuous_id.dist continuous_const)).continuousOn)
  obtain ⟨x_sp, hx_sp, hlt_sp⟩ := mem_iUnion₂.mp (hF₀_cov hz_sp)
  set gap_sph := -(F₀.inf' hF₀_ne fun x ↦ dist z_sp (ρ₀ x.1 • i₀) - dist z_sp i₀)
  have hgap_sph_pos : 0 < gap_sph := by
    have hinf := Finset.inf'_le (fun x : {x : Orientable g 0 // x ≠ 1} ↦
      dist z_sp (ρ₀ x.1 • i₀) - dist z_sp i₀) hx_sp
    have hlt' : dist z_sp (ρ₀ x_sp.1 • i₀) < dist z_sp i₀ := hlt_sp
    dsimp only [gap_sph]
    linarith
  set η₀ : ℝ := gap_sph / 2
  have hη₀_pos : 0 < η₀ := half_pos hgap_sph_pos
  -- Step 2: Enlarge `F₀` to `F₁` so `{z | ∀ x ∈ F₁, dist z I ≤ dist z (ρ₀ x • I)} = D₀`.
  have hfin_2R : {γ : Γ₀ | ((γ • ·) '' ({i₀} : Set ℍ) ∩ closedBall i₀ (2 * R)).Nonempty}.Finite :=
    ProperlyDiscontinuousSMul.finite_disjoint_inter_image isCompact_singleton
      (isCompact_closedBall i₀ (2 * R))
  set S_2R : Finset Γ₀ := hfin_2R.toFinset.filter (fun γ : Γ₀ ↦ γ ≠ 1)
  have hS2R_ne (γ : {γ // γ ∈ S_2R}) : γ.1 ≠ 1 :=
    (Finset.mem_filter.mp (show γ.1 ∈ hfin_2R.toFinset.filter _ from γ.2)).2
  set F₁ : Finset {x : Orientable g 0 // x ≠ 1} := F₀ ∪
    S_2R.attach.image fun γ ↦
      ⟨S₀.marking.symm γ.1, fun h1 ↦ hS2R_ne γ
        (S₀.marking.symm.injective (h1.trans (map_one _).symm))⟩
  have hP₀_eq_D₀ : {z : ℍ | ∀ x ∈ F₁, dist z i₀ ≤ dist z (ρ₀ x.1 • i₀)} = D₀ := by
    ext z; refine ⟨fun hz ↦ mem_dirichletDomain.mpr fun γ ↦ ?_, fun hz x _ ↦
      mem_dirichletDomain.mp hz (S₀.marking x.1)⟩
    have hz_lt : dist z i₀ < R - 1 := by
      by_contra hge; push Not at hge
      obtain ⟨σ, hσ0, hσd⟩ := exists_geodesicLine_zero_eq_and_dist_eq i₀ z
      let w' := geodesicLine σ (R - 1)
      have hw'_sph : w' ∈ K_sph := by
        rw [mem_sphere, ← hσ0, dist_geodesicLine, sub_zero, abs_of_pos (by linarith)]
      obtain ⟨x, hxF₀, hwx⟩ := mem_iUnion₂.mp (hF₀_cov hw'_sph)
      exact (dist_geodesicLine_le_of_dist_end_le hσ0 hσd (by linarith) (by rwa [dist_comm])
        (hz x (Finset.mem_union_left _ hxF₀))).not_gt hwx
    by_cases hγ1 : γ = 1; · simp [hγ1]
    by_cases hγ2R : dist (γ.1 • i₀) i₀ ≤ 2 * R
    · have hmem : γ ∈ S_2R :=
        Finset.mem_filter.mpr ⟨hfin_2R.mem_toFinset.mpr ⟨γ.1 • i₀, ⟨i₀, rfl, rfl⟩,
          mem_closedBall.mpr hγ2R⟩, hγ1⟩
      have hxF₁ : ⟨S₀.marking.symm γ, _⟩ ∈ F₁ := Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨⟨γ, hmem⟩, Finset.mem_attach _ _, rfl⟩)
      change dist z i₀ ≤ dist z (γ.1 • i₀)
      simpa [ρ₀] using hz _ hxF₁
    · push Not at hγ2R
      change dist z i₀ ≤ dist z (γ.1 • i₀)
      linarith [dist_triangle_left (γ.1 • i₀) i₀ z]
  -- Step 3: Parameters `r₀` (systole scale) and `r₁` (midpoint step scale).
  set r₀ : ℝ := min (systole (mkModuli S₀) / 4) 1
  have hr₀_pos : 0 < r₀ := lt_min (by linarith [systole_pos (mkModuli S₀)]) zero_lt_one
  have hr₁_lim : Tendsto (fun t : ℝ ↦ 2 * Real.cosh R * Real.sinh (2 * t) + Real.cosh (2 * t))
      (𝓝 0) (𝓝 1) := by
    have hc : Continuous (fun t : ℝ ↦ 2 * Real.cosh R * Real.sinh (2 * t) + Real.cosh (2 * t)) :=
      by fun_prop
    simpa using hc.tendsto 0
  have h1_lt_cr₀ : 1 < Real.cosh r₀ := Real.one_lt_cosh.mpr hr₀_pos.ne'
  obtain ⟨δ_r₁, hδ_r₁, hr₁_spec⟩ := Metric.tendsto_nhds_nhds.mp hr₁_lim (Real.cosh r₀ - 1)
    (sub_pos.mpr h1_lt_cr₀)
  set r₁ : ℝ := min (r₀ / 4) (δ_r₁ / 2)
  have hr₁_pos : 0 < r₁ := lt_min (by linarith) (half_pos hδ_r₁)
  have hr₁_cosh : 2 * Real.cosh R * Real.sinh (2 * r₁) + Real.cosh (2 * r₁) < Real.cosh r₀ := by
    have hd := @hr₁_spec r₁ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr₁_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ_r₁))
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).2]
  -- Step 4: Decreasing open thickenings `T_seq n = thickening (min ε_th (1 / (n + 1))) D₀`.
  set δ_vol : ℝ := (1 / 3) * (2 * Real.pi * (Real.cosh r₁ - 1))
  have hδ_vol_pos : 0 < δ_vol := by
    dsimp only [δ_vol]
    exact mul_pos (by norm_num) (mul_pos (by positivity)
      (sub_pos.mpr (Real.one_lt_cosh.mpr hr₁_pos.ne')))
  have hD₀_fin : volume D₀ ≠ ⊤ := hD₀_comp.measure_lt_top.ne
  let T_seq : ℕ → Set ℍ := fun n ↦ Metric.thickening (min ε_th (1 / ((n : ℝ) + 1))) D₀
  have hT_anti : Antitone T_seq := fun m n hmn ↦
    Metric.thickening_mono (min_le_min_left ε_th
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1))) D₀
  have hT_inter : (⋂ n : ℕ, T_seq n) = D₀ := by
    refine Subset.antisymm (fun z hz ↦ ?_)
      (subset_iInter fun n ↦ self_subset_thickening (lt_min hε_th (by positivity)) D₀)
    rw [← hD₀_comp.isClosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨w, hwD, hzw⟩ := Metric.mem_thickening_iff.mp (mem_iInter.mp hz n)
    exact ⟨w, hwD, hzw.trans_le ((min_le_right _ _).trans hn.le)⟩
  have hT0_fin : ∃ n : ℕ, volume (T_seq n) ≠ ⊤ := ⟨0, by
    have hsub0 : T_seq 0 ⊆ Metric.ball i₀ (R + ε_th) := fun z hz ↦ by
      obtain ⟨w, hwD, hzw⟩ := Metric.mem_thickening_iff.mp hz
      rw [mem_ball]
      linarith [mem_ball.mp (hD₀_ball hwD), min_le_left ε_th (1 / ((0 : ℝ) + 1)),
        dist_triangle z w i₀]
    exact ne_top_of_le_ne_top (by
      rw [UpperHalfPlane.volume_ball_eq i₀ (by linarith)]
      exact ENNReal.ofReal_ne_top) (measure_mono hsub0)⟩
  have hT_tend : Tendsto (fun n : ℕ ↦ volume (T_seq n)) atTop (𝓝 (volume D₀)) := by
    rw [← hT_inter]
    exact MeasureTheory.tendsto_measure_iInter_atTop
      (fun _ ↦ isOpen_thickening.measurableSet.nullMeasurableSet) hT_anti hT0_fin
  have hlt_top_add : volume D₀ < volume D₀ + ENNReal.ofReal δ_vol :=
    ENNReal.lt_add_right hD₀_fin (ENNReal.ofReal_pos.mpr hδ_vol_pos).ne'
  obtain ⟨n₀, hn₀⟩ := (hT_tend.eventually (isOpen_Iio.mem_nhds hlt_top_add)).exists
  set U_open : Set ℍ := T_seq n₀
  have hU_open : IsOpen U_open := isOpen_thickening
  have hD₀_sub_U : D₀ ⊆ U_open :=
    self_subset_thickening (lt_min hε_th (by positivity)) D₀
  have hU_sub_th : U_open ⊆ Metric.thickening ε_th D₀ :=
    Metric.thickening_mono (min_le_left _ _) D₀
  set K_out : Set ℍ := closedBall i₀ R \ U_open
  have hK_out_comp : IsCompact K_out := (isCompact_closedBall i₀ R).diff hU_open
  -- Uniform gap `η₁ > 0` separating `K_out` from `P(ρ)`.
  have hη₁_ex : ∃ η₁ > 0, ∀ z ∈ K_out, ∃ x ∈ F₁,
      dist z (ρ₀ x.1 • i₀) + η₁ < dist z i₀ := by
    by_cases hKne : K_out.Nonempty
    · have hF₁_ne : F₁.Nonempty := hF₀_ne.mono Finset.subset_union_left
      obtain ⟨z_m, hz_m, hmax_m⟩ := hK_out_comp.exists_isMaxOn hKne
        ((continuous_finset_inf' F₁ hF₁_ne (fun x z ↦ dist z (ρ₀ x.1 • i₀) - dist z i₀)
          fun x _ ↦ (continuous_id.dist continuous_const).sub
            (continuous_id.dist continuous_const)).continuousOn)
      have hzm_not : z_m ∉ D₀ := fun hzd ↦ hz_m.2 (hD₀_sub_U hzd)
      rw [← hP₀_eq_D₀] at hzm_not
      simp only [Set.mem_ofPred_eq, not_forall, not_le] at hzm_not
      obtain ⟨x_m, hx_m, hlt_m⟩ := hzm_not
      set gap₁ := -(F₁.inf' hF₁_ne fun x ↦ dist z_m (ρ₀ x.1 • i₀) - dist z_m i₀)
      have hgap₁_pos : 0 < gap₁ := by
        have hinf := Finset.inf'_le (fun x : {x : Orientable g 0 // x ≠ 1} ↦
          dist z_m (ρ₀ x.1 • i₀) - dist z_m i₀) hx_m
        dsimp only [gap₁]
        linarith [sub_neg.mpr hlt_m]
      refine ⟨gap₁ / 2, half_pos hgap₁_pos, fun z hz ↦ ?_⟩
      have hle_z := isMaxOn_iff.mp hmax_m z hz
      obtain ⟨x, hx, hinf_z⟩ := Finset.exists_mem_eq_inf' hF₁_ne
        (fun x : {x : Orientable g 0 // x ≠ 1} ↦ dist z (ρ₀ x.1 • i₀) - dist z i₀)
      refine ⟨x, hx, ?_⟩
      dsimp only [gap₁] at hgap₁_pos ⊢
      linarith [hinf_z, hle_z]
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
    | succ m ihm =>
      exact Finset.mem_biUnion.mpr ⟨1, ihm, Finset.mem_image.mpr
        ⟨1, Finset.mem_insert_self _ _, mul_one 1⟩⟩
  set W_fin : Finset (Orientable g 0) := W_step N_len
  set U_rep : Set (Orientable g 0 → PSL(2, ℝ)) :=
    ⋂ x ∈ F₁, {ρ | dist (ρ x.1 • i₀) (ρ₀ x.1 • i₀) < η_pert}
  have hU_rep_open : IsOpen U_rep :=
    F₁.finite_toSet.isOpen_biInter fun x _ ↦ isOpen_lt
      (((_root_.continuous_apply x.1).smul continuous_const).dist continuous_const) continuous_const
  have hρ₀_mem : ρ₀ ∈ U_rep := mem_iInter₂.mpr fun x _ ↦ by simpa using hη_pert_pos
  refine ⟨R, W_fin, U_rep, by linarith, h1_mem_W N_len, hU_rep_open, hρ₀_mem,
    hD₀_ball.trans (Metric.ball_subset_ball (by linarith)), fun S hS_mem ↦ ?_⟩
  set ρ_S : Orientable g 0 → PSL(2, ℝ) := fun x ↦ (S.marking x).1
  have hpert (x : {x : Orientable g 0 // x ≠ 1}) (hx : x ∈ F₁) :
      dist (ρ_S x.1 • i₀) (ρ₀ x.1 • i₀) < η_pert :=
    mem_iInter₂.mp hS_mem x hx
  set P_S : Set ℍ := {z : ℍ | ∀ x ∈ F₁, dist z i₀ ≤ dist z (ρ_S x.1 • i₀)}
  have hDS_sub_PS : dirichletDomain S.group i₀ ⊆ P_S := fun z hz x _ ↦
    mem_dirichletDomain.mp hz (S.marking x.1)
  have hPS_sph : ∀ z ∈ K_sph, ∃ x ∈ F₀, dist z (ρ_S x.1 • i₀) ≤ dist z i₀ - η₀ := by
    intro z hz
    have hle_z := isMaxOn_iff.mp hmax_sp z hz
    obtain ⟨x, hx, hinf_z⟩ := Finset.exists_mem_eq_inf' hF₀_ne
      (fun x : {x : Orientable g 0 // x ≠ 1} ↦ dist z (ρ₀ x.1 • i₀) - dist z i₀)
    have hpx := (hpert x (Finset.mem_union_left _ hx)).trans_le
      ((min_le_left _ _).trans (min_le_left _ _))
    refine ⟨x, hx, ?_⟩
    dsimp only [η₀, gap_sph] at hpx hη₀_pos ⊢
    linarith [hinf_z, hle_z, dist_triangle z (ρ₀ x.1 • i₀) (ρ_S x.1 • i₀),
      dist_comm (ρ_S x.1 • i₀) (ρ₀ x.1 • i₀)]
  have hPS_ball : P_S ⊆ Metric.ball i₀ (R - 1) := fun z hz ↦ by
    rw [mem_ball]
    by_contra hge; push Not at hge
    obtain ⟨σ, hσ0, hσd⟩ := exists_geodesicLine_zero_eq_and_dist_eq i₀ z
    let w' := geodesicLine σ (R - 1)
    have hw'_sph : w' ∈ K_sph := by
      rw [mem_sphere, ← hσ0, dist_geodesicLine, sub_zero, abs_of_pos (by linarith)]
    obtain ⟨x, hxF₀, hwx⟩ := hPS_sph w' hw'_sph
    have hw_le : dist w' i₀ ≤ dist w' (ρ_S x.1 • i₀) :=
      dist_geodesicLine_le_of_dist_end_le (r := R - 1) hσ0 hσd (by linarith)
        (by rw [dist_comm] at hge; exact hge) (hz x (Finset.mem_union_left _ hxF₀))
    linarith
  have hPS_Uopen : P_S ⊆ U_open := fun z hz ↦ by
    have hz_cb : z ∈ closedBall i₀ R :=
      mem_closedBall.mpr ((mem_ball.mp (hPS_ball hz)).le.trans (by linarith))
    by_contra hnotU
    obtain ⟨x, hxF₁, hgap⟩ := hη₁_spec z ⟨hz_cb, hnotU⟩
    have hpx := (hpert x hxF₁).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    linarith [hz x hxF₁, dist_triangle z (ρ₀ x.1 • i₀) (ρ_S x.1 • i₀),
      dist_comm (ρ_S x.1 • i₀) (ρ₀ x.1 • i₀)]
  have := S.isClosed.discrete
  have := S.isClosed.cancelSMul
  set D_S := dirichletDomain S.group i₀
  have hfree_S : i₀ ∈ freeLocus S.group ℍ :=
    (mem_freeLocus S.group ℍ (x := i₀)).mpr
      ((isCancelSMul_iff_stabilizer_eq_bot.mp S.isClosed.cancelSMul) i₀)
  have hF_S := Subgroup.isFundamentalDomain_dirichletDomain S.group hfree_S
  have hfree_0 : i₀ ∈ freeLocus Γ₀ ℍ :=
    (mem_freeLocus Γ₀ ℍ (x := i₀)).mpr
      ((isCancelSMul_iff_stabilizer_eq_bot.mp hΓ₀.cancelSMul) i₀)
  have hF_0 := Subgroup.isFundamentalDomain_dirichletDomain Γ₀ hfree_0
  have hvol_DS_eq_D₀ : volume D_S = volume D₀ := by
    rw [← hF_S.covolume_eq_volume, S.isClosed.covolume_eq, ← hΓ₀.covolume_eq,
      hF_0.covolume_eq_volume]
  have hPS_diff_vol : volume (P_S \ D_S) ≤ ENNReal.ofReal δ_vol := by
    have hPS_le : volume P_S ≤ volume D₀ + ENNReal.ofReal δ_vol :=
      (measure_mono hPS_Uopen).trans hn₀.le
    have hDS_meas : MeasurableSet D_S := (TauCeti.isClosed_dirichletDomain S.group i₀).measurableSet
    have hadd : volume (P_S \ D_S) + volume D₀ ≤ ENNReal.ofReal δ_vol + volume D₀ := by
      have heq := measure_sdiff hDS_sub_PS hDS_meas.nullMeasurableSet (hvol_DS_eq_D₀ ▸ hD₀_fin)
      rw [heq, ← hvol_DS_eq_D₀, tsub_add_cancel_of_le (measure_mono hDS_sub_PS),
        hvol_DS_eq_D₀, add_comm (ENNReal.ofReal δ_vol)]
      exact hPS_le
    exact (ENNReal.add_le_add_iff_right hD₀_fin).mp hadd
  -- Step 5: Every `y ≠ 1` has `r₀ ≤ dist (ρ_S y • I) I`.
  have hy_ge_r₀ (y : Orientable g 0) (hy : y ≠ 1) : r₀ ≤ dist (ρ_S y • i₀) i₀ := by
    by_contra hlt; push Not at hlt
    set q := ρ_S y • i₀
    have hq_pos : 0 < dist i₀ q := dist_pos.mpr fun hfix ↦ hy <| S.marking.injective <| by
      have hs : S.marking y ∈ stabilizer S.group i₀ :=
        mem_stabilizer_iff.mpr (by simpa [Subgroup.smul_def, ρ_S, q] using hfix.symm)
      rw [isCancelSMul_iff_stabilizer_eq_bot.mp S.isClosed.cancelSMul i₀, Subgroup.mem_bot] at hs
      exact hs.trans (map_one S.marking).symm
    obtain ⟨σ₀, hσ₀0, hσ₀d⟩ := exists_geodesicLine_zero_eq_and_dist_eq i₀ q
    set m := geodesicLine σ₀ (dist i₀ q / 2)
    set H₁ := {w ∈ Metric.ball m r₁ | dist w q < dist w i₀}
    have hH₁_sub : H₁ ⊆ P_S \ D_S := by
      rintro w ⟨hw_ball, hw_lt⟩
      refine ⟨fun x hxF₁ ↦ ?_, fun hwD ↦ hw_lt.not_ge (mem_dirichletDomain.mp hwD (S.marking y))⟩
      have hdm : dist m i₀ = dist i₀ q / 2 := by
        conv_lhs => rw [← hσ₀0]
        rw [dist_geodesicLine, sub_zero, abs_of_pos (half_pos hq_pos)]
      have hwI : dist w i₀ < r₀ := by
        have h1 : r₁ ≤ r₀ / 4 := min_le_left _ _
        linarith [mem_ball.mp hw_ball, dist_triangle w m i₀, dist_comm i₀ q]
      have hx0 : 4 * r₀ ≤ dist (ρ₀ x.1 • i₀) i₀ := by
        have h1 : S₀.marking x.1 ≠ 1 := fun h ↦ x.2 (S₀.marking.injective
          (h.trans (map_one _).symm))
        have h2 : systole (mkModuli S₀) ≤ pslTranslationLength (ρ₀ x.1) := by
          rw [systole_mkModuli]
          exact ciInf_le (f := fun γ : {γ : S₀.group // γ ≠ 1} ↦ pslTranslationLength γ.1.1)
            ⟨0, by rintro _ ⟨_, rfl⟩; exact pslTranslationLength_nonneg _⟩
            ⟨S₀.marking x.1, h1⟩
        have hsys_le := h2.trans (pslTranslationLength_le_dist _ i₀)
        have := min_le_left (systole (mkModuli S₀) / 4) 1
        linarith
      have hpx := (hpert x hxF₁).trans_le (min_le_right _ _)
      have hxS : 3 * r₀ < dist (ρ_S x.1 • i₀) i₀ := by
        linarith [dist_triangle (ρ₀ x.1 • i₀) (ρ_S x.1 • i₀) i₀,
          dist_comm (ρ_S x.1 • i₀) (ρ₀ x.1 • i₀)]
      linarith [dist_triangle (ρ_S x.1 • i₀) w i₀, dist_comm w (ρ_S x.1 • i₀)]
    have hvol2 := two_mul_volume_half_ball_midpoint hq_pos hσ₀0 hσ₀d (rad := r₁)
    rw [UpperHalfPlane.volume_ball_eq i₀ hr₁_pos.le] at hvol2
    have hle2 : 2 * volume H₁ ≤ 2 * ENNReal.ofReal δ_vol :=
      by gcongr; exact (measure_mono hH₁_sub).trans hPS_diff_vol
    rw [hvol2, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul zero_le_two] at hle2
    have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two hδ_vol_pos.le)).mp hle2
    dsimp only [δ_vol] at hreal
    nlinarith [mul_pos (by positivity : (0 : ℝ) < 2 * Real.pi)
      (sub_pos.mpr (Real.one_lt_cosh.mpr hr₁_pos.ne'))]
  -- Step 6: Word-length reduction step by `η_step` for every `y ≠ 1`.
  have hword_step (y : Orientable g 0) (hy : y ≠ 1) :
      ∃ x ∈ F₁, dist (ρ_S (x.1⁻¹ * y) • i₀) i₀ ≤ dist (ρ_S y • i₀) i₀ - η_step := by
    set q := ρ_S y • i₀
    set L := dist i₀ q
    have hL_ge : r₀ ≤ L := by dsimp only [L, q]; rw [dist_comm]; exact hy_ge_r₀ y hy
    obtain ⟨σ₀, hσ₀0, hσ₀d⟩ := exists_geodesicLine_zero_eq_and_dist_eq i₀ q
    by_cases hL_big : R - 1 < L
    · let w' := geodesicLine σ₀ (R - 1)
      have hw'_sph : w' ∈ K_sph := by
        rw [mem_sphere, ← hσ₀0, dist_geodesicLine, sub_zero, abs_of_pos (by linarith)]
      obtain ⟨x, hxF₀, hwx⟩ := hPS_sph w' hw'_sph
      refine ⟨x, Finset.mem_union_left _ hxF₀, ?_⟩
      have hd_wq : dist w' q = L - (R - 1) := by
        rw [← hσ₀d, dist_geodesicLine, abs_sub_comm, abs_of_pos (by linarith)]
      have h_id : dist (ρ_S (x.1⁻¹ * y) • i₀) i₀ = dist q (ρ_S x.1 • i₀) := by
        simp only [ρ_S, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul]
        rw [← dist_smul (S.marking x.1).1, smul_inv_smul, dist_comm]
      rw [h_id, show dist (ρ_S y • i₀) i₀ = L from dist_comm q i₀]
      have hwI : dist w' i₀ = R - 1 := mem_sphere.mp hw'_sph
      linarith [min_le_left η₀ (2 * r₁), dist_triangle q w' (ρ_S x.1 • i₀), dist_comm w' q]
    · push Not at hL_big
      set m := geodesicLine σ₀ (L / 2)
      set H₁ := {w ∈ Metric.ball m r₁ | dist w q < dist w i₀}
      have hnot_sub : ¬ (H₁ ⊆ P_S \ D_S) := fun hsub ↦ by
        have hvol2 := two_mul_volume_half_ball_midpoint (hr₀_pos.trans_le hL_ge) hσ₀0 hσ₀d
          (rad := r₁)
        rw [UpperHalfPlane.volume_ball_eq i₀ hr₁_pos.le] at hvol2
        have hle2 : 2 * volume H₁ ≤ 2 * ENNReal.ofReal δ_vol :=
          by gcongr; exact (measure_mono hsub).trans hPS_diff_vol
        rw [hvol2, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul zero_le_two] at hle2
        have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two hδ_vol_pos.le)).mp hle2
        dsimp only [δ_vol] at hreal
        nlinarith [mul_pos (by positivity : (0 : ℝ) < 2 * Real.pi)
          (sub_pos.mpr (Real.one_lt_cosh.mpr hr₁_pos.ne'))]
      have hex_x : ∃ x ∈ F₁, dist m (ρ_S x.1 • i₀) < L / 2 + 2 * r₁ := by
        by_contra hall; push Not at hall
        refine hnot_sub fun w ⟨hw_ball, hw_lt⟩ ↦ ⟨fun x hxF₁ ↦ ?_,
          fun hwD ↦ hw_lt.not_ge (mem_dirichletDomain.mp hwD (S.marking y))⟩
        have hdm : dist m i₀ = L / 2 := by
          conv_lhs => rw [← hσ₀0]
          rw [dist_geodesicLine, sub_zero, abs_of_pos (by linarith)]
        linarith [hall x hxF₁, mem_ball.mp hw_ball, dist_triangle m w (ρ_S x.1 • i₀),
          dist_triangle w m i₀, dist_comm m w]
      obtain ⟨x, hxF₁, hmx⟩ := hex_x
      refine ⟨x, hxF₁, ?_⟩
      set p := ρ_S x.1 • i₀
      have h_id : dist (ρ_S (x.1⁻¹ * y) • i₀) i₀ = dist q p := by
        simp only [ρ_S, p, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul]
        rw [← dist_smul (S.marking x.1).1, smul_inv_smul, dist_comm]
      rw [h_id, show dist (ρ_S y • i₀) i₀ = L from dist_comm q i₀]
      have hmid := cosh_dist_midpoint_identity hσ₀0 hσ₀d p
      have hIp : r₀ ≤ dist i₀ p := by rw [dist_comm]; exact hy_ge_r₀ x.1 x.2
      have h_trig : 2 * Real.cosh (L / 2) * Real.cosh (L / 2 + 2 * r₁) -
          Real.cosh (L - 2 * r₁) =
          2 * Real.sinh L * Real.sinh (2 * r₁) + Real.cosh (2 * r₁) := by
        have hc2 : Real.cosh L = 2 * Real.cosh (L / 2) ^ 2 - 1 := by
          have h1 := Real.cosh_two_mul (L / 2)
          rw [show 2 * (L / 2) = L by ring] at h1
          linear_combination h1 - Real.cosh_sq_sub_sinh_sq (L / 2)
        have hs2 : Real.sinh L = 2 * Real.sinh (L / 2) * Real.cosh (L / 2) := by
          have h := Real.sinh_two_mul (L / 2)
          rwa [show 2 * (L / 2) = L by ring] at h
        rw [Real.cosh_add (L / 2) (2 * r₁), Real.cosh_sub L (2 * r₁), hc2, hs2]
        ring
      have hsinh_L_le : Real.sinh L ≤ Real.cosh L := by
        have h1 : |Real.sinh L| ≤ Real.cosh L :=
          (sq_le_sq₀ (abs_nonneg _) (Real.cosh_pos L).le).mp
            (by rw [sq_abs]; linarith [Real.cosh_sq_sub_sinh_sq L])
        exact (le_abs_self _).trans h1
      have hL_pos : 0 < L := hr₀_pos.trans_le hL_ge
      have hR0 : 0 ≤ R := by linarith [hR_pos]
      have hL_le_R : L ≤ R := hL_big.trans (by linarith)
      have hsinh_le : Real.sinh L ≤ Real.cosh R :=
        hsinh_L_le.trans ((Real.cosh_strictMonoOn.le_iff_le
          (Set.mem_Ici.mpr hL_pos.le) (Set.mem_Ici.mpr hR0)).mpr hL_le_R)
      have hcosh_qp : Real.cosh (dist q p) < Real.cosh (L - 2 * r₁) := by
        have hLr_nn : 0 ≤ L / 2 + 2 * r₁ := by positivity
        have hcm : Real.cosh (dist m p) ≤ Real.cosh (L / 2 + 2 * r₁) :=
          (Real.cosh_strictMonoOn.le_iff_le (Set.mem_Ici.mpr dist_nonneg)
            (Set.mem_Ici.mpr hLr_nn)).mpr hmx.le
        have hcI : Real.cosh r₀ ≤ Real.cosh (dist i₀ p) :=
          (Real.cosh_strictMonoOn.le_iff_le hr₀_pos.le dist_nonneg).mpr hIp
        have hsh2 : 0 < Real.sinh (2 * r₁) := Real.sinh_pos_iff.mpr (by positivity)
        nlinarith [Real.cosh_pos (L / 2)]
      have hL_sub_pos : 0 ≤ L - 2 * r₁ := by
        have := min_le_left (r₀ / 4) (δ_r₁ / 2); linarith
      have hqp_lt : dist q p < L - 2 * r₁ :=
        (Real.cosh_strictMonoOn.lt_iff_lt dist_nonneg hL_sub_pos).mp hcosh_qp
      linarith [min_le_right η₀ (2 * r₁)]
  have hword_gen : ∀ (k : ℕ) (y : Orientable g 0),
      dist (ρ_S y • i₀) i₀ < (k : ℝ) * η_step → y ∈ W_step k := by
    intro k; induction k with
    | zero =>
      intro y hy; rw [Nat.cast_zero, zero_mul] at hy
      exact False.elim (dist_nonneg.not_gt hy)
    | succ k ih =>
      intro y hy
      by_cases hy1 : y = 1
      · subst hy1; exact h1_mem_W (k + 1)
      · obtain ⟨x, hxF₁, hstep⟩ := hword_step y hy1
        have hih := ih (x.1⁻¹ * y) (by push_cast at hy; linarith)
        exact Finset.mem_biUnion.mpr ⟨x.1⁻¹ * y, hih, Finset.mem_image.mpr
          ⟨x.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hxF₁), by group⟩⟩
  refine ⟨subset_inter (hDS_sub_PS.trans (hPS_ball.trans (Metric.ball_subset_ball (by linarith))))
    (hDS_sub_PS.trans (hPS_Uopen.trans hU_sub_th)), fun y hy ↦ hword_gen N_len y ?_⟩
  have hlt_fl : max B_bound 0 / η_step < (N_len : ℝ) := by
    dsimp only [N_len]; push_cast; exact Nat.lt_floor_add_one _
  have := (div_lt_iff₀ hη_step_pos).mp hlt_fl
  linarith [le_max_left B_bound 0]

/-- Openness of the Fricke conjugation quotient yields Moduli-space neighborhoods from
representation neighborhoods. -/
private lemma eventually_moduli_of_fricke_open {g : ℕ} (S₀ : MarkedClosedSurface g)
    {P : ModuliSpace g → Prop} {U_rep : Set (Orientable g 0 → PSL(2, ℝ))}
    (hU_open : IsOpen U_rep) (hρ₀ : (fun x ↦ (S₀.marking x).1) ∈ U_rep)
    (hP : ∀ S : MarkedClosedSurface g, (fun x ↦ (S.marking x).1) ∈ U_rep → P (mkModuli S)) :
    ∀ᶠ T in 𝓝 (mkTeichmuller S₀), P (Quotient.mk _ T) := by
  set π_F : (Orientable g 0 → PSL(2, ℝ)) → Quotient (frickeSetoid g 0) :=
    Quotient.mk (frickeSetoid g 0)
  let frickeMap : TeichmullerSpace g → Quotient (frickeSetoid g 0) :=
    Quotient.lift (fun S ↦ π_F fun x ↦ (S.marking x).1) fun _ _ ⟨σ, _, hm⟩ ↦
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
    change IsOpen (π_F ⁻¹' (π_F '' U_rep))
    rw [hpre]
    exact isOpen_iUnion fun σ ↦ hU_open.preimage <| continuous_pi fun x ↦
      (continuous_const.mul (_root_.continuous_apply x)).mul continuous_const
  have hV_open : IsOpen (frickeMap ⁻¹' (π_F '' U_rep)) := isOpen_induced hπU_open
  have hT₀_mem : mkTeichmuller S₀ ∈ frickeMap ⁻¹' (π_F '' U_rep) :=
    ⟨fun x ↦ (S₀.marking x).1, hρ₀, rfl⟩
  filter_upwards [hV_open.mem_nhds hT₀_mem] with T hT
  induction T using Quotient.inductionOn with | h S =>
  obtain ⟨ρ', hρ', heq⟩ := hT
  obtain ⟨σ, hσ⟩ := Quotient.exact heq
  rcases S.orient with ⟨hg, f, hf, he⟩
  let S' : MarkedClosedSurface g :=
    { group := S.group.map (MulAut.conj σ⁻¹).toMonoidHom
      isClosed := isClosedFuchsianGroup_conj S.isClosed σ⁻¹
      marking := S.marking.trans (conjSubgroupMulEquiv S.group σ⁻¹)
      orient := ⟨hg, f.trans (Homeomorph.smul σ⁻¹),
        hf.trans (isOrientationPreservingHomeomorph_smul σ⁻¹),
        fun γ₀ z ↦ by
          change σ⁻¹ • f ((γ₀ : PSL(2, ℝ)) • z) =
            (σ⁻¹ * (S.marking (hyperbolicSurfaceGroupMulEquiv hg γ₀) : PSL(2, ℝ)) * (σ⁻¹)⁻¹) •
              (σ⁻¹ • f z)
          rw [he γ₀ z, mul_smul, mul_smul, inv_smul_smul]⟩ }
  have hS'_rep : (fun x ↦ (S'.marking x).1) = ρ' := by
    ext x
    have hSx : (S.marking x).1 = σ * ρ' x * σ⁻¹ := hσ x
    change σ⁻¹ * (S.marking x).1 * (σ⁻¹)⁻¹ = ρ' x
    rw [hSx]; group
  have hmod_eq : mkModuli S = mkModuli S' :=
    (mkModuli_eq_mkModuli_iff S S').mpr ⟨σ⁻¹, rfl⟩
  have hp : P (mkModuli S') := hP S' (hS'_rep ▸ hρ')
  rwa [← hmod_eq] at hp

/-- Global continuity of `systole` on `ModuliSpace g`. -/
theorem continuous_systole {g : ℕ} : Continuous (systole : ModuliSpace g → ℝ) := by
  have hcont : Continuous (fun T : TeichmullerSpace g ↦ systole (Quotient.mk _ T)) := by
    refine continuous_iff_continuousAt.mpr fun T₀ ↦ ?_
    induction T₀ using Quotient.inductionOn with | h S₀ =>
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    classical
    obtain ⟨R₁, _, U₁, hR₁_pos, _, hU₁_o, hρ₀_₁, _, hspec₁⟩ :=
      exists_fricke_nhds_dirichlet_and_words S₀ zero_lt_one 0
    obtain ⟨_, W₂, U₂, _, _, hU₂_o, hρ₀_₂, _, hspec₂⟩ :=
      exists_fricke_nhds_dirichlet_and_words S₀ zero_lt_one (2 * R₁ + systole (mkModuli S₀) + 2)
    have := nonempty_ne_one_of_isClosedFuchsianGroup S₀.isClosed
    set δ_tol : ℝ := min (ε / 3) (1 / 2)
    have hδ_tol_pos : 0 < δ_tol := lt_min (by linarith) (by norm_num)
    have hex_min : ∃ γ : {γ : S₀.group // γ ≠ 1},
        pslTranslationLength γ.1.1 < systole (mkModuli S₀) + δ_tol :=
      exists_lt_of_ciInf_lt (by rw [← systole_mkModuli]; linarith)
    obtain ⟨γ_min, hγ_min⟩ := hex_min
    set x_min : Orientable g 0 := S₀.marking.symm γ_min.1
    have hx_min_ne : x_min ≠ 1 := fun h1 ↦ γ_min.2 (by simpa [x_min] using congrArg S₀.marking h1)
    set F_chk : Finset (Orientable g 0) := insert x_min (W₂.erase 1)
    set U_fin : Set (Orientable g 0 → PSL(2, ℝ)) := U₁ ∩ U₂ ∩
      (⋂ y ∈ F_chk, {ρ | |pslTranslationLength (ρ y) -
        pslTranslationLength ((S₀.marking y).1)| < δ_tol})
    have hU_fin_open : IsOpen U_fin := (hU₁_o.inter hU₂_o).inter <|
      F_chk.finite_toSet.isOpen_biInter fun y _ ↦ isOpen_lt
        (continuous_abs.comp ((continuous_pslTranslationLength.comp (_root_.continuous_apply y)).sub
          continuous_const)) continuous_const
    have hρ₀_fin : (fun x ↦ (S₀.marking x).1) ∈ U_fin :=
      ⟨⟨hρ₀_₁, hρ₀_₂⟩, mem_iInter₂.mpr fun y _ ↦ by simpa using hδ_tol_pos⟩
    refine eventually_moduli_of_fricke_open
      (P := fun X ↦ dist (systole X) (systole (mkModuli S₀)) < ε)
      S₀ hU_fin_open hρ₀_fin fun S hS ↦ ?_
    have hS₁ := (hspec₁ S hS.1.1).1
    have hS₂ := (hspec₂ S hS.1.2).2
    have hS_tol (y : Orientable g 0) (hy : y ∈ F_chk) :
        |pslTranslationLength ((S.marking y).1) -
          pslTranslationLength ((S₀.marking y).1)| < δ_tol :=
      mem_iInter₂.mp hS.2 y hy
    have hsys_S_le_xmin : systole (mkModuli S) ≤ pslTranslationLength ((S.marking x_min).1) := by
      have h1 : S.marking x_min ≠ 1 := fun h ↦ hx_min_ne (S.marking.injective
        (h.trans (map_one _).symm))
      rw [systole_mkModuli]
      exact ciInf_le (f := fun γ : {γ : S.group // γ ≠ 1} ↦ pslTranslationLength γ.1.1)
        ⟨0, by rintro _ ⟨_, rfl⟩; exact pslTranslationLength_nonneg _⟩
        ⟨S.marking x_min, h1⟩
    have h_upper : systole (mkModuli S) < systole (mkModuli S₀) + 2 * δ_tol := by
      have ht := (abs_lt.mp (hS_tol x_min (Finset.mem_insert_self _ _))).2
      have hm0 : (S₀.marking x_min).1 = γ_min.1.1 := by simp [x_min]
      rw [hm0] at ht
      linarith
    have := S.isClosed.discrete
    have := nonempty_ne_one_of_isClosedFuchsianGroup S.isClosed
    have hex_S : ∃ γ : {γ : S.group // γ ≠ 1},
        pslTranslationLength γ.1.1 < systole (mkModuli S) + δ_tol :=
      exists_lt_of_ciInf_lt (by rw [← systole_mkModuli]; linarith)
    obtain ⟨γ, hγ⟩ := hex_S
    obtain ⟨σ, s, hs, heq⟩ := exists_eq_conj_dilation_of_isClosedFuchsianGroup S.isClosed γ.2
    have hs_len : s = pslTranslationLength γ.1.1 := by
      rw [heq, pslTranslationLength_conj, pslTranslationLength_dilation, abs_of_pos hs]
    obtain ⟨β, hβ⟩ := exists_smul_mem_dirichletDomain (G := S.group) i₀ (σ • i₀)
    have hw_ball : β.1 • (σ • i₀) ∈ Metric.ball i₀ R₁ := (hS₁ hβ).1
    set γ' : S.group := β * γ.1 * β⁻¹
    have hγ'_ne : γ' ≠ 1 := fun h1 ↦ γ.2 (by
      simpa [γ', mul_assoc] using congrArg (fun u : S.group ↦ β⁻¹ * u * β) h1)
    set y' : Orientable g 0 := S.marking.symm γ'
    have hy'_ne : y' ≠ 1 := fun h1 ↦ hγ'_ne (by simpa [y'] using congrArg S.marking h1)
    have hy'_dist : dist ((S.marking y').1 • i₀) i₀ ≤ 2 * R₁ + systole (mkModuli S₀) + 2 := by
      have hsm : (S.marking y').1 = γ'.1 := by simp [y']
      set w : ℍ := β.1 • (σ • i₀)
      have hdw : dist (γ'.1 • w) w = s := by
        rw [show γ'.1 • w = β.1 • (γ.1.1 • (σ • i₀)) by simp [γ', w, mul_smul],
          dist_smul, heq, mul_smul, mul_smul, inv_smul_smul, dist_smul, pslMk_smul,
          dist_dilation_smul_I, abs_of_pos hs]
      have hd_iw : dist (γ'.1 • i₀) (γ'.1 • w) = dist i₀ w := dist_smul _ _ _
      have hδ_le : δ_tol ≤ 1 / 2 := min_le_right _ _
      rw [hsm]
      linarith [mem_ball.mp hw_ball, dist_comm w i₀,
        dist_triangle (γ'.1 • i₀) (γ'.1 • w) w, dist_triangle (γ'.1 • i₀) w i₀]
    have hy'_mem : y' ∈ F_chk :=
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hy'_ne, hS₂ y' hy'_dist⟩)
    have h_lower : systole (mkModuli S₀) - 2 * δ_tol < systole (mkModuli S) := by
      have ht := (abs_lt.mp (hS_tol y' hy'_mem)).1
      have hlen_y' : pslTranslationLength ((S.marking y').1) = pslTranslationLength γ.1.1 := by
        simp [y', γ']
      have h1_0 : S₀.marking y' ≠ 1 := fun h ↦ hy'_ne (S₀.marking.injective
        (h.trans (map_one _).symm))
      have hsys0_le : systole (mkModuli S₀) ≤ pslTranslationLength ((S₀.marking y').1) := by
        rw [systole_mkModuli]
        exact ciInf_le (f := fun γ : {γ : S₀.group // γ ≠ 1} ↦ pslTranslationLength γ.1.1)
          ⟨0, by rintro _ ⟨_, rfl⟩; exact pslTranslationLength_nonneg _⟩
          ⟨S₀.marking y', h1_0⟩
      linarith
    rw [Real.dist_eq, abs_lt]
    have hδ_eps : 2 * δ_tol < ε := by
      have := min_le_left (ε / 3) (1 / 2); linarith
    exact ⟨by linarith, by linarith⟩
  exact continuous_def.mpr fun U hU ↦ isOpen_coinduced.mpr (hU.preimage hcont)

/-- Global continuity of `surfaceDiam` on `ModuliSpace g`. -/
theorem continuous_surfaceDiam {g : ℕ} : Continuous (surfaceDiam : ModuliSpace g → ℝ) := by
  refine continuous_def.mpr fun U_out hU_out ↦ isOpen_coinduced.mpr (hU_out.preimage ?_)
  refine continuous_iff_continuousAt.mpr fun T₀ ↦ ?_
  induction T₀ using Quotient.inductionOn with | h S₀ =>
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  classical
  have hε6 : 0 < ε / 6 := by positivity
  obtain ⟨R₁, _, U₁, hR₁_pos, _, hU₁_o, hρ₀_₁, hD₀_R₁, hspec₁⟩ :=
    exists_fricke_nhds_dirichlet_and_words S₀ hε6 0
  obtain ⟨_, W₂, U₂, _, h1_W₂, hU₂_o, hρ₀_₂, _, hspec₂⟩ :=
    exists_fricke_nhds_dirichlet_and_words S₀ hε6 (4 * R₁)
  have hW₂_ne : W₂.Nonempty := ⟨1, h1_W₂⟩
  -- Uniform equicontinuity of `(q, z) ↦ q • z` on `{ρ₀ y} × closedBall I R₁` for each `y ∈ W₂`.
  have htube (y : Orientable g 0) : ∃ V : Set PSL(2, ℝ), IsOpen V ∧ (S₀.marking y).1 ∈ V ∧
      ∀ q ∈ V, ∀ z ∈ closedBall i₀ R₁, dist (q • z) ((S₀.marking y).1 • z) < ε / 6 := by
    set W_prod : Set (PSL(2, ℝ) × ℍ) :=
      {p | dist (p.1 • p.2) ((S₀.marking y).1 • p.2) < ε / 6}
    have hW_open : IsOpen W_prod :=
      isOpen_lt ((continuous_fst.smul continuous_snd).dist
        ((continuous_const (y := (S₀.marking y).1)).smul continuous_snd)) continuous_const
    have hsub : ({(S₀.marking y).1} : Set PSL(2, ℝ)) ×ˢ closedBall i₀ R₁ ⊆ W_prod := by
      rintro ⟨_, z⟩ ⟨rfl, _⟩; simpa [W_prod] using hε6
    obtain ⟨V, W_z, hV_o, -, hV_mem, hcb_sub, hVW⟩ :=
      generalized_tube_lemma isCompact_singleton (isCompact_closedBall i₀ R₁) hW_open hsub
    refine ⟨V, hV_o, hV_mem (mem_singleton _), fun q hq z hz ↦ ?_⟩
    exact show (q, z) ∈ W_prod from hVW ⟨hq, hcb_sub hz⟩
  choose V_y hVy_open hVy_mem hVy_dist using htube
  set U_fin : Set (Orientable g 0 → PSL(2, ℝ)) := U₁ ∩ U₂ ∩
    ⋂ y ∈ W₂, (fun ρ ↦ ρ y) ⁻¹' V_y y
  have hU_fin_open : IsOpen U_fin := (hU₁_o.inter hU₂_o).inter <|
    W₂.finite_toSet.isOpen_biInter fun y _ ↦ (hVy_open y).preimage (_root_.continuous_apply y)
  have hρ₀_fin : (fun x ↦ (S₀.marking x).1) ∈ U_fin :=
    ⟨⟨hρ₀_₁, hρ₀_₂⟩, mem_iInter₂.mpr fun y _ ↦ hVy_mem y⟩
  refine eventually_moduli_of_fricke_open
    (P := fun X ↦ dist (surfaceDiam X) (surfaceDiam (mkModuli S₀)) < ε)
    S₀ hU_fin_open hρ₀_fin fun S hS ↦ ?_
  -- Finite-minimum formula for orbital distance on `closedBall I R₁`:
  have horb_eq (S' : MarkedClosedSurface g)
      (hw_S' : ∀ y : Orientable g 0, dist ((S'.marking y).1 • i₀) i₀ ≤ 4 * R₁ → y ∈ W₂)
      (z₁ z₂ : ℍ) (hz₁ : z₁ ∈ closedBall i₀ R₁) (hz₂ : z₂ ∈ closedBall i₀ R₁) :
      PaperLib.MulAction.orbitDist S'.group (Quotient.mk _ z₁) (Quotient.mk _ z₂) =
        W₂.inf' hW₂_ne fun y ↦ dist ((S'.marking y).1 • z₁) z₂ := by
    rw [PaperLib.MulAction.orbitDist_mk]
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' hW₂_ne _ fun y _ ↦ ?_
      exact csInf_le (PaperLib.MulAction.bddBelow_range_dist_smul_left z₁ z₂) ⟨S'.marking y, rfl⟩
    · refine le_csInf (range_nonempty _) ?_
      rintro _ ⟨γ, rfl⟩
      dsimp only
      by_cases hle2R : dist (γ.1 • z₁) z₂ ≤ 2 * R₁
      · have hd4R : dist (γ.1 • i₀) i₀ ≤ 4 * R₁ := by
          have hd_iz : dist (γ.1 • i₀) (γ.1 • z₁) = dist i₀ z₁ := dist_smul _ _ _
          linarith [mem_closedBall.mp hz₁, mem_closedBall.mp hz₂, dist_comm z₁ i₀,
            dist_triangle (γ.1 • i₀) (γ.1 • z₁) z₂, dist_triangle (γ.1 • i₀) z₂ i₀]
        have hyW : S'.marking.symm γ ∈ W₂ := hw_S' (S'.marking.symm γ) (by simpa using hd4R)
        have hinf_le := Finset.inf'_le (fun y ↦ dist ((S'.marking y).1 • z₁) z₂) hyW
        have hmark_eq : (S'.marking (S'.marking.symm γ)).1 = γ.1 := by simp
        rwa [hmark_eq] at hinf_le
      · push Not at hle2R
        have h1_le := Finset.inf'_le (fun y ↦ dist ((S'.marking y).1 • z₁) z₂) h1_W₂
        have h1_eq : dist ((S'.marking 1).1 • z₁) z₂ = dist z₁ z₂ := by simp
        rw [h1_eq] at h1_le
        have htri_z : dist z₁ z₂ ≤ dist z₁ i₀ + dist z₂ i₀ := dist_triangle_right z₁ z₂ i₀
        have hd_eq : dist (γ • z₁) z₂ = dist (γ.1 • z₁) z₂ := rfl
        rw [hd_eq]
        linarith [mem_closedBall.mp hz₁, mem_closedBall.mp hz₂]
  have h_unif (z₁ z₂ : ℍ) (hz₁ : z₁ ∈ closedBall i₀ R₁) (hz₂ : z₂ ∈ closedBall i₀ R₁) :
      |PaperLib.MulAction.orbitDist S.group (Quotient.mk _ z₁) (Quotient.mk _ z₂) -
        PaperLib.MulAction.orbitDist S₀.group (Quotient.mk _ z₁) (Quotient.mk _ z₂)| ≤ ε / 6 := by
    rw [horb_eq S (hspec₂ S hS.1.2).2 z₁ z₂ hz₁ hz₂,
      horb_eq S₀ (hspec₂ S₀ hρ₀_₂).2 z₁ z₂ hz₁ hz₂, abs_sub_le_iff]
    refine ⟨?_, ?_⟩
    · rw [sub_le_comm]
      refine Finset.le_inf' hW₂_ne _ fun y hy ↦ ?_
      have h1 := Finset.inf'_le (fun y' ↦ dist ((S.marking y').1 • z₁) z₂) hy
      have h2 := hVy_dist y ((S.marking y).1) (mem_iInter₂.mp hS.2 y hy) z₁ hz₁
      linarith [dist_triangle ((S.marking y).1 • z₁) ((S₀.marking y).1 • z₁) z₂]
    · rw [sub_le_comm]
      refine Finset.le_inf' hW₂_ne _ fun y hy ↦ ?_
      have h1 := Finset.inf'_le (fun y' ↦ dist ((S₀.marking y').1 • z₁) z₂) hy
      have h2 := hVy_dist y ((S.marking y).1) (mem_iInter₂.mp hS.2 y hy) z₁ hz₁
      linarith [dist_triangle ((S₀.marking y).1 • z₁) ((S.marking y).1 • z₁) z₂,
        dist_comm ((S.marking y).1 • z₁) ((S₀.marking y).1 • z₁)]
  -- Express `surfaceDiam (mkModuli S')` via compactness on `QuotientSurface S'.group`:
  have hdiam_att (S' : MarkedClosedSurface g) :
      (∃ z₁ ∈ dirichletDomain S'.group i₀, ∃ z₂ ∈ dirichletDomain S'.group i₀,
        PaperLib.MulAction.orbitDist S'.group (Quotient.mk _ z₁) (Quotient.mk _ z₂) =
          surfaceDiam (mkModuli S')) ∧
      ∀ z₁ z₂ : ℍ,
        PaperLib.MulAction.orbitDist S'.group (Quotient.mk _ z₁) (Quotient.mk _ z₂) ≤
          surfaceDiam (mkModuli S') := by
    have := S'.isClosed.discrete
    let _ : MetricSpace (QuotientSurface S'.group) := instMetricSpaceQuotientSurface S'.group
    let q_mk : ℍ → QuotientSurface S'.group := Quotient.mk (orbitRel S'.group ℍ)
    have hcomp : IsCompact (Set.univ : Set (QuotientSurface S'.group)) :=
      @isCompact_univ _ _ S'.isClosed.compactQuotient
    obtain ⟨⟨x₁, x₂⟩, -, hmax⟩ := (hcomp.prod hcomp).exists_isMaxOn
      (univ_nonempty.prod univ_nonempty) (continuous_fst.dist continuous_snd).continuousOn
    have hdiam_eq : dist x₁ x₂ = surfaceDiam (mkModuli S') := by
      rw [surfaceDiam_mkModuli]
      exact le_antisymm (dist_le_diam_of_mem hcomp.isBounded (mem_univ _) (mem_univ _))
        (diam_le_of_forall_dist_le dist_nonneg fun a _ b _ ↦ isMaxOn_iff.mp hmax (a, b)
          ⟨mem_univ a, mem_univ b⟩)
    obtain ⟨u₁, rfl⟩ := Quotient.mk_surjective x₁
    obtain ⟨u₂, rfl⟩ := Quotient.mk_surjective x₂
    obtain ⟨γ₁, hγ₁⟩ := exists_smul_mem_dirichletDomain (G := S'.group) i₀ u₁
    obtain ⟨γ₂, hγ₂⟩ := exists_smul_mem_dirichletDomain (G := S'.group) i₀ u₂
    have hq₁ : q_mk (γ₁ • u₁) = q_mk u₁ := Quotient.sound ⟨γ₁, rfl⟩
    have hq₂ : q_mk (γ₂ • u₂) = q_mk u₂ := Quotient.sound ⟨γ₂, rfl⟩
    refine ⟨⟨γ₁ • u₁, hγ₁, γ₂ • u₂, hγ₂, ?_⟩, fun z₁ z₂ ↦ ?_⟩
    · change dist (q_mk (γ₁ • u₁)) (q_mk (γ₂ • u₂)) = _
      rwa [hq₁, hq₂]
    · rw [← hdiam_eq]
      exact isMaxOn_iff.mp hmax (q_mk z₁, q_mk z₂) ⟨mem_univ _, mem_univ _⟩
  obtain ⟨⟨z1_0, hz1_0, z2_0, hz2_0, hd₀_eq⟩, hd₀_ub⟩ := hdiam_att S₀
  obtain ⟨⟨z₁, hz₁, z₂, hz₂, hdS_eq⟩, hdS_ub⟩ := hdiam_att S
  have hz1_0_cb : z1_0 ∈ closedBall i₀ R₁ := ball_subset_closedBall (hD₀_R₁ hz1_0)
  have hz2_0_cb : z2_0 ∈ closedBall i₀ R₁ := ball_subset_closedBall (hD₀_R₁ hz2_0)
  have h_low : surfaceDiam (mkModuli S₀) - ε < surfaceDiam (mkModuli S) := by
    have h1 := hdS_ub z1_0 z2_0
    have h2 := (abs_le.mp (h_unif z1_0 z2_0 hz1_0_cb hz2_0_cb)).1
    linarith
  have hS₁ := (hspec₁ S hS.1.1).1
  obtain ⟨w₁, hw₁D, hzw₁⟩ := Metric.mem_thickening_iff.mp (hS₁ hz₁).2
  obtain ⟨w₂, hw₂D, hzw₂⟩ := Metric.mem_thickening_iff.mp (hS₁ hz₂).2
  have hw₁_cb : w₁ ∈ closedBall i₀ R₁ := ball_subset_closedBall (hD₀_R₁ hw₁D)
  have hw₂_cb : w₂ ∈ closedBall i₀ R₁ := ball_subset_closedBall (hD₀_R₁ hw₂D)
  have h_high : surfaceDiam (mkModuli S) < surfaceDiam (mkModuli S₀) + ε := by
    have htri : PaperLib.MulAction.orbitDist S.group (Quotient.mk _ z₁) (Quotient.mk _ z₂) ≤
        PaperLib.MulAction.orbitDist S.group (Quotient.mk _ z₁) (Quotient.mk _ w₁) +
          PaperLib.MulAction.orbitDist S.group (Quotient.mk _ w₁) (Quotient.mk _ w₂) +
          PaperLib.MulAction.orbitDist S.group (Quotient.mk _ w₂) (Quotient.mk _ z₂) := by
      have ht1 := PaperLib.MulAction.orbitDist_triangle (G := S.group)
        (Quotient.mk _ z₁) (Quotient.mk _ w₂) (Quotient.mk _ z₂)
      have ht2 := PaperLib.MulAction.orbitDist_triangle (G := S.group)
        (Quotient.mk _ z₁) (Quotient.mk _ w₁) (Quotient.mk _ w₂)
      linarith
    have hd_zw₁ : PaperLib.MulAction.orbitDist S.group (Quotient.mk _ z₁) (Quotient.mk _ w₁) <
        ε / 6 :=
      (PaperLib.MulAction.orbitDist_mk_le_dist z₁ w₁).trans_lt hzw₁
    have hd_w₂z : PaperLib.MulAction.orbitDist S.group (Quotient.mk _ w₂) (Quotient.mk _ z₂) <
        ε / 6 :=
      (PaperLib.MulAction.orbitDist_mk_le_dist w₂ z₂).trans_lt (by rwa [dist_comm])
    have h2 := (abs_le.mp (h_unif w₁ w₂ hw₁_cb hw₂_cb)).2
    have h3 := hd₀_ub w₁ w₂
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- The `1`-thick part `ThickModuliSpace g = {X | 1 ≤ systole X}` is closed, hence Borel
measurable in `ModuliSpace g`. -/
theorem measurableSet_thickModuliSpace (g : ℕ) : MeasurableSet (ThickModuliSpace g) :=
  (isClosed_le continuous_const continuous_systole).measurableSet

/-- The `1`-thin part `ThinModuliSpace g = {X | systole X < 1}` is open, hence Borel measurable in
`ModuliSpace g`. -/
theorem measurableSet_thinModuliSpace (g : ℕ) : MeasurableSet (ThinModuliSpace g) :=
  (isOpen_lt continuous_systole continuous_const).measurableSet

/-- Concrete non-vacuity witness on genus `2`: `ThickModuliSpace 2` and `ThinModuliSpace 2` are
disjoint Borel-measurable sets covering `ModuliSpace 2`. -/
theorem witness_measurable_thick_thin_genus_two :
    MeasurableSet (ThickModuliSpace 2) ∧ MeasurableSet (ThinModuliSpace 2) ∧
      ThickModuliSpace 2 ∪ ThinModuliSpace 2 = Set.univ :=
  ⟨measurableSet_thickModuliSpace 2, measurableSet_thinModuliSpace 2,
    thickModuliSpace_union_thinModuliSpace 2⟩

/-- Exact isometric realization of an essential curve `η` on a marked bordered surface `S`
embedded onto `Y.carrier` via `σ` as the unoriented primitive closed geodesic `δ` on `X`. -/
@[expose] def GeodesicSubsurface.IsInducedGeodesicBy {g : ℕ} {X : ModuliSpace g}
    (Y : GeodesicSubsurface X)
    (S : MarkedBorderedSurface Y.subGenus Y.numBoundary Y.boundaryLengths) (σ : PSL(2, ℝ))
    (η : EssentialCurve Y.subGenus Y.numBoundary) (δ : UnorientedPrimitiveGeodesic X) : Prop :=
  IsIsometricCoreEmbedding X Y.carrier S σ ∧
    ∃ (x : {z : Orientable Y.subGenus Y.numBoundary // IsEssentialElement z})
      (a : {γ : moduliGroup X // IsPrimitiveIn γ}) (γ : moduliGroup X),
      Quotient.mk (unorientedConjSetoid _ _) x = η ∧
      Quotient.mk (unorientedPrimitiveSetoid X) (Quotient.mk _ a) = δ ∧
      (σ * (S.marking x.1).1 * σ⁻¹ = γ.1 * a.1.1 * γ.1⁻¹ ∨
       σ * (S.marking x.1).1 * σ⁻¹ = γ.1 * a.1.1⁻¹ * γ.1⁻¹)

/-- Isometric correspondence tying an essential curve `η` on the bordered Teichmüller surface
`T` (representing `Y.completion`) to the unoriented primitive closed geodesic `δ` on `X`. -/
@[expose] def GeodesicSubsurface.IsInducedGeodesic {g : ℕ} {X : ModuliSpace g}
    (Y : GeodesicSubsurface X)
    (T : BorderedTeichmullerSpace Y.subGenus Y.numBoundary Y.boundaryLengths)
    (η : EssentialCurve Y.subGenus Y.numBoundary) (δ : UnorientedPrimitiveGeodesic X) : Prop :=
  ∃ (S : MarkedBorderedSurface Y.subGenus Y.numBoundary Y.boundaryLengths) (σ : PSL(2, ℝ)),
    Quotient.mk (borderedTeichmullerSetoid _ _ _) S = T ∧ Y.IsInducedGeodesicBy S σ η δ

/-- Under standard Lean axioms, any essential curve `η` on `T` isometrically realized as `δ` on `X`
has exact hyperbolic length `curveLength T η = unorientedPrimitiveLength δ`. -/
theorem GeodesicSubsurface.IsInducedGeodesic.curveLength_eq {g : ℕ} {X : ModuliSpace g}
    {Y : GeodesicSubsurface X}
    {T : BorderedTeichmullerSpace Y.subGenus Y.numBoundary Y.boundaryLengths}
    {η : EssentialCurve Y.subGenus Y.numBoundary} {δ : UnorientedPrimitiveGeodesic X}
    (h : Y.IsInducedGeodesic T η δ) :
    curveLength T η = unorientedPrimitiveLength δ := by
  rcases h with ⟨S, σ, hT, _, x, a, γ, hη, hδ, hγ | hγ⟩ <;>
    (rw [← hT, ← hη, ← hδ]
     change pslTranslationLength (S.marking x.1).1 = pslTranslationLength a.1.1
     simpa using congrArg pslTranslationLength hγ)

private lemma isPreconnected_subset_of_disjoint_frontier {α : Type*} [TopologicalSpace α]
    {A B : Set α} (hA : IsPreconnected A) (hBo : IsOpen B) (hinter : (A ∩ B).Nonempty)
    (hdisj : Disjoint A (frontier B)) : A ⊆ B := by
  by_contra hns
  obtain ⟨w, hwA, hwB⟩ := not_subset.mp hns
  have hcov : A ⊆ B ∪ (closure B)ᶜ := fun x hx ↦
    (em (x ∈ B)).imp id fun hxB hxc ↦ disjoint_left.mp hdisj hx ⟨hxc, by rwa [hBo.interior_eq]⟩
  obtain ⟨x₀, hx₀A, hx₀B⟩ := hinter
  rcases hA B (closure B)ᶜ hBo isClosed_closure.isOpen_compl hcov ⟨x₀, hx₀A, hx₀B⟩
      ⟨w, hwA, fun hwc ↦ disjoint_left.mp hdisj hwA ⟨hwc, by rwa [hBo.interior_eq]⟩⟩ with
    ⟨x, -, hxB, hxnc⟩
  exact hxnc (subset_closure hxB)

/-- Uniqueness of the embedded Nielsen core under standard Lean axioms: any two isometric core
embeddings `(S₁, σ₁)` and `(S₂, σ₂)` onto the same nonempty open subsurface `U ⊆ X` have
`moduliGroup X`-conjugate embedded Fuchsian subgroups and translated Nielsen cores. -/
theorem isIsometricCoreEmbedding_group_conj {g g₁ k₁ g₂ k₂ : ℕ}
    {L₁ : Fin k₁ → ℝ} {L₂ : Fin k₂ → ℝ} {X : ModuliSpace g}
    {U : Set (QuotientSurface (moduliGroup X))} (hU : U.Nonempty)
    {S₁ : MarkedBorderedSurface g₁ k₁ L₁} {σ₁ : PSL(2, ℝ)}
    {S₂ : MarkedBorderedSurface g₂ k₂ L₂} {σ₂ : PSL(2, ℝ)}
    (h₁ : IsIsometricCoreEmbedding X U S₁ σ₁) (h₂ : IsIsometricCoreEmbedding X U S₂ σ₂) :
    ∃ γ₀ : moduliGroup X,
      γ₀.1 • (σ₁ • interior S₁.core) = σ₂ • interior S₂.core ∧
      γ₀.1 • (σ₁ • S₁.core) = σ₂ • S₂.core ∧
      S₂.group.map (MulAut.conj σ₂).toMonoidHom =
        (S₁.group.map (MulAut.conj σ₁).toMonoidHom).map (MulAut.conj γ₀.1).toMonoidHom := by
  obtain ⟨u, hu⟩ := hU
  have hu₁ : u ∈ QuotientSurface.mk (moduliGroup X) '' (σ₁ • interior S₁.core) := by
    rw [h₁.2.2.2.2.1]; exact hu
  have hu₂ : u ∈ QuotientSurface.mk (moduliGroup X) '' (σ₂ • interior S₂.core) := by
    rw [h₂.2.2.2.2.1]; exact hu
  rcases hu₁ with ⟨_, ⟨z₁, hz₁, rfl⟩, hq₁⟩
  rcases hu₂ with ⟨_, ⟨z₂, hz₂, rfl⟩, hq₂⟩
  obtain ⟨γ₀, hγ₀⟩ := Quotient.exact (hq₂.trans hq₁.symm)
  change γ₀.1 • (σ₁ • z₁) = σ₂ • z₂ at hγ₀
  let V₁ : Set ℍ := γ₀.1 • (σ₁ • interior S₁.core)
  let V₂ : Set ℍ := σ₂ • interior S₂.core
  have hV₁_open : IsOpen V₁ :=
    (Homeomorph.smul γ₀.1).isOpenMap _ ((Homeomorph.smul σ₁).isOpenMap _ isOpen_interior)
  have hV₂_open : IsOpen V₂ := (Homeomorph.smul σ₂).isOpenMap _ isOpen_interior
  have hV₁_conn : IsPreconnected V₁ :=
    (h₁.2.2.1.image (σ₁ • ·) (continuous_const_smul σ₁).continuousOn).image (γ₀.1 • ·)
      (continuous_const_smul γ₀.1).continuousOn
  have hV₂_conn : IsPreconnected V₂ :=
    h₂.2.2.1.image (σ₂ • ·) (continuous_const_smul σ₂).continuousOn
  have hV₁_sub_U : QuotientSurface.mk (moduliGroup X) '' V₁ ⊆ U := by
    rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
    rw [← h₁.2.2.2.2.1]
    exact ⟨σ₁ • z, ⟨z, hz, rfl⟩, Quotient.sound (s := orbitRel _ _) ⟨γ₀⁻¹, by
      change γ₀.1⁻¹ • (γ₀.1 • (σ₁ • z)) = σ₁ • z; rw [inv_smul_smul]⟩⟩
  have hfr_sub {s : Set ℍ} (hclos : closure (interior s) = s) :
      frontier (interior s) ⊆ frontier s := by
    intro z hz
    refine ⟨subset_closure (hclos ▸ hz.1), ?_⟩
    simpa [interior_interior] using hz.2
  have hV₁_disj : Disjoint V₁ (frontier V₂) := disjoint_left.mpr fun w hw₁ hw₂ ↦ by
    have hhe := (Homeomorph.smul σ₂).image_frontier (interior S₂.core)
    rw [show (Homeomorph.smul σ₂) '' interior S₂.core = V₂ from rfl] at hhe
    rw [← hhe] at hw₂
    rcases hw₂ with ⟨y, hy, rfl⟩
    exact disjoint_left.mp h₂.2.2.2.2.2.2
      ⟨σ₂ • y, ⟨y, hfr_sub h₂.2.2.2.1 hy, rfl⟩, rfl⟩ (hV₁_sub_U ⟨σ₂ • y, hw₁, rfl⟩)
  have hV₂_disj : Disjoint V₂ (frontier V₁) := disjoint_left.mpr fun w hw₂ hw₁ ↦ by
    have hhe1 := (Homeomorph.smul γ₀.1).image_frontier (σ₁ • interior S₁.core)
    have hhe2 := (Homeomorph.smul σ₁).image_frontier (interior S₁.core)
    rw [show (Homeomorph.smul γ₀.1) '' (σ₁ • interior S₁.core) = V₁ from rfl] at hhe1
    rw [← hhe1] at hw₁
    rcases hw₁ with ⟨v, hv, rfl⟩
    rw [show (Homeomorph.smul σ₁) '' interior S₁.core = σ₁ • interior S₁.core from rfl] at hhe2
    rw [← hhe2] at hv
    rcases hv with ⟨y, hy, rfl⟩
    have hqfr : QuotientSurface.mk (moduliGroup X) (γ₀.1 • (σ₁ • y)) ∈
        QuotientSurface.mk (moduliGroup X) '' (σ₁ • frontier S₁.core) :=
      ⟨σ₁ • y, ⟨y, hfr_sub h₁.2.2.2.1 hy, rfl⟩, Quotient.sound (s := orbitRel _ _) ⟨γ₀⁻¹, by
        change γ₀.1⁻¹ • (γ₀.1 • (σ₁ • y)) = σ₁ • y; rw [inv_smul_smul]⟩⟩
    exact disjoint_left.mp h₁.2.2.2.2.2.2 hqfr (h₂.2.2.2.2.1 ▸ ⟨γ₀.1 • (σ₁ • y), hw₂, rfl⟩)
  have hmem_inter : σ₂ • z₂ ∈ V₁ ∩ V₂ :=
    ⟨hγ₀ ▸ ⟨σ₁ • z₁, ⟨z₁, hz₁, rfl⟩, rfl⟩, ⟨z₂, hz₂, rfl⟩⟩
  have hV_eq : V₁ = V₂ := Subset.antisymm
    (isPreconnected_subset_of_disjoint_frontier hV₁_conn hV₂_open ⟨_, hmem_inter⟩ hV₁_disj)
    (isPreconnected_subset_of_disjoint_frontier hV₂_conn hV₁_open ⟨_, hmem_inter.2, hmem_inter.1⟩
      hV₂_disj)
  have hcore_eq : γ₀.1 • (σ₁ • S₁.core) = σ₂ • S₂.core := by
    have hc1 : closure V₁ = γ₀.1 • (σ₁ • S₁.core) := by
      rw [show V₁ = (Homeomorph.smul γ₀.1) '' ((Homeomorph.smul σ₁) '' interior S₁.core) from rfl,
        ← (Homeomorph.smul γ₀.1).image_closure, ← (Homeomorph.smul σ₁).image_closure, h₁.2.2.2.1]
      rfl
    have hc2 : closure V₂ = σ₂ • S₂.core := by
      rw [show V₂ = (Homeomorph.smul σ₂) '' interior S₂.core from rfl,
        ← (Homeomorph.smul σ₂).image_closure, h₂.2.2.2.1]
      rfl
    rw [← hc1, ← hc2, hV_eq]
  refine ⟨γ₀, hV_eq, hcore_eq, ?_⟩
  have hstab {g' k' : ℕ} {L' : Fin k' → ℝ} {S' : MarkedBorderedSurface g' k' L'} {σ' : PSL(2, ℝ)}
      (h' : IsIsometricCoreEmbedding X U S' σ') (δ : moduliGroup X) (z : ℍ)
      (hz : z ∈ interior S'.core) :
      δ.1 ∈ S'.group.map (MulAut.conj σ').toMonoidHom ↔
        δ.1 • (σ' • z) ∈ σ' • interior S'.core := by
    refine ⟨?_, fun hmem ↦ h'.2.2.2.2.2.1 δ z hz hmem⟩
    rintro ⟨g_s, hg_s, hge⟩
    refine ⟨g_s • z, ?_, by
      rw [← hge]
      change σ' • (g_s • z) = (σ' * g_s * σ'⁻¹) • (σ' • z)
      rw [mul_smul, mul_smul, inv_smul_smul]⟩
    have hhi := (Homeomorph.smul g_s).image_interior S'.core
    rw [show (Homeomorph.smul g_s) '' S'.core = S'.core from S'.core_invariant ⟨g_s, hg_s⟩] at hhi
    exact hhi ▸ ⟨z, hz, rfl⟩
  ext a
  constructor
  · intro ha
    have ha_mod : a ∈ moduliGroup X := h₂.2.1 ha
    have hmem2 : a • (σ₂ • z₂) ∈ V₁ := hV_eq ▸ (hstab h₂ ⟨a, ha_mod⟩ z₂ hz₂).mp ha
    rw [← hγ₀] at hmem2
    rcases hmem2 with ⟨w, hw, hwa⟩
    have hmem1 : (γ₀.1⁻¹ * a * γ₀.1) • (σ₁ • z₁) ∈ σ₁ • interior S₁.core := by
      rw [mul_smul, mul_smul, ← hwa, inv_smul_smul]; exact hw
    have hconj_mod : γ₀.1⁻¹ * a * γ₀.1 ∈ moduliGroup X :=
      (moduliGroup X).mul_mem ((moduliGroup X).mul_mem ((moduliGroup X).inv_mem γ₀.2) ha_mod) γ₀.2
    exact ⟨_, (hstab h₁ ⟨_, hconj_mod⟩ z₁ hz₁).mpr hmem1, by simp [MulAut.conj_apply, mul_assoc]⟩
  · rintro ⟨b, hb, rfl⟩
    have hb_mod : b ∈ moduliGroup X := h₁.2.1 hb
    have hmem1 : b • (σ₁ • z₁) ∈ σ₁ • interior S₁.core := (hstab h₁ ⟨b, hb_mod⟩ z₁ hz₁).mp hb
    have hmem2 : (γ₀.1 * b * γ₀.1⁻¹) • (σ₂ • z₂) ∈ V₂ := by
      rw [← hV_eq, ← hγ₀, mul_smul, mul_smul, inv_smul_smul]
      exact ⟨b • (σ₁ • z₁), hmem1, rfl⟩
    have hconj_mod : γ₀.1 * b * γ₀.1⁻¹ ∈ moduliGroup X :=
      (moduliGroup X).mul_mem ((moduliGroup X).mul_mem γ₀.2 hb_mod) ((moduliGroup X).inv_mem γ₀.2)
    exact (hstab h₂ ⟨_, hconj_mod⟩ z₂ hz₂).mpr hmem2

/-- Under standard Lean axioms, if `η` is realized as a simple unoriented geodesic `δ` via
`Y.IsInducedGeodesic T η δ`, then `η` is a simple essential curve (hence cannot be filling). -/
theorem GeodesicSubsurface.IsInducedGeodesic.isSimpleEssentialCurve {g : ℕ} {X : ModuliSpace g}
    {Y : GeodesicSubsurface X}
    {T : BorderedTeichmullerSpace Y.subGenus Y.numBoundary Y.boundaryLengths}
    {η : EssentialCurve Y.subGenus Y.numBoundary} {δ : UnorientedPrimitiveGeodesic X}
    (h : Y.IsInducedGeodesic T η δ) (hsimp : IsSimpleUnoriented δ) :
    IsSimpleEssentialCurve Y.subGenus Y.numBoundary η := by
  rcases h with ⟨S, σ, -, hS, x, a, γ, hη, hδ, hγ⟩
  refine ⟨Y.boundaryLengths, S, ?_⟩
  rw [← hη]
  rw [← hδ] at hsimp
  intro d
  have hax : σ • pslAxis (S.marking x.1).1 = γ.1 • pslAxis a.1.1 := by
    rw [← pslAxis_conj σ]; rcases hγ with hγ | hγ <;> simp [hγ]
  let d' : moduliGroup X := ⟨σ * d.1 * σ⁻¹, hS.2.1 ⟨d.1, d.2, rfl⟩⟩
  have hsimp' : ∀ g' : moduliGroup X, g'.1 • pslAxis a.1.1 = pslAxis a.1.1 ∨
      Disjoint (g'.1 • pslAxis a.1.1) (pslAxis a.1.1) := hsimp
  rcases hsimp' (γ⁻¹ * d' * γ) with heq | hdisj
  · left
    have h1 : d'.1 • (γ.1 • pslAxis a.1.1) = γ.1 • pslAxis a.1.1 := by
      simpa [d', Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, smul_inv_smul] using
        congrArg (γ.1 • ·) heq
    rw [← hax] at h1
    simpa [d', mul_smul, inv_smul_smul] using congrArg (σ⁻¹ • ·) h1
  · right
    refine disjoint_left.mpr fun z ⟨w, hw, hzw⟩ hz ↦ ?_
    have hw_mem : σ • w ∈ γ.1 • pslAxis a.1.1 := hax ▸ ⟨w, hw, rfl⟩
    have hz_mem : σ • z ∈ γ.1 • pslAxis a.1.1 := hax ▸ ⟨z, hz, rfl⟩
    rcases hw_mem with ⟨u, hu, hwu⟩
    rcases hz_mem with ⟨v, hv, hzv⟩
    have h1 : γ.1⁻¹ • (σ • z) ∈ (γ⁻¹ * d' * γ : moduliGroup X).1 • pslAxis a.1.1 := by
      refine ⟨u, hu, ?_⟩
      have hdz : σ • z = d'.1 • (σ • w) := by
        rw [← hzw]; change σ • (d.1 • w) = (σ * d.1 * σ⁻¹) • (σ • w)
        rw [mul_smul, mul_smul, inv_smul_smul]
      rw [hdz, ← hwu]; simp [Subgroup.coe_mul, mul_smul]
    exact disjoint_left.mp hdisj h1 (by rwa [← hzv, inv_smul_smul])

/-- Under standard Lean axioms, every closed hyperbolic surface `X : ModuliSpace g` admits at least
one unoriented primitive closed geodesic. -/
theorem exists_unorientedPrimitiveGeodesic {g : ℕ} (X : ModuliSpace g) :
    Nonempty (UnorientedPrimitiveGeodesic X) := by
  classical
  obtain ⟨⟨a, ha⟩⟩ := nonempty_ne_one_of_isClosedFuchsianGroup (moduliIsClosed X)
  let N : ℕ := Nat.floor (pslTranslationLength a.1 / systole X)
  let P : ℕ → Prop := fun k ↦ ∃ b : moduliGroup X, 1 ≤ k ∧ a = b ^ k
  have hbd : ∀ k : ℕ, P k → k ≤ N := by
    rintro k ⟨b, hk, rfl⟩
    have hb : b ≠ 1 := fun h1 ↦ ha (by simp [h1])
    obtain ⟨σ, s, hs, hσ⟩ := exists_eq_conj_dilation_of_isClosedFuchsianGroup (moduliIsClosed X) hb
    have hlen_b : systole X ≤ s := by
      have := systole_le_pslTranslationLength X hb
      rwa [hσ, pslTranslationLength_conj, pslTranslationLength_dilation, abs_of_pos hs] at this
    have hlen_pow : pslTranslationLength (b ^ k : moduliGroup X).1 = (k : ℝ) * s := by
      have hcoe : ((b ^ k : moduliGroup X) : PSL(2, ℝ)) = (σ * ↑(dilation s) * σ⁻¹) ^ (k : ℤ) := by
        rw [Subgroup.coe_pow, hσ, zpow_natCast]
      rw [hcoe, pslTranslationLength_zpow_conj_dilation, abs_of_pos hs,
        abs_of_nonneg (by positivity)]
      simp
    refine Nat.le_floor ((le_div_iff₀ (systole_pos X)).mpr ?_)
    rw [hlen_pow]
    exact mul_le_mul_of_nonneg_left hlen_b (Nat.cast_nonneg k)
  let m : ℕ := Nat.findGreatest P N
  have h1_le : 1 ≤ N := hbd 1 ⟨a, le_rfl, (pow_one a).symm⟩
  have hmP : P m := Nat.findGreatest_spec h1_le ⟨a, le_rfl, (pow_one a).symm⟩
  obtain ⟨b, hm1, hbm⟩ := hmP
  have hb_prim : IsPrimitiveIn b := by
    refine ⟨fun h1 ↦ ha (by simp [hbm, h1]), fun d r hr hbd' ↦ ?_⟩
    have hPrm : P (r * m) := ⟨d, by nlinarith, by rw [hbm, hbd', ← pow_mul]⟩
    have hle : r * m ≤ m := Nat.le_findGreatest (hbd (r * m) hPrm) hPrm
    nlinarith
  exact ⟨Quotient.mk (unorientedPrimitiveSetoid X) (Quotient.mk _ ⟨b, hb_prim⟩)⟩

/-- Under standard Lean axioms, the whole-surface marked bordered surface embeds isometrically onto
`Set.univ` inside `X : ModuliSpace g` with shift `1`. -/
theorem isIsometricCoreEmbedding_univ {g : ℕ} (X : ModuliSpace g) :
    IsIsometricCoreEmbedding X Set.univ (closedToBorderedMarked (moduliMarkedRep X)) 1 := by
  have _ : ConnectedSpace ℍ :=
    UpperHalfPlane.fermiCoordHomeomorph.surjective.connectedSpace
      UpperHalfPlane.fermiCoordHomeomorph.continuous
  refine ⟨fun i ↦ i.elim0,
    fun _ ⟨a, ha, h⟩ ↦ by rw [← h]; simpa using (show a ∈ moduliGroup X from ha),
    by
      change IsPreconnected (interior (Set.univ : Set ℍ))
      rw [interior_univ]
      exact isPreconnected_univ,
    by change closure (interior (Set.univ : Set ℍ)) = Set.univ; simp,
    ?_,
    fun γ _ _ _ ↦ ⟨γ.1, γ.2, by simp⟩,
    by
      change Disjoint
        (QuotientSurface.mk (moduliGroup X) '' ((1 : PSL(2, ℝ)) • frontier (Set.univ : Set ℍ)))
        Set.univ
      simp [frontier_univ]⟩
  ext q
  change q ∈ QuotientSurface.mk (moduliGroup X) ''
      ((1 : PSL(2, ℝ)) • interior (Set.univ : Set ℍ)) ↔
    q ∈ Set.univ
  simp only [interior_univ, Set.mem_image, Set.mem_univ, iff_true]
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective q
  exact ⟨z, ⟨z, trivial, by simp⟩, rfl⟩

/-- Under standard Lean axioms, on any geodesic subsurface `Y : GeodesicSubsurface X` whose carrier
is the entire closed surface `Set.univ`, every unoriented primitive closed geodesic `δ` on `X` is
isometrically realized by some essential curve `η` on `Quotient.out Y.completion`. -/
theorem GeodesicSubsurface.exists_inducedGeodesic_of_carrier_eq_univ {g : ℕ} {X : ModuliSpace g}
    (Y : GeodesicSubsurface X) (hU : Y.carrier = Set.univ) (δ : UnorientedPrimitiveGeodesic X) :
    Y.numBoundary = 0 ∧
      ∃ η : EssentialCurve Y.subGenus Y.numBoundary,
        Y.IsInducedGeodesic (Quotient.out Y.completion) η δ := by
  have hEmb : IsIsometricCoreEmbedding X Y.carrier
      (closedToBorderedMarked (moduliMarkedRep X)) 1 := hU ▸ isIsometricCoreEmbedding_univ X
  obtain ⟨S₁, hS₁_out, hS₁_emb⟩ := Y.exists_isIsometricCoreEmbedding_out_completion
  obtain ⟨γ₀, -, -, hgrp_eq⟩ :=
    isIsometricCoreEmbedding_group_conj (hU ▸ Set.univ_nonempty) hEmb hS₁_emb
  have hS₁_grp : S₁.group.map (MulAut.conj Y.embeddingShift).toMonoidHom = moduliGroup X := by
    rw [hgrp_eq]
    ext a
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, one_mul, inv_one,
      mul_one]
    exact ⟨fun ⟨_, ⟨b, hb, rfl⟩, hba⟩ ↦ hba ▸ (moduliGroup X).mul_mem
      ((moduliGroup X).mul_mem γ₀.2 hb) ((moduliGroup X).inv_mem γ₀.2),
      fun ha ↦ ⟨γ₀.1⁻¹ * a * γ₀.1, ⟨_, (moduliGroup X).mul_mem
        ((moduliGroup X).mul_mem ((moduliGroup X).inv_mem γ₀.2) ha) γ₀.2, rfl⟩, by group⟩⟩
  have hk0 : Y.numBoundary = 0 := by
    have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot (le_refl (0 : ℝ))
    obtain ⟨ε, hε⟩ := Y.eventually_ncard_collar_components.exists
    have : IsEmpty (ConnectedComponents {x : QuotientSurface (moduliGroup X) //
        x ∈ Y.carrier ∧ ∃ y ∈ frontier Y.carrier, dist x y < ε}) :=
      ⟨fun c ↦ Quotient.inductionOn c fun ⟨_, _, _, hy, _⟩ ↦ by
        rw [hU, frontier_univ] at hy; exact hy⟩
    simp only [Set.univ_eq_empty_iff.mpr ‹_›, Set.ncard_empty] at hε
    exact hε.symm
  obtain ⟨p, hp⟩ := Quotient.mk_surjective δ
  obtain ⟨a, ha⟩ := Quotient.mk_surjective p
  have ha_mem : a.1.1 ∈ S₁.group.map (MulAut.conj Y.embeddingShift).toMonoidHom :=
    hS₁_grp.symm ▸ a.1.2
  rcases ha_mem with ⟨g_s, hg_s, hg_eq⟩
  let x₀ : Orientable Y.subGenus Y.numBoundary := S₁.marking.symm ⟨g_s, hg_s⟩
  have hx₀_ess : IsEssentialElement x₀ := by
    refine ⟨fun h1 ↦ a.2.1 (Subtype.ext ?_), fun ⟨i, _⟩ ↦ (Nat.not_lt_zero i.1 (hk0 ▸ i.2)).elim⟩
    have hg1 : g_s = 1 := by
      have := congrArg (fun u ↦ (S₁.marking u).1) h1
      simpa [x₀] using this
    simpa [hg1] using hg_eq.symm
  exact ⟨hk0, Quotient.mk (unorientedConjSetoid _ _) ⟨x₀, hx₀_ess⟩,
    S₁, Y.embeddingShift, hS₁_out, hS₁_emb, ⟨x₀, hx₀_ess⟩, a, 1, rfl, by rw [ha, hp],
    Or.inl (by simpa [x₀] using hg_eq)⟩

end WeilPetersson
