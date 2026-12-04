module

public import PaperLib.Geometry.Convex.CentroaffineSupport.LocalBrunnMinkowski

import TauCeti.Geometry.Manifold.Instances.Sphere

/-!
# Equality Characterization and Poincaré Bound for the Local Brunn–Minkowski Inequality

This module establishes the equality characterization of the centroaffine local Brunn–Minkowski
inequality on $\mathbb{S}^n \subset \mathbb{R}^{n+1}$ ($n \ge 1$),
  the resulting gradient-to-Laplacian
Poincaré bound, and an explicit equality witness on `EuclideanSpace ℝ (Fin 3)`:

- **Equality characterization**:
  `ConvexBody.localBrunnMinkowski_sphere_eq_iff` (and centered form
  `ConvexBody.localBrunnMinkowski_sphere_eq_iff_of_integral_eq_zero`): for $f \in
    C^2(\mathbb{S}^n)$,
  equality holds if and only if $f(x) = c + h_K(x)^{-1}\langle x, w\rangle$ for some
  $c \in \mathbb{R}$ and $w \in \mathbb{R}^{n+1}$.
- **Gradient-to-Laplacian Poincaré inequality**:
  `ConvexBody.localBrunnMinkowski_grad_le_laplacian_sq`: for $f \in C^2(\mathbb{S}^n)$,
  $$n \int_{\mathbb{S}^n} \mathcal{E}_K(f, f)(x)\,\mathrm{d}V_K(x) \le
    \int_{\mathbb{S}^n} \bigl(L_K f(x)\bigr)^2\,\mathrm{d}V_K(x).$$
- **Concrete equality witness**: `ConvexBody.localBrunnMinkowski_unitBall_fin_three_eq`.

## Main declarations

- `ConvexBody.localBrunnMinkowski_sphere_eq_iff`
- `ConvexBody.localBrunnMinkowski_sphere_eq_iff_of_integral_eq_zero`
- `ConvexBody.localBrunnMinkowski_grad_le_laplacian_sq`
- `ConvexBody.localBrunnMinkowski_unitBall_fin_three_eq`
-/

public section
noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped BigOperators ContDiff ENNReal Gradient Manifold Matrix Pointwise RealInnerProductSpace

namespace ConvexBody
section LocalBrunnMinkowskiEquality

private lemma sphere_val_ne_zero {E : Type*} [NormedAddCommGroup E] (u : Metric.sphere (0 : E) 1) :
    (u : E) ≠ 0 := fun h0 ↦ by
  have := norm_eq_of_mem_sphere u; rw [h0, norm_zero] at this; norm_num at this

private lemma sphere_compactSpace {E : Type*} [NormedAddCommGroup E] [ProperSpace E] :
    CompactSpace (Metric.sphere (0 : E) 1) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)

private lemma integrable_of_continuous_sphere {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MeasurableSpace (Metric.sphere (0 : E) 1)] [OpensMeasurableSpace (Metric.sphere (0 : E) 1)]
    (μ : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure μ]
    {f : Metric.sphere (0 : E) 1 → ℝ} (hf : Continuous f) : Integrable f μ :=
  let _ : CompactSpace (Metric.sphere (0 : E) 1) := sphere_compactSpace
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma eq_const_of_fderiv_eq_zero_on_compl_zero {n : ℕ} (hn : 1 ≤ n)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hG_diff : ContDiffOn ℝ 1 G ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hG_zero : ∀ z : EuclideanSpace ℝ (Fin (n + 1)), z ≠ 0 → fderiv ℝ G z = 0)
    {z₁ z₂ : EuclideanSpace ℝ (Fin (n + 1))} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    G z₁ = G z₂ := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  have hseg_const (u v : E) (hseg : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • u + t • v ≠ 0) : G u = G v := by
    let γ : ℝ → E := fun t ↦ (1 - t) • u + t • v
    have hγ_diff : Differentiable ℝ γ :=
      (((differentiable_const (1 : ℝ)).sub differentiable_id).smul_const u).add
        (differentiable_id.smul_const v)
    have hGd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : DifferentiableAt ℝ G (γ t) :=
      (hG_diff.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds (hseg t ht))).differentiableAt
        one_ne_zero
    simpa [γ] using (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (fun t ht ↦ ((hGd t ht).comp t (hγ_diff t)).differentiableWithinAt)
      (fun t ht ↦ by
        rw [((hGd t ht).comp t (hγ_diff t)).fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht),
          fderiv_comp t (hGd t ht) (hγ_diff t), hG_zero (γ t) (hseg t ht),
          ContinuousLinearMap.zero_comp])
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  by_cases havoid : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • z₁ + t • z₂ ≠ 0
  · exact hseg_const z₁ z₂ havoid
  · push Not at havoid; obtain ⟨t₀, ht₀, h0_eq⟩ := havoid
    have ht₀_ne0 : t₀ ≠ 0 := fun h ↦ hz₁ (by simpa [h] using h0_eq)
    have hfin_pos : 0 < Module.finrank ℝ (ℝ ∙ z₁)ᗮ := by
      have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ z₁)
      rw [finrank_span_singleton hz₁, finrank_euclideanSpace_fin] at h1; omega
    have _ : Nontrivial (ℝ ∙ z₁)ᗮ := Module.finrank_pos_iff.mp hfin_pos
    obtain ⟨v₀, hv₀_ne⟩ := exists_ne (0 : (ℝ ∙ z₁)ᗮ)
    have horth₁ : ⟪z₁, (v₀ : E)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp v₀.2
    have horth₂ : ⟪z₂, (v₀ : E)⟫ = 0 := by
      have hin := congrArg (fun z ↦ ⟪z, (v₀ : E)⟫) h0_eq
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, horth₁, mul_zero, zero_add,
        inner_zero_left] at hin
      exact (mul_eq_zero.mp hin).resolve_left ht₀_ne0
    have horth_avoid {z : E} (hz : z ≠ 0) (horth : ⟪z, (v₀ : E)⟫ = 0) :
        ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • z + t • (v₀ : E) ≠ 0 := fun t _ heq ↦ by
      have hin := congrArg (fun y ↦ ⟪y, (v₀ : E)⟫) heq
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, horth, mul_zero, zero_add,
        inner_zero_left] at hin
      have ht0 := (mul_eq_zero.mp hin).resolve_right
        (inner_self_ne_zero.mpr (Subtype.coe_ne_coe.mpr hv₀_ne))
      exact hz (by simpa [ht0] using heq)
    exact (hseg_const z₁ (v₀ : E) (horth_avoid hz₁ horth₁)).trans
      (hseg_const (v₀ : E) z₂ fun t ht ↦ by
        have h := horth_avoid hz₂ horth₂ (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        rwa [sub_sub_cancel, add_comm] at h)

private lemma homogC2Submodule_of_div_innerSupportFun {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (H : homogC2Submodule (n + 1)) :
    let E := EuclideanSpace ℝ (Fin (n + 1))
    let S := Metric.sphere (0 : E) 1
    let φ : S → ℝ := fun x ↦ (K.innerSupportFun (x : E))⁻¹ * H.1 (x : E)
    ContMDiff (𝓡 n) 𝓘(ℝ) 2 φ ∧
      ∀ z : E, z ≠ 0 → K.innerSupportFun z * Metric.sphereZeroHomogExt φ z = H.1 z := by
  intro E S φ
  let _ : Fact (Module.finrank ℝ E = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hK_diff : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set E) := (isC2Plus_iff.mp hK).1
  obtain ⟨hH_diff, hH_hom⟩ := mem_homogC2Submodule_iff.mp H.2
  have hh_pos (z : E) (hz : z ≠ 0) : 0 < K.innerSupportFun z :=
    (K.innerSupportFun_pos_iff h0).mpr hz
  have hext (z : E) (hz : z ≠ 0) :
      Metric.sphereZeroHomogExt φ z = (K.innerSupportFun z)⁻¹ * H.1 z := by
    rw [Metric.sphereZeroHomogExt_of_ne_zero hz]; dsimp only [φ]
    have hnz := norm_pos_iff.mpr hz
    rw [K.innerSupportFun_smul_of_nonneg z (inv_nonneg.mpr hnz.le),
      hH_hom z ‖z‖⁻¹ (inv_nonneg.mpr hnz.le), mul_inv]
    field_simp [hnz.ne', (hh_pos z hz).ne']
  have hcont : ContDiffOn ℝ 2 (Metric.sphereZeroHomogExt φ) ({0}ᶜ : Set E) :=
    ((hK_diff.inv fun z hz ↦ (hh_pos z hz).ne').mul hH_diff).congr hext
  exact ⟨Metric.contMDiff_sphere_iff_contDiffOn_sphereZeroHomogExt.mpr hcont, fun z hz ↦ by
    rw [hext z hz, ← mul_assoc, mul_inv_cancel₀ (hh_pos z hz).ne', one_mul]⟩

private def mulHomogC2 {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) : homogC2Submodule (n + 1) :=
  ⟨fun z ↦ K.innerSupportFun z * Metric.sphereZeroHomogExt f z,
    mem_homogC2Submodule_iff.mpr ⟨supportMul_contDiffOn hK hf, supportMul_homog K f⟩⟩

private lemma eq_zero_of_quadratic_nonpos {q₁₁ q₁₂ q₂₁ q₂₂ : ℝ} (hq₁₁ : 0 < q₁₁)
    (hquad : ∀ s : ℝ, 2 * s * (q₁₂ * q₁₁) + s ^ 2 * (q₂₂ * q₁₁ - q₂₁ ^ 2) ≤ 0) :
    q₁₂ = 0 := by
  set a := q₁₂ * q₁₁; set b := q₂₂ * q₁₁ - q₂₁ ^ 2
  have ha0 : a = 0 := by
    by_contra hne
    let m := min 1 (|a| / (|b| + 1))
    have hm_pos : 0 < m := lt_min zero_lt_one (div_pos (abs_pos.mpr hne) (by positivity))
    have hm_leb : m * |b| ≤ |a| := by
      calc m * |b| ≤ (|a| / (|b| + 1)) * (|b| + 1) :=
            mul_le_mul (min_le_right _ _) (by linarith) (abs_nonneg _) (by positivity)
        _ = |a| := div_mul_cancel₀ |a| (by positivity)
    let s := (a / |a|) * m
    have hs_abs : |s| = m := by
      dsimp only [s]; rw [abs_mul, abs_div, abs_abs, div_self (abs_ne_zero.mpr hne), one_mul,
        abs_of_pos hm_pos]
    have hsa : s * a = m * |a| := by
      dsimp only [s]; rw [mul_right_comm, div_mul_eq_mul_div, ← abs_mul_abs_self,
        mul_div_cancel_right₀ _ (abs_ne_zero.mpr hne), mul_comm]
    have hsb : |s ^ 2 * b| ≤ m * |a| := by
      rw [abs_mul, abs_pow, hs_abs, sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left hm_leb hm_pos.le
    have hpos : 0 < 2 * s * a + s ^ 2 * b := by
      have h1 := (abs_le.mp hsb).1
      linarith [show 2 * s * a = 2 * (m * |a|) by linarith [hsa],
        mul_pos hm_pos (abs_pos.mpr hne)]
    linarith [hquad s]
  exact (mul_eq_zero.mp ha0).resolve_right hq₁₁.ne'

private lemma eq_zero_of_integral_mul_homogC2_eq_zero {n : ℕ}
    {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hw_cont : Continuous w)
    (hw_orth : ∀ H : homogC2Submodule (n + 1),
      ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        H.1 (x : EuclideanSpace ℝ (Fin (n + 1))) * w x ∂(volume : Measure _).toSphere = 0) :
    ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, w x = 0 := by
  let E := EuclideanSpace ℝ (Fin (n + 1)); let S := Metric.sphere (0 : E) 1
  let σ : Measure S := (volume : Measure E).toSphere; have : CompactSpace S := sphere_compactSpace
  have hw_sq_int : ∫ x : S, w x ^ 2 ∂σ = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (integral_nonneg fun x ↦ sq_nonneg (w x))
    obtain ⟨Mw, hMw⟩ := isCompact_univ.exists_bound_of_continuousOn hw_cont.continuousOn
    let M := (max Mw 0 + 1) * (σ.real Set.univ + 1)
    obtain ⟨_, ⟨H, rfl⟩, hH_ball⟩ := Metric.mem_closure_iff.mp
      (dense_range_homogC2RestrictSphere (n + 1) ⟨w, hw_cont⟩) (ε / M)
      (div_pos hε (by positivity))
    rw [ContinuousMap.dist_lt_iff (div_pos hε (by positivity))] at hH_ball
    have hsub : ∫ x : S, w x ^ 2 ∂σ = ∫ x : S, (w x - H.1 (x : E)) * w x ∂σ := by
      have hrew : (fun x : S ↦ (w x - H.1 (x : E)) * w x) =
          fun x : S ↦ w x ^ 2 - H.1 (x : E) * w x := by funext x; ring
      have hH_cont : Continuous fun x : S ↦ H.1 (x : E) :=
        (homogC2RestrictSphere (n + 1) H).continuous.congr fun x ↦ homogC2RestrictSphere_apply H x
      rw [hrew, integral_sub (f := fun x : S ↦ w x ^ 2) (g := fun x : S ↦ H.1 (x : E) * w x)
        (integrable_of_continuous_sphere _ (hw_cont.pow 2))
        (integrable_of_continuous_sphere _ (hH_cont.mul hw_cont)),
        hw_orth H, sub_zero]
    rw [hsub, zero_add]
    refine (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
      ((norm_integral_le_of_norm_le_const (C := (ε / M) * max Mw 0)
        (ae_of_all _ fun x ↦ ?_)).trans ?_))
    · rw [Real.norm_eq_abs, abs_mul]
      have hd : |w x - H.1 (x : E)| ≤ ε / M := by
        rw [← Real.dist_eq]; have hx := hH_ball x
        rw [homogC2RestrictSphere_apply] at hx; exact hx.le
      have hb : |w x| ≤ max Mw 0 :=
        (Real.norm_eq_abs _ ▸ hMw x (Set.mem_univ x)).trans (le_max_left Mw 0)
      exact mul_le_mul hd hb (abs_nonneg _) (by positivity)
    · calc (ε / M) * (max Mw 0) * σ.real Set.univ
          ≤ (ε / M) * M := by
            rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            dsimp only [M]
            nlinarith [le_max_right Mw 0, measureReal_nonneg (μ := σ) (s := Set.univ)]
        _ = ε := div_mul_cancel₀ ε (by positivity)
  have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (w x))
    (integrable_of_continuous_sphere _ (hw_cont.pow 2))).mp hw_sq_int
  have heq0 : (fun x : S ↦ w x ^ 2) = 0 :=
    ((hw_cont.pow 2).ae_eq_iff_eq (μ := σ) continuous_zero).mp hae
  exact fun x ↦ sq_eq_zero_iff.mp (congrFun heq0 x)

private lemma volume_pert_sub_div_sq_eq {n : ℕ} (hn : 1 ≤ n)
    (K L₁ L₂ Kt : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (Hg : homogC2Submodule (n + 1)) (hHg_sub : Hg.1 = L₁.innerSupportFun - L₂.innerSupportFun)
    (hfirst_eq :
      Convex.mixedVolumePair 1 (L₁ : Set (EuclideanSpace ℝ (Fin (n + 1))))
          (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
        Convex.mixedVolumePair 1 (L₂ : Set (EuclideanSpace ℝ (Fin (n + 1))))
          (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hKt_supp : Kt.innerSupportFun = K.innerSupportFun + t • Hg.1) :
    let E := EuclideanSpace ℝ (Fin (n + 1))
    ∃ R_tail : ℝ,
      |R_tail| ≤ ∑ k ∈ Finset.range (n - 1),
        (((n + 1).choose (k + 3) : ℝ) *
          (Convex.mixedVolumePair (k + 3) (L₁ : Set E) (K : Set E) +
            Convex.mixedVolumePair (k + 3) (L₂ : Set E) (Kt : Set E))) ∧
      (volume.real (Kt : Set E) - volume.real (K : Set E)) / t ^ 2 =
        ((n + 1 : ℝ) * (Convex.mixedVolumePair 1 (L₂ : Set E) (K : Set E) -
          Convex.mixedVolumePair 1 (L₂ : Set E) (Kt : Set E))) / t +
        (((n + 1).choose 2 : ℝ) *
          (Convex.mixedVolumePair 2 (L₁ : Set E) (K : Set E) -
            Convex.mixedVolumePair 2 (L₂ : Set E) (Kt : Set E))) +
        t * R_tail := by
  intro E
  have hbody_eq : (Kt + t • L₂ : ConvexBody E) = K + t • L₁ :=
    eq_iff_forall_innerSupportFun_sphere_eq.mpr fun y ↦ by
      rw [innerSupportFun_add, innerSupportFun_add, innerSupportFun_smul ht0.le,
        innerSupportFun_smul ht0.le, hKt_supp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hy := congrFun hHg_sub (y : E); simp only [Pi.sub_apply] at hy
      have hmul : t * (L₁.innerSupportFun (y : E) - L₂.innerSupportFun (y : E)) =
          t * Hg.1 (y : E) := by rw [hy]
      linarith
  have hvol_eq :
      volume.real ((Kt + t • L₂ : ConvexBody E) : Set E) =
        volume.real ((K + t • L₁ : ConvexBody E) : Set E) := by rw [hbody_eq]
  have hexp (L M : ConvexBody E) :
      volume.real ((M + t • L : ConvexBody E) : Set E) =
        volume.real (M : Set E) +
          t * ((n + 1 : ℝ) * Convex.mixedVolumePair 1 (L : Set E) (M : Set E)) +
          t ^ 2 * (((n + 1).choose 2 : ℝ) * Convex.mixedVolumePair 2 (L : Set E) (M : Set E)) +
          t ^ 3 * ∑ k ∈ Finset.range (n - 1),
            ((n + 1).choose (k + 3) : ℝ) *
              Convex.mixedVolumePair (k + 3) (L : Set E) (M : Set E) * t ^ k := by
    have h1 := Convex.volumeReal_smul_add_smul_eq_sum_choose_mul_mixedVolumePair
      L M ht0.le zero_le_one
    rw [show (t • L + (1 : ℝ) • M : ConvexBody E) = M + t • L by
      rw [one_smul]; exact add_comm _ _] at h1
    rw [h1, show n + 2 = (n - 1) + 3 by omega, Finset.sum_range_succ',
      Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
      Convex.mixedVolumePair_zero, Finset.mul_sum]
    have hsum_eq :
        (∑ x ∈ Finset.range (n - 1),
          ((n + 1).choose (x + 1 + 1 + 1) : ℝ) * t ^ (x + 1 + 1 + 1) *
            Convex.mixedVolumePair (x + 1 + 1 + 1) (L : Set E) (M : Set E)) =
        ∑ k ∈ Finset.range (n - 1),
          t ^ 3 * (((n + 1).choose (k + 3) : ℝ) *
            Convex.mixedVolumePair (k + 3) (L : Set E) (M : Set E) * t ^ k) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [show k + 1 + 1 + 1 = 3 + k by omega, pow_add]; ring
    rw [hsum_eq]
    simp only [Nat.zero_add, Nat.choose_one_right, Nat.cast_add, Nat.cast_one, pow_one]
    ring
  rw [hexp L₂ Kt, hexp L₁ K, hfirst_eq] at hvol_eq
  let P1 := ∑ k ∈ Finset.range (n - 1),
    ((n + 1).choose (k + 3) : ℝ) * Convex.mixedVolumePair (k + 3) (L₁ : Set E) (K : Set E) * t ^ k
  let P2 := ∑ k ∈ Finset.range (n - 1),
    ((n + 1).choose (k + 3) : ℝ) * Convex.mixedVolumePair (k + 3) (L₂ : Set E) (Kt : Set E) * t ^ k
  change volume.real (Kt : Set E) +
      t * ((n + 1 : ℝ) * Convex.mixedVolumePair 1 (L₂ : Set E) (Kt : Set E)) +
      t ^ 2 * (((n + 1).choose 2 : ℝ) * Convex.mixedVolumePair 2 (L₂ : Set E) (Kt : Set E)) +
      t ^ 3 * P2 =
    volume.real (K : Set E) +
      t * ((n + 1 : ℝ) * Convex.mixedVolumePair 1 (L₂ : Set E) (K : Set E)) +
      t ^ 2 * (((n + 1).choose 2 : ℝ) * Convex.mixedVolumePair 2 (L₁ : Set E) (K : Set E)) +
      t ^ 3 * P1 at hvol_eq
  refine ⟨P1 - P2, ?_, ?_⟩
  · refine (abs_sub P1 P2).trans ?_
    refine le_trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)) ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hmv_nn (A B : ConvexBody E) (r : ℕ) :
        0 ≤ Convex.mixedVolumePair r (A : Set E) (B : Set E) := by
      rw [Convex.mixedVolumePair_def,
        show (fun i : Fin (n + 1) ↦ if (i : ℕ) < r then (A : Set E) else (B : Set E)) =
          fun i : Fin (n + 1) ↦ ((if i.1 < r then A else B : ConvexBody E) : Set E) by
          funext i; split_ifs <;> rfl,
        ← mixedVolume_eq_convex_mixedVolume]
      exact mixedVolume_nonneg _
    have htk : 0 ≤ t ^ k ∧ t ^ k ≤ 1 := ⟨pow_nonneg ht0.le k, pow_le_one₀ ht0.le ht1⟩
    have hp1 : 0 ≤ ((n + 1).choose (k + 3) : ℝ) *
        Convex.mixedVolumePair (k + 3) (L₁ : Set E) (K : Set E) :=
      mul_nonneg (Nat.cast_nonneg _) (hmv_nn L₁ K (k + 3))
    have hp2 : 0 ≤ ((n + 1).choose (k + 3) : ℝ) *
        Convex.mixedVolumePair (k + 3) (L₂ : Set E) (Kt : Set E) :=
      mul_nonneg (Nat.cast_nonneg _) (hmv_nn L₂ Kt (k + 3))
    rw [abs_of_nonneg (mul_nonneg hp1 htk.1), abs_of_nonneg (mul_nonneg hp2 htk.1)]
    linarith [mul_le_mul_of_nonneg_left htk.2 hp1, mul_le_mul_of_nonneg_left htk.2 hp2]
  · have hsub_v : volume.real (Kt : Set E) - volume.real (K : Set E) =
        t * ((n + 1 : ℝ) * (Convex.mixedVolumePair 1 (L₂ : Set E) (K : Set E) -
          Convex.mixedVolumePair 1 (L₂ : Set E) (Kt : Set E))) +
        t ^ 2 * (((n + 1).choose 2 : ℝ) *
          (Convex.mixedVolumePair 2 (L₁ : Set E) (K : Set E) -
            Convex.mixedVolumePair 2 (L₂ : Set E) (Kt : Set E))) +
        t ^ 3 * (P1 - P2) := by linarith
    rw [hsub_v]; have ht_ne : t ≠ 0 := ht0.ne'; field_simp [ht_ne]

private noncomputable def detMixTail {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) (Hg : homogC2Submodule (n + 1))
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n → Fin 2 ↦
      3 ≤ (Finset.univ.filter fun i : Fin n ↦ j i = 1).card),
    LinearMap.mixedDiscriminant (fun i ↦
      if j (finCongr (finrank_orth_sphere y) i) = 0 then
        tangentialHessian K.innerSupportFun (y : EuclideanSpace ℝ (Fin (n + 1)))
      else tangentialHessian Hg.1 (y : EuclideanSpace ℝ (Fin (n + 1)))) *
    t ^ ((Finset.univ.filter fun i : Fin n ↦ j i = 1).card - 3)

private lemma continuous_detMixTail {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hKc2 : K.IsC2Plus)
    (Hg : homogC2Submodule (n + 1)) :
    Continuous fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × ℝ ↦
      detMixTail K Hg p.1 p.2 := by
  unfold detMixTail
  refine Finset.induction_on (Finset.univ.filter fun j : Fin n → Fin 2 ↦
      3 ≤ (Finset.univ.filter fun i : Fin n ↦ j i = 1).card)
    (by simp only [Finset.sum_empty]; exact continuous_const) fun j s hj ih ↦ ?_
  simp only [Finset.sum_insert hj]
  exact (((continuous_det_tangentialHessian_mix_sphere hKc2 Hg j).comp continuous_fst).mul
    (continuous_snd.pow _)).add ih

private lemma tendsto_volume_pert_div_sq_of_hd1 {n : ℕ} (hn2 : 1 < n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hKc2 : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (Hg : homogC2Submodule (n + 1))
    (hHg_orth_det :
      ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        Hg.1 (y : EuclideanSpace ℝ (Fin (n + 1))) *
          LinearMap.det (tangentialHessian K.innerSupportFun
            (y : EuclideanSpace ℝ (Fin (n + 1)))) ∂(volume : Measure _).toSphere = 0)
    (hd1_all : ∀ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      LinearMap.mixedDiscriminant
        (fun j : Fin (Module.finrank ℝ (ℝ ∙ (y : EuclideanSpace ℝ (Fin (n + 1))))ᗮ) ↦
          if j.1 = 0 then tangentialHessian Hg.1 (y : EuclideanSpace ℝ (Fin (n + 1)))
          else tangentialHessian K.innerSupportFun (y : EuclideanSpace ℝ (Fin (n + 1)))) = 0)
    {δ : ℝ} (hδ_pos : 0 < δ)
    (hpert : ∀ t : ℝ, |t| < δ →
      ∃ Kt : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))),
        Kt.IsC2Plus ∧ (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ interior (Kt : Set _) ∧
        Kt.innerSupportFun = K.innerSupportFun + t • Hg.1) :
    let E := EuclideanSpace ℝ (Fin (n + 1))
    let S := Metric.sphere (0 : E) 1
    let σ : Measure S := (volume : Measure E).toSphere
    let d₂ (y : S) : ℝ := LinearMap.mixedDiscriminant
      (fun j : Fin (Module.finrank ℝ (ℝ ∙ (y : E))ᗮ) ↦
        if j.1 ≤ 1 then tangentialHessian Hg.1 (y : E)
        else tangentialHessian K.innerSupportFun (y : E))
    let Φ (t : ℝ) : ℝ :=
      if ht : |t| < δ then volume.real ((hpert t ht).choose : Set E) - volume.real (K : Set E)
      else 0
    Tendsto (fun t : ℝ ↦ Φ t / t ^ 2) (𝓝[>] 0)
      (𝓝 (((n + 1 : ℝ)⁻¹ * (n.choose 2 : ℝ)) *
        ∫ y : S, K.innerSupportFun (y : E) * d₂ y ∂σ)) := by
  intro E S σ d₂ Φ
  have : CompactSpace S := sphere_compactSpace
  have hKc2_diff : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set E) := (isC2Plus_iff.mp hKc2).1
  obtain ⟨hHg_diff, _⟩ := mem_homogC2Submodule_iff.mp Hg.2
  have hd₂_cont : Continuous d₂ :=
    (continuous_det_tangentialHessian_mix_sphere hKc2 Hg
      (fun i : Fin n ↦ if i.1 ≤ 1 then 1 else 0)).congr fun y ↦ by
        dsimp only [d₂]; congr 1; funext j; by_cases hj : j.1 ≤ 1 <;> simp [hj]
  have hdetK_cont : Continuous fun y : S ↦
      LinearMap.det (tangentialHessian K.innerSupportFun (y : E)) :=
    (continuous_det_tangentialHessian_mix_sphere hKc2 Hg (fun _ ↦ 0)).congr fun y ↦ by
      simp [LinearMap.mixedDiscriminant_const]
  have hhK_cont : Continuous fun y : S ↦ K.innerSupportFun (y : E) :=
    hKc2_diff.continuousOn.comp_continuous continuous_subtype_val sphere_val_ne_zero
  have hHg_cont : Continuous fun y : S ↦ Hg.1 (y : E) :=
    (homogC2RestrictSphere (n + 1) Hg).continuous.congr fun y ↦ homogC2RestrictSphere_apply Hg y
  let δ₀ := min (δ / 2) 1; have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hδ_pos) zero_lt_one
  let R_det := detMixTail K Hg
  have hR_det_cont : Continuous fun p : S × ℝ ↦ R_det p.1 p.2 := continuous_detMixTail hKc2 Hg
  let R_vol (y : S) (t : ℝ) : ℝ :=
    (K.innerSupportFun (y : E) + t * Hg.1 (y : E)) * R_det y t +
      Hg.1 (y : E) * ((n.choose 2 : ℝ) * d₂ y)
  have hR_vol_cont : Continuous fun p : S × ℝ ↦ R_vol p.1 p.2 :=
    ((hhK_cont.comp continuous_fst).add
      (continuous_snd.mul (hHg_cont.comp continuous_fst))).mul hR_det_cont |>.add
      ((hHg_cont.comp continuous_fst).mul (continuous_const.mul (hd₂_cont.comp continuous_fst)))
  obtain ⟨M_vol, hM_vol⟩ := (isCompact_univ.prod isCompact_Icc).exists_bound_of_continuousOn
    hR_vol_cont.continuousOn
  have hΦ_eq (t : ℝ) (ht : |t| < δ) :
      Φ t = volume.real ((hpert t ht).choose : Set E) - volume.real (K : Set E) := by
    dsimp only [Φ]; rw [dite_eq_left ht]
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  let C₁ := ((n + 1 : ℝ)⁻¹ * (max M_vol 0 + 1)) * (σ.real Set.univ + 1)
  refine ⟨min δ₀ (ε / C₁), lt_min hδ₀_pos (div_pos hε (by positivity)),
    fun t ht_pos ht_dist ↦ ?_⟩
  have ht0 : 0 < t := ht_pos
  have ht1 : t < 1 := lt_of_lt_of_le (by
    have := Real.dist_eq t 0 ▸ ht_dist; rw [sub_zero, abs_of_pos ht0] at this
    exact this.trans_le (min_le_left _ _)) (min_le_right _ _)
  have ht_abs : |t| < δ := by
    rw [abs_of_pos ht0]; linarith [show t < δ₀ by
      have := Real.dist_eq t 0 ▸ ht_dist; rw [sub_zero, abs_of_pos ht0] at this
      exact this.trans_le (min_le_left _ _), show δ₀ ≤ δ / 2 from min_le_left _ _]
  let Kt := (hpert t ht_abs).choose
  obtain ⟨hKt_c2, hKt_0, hKt_supp⟩ := (hpert t ht_abs).choose_spec
  have hvol_Kt : volume.real (Kt : Set E) =
      1 / ((n + 1 : ℕ) : ℝ) * ∫ u : S, Kt.innerSupportFun (u : E) *
        LinearMap.det (tangentialHessian Kt.innerSupportFun (u : E)) ∂σ :=
    hKt_c2.volume_real_eq_integral_det_tangentialHessian (by omega : 1 ≤ n + 1) hKt_0
  have hvol_K : volume.real (K : Set E) =
      1 / ((n + 1 : ℕ) : ℝ) * ∫ u : S, K.innerSupportFun (u : E) *
        LinearMap.det (tangentialHessian K.innerSupportFun (u : E)) ∂σ :=
    hKc2.volume_real_eq_integral_det_tangentialHessian (by omega : 1 ≤ n + 1) h0
  have hdetKt_cont : Continuous fun y : S ↦
      LinearMap.det (tangentialHessian Kt.innerSupportFun (y : E)) :=
    (continuous_det_tangentialHessian_mix_sphere hKt_c2 Hg (fun _ ↦ 0)).congr fun y ↦ by
      dsimp only [Kt]; simp [LinearMap.mixedDiscriminant_const]
  have hsub_vol : Φ t = ((n + 1 : ℝ)⁻¹) * ∫ y : S,
      (Kt.innerSupportFun (y : E) *
        LinearMap.det (tangentialHessian Kt.innerSupportFun (y : E)) -
        K.innerSupportFun (y : E) *
        LinearMap.det (tangentialHessian K.innerSupportFun (y : E))) ∂σ := by
    rw [hΦ_eq t ht_abs, hvol_Kt, hvol_K, one_div, Nat.cast_add_one, ← mul_sub,
      ← integral_sub
        (f := fun y : S ↦ Kt.innerSupportFun (y : E) *
          LinearMap.det (tangentialHessian Kt.innerSupportFun (y : E)))
        (g := fun y : S ↦ K.innerSupportFun (y : E) *
          LinearMap.det (tangentialHessian K.innerSupportFun (y : E)))
        (integrable_of_continuous_sphere _ (((isC2Plus_iff.mp hKt_c2).1.continuousOn.comp_continuous
          continuous_subtype_val sphere_val_ne_zero).mul hdetKt_cont))
        (integrable_of_continuous_sphere _ (hhK_cont.mul hdetK_cont))]
  have hexp_int :
      (∫ y : S, (Kt.innerSupportFun (y : E) *
          LinearMap.det (tangentialHessian Kt.innerSupportFun (y : E)) -
          K.innerSupportFun (y : E) *
          LinearMap.det (tangentialHessian K.innerSupportFun (y : E))) ∂σ) =
        t ^ 2 * ((n.choose 2 : ℝ) * ∫ y : S, K.innerSupportFun (y : E) * d₂ y ∂σ) +
          t ^ 3 * ∫ y : S, R_vol y t ∂σ := by
    have hpt (y : S) :
        Kt.innerSupportFun (y : E) *
          LinearMap.det (tangentialHessian Kt.innerSupportFun (y : E)) -
          K.innerSupportFun (y : E) *
          LinearMap.det (tangentialHessian K.innerSupportFun (y : E)) =
        t * (Hg.1 (y : E) * LinearMap.det (tangentialHessian K.innerSupportFun (y : E))) +
          t ^ 2 * ((n.choose 2 : ℝ) * (K.innerSupportFun (y : E) * d₂ y)) +
          t ^ 3 * R_vol y t := by
      have hhess_y : tangentialHessian Kt.innerSupportFun (y : E) =
          tangentialHessian K.innerSupportFun (y : E) + t • tangentialHessian Hg.1 (y : E) := by
        rw [hKt_supp]
        change tangentialHessian (fun z ↦ K.innerSupportFun z + t * Hg.1 z) (y : E) = _
        rw [tangentialHessian_add_of_contDiffOn hKc2_diff
          (contDiffOn_const.mul hHg_diff) (sphere_val_ne_zero y),
          tangentialHessian_const_mul_of_contDiffOn hHg_diff t (sphere_val_ne_zero y)]
      rw [hhess_y, det_tangentialHessian_add_smul_expansion hn2 Hg y (hd1_all y) t,
        hKt_supp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      dsimp only [R_vol, R_det, detMixTail]; ring
    simp_rw [hpt]
    have c1 : Continuous fun y : S ↦
        t * (Hg.1 (y : E) * LinearMap.det (tangentialHessian K.innerSupportFun (y : E))) :=
      continuous_const.mul (hHg_cont.mul hdetK_cont)
    have c2 : Continuous fun y : S ↦
        t ^ 2 * ((n.choose 2 : ℝ) * (K.innerSupportFun (y : E) * d₂ y)) :=
      continuous_const.mul (continuous_const.mul (hhK_cont.mul hd₂_cont))
    have c3 : Continuous fun y : S ↦ t ^ 3 * R_vol y t :=
      continuous_const.mul (hR_vol_cont.comp (continuous_id.prodMk continuous_const))
    rw [integral_add
          (f := fun y : S ↦
            t * (Hg.1 (y : E) * LinearMap.det (tangentialHessian K.innerSupportFun (y : E))) +
              t ^ 2 * ((n.choose 2 : ℝ) * (K.innerSupportFun (y : E) * d₂ y)))
          (g := fun y : S ↦ t ^ 3 * R_vol y t)
          (integrable_of_continuous_sphere _ (c1.add c2))
          (integrable_of_continuous_sphere _ c3),
      integral_add
          (f := fun y : S ↦
            t * (Hg.1 (y : E) * LinearMap.det (tangentialHessian K.innerSupportFun (y : E))))
          (g := fun y : S ↦ t ^ 2 * ((n.choose 2 : ℝ) * (K.innerSupportFun (y : E) * d₂ y)))
          (integrable_of_continuous_sphere _ c1)
          (integrable_of_continuous_sphere _ c2),
      integral_const_mul, hHg_orth_det, mul_zero, zero_add, integral_const_mul,
      integral_const_mul, integral_const_mul]
  rw [hsub_vol, hexp_int, Real.dist_eq]
  have halg : (((n + 1 : ℝ)⁻¹) *
      (t ^ 2 * ((n.choose 2 : ℝ) * ∫ y : S, K.innerSupportFun (y : E) * d₂ y ∂σ) +
        t ^ 3 * ∫ y : S, R_vol y t ∂σ)) / t ^ 2 -
      ((n + 1 : ℝ)⁻¹ * (n.choose 2 : ℝ)) * ∫ y : S, K.innerSupportFun (y : E) * d₂ y ∂σ =
      t * ((n + 1 : ℝ)⁻¹ * ∫ y : S, R_vol y t ∂σ) := by
    have ht_ne : t ≠ 0 := ht0.ne'; field_simp [ht_ne]; ring
  rw [halg, abs_mul, abs_of_pos ht0, abs_mul,
    abs_of_pos (by positivity : 0 < (n + 1 : ℝ)⁻¹)]
  have hR_bound : |∫ y : S, R_vol y t ∂σ| ≤ (max M_vol 0 + 1) * (σ.real Set.univ + 1) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := max M_vol 0 + 1)
      (ae_of_all _ fun y ↦ ?_)).trans ?_
    · have hb : ‖R_vol y t‖ ≤ max M_vol 0 :=
        (hM_vol (y, t) ⟨Set.mem_univ y, ⟨ht0.le, ht1.le⟩⟩).trans (le_max_left M_vol 0)
      linarith
    · nlinarith [le_max_right M_vol 0, measureReal_nonneg (μ := σ) (s := Set.univ)]
  have ht_lt_eps : t * C₁ < ε := by
    have h1 : t < ε / C₁ := by
      have := Real.dist_eq t 0 ▸ ht_dist; rw [sub_zero, abs_of_pos ht0] at this
      exact this.trans_le (min_le_right _ _)
    exact (lt_div_iff₀ (by positivity)).mp h1
  calc t * ((n + 1 : ℝ)⁻¹ * |∫ y : S, R_vol y t ∂σ|)
      ≤ t * ((n + 1 : ℝ)⁻¹ * ((max M_vol 0 + 1) * (σ.real Set.univ + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR_bound (by positivity)) ht0.le
    _ = t * C₁ := by dsimp only [C₁]; ring
    _ < ε := ht_lt_eps

private lemma tendsto_volume_pert_div_sq_zero {n : ℕ} (hn2 : 1 < n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hKc2 : K.IsC2Plus)
    (Hg : homogC2Submodule (n + 1))
    (hd1_all : ∀ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      LinearMap.mixedDiscriminant
        (fun j : Fin (Module.finrank ℝ (ℝ ∙ (y : EuclideanSpace ℝ (Fin (n + 1))))ᗮ) ↦
          if j.1 = 0 then tangentialHessian Hg.1 (y : EuclideanSpace ℝ (Fin (n + 1)))
          else tangentialHessian K.innerSupportFun (y : EuclideanSpace ℝ (Fin (n + 1)))) = 0)
    (hQ_orth : ∀ H : homogC2Submodule (n + 1),
      mixedC2BilinForm (by omega : 2 ≤ n + 1) (fun _ ↦ K) Hg H = 0)
    {δ : ℝ} (hδ_pos : 0 < δ)
    (hpert : ∀ t : ℝ, |t| < δ →
      ∃ Kt : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))),
        Kt.IsC2Plus ∧ (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ interior (Kt : Set _) ∧
        Kt.innerSupportFun = K.innerSupportFun + t • Hg.1) :
    let E := EuclideanSpace ℝ (Fin (n + 1))
    let Φ (t : ℝ) : ℝ :=
      if ht : |t| < δ then volume.real ((hpert t ht).choose : Set E) - volume.real (K : Set E)
      else 0
    Tendsto (fun t : ℝ ↦ Φ t / t ^ 2) (𝓝[>] 0) (𝓝 0) := by
  intro E Φ
  let S := Metric.sphere (0 : E) 1; let σ : Measure S := (volume : Measure E).toSphere
  have : CompactSpace S := sphere_compactSpace
  have hKc2_diff : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set E) := (isC2Plus_iff.mp hKc2).1
  obtain ⟨hHg_diff, _⟩ := mem_homogC2Submodule_iff.mp Hg.2
  let Q := mixedC2BilinForm (by omega : 2 ≤ n + 1) (fun _ ↦ K)
  let d₂ (y : S) : ℝ := LinearMap.mixedDiscriminant
    (fun j : Fin (Module.finrank ℝ (ℝ ∙ (y : E))ᗮ) ↦
      if j.1 ≤ 1 then tangentialHessian Hg.1 (y : E)
      else tangentialHessian K.innerSupportFun (y : E))
  have hd₂_cont : Continuous d₂ :=
    (continuous_det_tangentialHessian_mix_sphere hKc2 Hg
      (fun i : Fin n ↦ if i.1 ≤ 1 then 1 else 0)).congr fun y ↦ by
        dsimp only [d₂]; congr 1; funext j; by_cases hj : j.1 ≤ 1 <;> simp [hj]
  have hdetK_cont : Continuous fun y : S ↦
      LinearMap.det (tangentialHessian K.innerSupportFun (y : E)) :=
    (continuous_det_tangentialHessian_mix_sphere hKc2 Hg (fun _ ↦ 0)).congr fun y ↦ by
      simp [LinearMap.mixedDiscriminant_const]
  obtain ⟨L₁, L₂, hL₁, hL₂, hHg_sub⟩ := exists_isC2Plus_sub_of_mem_homogC2Submodule Hg.2
  let δ₀ := min (δ / 2) 1; have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hδ_pos) zero_lt_one
  let R_det := detMixTail K Hg
  have hR_det_cont : Continuous fun p : S × ℝ ↦ R_det p.1 p.2 := continuous_detMixTail hKc2 Hg
  obtain ⟨M_det, hM_det⟩ := (isCompact_univ.prod isCompact_Icc).exists_bound_of_continuousOn
    hR_det_cont.continuousOn
  have hΦ_eq (t : ℝ) (ht : |t| < δ) :
      Φ t = volume.real ((hpert t ht).choose : Set E) - volume.real (K : Set E) := by
    dsimp only [Φ]; rw [dite_eq_left ht]
  let e₁ : homogC2Submodule (n + 1) :=
    ⟨L₁.innerSupportFun, hL₁.innerSupportFun_mem_homogC2Submodule⟩
  let e₂ : homogC2Submodule (n + 1) :=
    ⟨L₂.innerSupportFun, hL₂.innerSupportFun_mem_homogC2Submodule⟩
  let eK : homogC2Submodule (n + 1) :=
    ⟨K.innerSupportFun, hKc2.innerSupportFun_mem_homogC2Submodule⟩
  have hdiff_e : e₁ - e₂ = Hg := Subtype.ext hHg_sub.symm
  have hfirst_eq :
      Convex.mixedVolumePair 1 (L₁ : Set E) (K : Set E) =
        Convex.mixedVolumePair 1 (L₂ : Set E) (K : Set E) := by
    have hmv1 (L : ConvexBody E) (hL : L.IsC2Plus) :
        Convex.mixedVolumePair 1 (L : Set E) (K : Set E) =
          Q ⟨L.innerSupportFun, hL.innerSupportFun_mem_homogC2Submodule⟩ eK := by
      rw [mixedC2BilinForm_apply_innerSupportFun (by omega : 2 ≤ n + 1) _ hL hKc2,
        Convex.mixedVolumePair_def,
        show (fun i : Fin (n + 1) ↦ if (i : ℕ) < 1 then (L : Set E) else (K : Set E)) =
          fun i : Fin (n + 1) ↦ ((if i.1 < 1 then L else K : ConvexBody E) : Set E) by
          funext i; split_ifs <;> rfl,
        ← mixedVolume_eq_convex_mixedVolume]
      congr 1; funext r; rcases r with ⟨_ | _ | m, hm⟩ <;> simp [afTuple_def]
    rw [hmv1 L₁ hL₁, hmv1 L₂ hL₂, ← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub, hdiff_e,
      hQ_orth eK]
  have hquad_zero :
      Convex.mixedVolumePair 2 (L₁ : Set E) (K : Set E) -
        Convex.mixedVolumePair 2 (L₂ : Set E) (K : Set E) = 0 := by
    have hmv2 (L : ConvexBody E) (hL : L.IsC2Plus) :
        Convex.mixedVolumePair 2 (L : Set E) (K : Set E) =
          Q ⟨L.innerSupportFun, hL.innerSupportFun_mem_homogC2Submodule⟩
            ⟨L.innerSupportFun, hL.innerSupportFun_mem_homogC2Submodule⟩ := by
      rw [mixedC2BilinForm_apply_innerSupportFun (by omega : 2 ≤ n + 1) _ hL hL,
        Convex.mixedVolumePair_def,
        show (fun i : Fin (n + 1) ↦ if (i : ℕ) < 2 then (L : Set E) else (K : Set E)) =
          fun i : Fin (n + 1) ↦ ((if i.1 < 2 then L else K : ConvexBody E) : Set E) by
          funext i; split_ifs <;> rfl,
        ← mixedVolume_eq_convex_mixedVolume]
      congr 1; funext r; rcases r with ⟨_ | _ | m, hm⟩ <;> simp [afTuple_def]
    rw [hmv2 L₁ hL₁, hmv2 L₂ hL₂]
    have hsym := (mixedC2BilinForm_isSymm (by omega : 2 ≤ n + 1)
      (fun _ : Fin ((n + 1) - 2) ↦ K)).eq
    have hid : Q e₁ e₁ - Q e₂ e₂ = Q (e₁ - e₂) (e₁ + e₂) := by
      rw [map_sub, LinearMap.sub_apply, map_add, map_add, hsym e₂ e₁]; ring
    rw [hid, hdiff_e, hQ_orth (e₁ + e₂)]
  have hKt_tend :
      Tendsto (fun t : ℝ ↦ if ht : |t| < δ then (hpert t ht).choose else K) (𝓝[>] 0) (𝓝 K) := by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨Mh, hMh⟩ := isCompact_univ.exists_bound_of_continuousOn
      (homogC2RestrictSphere (n + 1) Hg).continuous.continuousOn
    refine ⟨min δ₀ (ε / (max Mh 0 + 1)),
      lt_min hδ₀_pos (div_pos hε (by positivity)), fun t ht_pos ht_dist ↦ ?_⟩
    have ht0 : 0 < t := ht_pos
    have ht_abs : |t| < δ := by
      rw [abs_of_pos ht0]; linarith [show t < δ₀ by
        have := Real.dist_eq t 0 ▸ ht_dist; rw [sub_zero, abs_of_pos ht0] at this
        exact this.trans_le (min_le_left _ _), show δ₀ ≤ δ / 2 from min_le_left _ _]
    rw [dite_eq_left ht_abs]; obtain ⟨_, _, hKt_supp⟩ := (hpert t ht_abs).choose_spec
    rw [dist_eq_sSup_closedBall_abs_supportFun_sub]
    refine lt_of_le_of_lt (csSup_le (a := t * (max Mh 0 + 1)) (Set.Nonempty.image _
        (Metric.nonempty_closedBall.mpr zero_le_one)) ?_) ?_
    · rintro _ ⟨φ, hφ, rfl⟩
      let v : E := (InnerProductSpace.toDual ℝ E).symm φ
      have hv_norm : ‖v‖ ≤ 1 := by simpa [v] using Metric.mem_closedBall.mp hφ
      rw [show φ = InnerProductSpace.toDual ℝ E v by simp [v]]; dsimp only
      rw [← innerSupportFun_eq_supportFun_toDual, ← innerSupportFun_eq_supportFun_toDual]
      by_cases hv : v = 0
      · simp only [hv, innerSupportFun_zero, sub_self, abs_zero]
        positivity
      · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let u : S := ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hv)⟩
        have hv_eq : v = ‖v‖ • (u : E) := by
          dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hnv.ne', one_smul]
        rw [hv_eq, innerSupportFun_smul_of_nonneg _ (u : E) hnv.le,
          K.innerSupportFun_smul_of_nonneg (u : E) hnv.le, hKt_supp, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul,
          show ‖v‖ * (K.innerSupportFun (u : E) + t * Hg.1 (u : E)) -
            ‖v‖ * K.innerSupportFun (u : E) = ‖v‖ * (t * Hg.1 (u : E)) by ring,
          abs_mul, abs_of_pos hnv, abs_mul, abs_of_pos ht0]
        have hHg_u : |Hg.1 (u : E)| ≤ max Mh 0 := by
          have hu := Real.norm_eq_abs _ ▸ hMh u (Set.mem_univ u)
          rw [homogC2RestrictSphere_apply] at hu; exact hu.trans (le_max_left Mh 0)
        calc ‖v‖ * (t * |Hg.1 (u : E)|) ≤ 1 * (t * (max Mh 0 + 1)) :=
              mul_le_mul hv_norm (mul_le_mul_of_nonneg_left (by linarith) ht0.le)
                (by positivity) zero_le_one
          _ = t * (max Mh 0 + 1) := one_mul _
    · have h1 : t < ε / (max Mh 0 + 1) := by
        have := Real.dist_eq t 0 ▸ ht_dist; rw [sub_zero, abs_of_pos ht0] at this
        exact this.trans_le (min_le_right _ _)
      exact (lt_div_iff₀ (by positivity)).mp h1
  have hmv2_tend : Tendsto (fun t : ℝ ↦
      Convex.mixedVolumePair 2 (L₂ : Set E)
        ((if ht : |t| < δ then (hpert t ht).choose else K : ConvexBody E) : Set E))
      (𝓝[>] 0) (𝓝 (Convex.mixedVolumePair 2 (L₂ : Set E) (K : Set E))) := by
    have hcont_mv : Continuous fun M : ConvexBody E ↦
        Convex.mixedVolumePair 2 (L₂ : Set E) (M : Set E) := by
      have hpi : Continuous fun M : ConvexBody E ↦
          fun r : Fin (n + 1) ↦ if (r : ℕ) < 2 then L₂ else M :=
        continuous_pi fun r ↦ by
          by_cases hr : (r : ℕ) < 2 <;> [simpa [hr] using continuous_const;
            simpa [hr] using continuous_id']
      refine (Convex.continuous_mixedVolume.comp hpi).congr fun M ↦ ?_
      dsimp only [Function.comp_apply]; rw [Convex.mixedVolumePair_def]
      congr 1; funext r; by_cases hr : (r : ℕ) < 2 <;> simp [hr]
    exact hcont_mv.continuousAt.tendsto.comp hKt_tend
  have hL₂_cont : Continuous fun y : S ↦ L₂.innerSupportFun (y : E) :=
    (isC2Plus_iff.mp hL₂).1.continuousOn.comp_continuous continuous_subtype_val sphere_val_ne_zero
  obtain ⟨ML₂, hML₂⟩ := isCompact_univ.exists_bound_of_continuousOn hL₂_cont.continuousOn
  obtain ⟨Md₂, hMd₂⟩ := isCompact_univ.exists_bound_of_continuousOn hd₂_cont.continuousOn
  have hmv1_bound (t : ℝ) (ht : |t| < δ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
      |Convex.mixedVolumePair 1 (L₂ : Set E) ((hpert t ht).choose : Set E) -
        Convex.mixedVolumePair 1 (L₂ : Set E) (K : Set E)| ≤
      t ^ 2 * ((n + 1 : ℝ)⁻¹ * (max ML₂ 0 + 1) *
        ((n.choose 2 : ℝ) * (max Md₂ 0 + 1) + (max M_det 0 + 1)) * (σ.real Set.univ + 1)) := by
    let Kt := (hpert t ht).choose; obtain ⟨hKt_c2, _, hKt_supp⟩ := (hpert t ht).choose_spec
    have hmv_eq (M : ConvexBody E) (hM : M.IsC2Plus) :
        Convex.mixedVolumePair 1 (L₂ : Set E) (M : Set E) =
          ((n + 1 : ℝ)⁻¹) * ∫ y : S, L₂.innerSupportFun (y : E) *
            LinearMap.det (tangentialHessian M.innerSupportFun (y : E)) ∂σ := by
      have h1 : Convex.mixedVolumePair 1 (L₂ : Set E) (M : Set E) =
          mixedVolume (consBody L₂ (fun _ : Fin ((n + 1) - 1) ↦ M)) := by
        rw [Convex.mixedVolumePair_def,
          show (fun i : Fin (n + 1) ↦ if (i : ℕ) < 1 then (L₂ : Set E) else (M : Set E)) =
            fun i : Fin (n + 1) ↦ ((if i.1 < 1 then L₂ else M : ConvexBody E) : Set E) by
            funext i; split_ifs <;> rfl,
          ← mixedVolume_eq_convex_mixedVolume]
        congr 1; funext r; rcases r with ⟨_ | m, hm⟩ <;> simp [consBody_def]
      rw [h1, mixedVolume_eq_inv_mul_integral_mixedAreaMeasure (by omega : 1 ≤ n + 1),
        integral_mixedAreaMeasure_eq_integral_of_isC2Plus (by omega : 1 ≤ n + 1) (fun _ ↦ hM)]
      dsimp only [S, σ]; simp [Nat.cast_add_one]
    have hdetKt_cont : Continuous fun y : S ↦
        LinearMap.det (tangentialHessian Kt.innerSupportFun (y : E)) :=
      (continuous_det_tangentialHessian_mix_sphere hKt_c2 Hg (fun _ ↦ 0)).congr fun y ↦ by
        dsimp only [Kt]; simp [LinearMap.mixedDiscriminant_const]
    rw [hmv_eq Kt hKt_c2, hmv_eq K hKc2, ← mul_sub,
      ← integral_sub
        (f := fun y : S ↦ L₂.innerSupportFun (y : E) *
          LinearMap.det (tangentialHessian Kt.innerSupportFun (y : E)))
        (g := fun y : S ↦ L₂.innerSupportFun (y : E) *
          LinearMap.det (tangentialHessian K.innerSupportFun (y : E)))
        (integrable_of_continuous_sphere _ (hL₂_cont.mul hdetKt_cont))
        (integrable_of_continuous_sphere _ (hL₂_cont.mul hdetK_cont)),
      abs_mul, abs_of_pos (by positivity : 0 < (n + 1 : ℝ)⁻¹)]
    let C_int := t ^ 2 * ((max ML₂ 0 + 1) *
      ((n.choose 2 : ℝ) * (max Md₂ 0 + 1) + (max M_det 0 + 1)))
    have hint_le :
        |∫ y : S, (L₂.innerSupportFun (y : E) *
            LinearMap.det (tangentialHessian Kt.innerSupportFun (y : E)) -
            L₂.innerSupportFun (y : E) *
            LinearMap.det (tangentialHessian K.innerSupportFun (y : E))) ∂σ| ≤
          C_int * (σ.real Set.univ + 1) := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := C_int) (ae_of_all _ fun y ↦ ?_)).trans ?_
      · have hhess_y : tangentialHessian Kt.innerSupportFun (y : E) =
            tangentialHessian K.innerSupportFun (y : E) + t • tangentialHessian Hg.1 (y : E) := by
          rw [hKt_supp]
          change tangentialHessian (fun z ↦ K.innerSupportFun z + t * Hg.1 z) (y : E) = _
          rw [tangentialHessian_add_of_contDiffOn hKc2_diff
            (contDiffOn_const.mul hHg_diff) (sphere_val_ne_zero y),
            tangentialHessian_const_mul_of_contDiffOn hHg_diff t (sphere_val_ne_zero y)]
        rw [Real.norm_eq_abs, ← mul_sub, hhess_y,
          det_tangentialHessian_add_smul_expansion hn2 Hg y (hd1_all y) t,
          add_assoc, add_sub_cancel_left, abs_mul]
        have hL₂_y : |L₂.innerSupportFun (y : E)| ≤ max ML₂ 0 :=
          (Real.norm_eq_abs _ ▸ hML₂ y (Set.mem_univ y)).trans (le_max_left ML₂ 0)
        have hd₂_y : |d₂ y| ≤ max Md₂ 0 :=
          (Real.norm_eq_abs _ ▸ hMd₂ y (Set.mem_univ y)).trans (le_max_left Md₂ 0)
        have hR_y : |R_det y t| ≤ max M_det 0 :=
          (Real.norm_eq_abs _ ▸ hM_det (y, t) ⟨Set.mem_univ y, ⟨ht0.le, ht1⟩⟩).trans
            (le_max_left M_det 0)
        have hdet_diff :
            |t ^ 2 * ((n.choose 2 : ℝ) * d₂ y) + t ^ 3 * R_det y t| ≤
              t ^ 2 * ((n.choose 2 : ℝ) * (max Md₂ 0 + 1) + (max M_det 0 + 1)) := by
          calc |t ^ 2 * ((n.choose 2 : ℝ) * d₂ y) + t ^ 3 * R_det y t|
              ≤ |t ^ 2 * ((n.choose 2 : ℝ) * d₂ y)| + |t ^ 3 * R_det y t| := abs_add_le _ _
            _ = t ^ 2 * ((n.choose 2 : ℝ) * |d₂ y|) + t ^ 2 * (t * |R_det y t|) := by
                  rw [abs_mul, abs_pow, abs_of_pos ht0, abs_mul,
                    abs_of_nonneg (Nat.cast_nonneg _), abs_mul, abs_pow,
                    abs_of_pos ht0, pow_succ]; ring
            _ ≤ t ^ 2 * ((n.choose 2 : ℝ) * (max Md₂ 0 + 1) + (max M_det 0 + 1)) := by
                  rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
                  have h1 : t * |R_det y t| ≤ 1 * (max M_det 0 + 1) :=
                    mul_le_mul ht1 (by linarith) (abs_nonneg _) zero_le_one
                  nlinarith [Nat.cast_nonneg (α := ℝ) (n.choose 2)]
        calc |L₂.innerSupportFun (y : E)| *
                |t ^ 2 * ((n.choose 2 : ℝ) * d₂ y) + t ^ 3 * R_det y t|
            ≤ (max ML₂ 0 + 1) *
                (t ^ 2 * ((n.choose 2 : ℝ) * (max Md₂ 0 + 1) + (max M_det 0 + 1))) :=
              mul_le_mul (by linarith) hdet_diff (abs_nonneg _) (by positivity)
          _ = C_int := by dsimp only [C_int]; ring
      · exact mul_le_mul_of_nonneg_left (by linarith [measureReal_nonneg (μ := σ) (s := Set.univ)])
          (by positivity)
    calc (n + 1 : ℝ)⁻¹ * |∫ y : S, _ ∂σ|
        ≤ (n + 1 : ℝ)⁻¹ * (C_int * (σ.real Set.univ + 1)) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = t ^ 2 * ((n + 1 : ℝ)⁻¹ * (max ML₂ 0 + 1) *
            ((n.choose 2 : ℝ) * (max Md₂ 0 + 1) + (max M_det 0 + 1)) *
            (σ.real Set.univ + 1)) := by dsimp only [C_int]; ring
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ_mv2, hδ_mv2, hmv2_near⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hmv2_tend (ε / (3 * (((n + 1).choose 2 : ℝ) + 1)))
      (div_pos hε (by positivity))
  obtain ⟨MB, hMB⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp K.isCompact.isBounded
  obtain ⟨Mh, hMh⟩ := isCompact_univ.exists_bound_of_continuousOn
    (homogC2RestrictSphere (n + 1) Hg).continuous.continuousOn
  let R_ball := max MB 0 + max Mh 0 + 1
  have hKt_sub_ball (t : ℝ) (ht : |t| < δ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
      (hpert t ht).choose ≤ ConvexBody.closedBall (0 : E) _ (by positivity : 0 ≤ R_ball) := by
    obtain ⟨_, _, hKt_supp⟩ := (hpert t ht).choose_spec
    rw [le_iff_forall_innerSupportFun_sphere_le]; intro y
    rw [hKt_supp, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      innerSupportFun_eq_supportFun_toDual, innerSupportFun_eq_supportFun_toDual,
      supportFun_closedBall, InnerProductSpace.toDual_apply_apply, inner_zero_right, zero_add,
      LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere y, mul_one]
    have hKy : K.supportFun (InnerProductSpace.toDual ℝ E (y : E)) ≤ max MB 0 := by
      rw [← innerSupportFun_eq_supportFun_toDual]
      obtain ⟨z, hz, hzy⟩ := K.exists_mem_inner_eq_innerSupportFun (y : E)
      rw [← hzy]
      exact (real_inner_le_norm z (y : E)).trans (by
        rw [norm_eq_of_mem_sphere y, mul_one]
        exact (mem_closedBall_zero_iff.mp (hMB hz)).trans (le_max_left _ _))
    have hHy : Hg.1 (y : E) ≤ max Mh 0 := by
      have hy := Real.norm_eq_abs _ ▸ hMh y (Set.mem_univ y); rw [homogC2RestrictSphere_apply] at hy
      exact (le_abs_self _).trans (hy.trans (le_max_left Mh 0))
    dsimp only [R_ball, E] at *; nlinarith [le_max_right Mh 0]
  let B_bound : ConvexBody E := ConvexBody.closedBall (0 : E) _ (by positivity : 0 ≤ R_ball)
  let C_tail : ℝ :=
    ∑ k ∈ Finset.range (n - 1),
      (((n + 1).choose (k + 3) : ℝ) *
        (Convex.mixedVolumePair (k + 3) (L₁ : Set E) (K : Set E) +
          Convex.mixedVolumePair (k + 3) (L₂ : Set E) (B_bound : Set E)))
  let C_lin : ℝ := (n + 1 : ℝ) * ((n + 1 : ℝ)⁻¹ * (max ML₂ 0 + 1) *
    ((n.choose 2 : ℝ) * (max Md₂ 0 + 1) + (max M_det 0 + 1)) * (σ.real Set.univ + 1))
  refine ⟨min (min δ₀ δ_mv2) (min (ε / (3 * (C_lin + 1))) (ε / (3 * (|C_tail| + 1)))),
    lt_min (lt_min hδ₀_pos hδ_mv2)
      (lt_min (div_pos hε (by positivity)) (div_pos hε (by positivity))),
    fun t ht_pos ht_dist ↦ ?_⟩
  have ht0 : 0 < t := ht_pos
  have ht_d : t < min (min δ₀ δ_mv2) (min (ε / (3 * (C_lin + 1))) (ε / (3 * (|C_tail| + 1)))) := by
    have := Real.dist_eq t 0 ▸ ht_dist; rwa [sub_zero, abs_of_pos ht0] at this
  have ht_δ₀ : t < δ₀ := lt_of_lt_of_le (lt_of_lt_of_le ht_d (min_le_left _ _)) (min_le_left _ _)
  have ht1 : t ≤ 1 := (ht_δ₀.trans_le (min_le_right _ _)).le
  have ht_abs : |t| < δ := by
    rw [abs_of_pos ht0]; linarith [show δ₀ ≤ δ / 2 from min_le_left _ _]
  let Kt := (hpert t ht_abs).choose; obtain ⟨_, _, hKt_supp⟩ := (hpert t ht_abs).choose_spec
  obtain ⟨R_tail, hR_tail_le, hΦ_decomp⟩ :=
    volume_pert_sub_div_sq_eq (by omega : 1 ≤ n) K L₁ L₂ Kt
      Hg hHg_sub hfirst_eq ht0 ht1 hKt_supp
  rw [← hΦ_eq t ht_abs] at hΦ_decomp
  have hR_tail_C : |R_tail| ≤ C_tail := by
    refine hR_tail_le.trans (Finset.sum_le_sum fun k _ ↦ ?_)
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
    rw [Convex.mixedVolumePair_def, Convex.mixedVolumePair_def,
      show (fun i : Fin (n + 1) ↦ if (i : ℕ) < k + 3 then (L₂ : Set E) else (Kt : Set E)) =
        fun i : Fin (n + 1) ↦ ((if i.1 < k + 3 then L₂ else Kt : ConvexBody E) : Set E) by
        funext i; split_ifs <;> rfl,
      show (fun i : Fin (n + 1) ↦ if (i : ℕ) < k + 3 then (L₂ : Set E) else (B_bound : Set E)) =
        fun i : Fin (n + 1) ↦ ((if i.1 < k + 3 then L₂ else B_bound : ConvexBody E) : Set E) by
        funext i; split_ifs <;> rfl]
    refine Convex.mixedVolume_mono_forall
      (fun i : Fin (n + 1) ↦ if i.1 < k + 3 then L₂ else Kt)
      (fun i : Fin (n + 1) ↦ if i.1 < k + 3 then L₂ else B_bound) fun r ↦ ?_
    by_cases hr : r.1 < k + 3
    · simp [hr]
    · simp only [hr, ↓reduceIte]; exact hKt_sub_ball t ht_abs ht0 ht1
  have hterm1 :
      |((n + 1 : ℝ) * (Convex.mixedVolumePair 1 (L₂ : Set E) (K : Set E) -
        Convex.mixedVolumePair 1 (L₂ : Set E) (Kt : Set E))) / t| < ε / 3 := by
    rw [abs_div, abs_of_pos ht0, abs_mul, abs_of_pos (by positivity : 0 < (n + 1 : ℝ)),
      abs_sub_comm]
    have hb1 : |Convex.mixedVolumePair 1 (L₂ : Set E) (Kt : Set E) -
        Convex.mixedVolumePair 1 (L₂ : Set E) (K : Set E)| ≤ _ := hmv1_bound t ht_abs ht0 ht1
    have hdiv_le :
        (n + 1 : ℝ) * |Convex.mixedVolumePair 1 (L₂ : Set E) (Kt : Set E) -
          Convex.mixedVolumePair 1 (L₂ : Set E) (K : Set E)| / t ≤ t * C_lin := by
      rw [div_le_iff₀ ht0]
      calc (n + 1 : ℝ) * |Convex.mixedVolumePair 1 (L₂ : Set E) (Kt : Set E) -
              Convex.mixedVolumePair 1 (L₂ : Set E) (K : Set E)|
          ≤ (n + 1 : ℝ) * (t ^ 2 * ((n + 1 : ℝ)⁻¹ * (max ML₂ 0 + 1) *
              ((n.choose 2 : ℝ) * (max Md₂ 0 + 1) + (max M_det 0 + 1)) *
              (σ.real Set.univ + 1))) := mul_le_mul_of_nonneg_left hb1 (by positivity)
        _ = (t * C_lin) * t := by dsimp only [C_lin]; ring
    have ht_lin : t < ε / (3 * (C_lin + 1)) :=
      lt_of_lt_of_le (lt_of_lt_of_le ht_d (min_le_right _ _)) (min_le_left _ _)
    have h2 : t * (C_lin + 1) < ε / 3 := by
      rw [← div_div] at ht_lin; exact (lt_div_iff₀ (by positivity)).mp ht_lin
    nlinarith
  have hterm2 :
      |((n + 1).choose 2 : ℝ) * (Convex.mixedVolumePair 2 (L₁ : Set E) (K : Set E) -
        Convex.mixedVolumePair 2 (L₂ : Set E) (Kt : Set E))| < ε / 3 := by
    have hsplit2 :
        Convex.mixedVolumePair 2 (L₁ : Set E) (K : Set E) -
          Convex.mixedVolumePair 2 (L₂ : Set E) (Kt : Set E) =
        Convex.mixedVolumePair 2 (L₂ : Set E) (K : Set E) -
          Convex.mixedVolumePair 2 (L₂ : Set E) (Kt : Set E) := by linarith [hquad_zero]
    rw [hsplit2, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_sub_comm]
    have hnear := hmv2_near ht0 (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
      exact lt_of_lt_of_le (lt_of_lt_of_le ht_d (min_le_left _ _)) (min_le_right _ _))
    rw [dite_eq_left ht_abs, Real.dist_eq] at hnear
    calc ((n + 1).choose 2 : ℝ) * |Convex.mixedVolumePair 2 (L₂ : Set E) (Kt : Set E) -
            Convex.mixedVolumePair 2 (L₂ : Set E) (K : Set E)|
        < (((n + 1).choose 2 : ℝ) + 1) * (ε / (3 * (((n + 1).choose 2 : ℝ) + 1))) :=
          mul_lt_mul'' (lt_add_one _) hnear (Nat.cast_nonneg _) (abs_nonneg _)
      _ = ε / 3 := by field_simp [show ((n + 1).choose 2 : ℝ) + 1 ≠ 0 by positivity]
  have hterm3 : |t * R_tail| < ε / 3 := by
    rw [abs_mul, abs_of_pos ht0]
    have ht_tail : t < ε / (3 * (|C_tail| + 1)) :=
      lt_of_lt_of_le (lt_of_lt_of_le ht_d (min_le_right _ _)) (min_le_right _ _)
    have h1 : t * (|C_tail| + 1) < ε / 3 := by
      rw [← div_div] at ht_tail; exact (lt_div_iff₀ (by positivity)).mp ht_tail
    have h2 : t * |R_tail| ≤ t * (|C_tail| + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [le_abs_self C_tail]) ht0.le
    linarith
  rw [Real.dist_eq, sub_zero, hΦ_decomp]
  linarith [abs_add_le (((n + 1 : ℝ) * (Convex.mixedVolumePair 1 (L₂ : Set E) (K : Set E) -
      Convex.mixedVolumePair 1 (L₂ : Set E) (Kt : Set E))) / t)
    (((n + 1).choose 2 : ℝ) * (Convex.mixedVolumePair 2 (L₁ : Set E) (K : Set E) -
      Convex.mixedVolumePair 2 (L₂ : Set E) (Kt : Set E))),
    abs_add_le (((n + 1 : ℝ) * (Convex.mixedVolumePair 1 (L₂ : Set E) (K : Set E) -
      Convex.mixedVolumePair 1 (L₂ : Set E) (Kt : Set E))) / t +
      ((n + 1).choose 2 : ℝ) * (Convex.mixedVolumePair 2 (L₁ : Set E) (K : Set E) -
        Convex.mixedVolumePair 2 (L₂ : Set E) (Kt : Set E))) (t * R_tail)]

private lemma integral_innerSupportFun_mul_d2_eq_zero {n : ℕ} (hn2 : 1 < n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hKc2 : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (Hg : homogC2Submodule (n + 1))
    (hHg_orth_det :
      ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        Hg.1 (y : EuclideanSpace ℝ (Fin (n + 1))) *
          LinearMap.det (tangentialHessian K.innerSupportFun
            (y : EuclideanSpace ℝ (Fin (n + 1)))) ∂(volume : Measure _).toSphere = 0)
    (hd1_all : ∀ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      LinearMap.mixedDiscriminant
        (fun j : Fin (Module.finrank ℝ (ℝ ∙ (y : EuclideanSpace ℝ (Fin (n + 1))))ᗮ) ↦
          if j.1 = 0 then tangentialHessian Hg.1 (y : EuclideanSpace ℝ (Fin (n + 1)))
          else tangentialHessian K.innerSupportFun (y : EuclideanSpace ℝ (Fin (n + 1)))) = 0)
    (hQ_orth : ∀ H : homogC2Submodule (n + 1),
      mixedC2BilinForm (by omega : 2 ≤ n + 1) (fun _ ↦ K) Hg H = 0) :
    ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      K.innerSupportFun (y : EuclideanSpace ℝ (Fin (n + 1))) *
        (-LinearMap.mixedDiscriminant
          (fun j : Fin (Module.finrank ℝ (ℝ ∙ (y : EuclideanSpace ℝ (Fin (n + 1))))ᗮ) ↦
            if j.1 ≤ 1 then tangentialHessian Hg.1 (y : EuclideanSpace ℝ (Fin (n + 1)))
            else tangentialHessian K.innerSupportFun (y : EuclideanSpace ℝ (Fin (n + 1)))))
      ∂(volume : Measure _).toSphere = 0 := by
  obtain ⟨δ, hδ_pos, hpert⟩ := exists_pos_isC2Plus_add_smul_homogC2 (by omega : 1 ≤ n) hKc2 h0 Hg
  have huniq := tendsto_nhds_unique
    (tendsto_volume_pert_div_sq_of_hd1 hn2 hKc2 h0 Hg hHg_orth_det hd1_all hδ_pos hpert)
    (tendsto_volume_pert_div_sq_zero hn2 hKc2 Hg hd1_all hQ_orth hδ_pos hpert)
  have hch_pos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ * (n.choose 2 : ℝ) :=
    mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.choose_pos hn2))
  have hint0 :
      ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        K.innerSupportFun (y : EuclideanSpace ℝ (Fin (n + 1))) *
          LinearMap.mixedDiscriminant
            (fun j : Fin (Module.finrank ℝ (ℝ ∙ (y : EuclideanSpace ℝ (Fin (n + 1))))ᗮ) ↦
              if j.1 ≤ 1 then tangentialHessian Hg.1 (y : EuclideanSpace ℝ (Fin (n + 1)))
              else tangentialHessian K.innerSupportFun (y : EuclideanSpace ℝ (Fin (n + 1))))
        ∂(volume : Measure _).toSphere = 0 :=
    (mul_eq_zero.mp huniq).resolve_left hch_pos.ne'
  simp_rw [mul_neg]; rw [integral_neg, hint0, neg_zero]

private lemma exists_inner_of_tangentialHessian_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hKc2 : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ) 2 g)
    (hhess : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      tangentialHessian (mulHomogC2 hKc2 hg).1 (x : EuclideanSpace ℝ (Fin (n + 1))) = 0) :
    ∃ w : EuclideanSpace ℝ (Fin (n + 1)),
      ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        g x = (K.innerSupportFun (x : EuclideanSpace ℝ (Fin (n + 1))))⁻¹ *
          ⟪(x : EuclideanSpace ℝ (Fin (n + 1))), w⟫ := by
  let E := EuclideanSpace ℝ (Fin (n + 1)); let S := Metric.sphere (0 : E) 1
  let Hg := mulHomogC2 hKc2 hg
  obtain ⟨hHg_diff, hHg_hom⟩ := mem_homogC2Submodule_iff.mp Hg.2
  have hfd_grad_Hg_zero (z : E) (hz : z ≠ 0) : fderiv ℝ (gradient Hg.1) z = 0 := by
    have hnz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let x : S := ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hz)⟩
    have hz_eq : z = ‖z‖ • (x : E) := by
      dsimp only [x]; rw [smul_smul, mul_inv_cancel₀ hnz_pos.ne', one_smul]
    rw [hz_eq, fderiv_gradient_smul_of_pos hHg_diff hHg_hom (sphere_val_ne_zero x) hnz_pos]
    suffices h0x : fderiv ℝ (gradient Hg.1) (x : E) = 0 by rw [h0x, smul_zero]
    ext v
    let xE := (x : E); let v_perp : (ℝ ∙ xE)ᗮ := (ℝ ∙ xE)ᗮ.orthogonalProjectionOnto v
    have hv_decomp : v = ⟪xE, v⟫ • xE + (v_perp : E) := by
      have hm : v - ⟪xE, v⟫ • xE ∈ (ℝ ∙ xE)ᗮ := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow,
          mul_one, sub_self]
      have h1 := (ℝ ∙ xE)ᗮ.starProjection_eq_self_iff.mpr hm
      rw [map_sub, map_smul, (ℝ ∙ xE)ᗮ.starProjection_apply_eq_zero_iff.mpr
        (Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton_self xE)),
        smul_zero, sub_zero] at h1
      change v = _ + (ℝ ∙ xE)ᗮ.starProjection v; rw [h1]; abel
    rw [hv_decomp, map_add, map_smul,
      fderiv_gradient_self hHg_diff hHg_hom (sphere_val_ne_zero x),
      ← coe_tangentialHessian_eq hHg_diff hHg_hom (sphere_val_ne_zero x) v_perp,
      hhess x]; simp
  let x₀ : S := ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩
  let w := gradient Hg.1 (x₀ : E)
  have hgrad_Hg_const (z : E) (hz : z ≠ 0) : gradient Hg.1 z = w :=
    eq_const_of_fderiv_eq_zero_on_compl_zero hn
      ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
        (fun _ hy ↦ ((hHg_diff.contDiffAt
          (isClosed_singleton.isOpen_compl.mem_nhds hy)).fderiv_right le_rfl).contDiffWithinAt))
      hfd_grad_Hg_zero hz (sphere_val_ne_zero x₀)
  refine ⟨w, fun x ↦ ?_⟩
  have heuler := inner_gradient_self_eq hHg_diff hHg_hom (sphere_val_ne_zero x)
  rw [hgrad_Hg_const (x : E) (sphere_val_ne_zero x), real_inner_comm] at heuler
  have hgx : Hg.1 (x : E) = K.innerSupportFun (x : E) * g x := by
    dsimp only [Hg, mulHomogC2]; rw [Metric.sphereZeroHomogExt_coe_sphere]
  have hh_ne := ((zero_mem_interior_iff_forall_sphere_pos K).mp h0 x).ne'
  calc g x = (K.innerSupportFun (x : E))⁻¹ * (K.innerSupportFun (x : E) * g x) := by
        rw [← mul_assoc, inv_mul_cancel₀ hh_ne, one_mul]
    _ = (K.innerSupportFun (x : E))⁻¹ * ⟪(x : E), w⟫ := by rw [← hgx, heuler]

private lemma supportLaplacian_sub_const {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hKc2 : K.IsC2Plus)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) (c : ℝ) :
    K.supportLaplacian (fun x ↦ f x - c) = K.supportLaplacian f := by
  funext x; have h1 := hKc2.supportLaplacian_add hf (contMDiff_const (c := -c)) x
  rw [hKc2.supportLaplacian_const (-c) x, add_zero] at h1; exact h1

private lemma integral_supportDirichletPairing_sub_const {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hKc2 : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) (c : ℝ) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        K.supportDirichletPairing (fun y ↦ f y - c) (fun y ↦ f y - c) x ∂K.coneVolumeMeasure =
      ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        K.supportDirichletPairing f f x ∂K.coneVolumeMeasure := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  have : CompactSpace S := sphere_compactSpace; have _ := hKc2.isFiniteMeasure_coneVolumeMeasure
  have hg : ContMDiff (𝓡 n) 𝓘(ℝ) 2 (fun x : S ↦ f x - c) := hf.sub (contMDiff_const (c := c))
  rw [← neg_inj,
    ← integral_mul_supportLaplacian_eq_neg_integral_supportDirichletPairing hn hKc2 h0 hg hg,
    ← integral_mul_supportLaplacian_eq_neg_integral_supportDirichletPairing hn hKc2 h0 hf hf,
    supportLaplacian_sub_const hKc2 hf c]
  have hrew : (fun x : S ↦ (f x - c) * K.supportLaplacian f x) =
      fun x : S ↦ f x * K.supportLaplacian f x - c * K.supportLaplacian f x := by funext x; ring
  rw [hrew, integral_sub (f := fun x : S ↦ f x * K.supportLaplacian f x)
        (g := fun x : S ↦ c * K.supportLaplacian f x)
      (integrable_of_continuous_sphere _ (hf.continuous.mul (hKc2.continuous_supportLaplacian hf)))
      (integrable_of_continuous_sphere _
        (continuous_const.mul (hKc2.continuous_supportLaplacian hf))),
    integral_const_mul, integral_supportLaplacian_eq_zero hn hKc2 h0 hf, mul_zero, sub_zero]

/-- **Equality characterization in the local Brunn–Minkowski inequality on $\mathbb{S}^n$**:
for $n \ge 1$, a smooth strictly convex body $K \subseteq \mathbb{R}^{n+1}$ with
$0 \in \mathrm{int}(K)$, and $f \in C^2(\mathbb{S}^n)$, equality holds in
`ConvexBody.localBrunnMinkowski_sphere` if and only if
$$f(x) = c + h_K(x)^{-1}\langle x, w\rangle$$
for some $c \in \mathbb{R}$ and $w \in \mathbb{R}^{n+1}$. -/
theorem localBrunnMinkowski_sphere_eq_iff {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) :
    ((n : ℝ) * ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          f x ^ 2 ∂K.coneVolumeMeasure =
        (∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
            K.supportDirichletPairing f f x ∂K.coneVolumeMeasure) +
          (n : ℝ) * (∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
            f x ∂K.coneVolumeMeasure) ^ 2 / (K.coneVolumeMeasure Set.univ).toReal) ↔
      ∃ (c : ℝ) (w : EuclideanSpace ℝ (Fin (n + 1))),
        ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          f x = c + (K.innerSupportFun (x : EuclideanSpace ℝ (Fin (n + 1))))⁻¹ *
            ⟪(x : EuclideanSpace ℝ (Fin (n + 1))), w⟫ := by
  let E := EuclideanSpace ℝ (Fin (n + 1)); let S := Metric.sphere (0 : E) 1
  let σ : Measure S := (volume : Measure E).toSphere; have : CompactSpace S := sphere_compactSpace
  have hKc2 := hK.isC2Plus; have _ := hKc2.isFiniteMeasure_coneVolumeMeasure
  have hKc2_diff : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set E) := (isC2Plus_iff.mp hKc2).1
  have hV_pos := coneVolumeMeasure_real_univ_pos hKc2 h0
  have hV_ne : (K.coneVolumeMeasure Set.univ).toReal ≠ 0 := by
    rw [← Measure.real_def]; exact hV_pos.ne'
  constructor
  · intro heq
    let c := (∫ x : S, f x ∂K.coneVolumeMeasure) / (K.coneVolumeMeasure Set.univ).toReal
    let g : S → ℝ := fun x ↦ f x - c
    have hg : ContMDiff (𝓡 n) 𝓘(ℝ) 2 g := hf.sub (contMDiff_const (c := c))
    have hg_int : ∫ x : S, g x ∂K.coneVolumeMeasure = 0 := by
      rw [integral_sub (integrable_of_continuous_sphere _ hf.continuous) (integrable_const c),
        integral_const, smul_eq_mul, Measure.real]
      dsimp only [c]; rw [mul_div_cancel₀ _ hV_ne, sub_self]
    have hLg_eq : K.supportLaplacian g = K.supportLaplacian f :=
      supportLaplacian_sub_const hKc2 hf c
    have hg_sq_eq :
        ∫ x : S, g x ^ 2 ∂K.coneVolumeMeasure =
          (∫ x : S, f x ^ 2 ∂K.coneVolumeMeasure) -
            (∫ x : S, f x ∂K.coneVolumeMeasure) ^ 2 / (K.coneVolumeMeasure Set.univ).toReal := by
      have hrew : (fun x : S ↦ g x ^ 2) = fun x : S ↦ f x ^ 2 - 2 * c * f x + c ^ 2 := by
        funext x; dsimp only [g]; ring
      rw [hrew, integral_add (f := fun x : S ↦ f x ^ 2 - 2 * c * f x) (g := fun _ : S ↦ c ^ 2)
            (integrable_of_continuous_sphere _
              ((hf.continuous.pow 2).sub (continuous_const.mul hf.continuous)))
            (integrable_const _),
        integral_sub (f := fun x : S ↦ f x ^ 2) (g := fun x : S ↦ 2 * c * f x)
            (integrable_of_continuous_sphere _ (hf.continuous.pow 2))
            (integrable_of_continuous_sphere _ (continuous_const.mul hf.continuous)),
        integral_const_mul, integral_const, smul_eq_mul, Measure.real]
      dsimp only [c]; field_simp [hV_ne]; ring
    have hEg_eq :
        ∫ x : S, K.supportDirichletPairing g g x ∂K.coneVolumeMeasure =
          ∫ x : S, K.supportDirichletPairing f f x ∂K.coneVolumeMeasure :=
      integral_supportDirichletPairing_sub_const hn hKc2 h0 hf c
    have hg_bal :
        ∫ x : S, g x * (K.supportLaplacian g x + (n : ℝ) * g x) ∂K.coneVolumeMeasure = 0 := by
      have hrew : (fun x : S ↦ g x * (K.supportLaplacian g x + (n : ℝ) * g x)) =
          fun x : S ↦ g x * K.supportLaplacian g x + (n : ℝ) * g x ^ 2 := by funext x; ring
      rw [hrew, integral_add (f := fun x : S ↦ g x * K.supportLaplacian g x)
            (g := fun x : S ↦ (n : ℝ) * g x ^ 2)
            (integrable_of_continuous_sphere _
              (hg.continuous.mul (hKc2.continuous_supportLaplacian hg)))
            (integrable_of_continuous_sphere _ (continuous_const.mul (hg.continuous.pow 2))),
        integral_mul_supportLaplacian_eq_neg_integral_supportDirichletPairing hn hKc2 h0 hg hg,
        integral_const_mul, hEg_eq, hg_sq_eq]
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      rw [mul_sub, mul_div_assoc] at *; linarith
    let Q := mixedC2BilinForm (by omega : 2 ≤ n + 1) (fun _ ↦ K)
    let hK_elem : homogC2Submodule (n + 1) :=
      ⟨K.innerSupportFun, hKc2.innerSupportFun_mem_homogC2Submodule⟩
    let Hg := mulHomogC2 hKc2 hg
    obtain ⟨hHg_diff, _⟩ := mem_homogC2Submodule_iff.mp Hg.2
    have hHg_orth_det :
        ∫ y : S, Hg.1 (y : E) *
          LinearMap.det (tangentialHessian K.innerSupportFun (y : E)) ∂σ = 0 := by
      have h1 := hg_int; rw [integral_coneVolumeMeasure_eq_integral hKc2 h0] at h1
      refine (integral_congr_ae (ae_of_all _ fun y ↦ ?_)).trans h1
      dsimp only [Hg, mulHomogC2]; rw [Metric.sphereZeroHomogExt_coe_sphere]; ring
    have hQ_gg : Q Hg Hg = 0 := by
      have h1 := mixedC2BilinForm_eq_integral_supportLaplacian hn hKc2 h0 hg hg
      rw [hg_bal] at h1; exact (mul_eq_zero.mp h1).resolve_left (by positivity)
    have h1_elem : mulHomogC2 hKc2 (contMDiff_const (c := (1 : ℝ))) = hK_elem :=
      homogC2Submodule_ext_sphere fun x ↦ by
        dsimp only [mulHomogC2, hK_elem]; simp [Metric.sphereZeroHomogExt_coe_sphere]
    have hQ_g1 : Q Hg hK_elem = 0 := by
      have h1 : (n : ℝ) * ((n : ℝ) + 1) *
          Q Hg (mulHomogC2 hKc2 (contMDiff_const (c := (1 : ℝ)))) = _ :=
        mixedC2BilinForm_eq_integral_supportLaplacian hn hKc2 h0 hg (contMDiff_const (c := (1 : ℝ)))
      rw [h1_elem] at h1
      simp only [hKc2.supportLaplacian_const (1 : ℝ), zero_add, mul_one, integral_mul_const] at h1
      rw [hg_int, zero_mul] at h1; exact (mul_eq_zero.mp h1).resolve_left (by positivity)
    have hQ_11_pos : 0 < Q hK_elem hK_elem := by
      have h1 : (n : ℝ) * ((n : ℝ) + 1) *
          Q (mulHomogC2 hKc2 (contMDiff_const (c := (1 : ℝ))))
            (mulHomogC2 hKc2 (contMDiff_const (c := (1 : ℝ)))) = _ :=
        mixedC2BilinForm_eq_integral_supportLaplacian hn hKc2 h0
          (contMDiff_const (c := (1 : ℝ))) (contMDiff_const (c := (1 : ℝ)))
      rw [h1_elem] at h1
      simp only [hKc2.supportLaplacian_const (1 : ℝ), zero_add, mul_one, one_mul, integral_const,
        smul_eq_mul] at h1
      have hpos : 0 < (n : ℝ) * ((n : ℝ) + 1) * Q hK_elem hK_elem := by rw [h1]; positivity
      exact pos_of_mul_pos_right hpos (by positivity)
    have hQ_orth (H : homogC2Submodule (n + 1)) : Q Hg H = 0 := by
      have hsym : ∀ x y : homogC2Submodule (n + 1), Q x y = Q y x :=
        (mixedC2BilinForm_isSymm (by omega : 2 ≤ n + 1) (fun _ : Fin ((n + 1) - 2) ↦ K)).eq
      have hquad (s : ℝ) :
          2 * s * (Q Hg H * Q hK_elem hK_elem) +
            s ^ 2 * (Q H H * Q hK_elem hK_elem - Q H hK_elem ^ 2) ≤ 0 := by
        have h1 := mixedC2BilinForm_const_mul_self_le_sq hn hKc2 h0 (Hg + s • H)
        change Q (Hg + s • H) (Hg + s • H) * Q hK_elem hK_elem ≤ Q (Hg + s • H) hK_elem ^ 2 at h1
        rw [map_add, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.add_apply,
          LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
          hQ_gg, hQ_g1, hsym H Hg] at h1
        simp only [smul_eq_mul] at h1; nlinarith
      exact eq_zero_of_quadratic_nonpos hQ_11_pos hquad
    have hdetK_cont : Continuous fun y : S ↦
        LinearMap.det (tangentialHessian K.innerSupportFun (y : E)) :=
      (continuous_det_tangentialHessian_mix_sphere hKc2 Hg (fun _ ↦ 0)).congr fun y ↦ by
        simp [LinearMap.mixedDiscriminant_const]
    let r : S → ℝ := fun x ↦ K.supportLaplacian g x + (n : ℝ) * g x
    let w_res : S → ℝ := fun x ↦ LinearMap.det (tangentialHessian K.innerSupportFun (x : E)) * r x
    have hw_cont : Continuous w_res := hdetK_cont.mul
      ((hKc2.continuous_supportLaplacian hg).add (continuous_const.mul hg.continuous))
    have hw_zero : ∀ x : S, w_res x = 0 :=
      eq_zero_of_integral_mul_homogC2_eq_zero hw_cont fun H ↦ by
        obtain ⟨hφ_c2, _⟩ := homogC2Submodule_of_div_innerSupportFun hKc2 h0 H
        let φ : S → ℝ := fun x ↦ (K.innerSupportFun (x : E))⁻¹ * H.1 (x : E)
        have hH_eq : mulHomogC2 hKc2 hφ_c2 = H := homogC2Submodule_ext_sphere fun x ↦ by
          dsimp only [mulHomogC2, φ]; rw [Metric.sphereZeroHomogExt_coe_sphere, ← mul_assoc,
            mul_inv_cancel₀ ((zero_mem_interior_iff_forall_sphere_pos K).mp h0 x).ne', one_mul]
        have h1 : (n : ℝ) * ((n : ℝ) + 1) * Q (mulHomogC2 hKc2 hφ_c2) Hg = _ :=
          mixedC2BilinForm_eq_integral_supportLaplacian hn hKc2 h0 hφ_c2 hg
        rw [hH_eq, (mixedC2BilinForm_isSymm (by omega : 2 ≤ n + 1) _).eq H Hg, hQ_orth H, mul_zero,
          integral_coneVolumeMeasure_eq_integral hKc2 h0] at h1
        refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans h1.symm
        dsimp only [φ, w_res, r]
        have hh_ne := ((zero_mem_interior_iff_forall_sphere_pos K).mp h0 x).ne'
        calc H.1 (x : E) * (LinearMap.det (tangentialHessian K.innerSupportFun (x : E)) *
                (K.supportLaplacian g x + (n : ℝ) * g x))
            = ((K.innerSupportFun (x : E))⁻¹ * K.innerSupportFun (x : E)) *
                (H.1 (x : E) * (LinearMap.det (tangentialHessian K.innerSupportFun (x : E)) *
                  (K.supportLaplacian g x + (n : ℝ) * g x))) := by
              rw [inv_mul_cancel₀ hh_ne, one_mul]
          _ = ((K.innerSupportFun (x : E))⁻¹ * H.1 (x : E)) *
                (K.supportLaplacian g x + (n : ℝ) * g x) *
                (K.innerSupportFun (x : E) *
                  LinearMap.det (tangentialHessian K.innerSupportFun (x : E))) := by ring
    have hr_zero (x : S) : r x = 0 :=
      (mul_eq_zero.mp (hw_zero x)).resolve_left (hKc2.det_tangentialHessian_pos x).ne'
    have hd1_all (y : S) : LinearMap.mixedDiscriminant
        (fun j : Fin (Module.finrank ℝ (ℝ ∙ (y : E))ᗮ) ↦
          if j.1 = 0 then tangentialHessian Hg.1 (y : E)
          else tangentialHessian K.innerSupportFun (y : E)) = 0 := by
      have h1 := hr_zero y; dsimp only [r, Hg, mulHomogC2] at h1 ⊢; rw [supportLaplacian_def] at h1
      have htr_y : LinearMap.trace ℝ _
          (K.tangentialHessianInv y ∘ₗ tangentialHessian (fun z ↦ K.innerSupportFun z *
            Metric.sphereZeroHomogExt g z) (y : E)) = 0 := by linarith
      have hupd : (fun j : Fin (Module.finrank ℝ (ℝ ∙ (y : E))ᗮ) ↦
          if j.1 = 0 then tangentialHessian (fun z ↦ K.innerSupportFun z *
            Metric.sphereZeroHomogExt g z) (y : E)
          else tangentialHessian K.innerSupportFun (y : E)) =
          Function.update (fun _ ↦ tangentialHessian K.innerSupportFun (y : E))
            ⟨0, by rw [finrank_orth_sphere y]; omega⟩
            (tangentialHessian (fun z ↦ K.innerSupportFun z *
              Metric.sphereZeroHomogExt g z) (y : E)) := by
        funext j; by_cases hj : j = ⟨0, by rw [finrank_orth_sphere y]; omega⟩
        · subst hj; simp
        · simp [hj, show j.1 ≠ 0 from fun h ↦ hj (Fin.ext h)]
      rw [hupd, LinearMap.mixedDiscriminant_update_eq_trace _
        (hKc2.tangentialHessianInv_comp_tangentialHessian y), htr_y, mul_zero]
    have hhess_Hg_zero (x : S) : tangentialHessian Hg.1 (x : E) = 0 := by
      let W := (ℝ ∙ (x : E))ᗮ
      let A := tangentialHessian K.innerSupportFun (x : E)
      let B := tangentialHessian Hg.1 (x : E)
      have hA_sym : A.IsSymmetric := tangentialHessian_isSymmetric hKc2_diff (sphere_val_ne_zero x)
      have hB_sym : B.IsSymmetric := tangentialHessian_isSymmetric hHg_diff (sphere_val_ne_zero x)
      rcases Nat.eq_or_lt_of_le hn with rfl | hn2
      · refine LinearMap.eq_zero_of_mixedDiscriminant_eq_zero
          hA_sym (fun v hv ↦ hKc2.tangentialHessian_pos x hv) hB_sym
          (Or.inl ⟨finrank_orth_sphere x, ?_⟩)
        have h1 := hd1_all x
        have hW : Module.finrank ℝ W = 1 := finrank_orth_sphere x
        have hfun : (fun j : Fin (Module.finrank ℝ W) ↦ if j.1 = 0 then B else A) =
            fun _ ↦ B := by
          funext j; have hj0 : j.1 = 0 := by have := j.2; omega
          simp [hj0]
        rwa [hfun, LinearMap.mixedDiscriminant_const] at h1
      · have hm2 : 2 ≤ Module.finrank ℝ W := by rw [finrank_orth_sphere x]; omega
        let d₂ (y : S) : ℝ := LinearMap.mixedDiscriminant
          (fun j : Fin (Module.finrank ℝ (ℝ ∙ (y : E))ᗮ) ↦
            if j.1 ≤ 1 then tangentialHessian Hg.1 (y : E)
            else tangentialHessian K.innerSupportFun (y : E))
        have hd₂_nonpos (y : S) : d₂ y ≤ 0 :=
          LinearMap.mixedDiscriminant_two_nonpos_of_one_eq_zero
            (by rw [finrank_orth_sphere y]; omega)
            (tangentialHessian_isSymmetric hKc2_diff (sphere_val_ne_zero y))
            (fun v hv ↦ hKc2.tangentialHessian_pos y hv)
            (tangentialHessian_isSymmetric hHg_diff (sphere_val_ne_zero y)) (hd1_all y)
        have hd₂_cont : Continuous d₂ :=
          (continuous_det_tangentialHessian_mix_sphere hKc2 Hg
            (fun i : Fin n ↦ if i.1 ≤ 1 then 1 else 0)).congr fun y ↦ by
              dsimp only [d₂]; congr 1; funext j; by_cases hj : j.1 ≤ 1 <;> simp [hj]
        have hd₂_int : ∫ y : S, K.innerSupportFun (y : E) * (-d₂ y) ∂σ = 0 :=
          integral_innerSupportFun_mul_d2_eq_zero hn2 hKc2 h0 Hg hHg_orth_det hd1_all hQ_orth
        have hd₂_zero : d₂ x = 0 := by
          have hcont_neg : Continuous fun y : S ↦ K.innerSupportFun (y : E) * (-d₂ y) :=
            (hKc2_diff.continuousOn.comp_continuous continuous_subtype_val
              sphere_val_ne_zero).mul hd₂_cont.neg
          have hae := (integral_eq_zero_iff_of_nonneg (fun y ↦ mul_nonneg
              ((zero_mem_interior_iff_forall_sphere_pos K).mp h0 y).le
              (neg_nonneg.mpr (hd₂_nonpos y)))
            (integrable_of_continuous_sphere _ hcont_neg)).mp hd₂_int
          have heq0 := (hcont_neg.ae_eq_iff_eq (μ := σ) continuous_zero).mp hae
          exact neg_eq_zero.mp ((mul_eq_zero.mp (congrFun heq0 x)).resolve_left
            ((zero_mem_interior_iff_forall_sphere_pos K).mp h0 x).ne')
        exact LinearMap.eq_zero_of_mixedDiscriminant_eq_zero
          hA_sym (fun v hv ↦ hKc2.tangentialHessian_pos x hv) hB_sym
          (Or.inr ⟨hm2, hd1_all x, hd₂_zero⟩)
    obtain ⟨w, hw⟩ := exists_inner_of_tangentialHessian_eq_zero hn hKc2 h0 hg hhess_Hg_zero
    refine ⟨c, w, fun x ↦ ?_⟩; have hx := hw x; dsimp only [g] at hx; linarith
  · rintro ⟨c, w, hfw⟩
    let φ : S → ℝ := fun x ↦ (K.innerSupportFun (x : E))⁻¹ * ⟪(x : E), w⟫
    obtain ⟨hφ_c2', hφ_mul'⟩ := homogC2Submodule_of_div_innerSupportFun hKc2 h0
      ⟨fun z ↦ ⟪w, z⟫, inner_left_mem_homogC2Submodule w⟩
    have hφ_eq_aux : (fun x : S ↦ (K.innerSupportFun (x : E))⁻¹ * ⟪w, (x : E)⟫) = φ := by
      funext x; dsimp only [φ]; rw [real_inner_comm]
    have hφ_c2 : ContMDiff (𝓡 n) 𝓘(ℝ) 2 φ := hφ_eq_aux ▸ hφ_c2'
    have hφ_mul (z : E) (hz : z ≠ 0) :
        K.innerSupportFun z * Metric.sphereZeroHomogExt φ z = ⟪w, z⟫ :=
      hφ_eq_aux ▸ hφ_mul' z hz
    have hf_eq : f = fun x ↦ c + φ x := funext hfw
    have hLφ (x : S) : K.supportLaplacian φ x = -(n : ℝ) * φ x := by
      rw [supportLaplacian_def]
      have hev : (fun z : E ↦ K.innerSupportFun z * Metric.sphereZeroHomogExt φ z) =ᶠ[𝓝 (x : E)]
          fun z : E ↦ ⟪w, z⟫ := by
        filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds (sphere_val_ne_zero x)] with z hz
        exact hφ_mul z hz
      have hhess0 : tangentialHessian
          (fun z : E ↦ K.innerSupportFun z * Metric.sphereZeroHomogExt φ z) (x : E) = 0 := by
        refine LinearMap.ext fun v ↦ Subtype.ext ?_
        simp only [tangentialHessian_apply, LinearMap.zero_apply, Submodule.coe_zero]
        have hg_ev : gradient (fun z : E ↦
            K.innerSupportFun z * Metric.sphereZeroHomogExt φ z) =ᶠ[𝓝 (x : E)] fun _ : E ↦ w := by
          filter_upwards [hev.eventuallyEq_nhds] with y hy
          have hlin : fderiv ℝ (fun z : E ↦ ⟪w, z⟫) y = InnerProductSpace.toDual ℝ E w :=
            ((InnerProductSpace.toDual ℝ E w).hasFDerivAt).fderiv
          rw [gradient, hy.fderiv_eq, hlin]; exact (InnerProductSpace.toDual ℝ E).symm_apply_apply w
        rw [hg_ev.fderiv_eq, fderiv_const_apply]; simp
      rw [hhess0, LinearMap.comp_zero, map_zero, zero_sub]; ring
    have hφ_int : ∫ x : S, φ x ∂K.coneVolumeMeasure = 0 :=
      integral_inv_innerSupportFun_mul_inner_coneVolumeMeasure hKc2 h0 w
    have hf_int :
        ∫ x : S, f x ∂K.coneVolumeMeasure = c * (K.coneVolumeMeasure Set.univ).toReal := by
      rw [hf_eq, integral_add (f := fun _ : S ↦ c) (g := φ)
        (integrable_const c) (integrable_of_continuous_sphere _ hφ_c2.continuous),
        integral_const, smul_eq_mul, Measure.real, hφ_int, add_zero, mul_comm]
    have hf_sq_int :
        ∫ x : S, f x ^ 2 ∂K.coneVolumeMeasure =
          c ^ 2 * (K.coneVolumeMeasure Set.univ).toReal +
            ∫ x : S, φ x ^ 2 ∂K.coneVolumeMeasure := by
      have hrew : (fun x : S ↦ f x ^ 2) = fun x : S ↦ c ^ 2 + 2 * c * φ x + φ x ^ 2 := by
        funext x; rw [hf_eq]; ring
      rw [hrew, integral_add (f := fun x : S ↦ c ^ 2 + 2 * c * φ x) (g := fun x : S ↦ φ x ^ 2)
            (integrable_of_continuous_sphere _
              (continuous_const.add (continuous_const.mul hφ_c2.continuous)))
            (integrable_of_continuous_sphere _ (hφ_c2.continuous.pow 2)),
        integral_add (f := fun _ : S ↦ c ^ 2) (g := fun x : S ↦ 2 * c * φ x) (integrable_const _)
            (integrable_of_continuous_sphere _ (continuous_const.mul hφ_c2.continuous)),
        integral_const, smul_eq_mul, Measure.real, integral_const_mul, hφ_int]; ring
    have hE_int :
        ∫ x : S, K.supportDirichletPairing f f x ∂K.coneVolumeMeasure =
          (n : ℝ) * ∫ x : S, φ x ^ 2 ∂K.coneVolumeMeasure := by
      have hφ_sub : (fun x : S ↦ f x - c) = φ := funext fun x ↦ by rw [hf_eq]; ring
      rw [← integral_supportDirichletPairing_sub_const hn hKc2 h0 hf c, hφ_sub, ← neg_inj,
        ← integral_mul_supportLaplacian_eq_neg_integral_supportDirichletPairing
          hn hKc2 h0 hφ_c2 hφ_c2]
      have hrew : (fun x : S ↦ φ x * K.supportLaplacian φ x) = fun x : S ↦ -(n : ℝ) * φ x ^ 2 := by
        funext x; rw [hLφ x]; ring
      rw [hrew, integral_const_mul]; ring
    rw [hf_sq_int, hE_int, hf_int]; field_simp [hV_ne]; ring

/-- Centered form of `ConvexBody.localBrunnMinkowski_sphere_eq_iff`: when
$\int_{\mathbb{S}^n} f\,\mathrm{d}V_K = 0$, equality holds if and only if
$f(x) = h_K(x)^{-1}\langle x, w\rangle$ for some $w \in \mathbb{R}^{n+1}$. -/
theorem localBrunnMinkowski_sphere_eq_iff_of_integral_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f)
    (hf_int : ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      f x ∂K.coneVolumeMeasure = 0) :
    ((n : ℝ) * ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          f x ^ 2 ∂K.coneVolumeMeasure =
        ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          K.supportDirichletPairing f f x ∂K.coneVolumeMeasure) ↔
      ∃ w : EuclideanSpace ℝ (Fin (n + 1)),
        ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          f x = (K.innerSupportFun (x : EuclideanSpace ℝ (Fin (n + 1))))⁻¹ *
            ⟪(x : EuclideanSpace ℝ (Fin (n + 1))), w⟫ := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  have : CompactSpace S := sphere_compactSpace; have hKc2 := hK.isC2Plus
  have _ := hKc2.isFiniteMeasure_coneVolumeMeasure
  have hiff := localBrunnMinkowski_sphere_eq_iff hn hK h0 hf
  rw [hf_int, zero_pow two_ne_zero, mul_zero, zero_div, add_zero] at hiff
  refine hiff.trans ⟨fun ⟨c, w, hw⟩ ↦ ⟨w, fun x ↦ ?_⟩, fun ⟨w, hw⟩ ↦ ⟨0, w, fun x ↦ by simp [hw x]⟩⟩
  have h0_int : ∫ y : S, f y ∂K.coneVolumeMeasure = c * (K.coneVolumeMeasure Set.univ).toReal := by
    let ψ : S → ℝ := fun y ↦ (K.innerSupportFun (y : EuclideanSpace ℝ (Fin (n + 1))))⁻¹ *
      ⟪(y : EuclideanSpace ℝ (Fin (n + 1))), w⟫
    have hψ_cont : Continuous ψ :=
      (((isC2Plus_iff.mp hKc2).1.continuousOn.comp_continuous continuous_subtype_val
        sphere_val_ne_zero).inv₀
        fun y ↦ ((zero_mem_interior_iff_forall_sphere_pos K).mp h0 y).ne').mul
        (continuous_subtype_val.inner continuous_const)
    rw [show f = fun y : S ↦ c + ψ y from funext hw, integral_add (f := fun _ : S ↦ c) (g := ψ)
        (integrable_const c) (integrable_of_continuous_sphere _ hψ_cont),
      integral_const, smul_eq_mul, Measure.real,
      integral_inv_innerSupportFun_mul_inner_coneVolumeMeasure hKc2 h0 w, add_zero, mul_comm]
  have hc0 : c = 0 := (mul_eq_zero.mp (h0_int.symm.trans hf_int)).resolve_right
    (coneVolumeMeasure_real_univ_pos hKc2 h0).ne'
  simpa [hc0] using hw x

/-- **Gradient-to-Laplacian Poincaré inequality on $\mathbb{S}^n$**: for $n \ge 1$, a smooth
strictly convex body $K \subseteq \mathbb{R}^{n+1}$ with $0 \in \mathrm{int}(K)$, and every
$f \in C^2(\mathbb{S}^n)$,
$$n \int_{\mathbb{S}^n} \mathcal{E}_K(f, f)(x)\,\mathrm{d}V_K(x) \le
  \int_{\mathbb{S}^n} \bigl(L_K f(x)\bigr)^2\,\mathrm{d}V_K(x).$$ -/
theorem localBrunnMinkowski_grad_le_laplacian_sq {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) :
    (n : ℝ) * ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        K.supportDirichletPairing f f x ∂K.coneVolumeMeasure ≤
      ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        (K.supportLaplacian f x) ^ 2 ∂K.coneVolumeMeasure := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  have : CompactSpace S := sphere_compactSpace; have hKc2 := hK.isC2Plus
  have _ := hKc2.isFiniteMeasure_coneVolumeMeasure
  have hV_pos := coneVolumeMeasure_real_univ_pos hKc2 h0
  have hV_ne : (K.coneVolumeMeasure Set.univ).toReal ≠ 0 := hV_pos.ne'
  let c := (∫ x : S, f x ∂K.coneVolumeMeasure) / (K.coneVolumeMeasure Set.univ).toReal
  let g : S → ℝ := fun x ↦ f x - c
  have hg : ContMDiff (𝓡 n) 𝓘(ℝ) 2 g := hf.sub (contMDiff_const (c := c))
  have hg_int : ∫ x : S, g x ∂K.coneVolumeMeasure = 0 := by
    rw [integral_sub (integrable_of_continuous_sphere _ hf.continuous) (integrable_const c),
      integral_const, smul_eq_mul, Measure.real]
    dsimp only [c]; rw [mul_div_cancel₀ _ hV_ne, sub_self]
  have hLg_eq : K.supportLaplacian g = K.supportLaplacian f := supportLaplacian_sub_const hKc2 hf c
  have hEg_eq :
      ∫ x : S, K.supportDirichletPairing g g x ∂K.coneVolumeMeasure =
        ∫ x : S, K.supportDirichletPairing f f x ∂K.coneVolumeMeasure :=
    integral_supportDirichletPairing_sub_const hn hKc2 h0 hf c
  have hbm := localBrunnMinkowski_sphere hn hK h0 (hg.of_le (by simp))
  rw [hg_int, zero_pow two_ne_zero, mul_zero, zero_div, add_zero, hEg_eq] at hbm
  set E_int := ∫ x : S, K.supportDirichletPairing f f x ∂K.coneVolumeMeasure
  set G_int := ∫ x : S, g x ^ 2 ∂K.coneVolumeMeasure
  set L_int := ∫ x : S, (K.supportLaplacian f x) ^ 2 ∂K.coneVolumeMeasure
  have hE_nonneg : 0 ≤ E_int := integral_nonneg fun x ↦ hKc2.supportDirichletPairing_nonneg h0 f x
  have hL_nonneg : 0 ≤ L_int := integral_nonneg fun x ↦ sq_nonneg (K.supportLaplacian f x)
  have hE_ibp : E_int = -∫ x : S, g x * K.supportLaplacian f x ∂K.coneVolumeMeasure := by
    have h1 :=
      integral_mul_supportLaplacian_eq_neg_integral_supportDirichletPairing hn hKc2 h0 hg hg
    rw [hLg_eq] at h1; linarith
  have hcs : E_int ^ 2 ≤ G_int * L_int := by
    have hquad (t : ℝ) : 0 ≤ t ^ 2 * G_int + 2 * t * (-E_int) + L_int := by
      have hnn : 0 ≤ ∫ x : S, (t * g x + K.supportLaplacian f x) ^ 2 ∂K.coneVolumeMeasure :=
        integral_nonneg fun x ↦ sq_nonneg _
      have hrew : (fun x : S ↦ (t * g x + K.supportLaplacian f x) ^ 2) =
          fun x : S ↦ t ^ 2 * g x ^ 2 + 2 * t * (g x * K.supportLaplacian f x) +
            (K.supportLaplacian f x) ^ 2 := by funext x; ring
      have hc_g2 : Integrable (fun x : S ↦ t ^ 2 * g x ^ 2) K.coneVolumeMeasure :=
        integrable_of_continuous_sphere _ (continuous_const.mul (hg.continuous.pow 2))
      have hc_gL :
          Integrable (fun x : S ↦ 2 * t * (g x * K.supportLaplacian f x)) K.coneVolumeMeasure :=
        integrable_of_continuous_sphere _
          (continuous_const.mul (hg.continuous.mul (hKc2.continuous_supportLaplacian hf)))
      rw [hrew, integral_add
            (f := fun x : S ↦ t ^ 2 * g x ^ 2 + 2 * t * (g x * K.supportLaplacian f x))
            (g := fun x : S ↦ (K.supportLaplacian f x) ^ 2) (hc_g2.add hc_gL)
            (integrable_of_continuous_sphere _ ((hKc2.continuous_supportLaplacian hf).pow 2)),
          integral_add (f := fun x : S ↦ t ^ 2 * g x ^ 2)
            (g := fun x : S ↦ 2 * t * (g x * K.supportLaplacian f x)) hc_g2 hc_gL,
          integral_const_mul, integral_const_mul] at hnn
      dsimp only [G_int, L_int]; rw [hE_ibp]; linarith
    have hdisc := discrim_le_zero (a := G_int) (b := -2 * E_int) (c := L_int) fun t ↦ by
      have h1 := hquad t; linarith [show t * t = t ^ 2 from (sq t).symm]
    change (-2 * E_int) ^ 2 - 4 * G_int * L_int ≤ 0 at hdisc; nlinarith
  rcases eq_or_lt_of_le hE_nonneg with hE0 | hE_pos
  · rw [← hE0, mul_zero]; exact hL_nonneg
  · have hmul : (n : ℝ) * E_int ^ 2 ≤ E_int * L_int :=
      (mul_le_mul_of_nonneg_left hcs (by positivity)).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hbm hL_nonneg)
    exact le_of_mul_le_mul_left (by nlinarith) hE_pos

/-- Concrete equality witness on `EuclideanSpace ℝ (Fin 3)`: for $K = B^3$ and the coordinate height
$f(x) = \langle x, e_0\rangle$, both sides of the local Brunn–Minkowski inequality equal
$\frac{8}{3}\pi$. -/
theorem localBrunnMinkowski_unitBall_fin_three_eq :
    let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
      fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin 3)), EuclideanSpace.single 0 (1 : ℝ)⟫
    (2 : ℝ) * ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        f x ^ 2 ∂(unitBall 3).coneVolumeMeasure =
      (∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          (unitBall 3).supportDirichletPairing f f x ∂(unitBall 3).coneVolumeMeasure) +
        (2 : ℝ) * (∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          f x ∂(unitBall 3).coneVolumeMeasure) ^ 2 /
          ((unitBall 3).coneVolumeMeasure Set.univ).toReal ∧
      (2 : ℝ) * ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        f x ^ 2 ∂(unitBall 3).coneVolumeMeasure = 8 / 3 * Real.pi := by
  intro f; let E := EuclideanSpace ℝ (Fin 3); let S := Metric.sphere (0 : E) 1
  have : Fact (Module.finrank ℝ E = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ) 2 f :=
    (Metric.contMDiff_restrict_sphere_of_contDiffOn (n := 2)
      (InnerProductSpace.toDual ℝ E (EuclideanSpace.single 0 (1 : ℝ))).contDiff.contDiffOn).congr
      fun x ↦ real_inner_comm _ _
  have heq := (localBrunnMinkowski_sphere_eq_iff (by decide : 1 ≤ 2)
    ((unitBall_def 3).symm ▸ IsSmoothStrictlyConvex.closedBall 0 zero_lt_one)
    (zero_mem_interior_unitBall 3) hf).mpr ⟨0, EuclideanSpace.single 0 1, fun x ↦ by
      rw [innerSupportFun_unitBall 3 (x : E), norm_eq_of_mem_sphere x]; simp [f]⟩
  refine ⟨heq, ?_⟩
  rw [show (unitBall 3 : ConvexBody E) = unitBall (2 + 1) from rfl, coneVolumeMeasure_unitBall 2]
  have hmass : ((volume : Measure E).toSphere).real Set.univ = 4 * Real.pi := by
    have h1 := coneVolumeMeasure_real_univ
      (n := 2) (isC2Plus_unitBall 3) (zero_mem_interior_unitBall 3)
    rw [show (unitBall 3 : ConvexBody E) = unitBall (2 + 1) from rfl, coneVolumeMeasure_unitBall 2,
      volume_real_unitBall_eq, unitBallVol_three] at h1
    rw [Measure.real] at h1 ⊢; linarith
  have hmom := Metric.three_mul_integral_sphere_inner_sq_fin_three; rw [hmass] at hmom
  change (2 : ℝ) * ∫ x : S, ⟪(x : E), EuclideanSpace.single 0 (1 : ℝ)⟫ ^ 2
    ∂(volume : Measure E).toSphere = 8 / 3 * Real.pi
  linarith
end LocalBrunnMinkowskiEquality
end ConvexBody
end
