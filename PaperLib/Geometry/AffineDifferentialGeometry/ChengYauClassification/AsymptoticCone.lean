/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.CompletenessBounds
public import PaperLib.Geometry.AffineDifferentialGeometry.HyperbolicSphere.Asymptotics

import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Order.IntermediateValue

/-!
# Asymptotic Sharp Convex Cone of Complete Hyperbolic Affine Spheres

Constructs the unique asymptotic sharp open convex cone `C ⊆ V` of a complete connected hyperbolic
affine sphere `(M, g)` of dimension `n ≥ 1`, completing the Cheng–Yau–Li completeness
classification:

1. From `forall_isCompact_of_completeSpace` and `globalSectionGraph_of_forall_isCompact`, the
   section projection `proj = hS.sectionMap p₀ : M → ker (ν p₀)` is a global smooth
   diffeomorphism with inverse `ψ` and global convex height
   `F y = ν p₀ (f (ψ y)) ≥ lam⁻¹`. Thus `f` is injective, proper, and a closed embedding.
2. Applying the same compactness theorem to the Legendre dual `hS.legendreDual` shows that
   `p ↦ ν p (f p₀)` tends to `+∞` along `cocompact M`.
3. The recession function `h(y) = ⨅ (t > 0), F (t • y) / t` is positively homogeneous,
   subadditive, coercive (`δ ‖y‖ ≤ h y`), Lipschitz continuous, and satisfies the asymptotic
   gap estimate `0 < F x - h x ≤ (lam ^ 2 * ν (ψ x) (f p₀))⁻¹`.
4. The open epigraph `C := {v : V | h (sectionProj p₀ v) < ν p₀ v}` is a sharp open convex cone
   to which `f` is asymptotic and whose every positive interior ray meets `f` in a unique point.
-/

@[expose] public section

open Bundle Filter Function Manifold Metric Module Set TauCeti.Manifold Topology
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti

section AsymptoticConeConstruction

variable {n : ℕ} {M V : Type*} [MetricSpace M] [ConnectedSpace M] [CompleteSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)] [IsRiemannianManifold (𝓡 n) M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}

/-- On a complete connected hyperbolic affine sphere of dimension `n ≥ 1`, the immersion `f` is
injective and has a unique asymptotic sharp open convex cone `C ⊆ V`. -/
theorem IsHyperbolicAffineSphere.injective_and_hasUniqueAsymptoticSharpCone_of_completeSpace
    (hS : IsHyperbolicAffineSphere n f ν lam) (hn : 1 ≤ n) :
    Function.Injective f ∧ HasUniqueAsymptoticSharpCone f := by
  obtain ⟨p₀⟩ := (inferInstance : Nonempty M)
  have hcomp := hS.forall_isCompact_of_completeSpace hn p₀
  obtain ⟨hbij, hw_ge, hu_ge, ψ, hψ_sm, hψ_l, hψ_r, hF_conv⟩ :=
    hS.globalSectionGraph_of_forall_isCompact hn p₀ hcomp
  let H := LinearMap.ker (ν p₀).toLinearMap
  let proj : M → H := hS.sectionMap p₀
  let F : H → ℝ := fun y ↦ ν p₀ (f (ψ y))
  have hψ0 : ψ 0 = p₀ := by rw [← hS.sectionMap_self p₀, hψ_l p₀]
  have hF0 : F 0 = lam⁻¹ := by dsimp only [F]; rw [hψ0, hS.conormal_imm p₀]
  have hF_ge : ∀ y : H, lam⁻¹ ≤ F y := fun y ↦ hu_ge (ψ y)
  have hF_cd : ContDiff ℝ ∞ F :=
    contMDiff_iff_contDiff.mp
      (((ν p₀).contDiff.contMDiff (n := ∞)).comp (hS.contMDiff_imm.comp hψ_sm))
  -- Basic algebraic identities for `sectionProj p₀`.
  have hproj_coe : ∀ y : H, hS.sectionProj p₀ (y : V) = y := fun y ↦ by
    apply Subtype.ext
    change (y : V) - ν p₀ (y : V) • (lam • f p₀) = (y : V)
    have hy0 : ν p₀ (y : V) = 0 := y.2
    rw [hy0, zero_smul, sub_zero]
  have hproj_norm : hS.sectionProj p₀ (lam • f p₀) = 0 := by
    rw [map_smul]
    change lam • hS.sectionMap p₀ p₀ = 0
    rw [hS.sectionMap_self p₀, smul_zero]
  -- 1. Injectivity, properness, and closed-embedding property of `f`.
  have hf_inj : Function.Injective f := fun p₁ p₂ heq ↦
    hbij.1 (show hS.sectionProj p₀ (f p₁) = hS.sectionProj p₀ (f p₂) by rw [heq])
  have hf_prop : IsProperMap f := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hS.contMDiff_imm.continuous, fun K hK ↦ ?_⟩
    have hK_img : IsCompact ((ν p₀) '' K) := hK.image (ν p₀).continuous
    obtain ⟨B, hB⟩ := hK_img.isBounded.subset_closedBall (0 : ℝ)
    let C : ℝ := max (|B| + 1) (lam⁻¹ + 1)
    have hC_gt : lam⁻¹ < C := by
      dsimp only [C]; linarith [le_max_right (|B| + 1) (lam⁻¹ + 1)]
    have hsub : f ⁻¹' K ⊆ closure (sectionSublevel f ν p₀ C) := by
      intro p hp
      apply subset_closure
      rw [hS.sectionSublevel_eq_setOf_lt_of_global p₀ hψ_sm hψ_l hF_conv hC_gt]
      have h1 : dist (ν p₀ (f p)) 0 ≤ B := Metric.mem_closedBall.mp (hB ⟨f p, hp, rfl⟩)
      rw [Real.dist_eq, sub_zero] at h1
      have h2 : ν p₀ (f p) ≤ |B| := (le_abs_self _).trans (h1.trans (le_abs_self B))
      have h3 : |B| + 1 ≤ C := le_max_left _ _
      change ν p₀ (f p) < C
      linarith
    exact (hcomp C hC_gt).of_isClosed_subset
      (hK.isClosed.preimage hS.contMDiff_imm.continuous) hsub
  have hf_clEmb : Topology.IsClosedEmbedding f :=
    Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      hS.contMDiff_imm.continuous hf_inj hf_prop.isClosedMap
  -- 2. Legendre dual gives `ν · (f p₀) → +∞` along `cocompact M`.
  have hw_cocompact : Tendsto (fun p : M ↦ ν p (f p₀)) (cocompact M) atTop := by
    let hS_dual := hS.legendreDual
    have hcomp_dual := hS_dual.forall_isCompact_of_completeSpace hn p₀
    obtain ⟨_, _, _, ψ_d, hψd_sm, hψd_l, _, hFd_conv⟩ :=
      hS_dual.globalSectionGraph_of_forall_isCompact hn p₀ hcomp_dual
    rw [Filter.tendsto_atTop]
    intro b
    let C : ℝ := max b lam⁻¹ + 1
    have hC_gt : lam⁻¹ < C := by dsimp only [C]; linarith [le_max_right b lam⁻¹]
    have hK_comp : IsCompact (closure (sectionSublevel ν
        (fun p ↦ NormedSpace.inclusionInDoubleDual ℝ V (f p)) p₀ C)) :=
      hcomp_dual C hC_gt
    refine Filter.mem_of_superset hK_comp.compl_mem_cocompact fun p hp ↦ ?_
    by_contra hlt
    change ¬ (b ≤ ν p (f p₀)) at hlt
    push Not at hlt
    have hp_lt : NormedSpace.inclusionInDoubleDual ℝ V (f p₀) (ν p) < C := by
      change ν p (f p₀) < C
      dsimp only [C]; linarith [le_max_left b lam⁻¹]
    have hp_mem : p ∈ sectionSublevel ν
        (fun q ↦ NormedSpace.inclusionInDoubleDual ℝ V (f q)) p₀ C := by
      rw [hS_dual.sectionSublevel_eq_setOf_lt_of_global p₀ hψd_sm hψd_l hFd_conv hC_gt]
      exact hp_lt
    exact hp (subset_closure hp_mem)
  -- 3. Recession function `h y = ⨅ (t > 0), F (t • y) / t` and its properties.
  have hanti :
      ∀ y : H, StrictAntiOn (fun t : ℝ ↦ F (t • y) / t) (Ioi (0 : ℝ)) := fun y ↦
    hS.sectionGraph_radial_div_strictAntiOn p₀ isOpen_univ hψ_sm.contMDiffOn
      (fun z _ ↦ hψ_r z) (convex_Ioi (0 : ℝ)) (fun _ ht ↦ ht) (fun _ _ ↦ mem_univ _)
      (fun _ _ ↦ (inv_pos.mpr hS.lam_pos).trans_le (hw_ge _))
  let h : H → ℝ := fun y ↦ ⨅ t : {t : ℝ // 0 < t}, F (t.1 • y) / t.1
  have hbdd_ray :
      ∀ y : H, BddBelow (Set.range fun t : {t : ℝ // 0 < t} ↦ F (t.1 • y) / t.1) :=
    fun y ↦ ⟨0, by
      rintro _ ⟨t, rfl⟩
      exact div_nonneg ((inv_pos.mpr hS.lam_pos).le.trans (hF_ge _)) t.2.le⟩
  have hh_nonneg : ∀ y : H, 0 ≤ h y := fun y ↦
    le_ciInf fun t ↦ div_nonneg ((inv_pos.mpr hS.lam_pos).le.trans (hF_ge _)) t.2.le
  have hh_le_ray : ∀ (y : H) {t : ℝ}, 0 < t → h y ≤ F (t • y) / t := fun y {t} ht ↦
    ciInf_le (hbdd_ray y) ⟨t, ht⟩
  have hh_lt_ray : ∀ (y : H) {t : ℝ}, 0 < t → h y < F (t • y) / t := fun y {t} ht ↦
    (hh_le_ray y (by linarith : 0 < 2 * t)).trans_lt
      (hanti y ht (by linarith : (0 : ℝ) < 2 * t) (by linarith))
  have hh_lt_F : ∀ y : H, h y < F y := fun y ↦ by
    simpa only [one_smul, div_one] using hh_lt_ray y zero_lt_one
  have hh_tendsto :
      ∀ y : H, Tendsto (fun t : ℝ ↦ F (t • y) / t) atTop (𝓝 (h y)) := fun y ↦ by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨⟨t₀, ht₀_pos⟩, ht₀⟩ :=
      exists_lt_of_ciInf_lt (show h y < h y + ε by linarith)
    refine ⟨t₀, fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := ht₀_pos.trans_le ht
    have hle1 : h y ≤ F (t • y) / t := hh_le_ray y ht_pos
    have hle2 : F (t • y) / t ≤ F (t₀ • y) / t₀ :=
      (hanti y).antitoneOn ht₀_pos ht_pos ht
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle1)]
    linarith
  have hh_zero : h 0 = 0 := by
    have ht1 : Tendsto (fun t : ℝ ↦ F (t • (0 : H)) / t) atTop (𝓝 (h 0)) := hh_tendsto 0
    have ht2 : Tendsto (fun t : ℝ ↦ lam⁻¹ / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have heq : (fun t : ℝ ↦ F (t • (0 : H)) / t) = fun t : ℝ ↦ lam⁻¹ / t :=
      funext fun t ↦ by rw [smul_zero, hF0]
    rw [heq] at ht1
    exact tendsto_nhds_unique ht1 ht2
  have hh_smul : ∀ {c : ℝ}, 0 ≤ c → ∀ y : H, h (c • y) = c * h y := fun {c} hc y ↦ by
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · rw [zero_smul, zero_mul, hh_zero]
    · have ht1 : Tendsto (fun t : ℝ ↦ F (t • (c • y)) / t) atTop (𝓝 (h (c • y))) :=
        hh_tendsto (c • y)
      have hmul_top : Tendsto (fun t : ℝ ↦ t * c) atTop atTop :=
        tendsto_id.atTop_mul_const hc_pos
      have ht2 :
          Tendsto (fun t : ℝ ↦ c * (F ((t * c) • y) / (t * c))) atTop (𝓝 (c * h y)) :=
        ((hh_tendsto y).comp hmul_top).const_mul c
      have hev : (fun t : ℝ ↦ F (t • (c • y)) / t) =ᶠ[atTop]
          fun t : ℝ ↦ c * (F ((t * c) • y) / (t * c)) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [smul_smul]
        field_simp [ht.ne', hc_pos.ne']
      exact tendsto_nhds_unique ht1 (ht2.congr' hev.symm)
  have hh_add : ∀ y₁ y₂ : H, h (y₁ + y₂) ≤ h y₁ + h y₂ := fun y₁ y₂ ↦ by
    have h2_top : Tendsto (fun t : ℝ ↦ 2 * t) atTop atTop :=
      tendsto_id.const_mul_atTop zero_lt_two
    have ht_rhs : Tendsto
        (fun t : ℝ ↦ F ((2 * t) • y₁) / (2 * t) + F ((2 * t) • y₂) / (2 * t))
        atTop (𝓝 (h y₁ + h y₂)) :=
      ((hh_tendsto y₁).comp h2_top).add ((hh_tendsto y₂).comp h2_top)
    refine le_of_tendsto_of_tendsto (hh_tendsto (y₁ + y₂)) ht_rhs ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hmid : t • (y₁ + y₂) =
        (2⁻¹ : ℝ) • ((2 * t) • y₁) + (2⁻¹ : ℝ) • ((2 * t) • y₂) := by
      rw [smul_add, smul_smul, smul_smul]
      have h2t : (2⁻¹ : ℝ) * (2 * t) = t := by ring
      rw [h2t]
    have hc :
        F (t • (y₁ + y₂)) ≤
          (2⁻¹ : ℝ) * F ((2 * t) • y₁) + (2⁻¹ : ℝ) * F ((2 * t) • y₂) := by
      rw [hmid]
      simpa only [smul_eq_mul] using
        (hF_conv.2 (mem_univ ((2 * t) • y₁)) (mem_univ ((2 * t) • y₂)))
          (a := (2⁻¹ : ℝ)) (b := 2⁻¹) (by norm_num) (by norm_num) (by norm_num)
    have hdiv := div_le_div_of_nonneg_right hc ht.le
    have hrhs :
        ((2⁻¹ : ℝ) * F ((2 * t) • y₁) + (2⁻¹ : ℝ) * F ((2 * t) • y₂)) / t =
          F ((2 * t) • y₁) / (2 * t) + F ((2 * t) • y₂) / (2 * t) := by
      field_simp [ht.ne']
    linarith
  -- Coercivity and upper linear bound on unit sphere of `H`.
  have hsph_ne : (Metric.sphere (0 : H) 1).Nonempty := by
    have hfinH : Module.finrank ℝ H = n := hS.finrank_ker_conormal p₀
    have hnt : Nontrivial H := Module.nontrivial_of_finrank_pos (by rw [hfinH]; omega)
    obtain ⟨z, hz⟩ := exists_ne (0 : H)
    refine ⟨(‖z‖⁻¹) • z, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hz)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hF_gt_sph : ∀ z ∈ Metric.sphere (0 : H) 1, lam⁻¹ < F z := fun z hz ↦ by
    have hz_ne : z ≠ 0 := by
      intro h0; rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hz; norm_num at hz
    exact hS.sectionGraph_radial_gt_inv_lam p₀ isOpen_univ hψ_sm.contMDiffOn
      (fun w _ ↦ hψ_r w) hψ0 hz_ne (fun _ _ ↦ mem_univ _)
      fun _ _ ↦ (inv_pos.mpr hS.lam_pos).trans_le (hw_ge _)
  obtain ⟨z_min, hz_min_mem, hz_min⟩ :=
    (isCompact_sphere (0 : H) 1).exists_isMinOn hsph_ne hF_cd.continuous.continuousOn
  obtain ⟨z_max, -, hz_max⟩ :=
    (isCompact_sphere (0 : H) 1).exists_isMaxOn hsph_ne hF_cd.continuous.continuousOn
  let δ : ℝ := F z_min - lam⁻¹
  have hδ_pos : 0 < δ := sub_pos.mpr (hF_gt_sph z_min hz_min_mem)
  let M_h : ℝ := max (F z_max) 0
  have hM_nn : 0 ≤ M_h := le_max_right _ _
  have hh_coercive : ∀ y : H, δ * ‖y‖ ≤ h y := fun y ↦ by
    by_cases hy0 : y = 0
    · subst hy0; rw [norm_zero, mul_zero, hh_zero]
    · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      let z : H := ‖y‖⁻¹ • y
      have hz_sph : z ∈ Metric.sphere (0 : H) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hyn), inv_mul_cancel₀ hyn.ne']
      have hδ_le_hz : δ ≤ h z := by
        have h1 : δ ≤ F z - lam⁻¹ := sub_le_sub_right (hz_min hz_sph) lam⁻¹
        refine h1.trans (ge_of_tendsto (hh_tendsto z) ?_)
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
        have ht_pos : 0 < t := zero_lt_one.trans_le ht
        have hc : F z ≤ (1 - t⁻¹) * F 0 + t⁻¹ * F (t • z) := by
          have h := (hF_conv.2 (mem_univ (0 : H)) (mem_univ (t • z)))
            (a := 1 - t⁻¹) (b := t⁻¹)
            (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ ht)
            (inv_pos.mpr ht_pos).le (by ring)
          simpa only [smul_zero, zero_add, smul_smul, inv_mul_cancel₀ ht_pos.ne',
            one_smul, smul_eq_mul] using h
        rw [hF0] at hc
        have hinv_nn : 0 ≤ lam⁻¹ * t⁻¹ :=
          mul_nonneg (inv_pos.mpr hS.lam_pos).le (inv_pos.mpr ht_pos).le
        rw [div_eq_inv_mul]
        linarith
      have hy_eq : y = ‖y‖ • z := by
        dsimp only [z]; rw [smul_smul, mul_inv_cancel₀ hyn.ne', one_smul]
      conv_rhs => rw [hy_eq, hh_smul hyn.le z]
      nlinarith
  have hh_upper : ∀ y : H, h y ≤ M_h * ‖y‖ := fun y ↦ by
    by_cases hy0 : y = 0
    · subst hy0; rw [norm_zero, mul_zero, hh_zero]
    · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      let z : H := ‖y‖⁻¹ • y
      have hz_sph : z ∈ Metric.sphere (0 : H) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hyn), inv_mul_cancel₀ hyn.ne']
      have hhz_le : h z ≤ M_h :=
        (hh_lt_F z).le.trans ((hz_max hz_sph).trans (le_max_left _ _))
      have hy_eq : y = ‖y‖ • z := by
        dsimp only [z]; rw [smul_smul, mul_inv_cancel₀ hyn.ne', one_smul]
      conv_lhs => rw [hy_eq, hh_smul hyn.le z]
      nlinarith
  have hh_cont : Continuous h := by
    rw [Metric.continuous_iff]
    intro y₁ ε hε
    refine ⟨ε / (M_h + 1), div_pos hε (by linarith), fun y₂ hy₂ ↦ ?_⟩
    have h1 : h y₁ - h y₂ ≤ M_h * ‖y₁ - y₂‖ := by
      have ha : h y₁ = h (y₂ + (y₁ - y₂)) := by rw [add_sub_cancel]
      linarith [hh_add y₂ (y₁ - y₂), hh_upper (y₁ - y₂)]
    have h2 : h y₂ - h y₁ ≤ M_h * ‖y₁ - y₂‖ := by
      have ha : h y₂ = h (y₁ + (y₂ - y₁)) := by rw [add_sub_cancel]
      have hu2 : h (y₂ - y₁) ≤ M_h * ‖y₁ - y₂‖ := by
        simpa only [norm_sub_rev] using hh_upper (y₂ - y₁)
      linarith [ha, hh_add y₁ (y₂ - y₁), hu2]
    have habs : |h y₂ - h y₁| ≤ M_h * dist y₂ y₁ := by
      rw [dist_eq_norm, norm_sub_rev]
      exact abs_le.mpr ⟨by linarith, h2⟩
    rw [Real.dist_eq]
    have hmul : M_h * dist y₂ y₁ < (M_h + 1) * (ε / (M_h + 1)) := by
      have hdist_nn : 0 ≤ dist y₂ y₁ := dist_nonneg
      nlinarith
    rw [mul_div_cancel₀ _ (by linarith : M_h + 1 ≠ 0)] at hmul
    exact habs.trans_lt hmul
  -- 4. Asymptotic gap estimate: `F x - h x ≤ (lam ^ 2 * ν (ψ x) (f p₀))⁻¹`.
  have hh_gap : ∀ x : H, F x - h x ≤ (lam ^ 2 * ν (ψ x) (f p₀))⁻¹ := fun x ↦ by
    have hleg := hS.sectionGraph_legendre_id p₀ isOpen_univ hψ_sm.contMDiffOn
      (fun z _ ↦ hψ_r z) (mem_univ x)
    have hdiff_eq : F x - fderiv ℝ F x x = (lam ^ 2 * ν (ψ x) (f p₀))⁻¹ :=
      eq_inv_of_mul_eq_one_right hleg
    suffices hfd : fderiv ℝ F x x ≤ h x by linarith
    have hlin_bd :
        ∀ t : ℝ, 1 < t → (t - 1) * fderiv ℝ F x x ≤ F (t • x) - F x := fun t ht ↦ by
      let η : ℝ → ℝ := fun s ↦ F ((1 + s * (t - 1)) • x)
      have hη_deriv : HasDerivAt η ((t - 1) * fderiv ℝ F x x) 0 := by
        have harg : HasDerivAt (fun s : ℝ ↦ (1 + s * (t - 1)) • x) ((t - 1) • x) 0 := by
          have hs : HasDerivAt (fun s : ℝ ↦ 1 + s * (t - 1)) (t - 1) 0 := by
            have hd := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
              ((hasDerivAt_id' (0 : ℝ)).mul_const (t - 1))
            exact hd.congr_deriv (by ring)
          exact hs.smul_const x
        have hF_fd : HasFDerivAt F (fderiv ℝ F x) ((1 + (0 : ℝ) * (t - 1)) • x) := by
          rw [zero_mul, add_zero, one_smul]
          exact ((hF_cd.differentiable (by simp)) x).hasFDerivAt
        have hcomp_d := hF_fd.comp_hasDerivAt 0 harg
        rw [map_smul, smul_eq_mul] at hcomp_d
        exact hcomp_d
      have htend := (hasDerivAt_iff_tendsto_slope_zero.mp hη_deriv).mono_left
        (nhdsGT_le_nhdsNE (0 : ℝ))
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      have hsm_eq : (1 + s * (t - 1)) • x = (1 - s) • x + s • (t • x) := by
        rw [smul_smul, ← add_smul]; congr 1; ring
      have hc : F ((1 + s * (t - 1)) • x) ≤ (1 - s) * F x + s * F (t • x) := by
        rw [hsm_eq]
        simpa only [smul_eq_mul] using
          (hF_conv.2 (mem_univ x) (mem_univ (t • x))) (a := 1 - s) (b := s)
            (by linarith [hs.2]) hs.1.le (by ring)
      have hη0 : η 0 = F x := by dsimp only [η]; rw [zero_mul, add_zero, one_smul]
      rw [smul_eq_mul, zero_add, hη0, inv_mul_eq_div, div_le_iff₀ hs.1]
      dsimp only [η]
      linarith
    have ht_lhs : Tendsto (fun t : ℝ ↦ (1 - t⁻¹) * fderiv ℝ F x x + F x / t)
        atTop (𝓝 (fderiv ℝ F x x)) := by
      have h1 : Tendsto (fun t : ℝ ↦ (1 - t⁻¹) * fderiv ℝ F x x)
          atTop (𝓝 ((1 - 0) * fderiv ℝ F x x)) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero).mul_const _
      have h2 : Tendsto (fun t : ℝ ↦ F x / t) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa only [sub_zero, one_mul, add_zero] using h1.add h2
    refine le_of_tendsto_of_tendsto ht_lhs (hh_tendsto x) ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have ht_pos : 0 < t := zero_lt_one.trans ht
    have h1 := hlin_bd t ht
    have h2 : ((t - 1) * fderiv ℝ F x x + F x) / t ≤ F (t • x) / t :=
      div_le_div_of_nonneg_right (by linarith) ht_pos.le
    have h3 : ((t - 1) * fderiv ℝ F x x + F x) / t =
        (1 - t⁻¹) * fderiv ℝ F x x + F x / t := by
      field_simp [ht_pos.ne']
    linarith
  -- 5. Define the open epigraph cone `C := {v : V | h (sectionProj p₀ v) < ν p₀ v}`.
  let C : Set V := {v : V | h (hS.sectionProj p₀ v) < ν p₀ v}
  have hC_open : IsOpen C :=
    isOpen_lt (hh_cont.comp (hS.sectionProj p₀).continuous) (ν p₀).continuous
  have hC_cl : closure C = {v : V | h (hS.sectionProj p₀ v) ≤ ν p₀ v} := by
    refine Subset.antisymm
      (closure_minimal (fun v (hv : h (hS.sectionProj p₀ v) < ν p₀ v) ↦ le_of_lt hv)
        (isClosed_le (hh_cont.comp (hS.sectionProj p₀).continuous) (ν p₀).continuous)) ?_
    intro v hv
    let seq : ℕ → V := fun k ↦ v + (((k : ℝ) + 1)⁻¹) • (lam • f p₀)
    have htend : Tendsto seq atTop (𝓝 v) := by
      have h0 :
          Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹) • (lam • f p₀)) atTop (𝓝 0) := by
        simpa only [Function.comp_apply, zero_smul] using
          (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add
              (tendsto_const_nhds (x := (1 : ℝ))))).smul_const (lam • f p₀)
      simpa only [add_zero] using tendsto_const_nhds.add h0
    refine mem_closure_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)
    change h (hS.sectionProj p₀ (seq k)) < ν p₀ (seq k)
    dsimp only [seq]
    rw [map_add, map_smul, hproj_norm, smul_zero, add_zero,
      map_add, map_smul, hS.conormal_affineNormal p₀, smul_eq_mul, mul_one]
    have hk : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    linarith [show h (hS.sectionProj p₀ v) ≤ ν p₀ v from hv]
  have hC_fr : frontier C = {v : V | h (hS.sectionProj p₀ v) = ν p₀ v} := by
    rw [frontier, hC_open.interior_eq, hC_cl]
    ext v
    change (h (hS.sectionProj p₀ v) ≤ ν p₀ v ∧
        ¬ h (hS.sectionProj p₀ v) < ν p₀ v) ↔
      h (hS.sectionProj p₀ v) = ν p₀ v
    rw [not_lt]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun heq ↦ ⟨heq.le, heq.ge⟩⟩
  have hC : IsSharpConvexCone C := by
    refine ⟨hC_open, ⟨f p₀, ?_⟩, ?_, ?_, ?_, ?_⟩
    · change h (hS.sectionMap p₀ p₀) < ν p₀ (f p₀)
      rw [hS.sectionMap_self p₀, hh_zero, hS.conormal_imm p₀]
      exact inv_pos.mpr hS.lam_pos
    · intro v₁ hv₁ v₂ hv₂ a b ha hb hab
      change h (hS.sectionProj p₀ (a • v₁ + b • v₂)) < ν p₀ (a • v₁ + b • v₂)
      rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hsub : h (a • hS.sectionProj p₀ v₁ + b • hS.sectionProj p₀ v₂) ≤
          a * h (hS.sectionProj p₀ v₁) + b * h (hS.sectionProj p₀ v₂) := by
        calc h (a • hS.sectionProj p₀ v₁ + b • hS.sectionProj p₀ v₂)
            ≤ h (a • hS.sectionProj p₀ v₁) + h (b • hS.sectionProj p₀ v₂) :=
              hh_add _ _
          _ = a * h (hS.sectionProj p₀ v₁) + b * h (hS.sectionProj p₀ v₂) := by
              rw [hh_smul ha, hh_smul hb]
      refine hsub.trans_lt ?_
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith [show h (hS.sectionProj p₀ v₂) < ν p₀ v₂ from hv₂]
      · have h1 : a * h (hS.sectionProj p₀ v₁) < a * ν p₀ v₁ :=
          mul_lt_mul_of_pos_left hv₁ ha_pos
        have h2 : b * h (hS.sectionProj p₀ v₂) ≤ b * ν p₀ v₂ :=
          mul_le_mul_of_nonneg_left (le_of_lt hv₂) hb
        linarith
    · intro h0
      change h (hS.sectionProj p₀ 0) < ν p₀ 0 at h0
      rw [map_zero, map_zero, hh_zero] at h0
      exact lt_irrefl 0 h0
    · intro v hv t ht
      change h (hS.sectionProj p₀ (t • v)) < ν p₀ (t • v)
      rw [map_smul, map_smul, hh_smul ht.le, smul_eq_mul]
      exact mul_lt_mul_of_pos_left hv ht
    · intro v hv hnv
      rw [hC_cl] at hv hnv
      have h1 : h (hS.sectionProj p₀ v) ≤ ν p₀ v := hv
      have h2 : h (-hS.sectionProj p₀ v) ≤ -ν p₀ v := by
        change h (hS.sectionProj p₀ (-v)) ≤ ν p₀ (-v) at hnv
        simpa only [map_neg] using hnv
      have hnorm : δ * ‖hS.sectionProj p₀ v‖ ≤ 0 := by
        have hc1 := hh_coercive (hS.sectionProj p₀ v)
        have hc2 := hh_coercive (-hS.sectionProj p₀ v)
        rw [norm_neg] at hc2
        linarith
      have hproj0 : hS.sectionProj p₀ v = 0 := by
        have hle : ‖hS.sectionProj p₀ v‖ ≤ 0 := nonpos_of_mul_nonpos_right hnorm hδ_pos
        exact norm_le_zero_iff.mp hle
      have hν0 : ν p₀ v = 0 := by
        rw [hproj0, hh_zero] at h1
        rw [hproj0, neg_zero, hh_zero] at h2
        linarith
      rw [← hS.sectionProj_add_smul p₀ v, hproj0, hν0,
        ZeroMemClass.coe_zero, zero_smul, add_zero]
  -- 6. Verify `IsAsymptoticToCone C f`.
  have hrange_sub : Set.range f ⊆ C := by
    rintro _ ⟨p, rfl⟩
    change h (proj p) < ν p₀ (f p)
    have hlt := hh_lt_F (proj p)
    dsimp only [F] at hlt
    rwa [hψ_l p] at hlt
  have hinfDist :
      Tendsto (fun p : M ↦ Metric.infDist (f p) (frontier C)) (cocompact M) (𝓝 0) := by
    let bound : M → ℝ := fun p ↦ (lam ^ 2 * ν p (f p₀))⁻¹ * ‖lam • f p₀‖
    have hbound_tend : Tendsto bound (cocompact M) (𝓝 0) := by
      have hmul : Tendsto (fun p : M ↦ lam ^ 2 * ν p (f p₀)) (cocompact M) atTop :=
        hw_cocompact.const_mul_atTop (sq_pos_of_pos hS.lam_pos)
      simpa only [bound, Function.comp_apply, zero_mul] using
        (tendsto_inv_atTop_zero.comp hmul).mul_const ‖lam • f p₀‖
    refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun p ↦ ?_) hbound_tend
    let x : H := proj p
    let vp : V := (x : V) + h x • (lam • f p₀)
    have hvp_fr : vp ∈ frontier C := by
      rw [hC_fr]
      change h (hS.sectionProj p₀ vp) = ν p₀ vp
      dsimp only [vp]
      rw [map_add, map_smul, hproj_coe, hproj_norm, smul_zero, add_zero,
        map_add, map_smul, hS.conormal_affineNormal p₀, smul_eq_mul, mul_one]
      have hx0 : ν p₀ (x : V) = 0 := x.2
      rw [hx0, zero_add]
    have hsub_eq : f p - vp = (F x - h x) • (lam • f p₀) := by
      have hfp : f p = (x : V) + F x • (lam • f p₀) := by
        dsimp only [F, x]; rw [hψ_l p]; exact (hS.sectionMap_add_smul p₀ p).symm
      rw [hfp]
      dsimp only [vp]
      rw [sub_smul]
      abel
    calc Metric.infDist (f p) (frontier C)
        ≤ dist (f p) vp := Metric.infDist_le_dist_of_mem hvp_fr
      _ = (F x - h x) * ‖lam • f p₀‖ := by
          rw [dist_eq_norm, hsub_eq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hh_lt_F x).le)]
      _ ≤ (lam ^ 2 * ν p (f p₀))⁻¹ * ‖lam • f p₀‖ := by
          have hg := hh_gap x
          rw [hψ_l p] at hg
          exact mul_le_mul_of_nonneg_right hg (norm_nonneg _)
  have hrayAcc : rayAccumulationSet f = {v : V | v ≠ 0 ∧ v ∈ frontier C} := by
    refine Subset.antisymm
      (rayAccumulationSet_subset_frontier_of_tendsto_infDist hC hf_prop hinfDist) ?_
    rintro v ⟨hv0, hv_fr⟩
    rw [hC_fr] at hv_fr
    have hv_eq : h (hS.sectionProj p₀ v) = ν p₀ v := hv_fr
    let y : H := hS.sectionProj p₀ v
    have hy0 : y ≠ 0 := fun h0 ↦ hv0 <| by
      have hν0 : ν p₀ v = 0 := by rw [← hv_eq]; change h y = 0; rw [h0, hh_zero]
      rw [← hS.sectionProj_add_smul p₀ v]
      change (y : V) + ν p₀ v • (lam • f p₀) = 0
      rw [h0, hν0, ZeroMemClass.coe_zero, zero_smul, add_zero]
    refine ⟨hv0, fun U hU K hK ↦ ?_⟩
    obtain ⟨R, hR⟩ :=
      (hK.image (hS.contMDiff_sectionMap p₀).continuous).isBounded.subset_closedBall (0 : H)
    have htend_v : Tendsto (fun t : ℝ ↦ (y : V) + (F (t • y) / t) • (lam • f p₀))
        atTop (𝓝 v) := by
      have h1 : Tendsto (fun t : ℝ ↦ (y : V) + (F (t • y) / t) • (lam • f p₀))
          atTop (𝓝 ((y : V) + h y • (lam • f p₀))) :=
        tendsto_const_nhds.add ((hh_tendsto y).smul_const (lam • f p₀))
      have hv_decomp : (y : V) + h y • (lam • f p₀) = v := by
        change (hS.sectionProj p₀ v : V) + h (hS.sectionProj p₀ v) • (lam • f p₀) = v
        rw [hv_eq]
        exact hS.sectionProj_add_smul p₀ v
      rwa [hv_decomp] at h1
    have hnorm_top : Tendsto (fun t : ℝ ↦ t * ‖y‖) atTop atTop :=
      tendsto_id.atTop_mul_const (norm_pos_iff.mpr hy0)
    have hev : ∀ᶠ t : ℝ in atTop,
        0 < t ∧ R < t * ‖y‖ ∧ (y : V) + (F (t • y) / t) • (lam • f p₀) ∈ U :=
      (eventually_gt_atTop (0 : ℝ)).and
        ((hnorm_top.eventually (eventually_gt_atTop R)).and (htend_v.eventually hU))
    obtain ⟨t, ht_pos, ht_R, ht_U⟩ := hev.exists
    refine ⟨ψ (t • y), fun hmemK ↦ ?_, t⁻¹, inv_pos.mpr ht_pos, ?_⟩
    · have h1 : dist (proj (ψ (t • y))) 0 ≤ R :=
        Metric.mem_closedBall.mp (hR ⟨ψ (t • y), hmemK, rfl⟩)
      dsimp only [proj] at h1
      rw [hψ_r (t • y), dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le] at h1
      linarith
    · have hfp : f (ψ (t • y)) = (t • y : V) + F (t • y) • (lam • f p₀) := by
        have h1 := (hS.sectionMap_add_smul p₀ (ψ (t • y))).symm
        rwa [hψ_r (t • y)] at h1
      have hsc :
          t⁻¹ • f (ψ (t • y)) = (y : V) + (F (t • y) / t) • (lam • f p₀) := by
        rw [hfp, smul_add, smul_smul, smul_smul,
          inv_mul_cancel₀ ht_pos.ne', one_smul, div_eq_inv_mul]
      rwa [hsc]
  have hasymp : IsAsymptoticToCone C f := ⟨hrange_sub, hf_clEmb, hf_prop, hinfDist, hrayAcc⟩
  -- 7. Unique ray intersection for every `v ∈ C`.
  have hray : ∀ v ∈ C, ∃! p : M, ∃ t : ℝ, 0 < t ∧ f p = t • v := fun v hv ↦ by
    let y : H := hS.sectionProj p₀ v
    let sv : ℝ := ν p₀ v
    have hhy_lt : h y < sv := hv
    have hsv_pos : 0 < sv := (hh_nonneg y).trans_lt hhy_lt
    have hchar : ∀ (p : M) {t : ℝ}, 0 < t →
        (f p = t • v ↔ p = ψ (t • y) ∧ F (t • y) / t = sv) := fun p {t} ht ↦ by
      constructor
      · intro hfp
        have hproj_p : proj p = t • y := by
          change hS.sectionProj p₀ (f p) = t • hS.sectionProj p₀ v
          rw [hfp, map_smul]
        have hp_eq : p = ψ (t • y) := by rw [← hproj_p, hψ_l p]
        have hF_eq : F (t • y) = t * sv := by
          dsimp only [F, sv]; rw [← hp_eq, hfp, map_smul, smul_eq_mul]
        exact ⟨hp_eq, by rw [hF_eq, mul_div_cancel_left₀ _ ht.ne']⟩
      · rintro ⟨rfl, hFt⟩
        have hF_eq : F (t • y) = t * sv := by
          have := (div_eq_iff ht.ne').mp hFt
          linarith
        have hfp : f (ψ (t • y)) = (t • y : V) + F (t • y) • (lam • f p₀) := by
          have h1 := (hS.sectionMap_add_smul p₀ (ψ (t • y))).symm
          rwa [hψ_r (t • y)] at h1
        rw [hfp, hF_eq, mul_smul, ← smul_add]
        congr 1
        exact hS.sectionProj_add_smul p₀ v
    -- Existence by IVT on `t ↦ F (t • y) / t`.
    let t_lo : ℝ := lam⁻¹ / (sv + 1)
    have ht_lo_pos : 0 < t_lo := div_pos (inv_pos.mpr hS.lam_pos) (by linarith)
    have hlo_ge : sv ≤ F (t_lo • y) / t_lo := by
      have h1 : lam⁻¹ / t_lo ≤ F (t_lo • y) / t_lo :=
        div_le_div_of_nonneg_right (hF_ge _) ht_lo_pos.le
      have h2 : lam⁻¹ / t_lo = sv + 1 := by
        dsimp only [t_lo]
        field_simp [hS.lam_pos.ne', (show sv + 1 ≠ 0 by linarith)]
      linarith
    obtain ⟨t_hi, ht_hi_ge, ht_hi_lt⟩ :=
      ((eventually_ge_atTop t_lo).and
        ((hh_tendsto y).eventually (gt_mem_nhds hhy_lt))).exists
    have hcont_q : ContinuousOn (fun t : ℝ ↦ F (t • y) / t) (Icc t_lo t_hi) := fun t ht ↦
      ((hF_cd.continuous.comp (continuous_id.smul continuous_const)).continuousAt.div
        continuousAt_id (ht_lo_pos.trans_le ht.1).ne').continuousWithinAt
    obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ :=
      intermediate_value_Icc' ht_hi_ge hcont_q ⟨ht_hi_lt.le, hlo_ge⟩
    have ht₀_pos : 0 < t₀ := ht_lo_pos.trans_le ht₀_mem.1
    refine ⟨ψ (t₀ • y),
      ⟨t₀, ht₀_pos, (hchar (ψ (t₀ • y)) ht₀_pos).mpr ⟨rfl, ht₀_eq⟩⟩, ?_⟩
    rintro q ⟨t₁, ht₁_pos, hfq⟩
    obtain ⟨rfl, ht₁_eq⟩ := (hchar q ht₁_pos).mp hfq
    have ht_eq : t₁ = t₀ := (hanti y).injOn ht₁_pos ht₀_pos (ht₁_eq.trans ht₀_eq.symm)
    rw [ht_eq]
  exact ⟨hf_inj, hasUniqueAsymptoticSharpCone_of_exists hC hasymp hray⟩

end AsymptoticConeConstruction

section MainTheoremProof

universe u

/-- Pure-proof under standard Lean axioms of the Cheng–Yau–Li completeness and properness
classification theorem
(matching the exact signature of `TauCeti.cheng_yau_li_completeness_classification`). -/
theorem cheng_yau_li_completeness_classification_proof
    {n : ℕ} (hn : 1 ≤ n) {M V : Type u} [MetricSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)] [IsRiemannianManifold (𝓡 n) M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (_hdim : Module.finrank ℝ V = n + 1) {vol : AlternatingMap ℝ V ℝ (Fin (n + 1))}
    (_hvol : vol ≠ 0) {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}
    (hS : IsHyperbolicAffineSphere n f ν lam) (_hB : IsBlaschkeNormalized vol f lam) :
    (IsProperMap f → CompleteSpace M) ∧
      (CompleteSpace M → Function.Injective f ∧ HasUniqueAsymptoticSharpCone f) :=
  ⟨fun hprop ↦ hS.completeSpace_of_isProperMap hn hprop, fun _ ↦
    hS.injective_and_hasUniqueAsymptoticSharpCone_of_completeSpace hn⟩

end MainTheoremProof

end TauCeti

end
