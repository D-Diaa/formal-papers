module

public import PaperLib.Topology.SurfaceMappingClass.RibbonOneMap

import PaperLib.Topology.JordanCurve.Enclosure
import PaperLib.Topology.SurfaceMappingClass.AnnulusTheorem
import TauCeti.Analysis.Complex.PlaneSeparation.Inside

/-!
# Open Embedding and Collar Decomposition for a Single Transverse Crossing

Proves injectivity, exact image `(U_A(ε) ∪ U_B(δ)) \ A`, openness (`IsOpenEmbedding`), and
ambient isotopy of the two inner hole boundaries `ctx.psi '' rectBoundary (±3) (5/4) (5/4)` to `A`
for `OneCrossRibbon.psi`.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup
  TauCeti TauCeti.UpperHalfPlane Topology UpperHalfPlane
open scoped MatrixGroups Pointwise Real unitInterval

namespace TopologicalSpace

namespace OneCrossRibbon

variable {g : ℕ} {hg : 2 ≤ g} {γA γB : PSL(2, ℝ)}
  {hγA : γA ∈ hyperbolicSurfaceGroup g hg} {hneA : γA ≠ 1}
  {hγB : γB ∈ hyperbolicSurfaceGroup g hg} {hneB : γB ≠ 1}
  {U_avoid : Set (HyperbolicSurface g hg)} {δ₀ : PSL(2, ℝ)}
  {hne₀ : Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ≠
    Set.range (geodesicLine (δ₀ * hyperbolicAxisFrame g hg γB hγB hneB))}
  {hint₀ : (Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ∩
    Set.range (geodesicLine (δ₀ * hyperbolicAxisFrame g hg γB hγB hneB))).Nonempty}
  (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀)

/-- Bounds `0 < |ctx.rAnn z| ≤ ctx.ε` on the closed left and right annuli (`1 ≤ |z.re|`) of
`rectModelOne`. -/
theorem rAnn_abs_bounds {z : ℂ} (hz : z ∈ rectModelOne) (hre : 1 ≤ |z.re|) :
    0 < |ctx.rAnn z| ∧ |ctx.rAnn z| ≤ ctx.ε := by
  have hgt1 := annScale_gt_one_of_mem hz
  have hle2 : annScale z ≤ 2 := by
    rcases eq_or_lt_of_le hre with heq | hlt
    · exact (annScale_eq_two_of_abs_re_eq_one hz heq.symm).le
    · exact (annScale_lt_two_of_mem hz hlt).le
  have habs : |ctx.rAnn z| = ctx.ε * (annScale z - 1) := by
    rw [rAnn_def, abs_mul, abs_mul, abs_of_pos ctx.hε, abs_of_pos (sub_pos.mpr hgt1)]
    split_ifs <;> simp [ctx.abs_sigma]
  rw [habs]
  exact ⟨mul_pos ctx.hε (by linarith), by nlinarith [ctx.hε]⟩

private lemma mid_bridge_bounds {z : ℂ} (hz : z ∈ rectModelOne) (hlt : |z.re| < 1) :
    let ρ := -ctx.sigma * (ctx.δ / 2) * z.im
    |ρ| < ctx.δ ∧ ctx.sB (ctx.sigma * ctx.ε) ρ < ctx.sBBridge z.re z.im ∧
      ctx.sBBridge z.re z.im < ctx.sB (-ctx.sigma * ctx.ε) ρ + ctx.ℓB := by
  have h0 := mem_rectOpen_one.mp hz.1
  simp only [zero_re, zero_im, sub_zero] at h0
  have hρ : |-ctx.sigma * (ctx.δ / 2) * z.im| < ctx.δ := by
    rw [abs_mul, abs_mul, abs_neg, ctx.abs_sigma, one_mul, abs_of_pos (half_pos ctx.hδ)]
    nlinarith [ctx.hδ, h0.2]
  have hsp := ctx.sB_bridge_nonempty
    (by linarith [ctx.hδ] : |-ctx.sigma * (ctx.δ / 2) * z.im| ≤ 2 * ctx.δ)
  have hx := abs_lt.mp hlt
  rw [sBBridge_def]
  exact ⟨hρ, by nlinarith, by nlinarith⟩

/-- Injectivity of `ctx.psi` on `rectModelOne`. -/
theorem injOn_psi : Set.InjOn ctx.psi rectModelOne := by
  intro z₁ hz₁ z₂ hz₂ heq
  by_cases h1 : |z₁.re| < 1
  · by_cases h2 : |z₂.re| < 1
    · rw [psi_def, ite_eq_left h1.le, psi_def, ite_eq_left h2.le] at heq
      have hm1 := ctx.mid_bridge_bounds hz₁ h1
      have hm2 := ctx.mid_bridge_bounds hz₂ h2
      dsimp only at hm1 hm2
      obtain ⟨hρ_eq, n, hn⟩ := ctx.eq_of_proj_collarB
        (by rw [geodesicCoordR_geodesicCoordInv]; linarith [hm1.1, ctx.hδ])
        (by rw [geodesicCoordR_geodesicCoordInv]; linarith [hm2.1, ctx.hδ]) heq
      rw [geodesicCoordR_geodesicCoordInv, geodesicCoordR_geodesicCoordInv] at hρ_eq
      rw [geodesicCoordS_geodesicCoordInv, geodesicCoordS_geodesicCoordInv] at hn
      dsimp only at hρ_eq hn
      have hy : z₁.im = z₂.im := by
        have hne : -ctx.sigma * (ctx.δ / 2) ≠ 0 :=
          mul_ne_zero (neg_ne_zero.mpr ctx.sigma_ne_zero) (half_pos ctx.hδ).ne'
        exact mul_left_cancel₀ hne hρ_eq
      have hℓB := hyperbolicTranslationLength_pos g hg γB hγB hneB
      have hρ_le : |-ctx.sigma * (ctx.δ / 2) * z₁.im| ≤ 2 * ctx.δ := by linarith [hm1.1, ctx.hδ]
      have hsp := ctx.sB_bridge_nonempty hρ_le
      have hmono : ctx.sB (-ctx.sigma * ctx.ε) (-ctx.sigma * (ctx.δ / 2) * z₁.im) <
          ctx.sB (ctx.sigma * ctx.ε) (-ctx.sigma * (ctx.δ / 2) * z₁.im) := by
        simpa only [mul_neg, neg_mul] using
          ctx.sB_strictMono (-ctx.sigma * (ctx.δ / 2) * z₁.im)
            (by linarith [ctx.hε] : -ctx.ε < ctx.ε)
      have hn0 : n = 0 := int_eq_of_mul_between_one hℓB
        (by
          push_cast; rw [← hy] at hm2 hn
          linarith [hm1.2.1, hm1.2.2, hm2.2.1, hm2.2.2, hmono, hn])
        (by
          push_cast; rw [← hy] at hm2 hn
          linarith [hm1.2.1, hm1.2.2, hm2.2.1, hm2.2.2, hmono, hn])
      subst hn0
      simp only [Int.cast_zero, zero_mul, add_zero] at hn
      rw [sBBridge_def, sBBridge_def, hy] at hn
      have hx : z₁.re = z₂.re := by rw [← hy] at hn; nlinarith
      exact Complex.ext hx hy
    · exfalso
      push Not at h2
      rw [psi_def, ite_eq_left h1.le, ctx.psi_eq_ann_of_abs_re_ge_one hz₂ h2] at heq
      have hm1 := ctx.mid_bridge_bounds hz₁ h1
      dsimp only at hm1
      have hr2 := ctx.rAnn_abs_bounds hz₂ h2
      have hgt := ctx.bridge_strict_collarA hm1.1 hm1.2
        (by rw [geodesicCoordR_geodesicCoordInv]; linarith [hr2.2, ctx.hε]) heq
      rw [geodesicCoordR_geodesicCoordInv] at hgt
      linarith [hr2.2]
  · push Not at h1
    by_cases h2 : |z₂.re| < 1
    · exfalso
      rw [ctx.psi_eq_ann_of_abs_re_ge_one hz₁ h1, psi_def, ite_eq_left h2.le] at heq
      have hm2 := ctx.mid_bridge_bounds hz₂ h2
      dsimp only at hm2
      have hr1 := ctx.rAnn_abs_bounds hz₁ h1
      have hgt := ctx.bridge_strict_collarA hm2.1 hm2.2
        (by rw [geodesicCoordR_geodesicCoordInv]; linarith [hr1.2, ctx.hε]) heq.symm
      rw [geodesicCoordR_geodesicCoordInv] at hgt
      linarith [hr1.2]
    · push Not at h2
      rw [ctx.psi_eq_ann_of_abs_re_ge_one hz₁ h1, ctx.psi_eq_ann_of_abs_re_ge_one hz₂ h2] at heq
      have hr1 := ctx.rAnn_abs_bounds hz₁ h1
      have hr2 := ctx.rAnn_abs_bounds hz₂ h2
      obtain ⟨hr_eq, n, hn⟩ := ctx.eq_of_proj_collarA
        (by rw [geodesicCoordR_geodesicCoordInv]; linarith [hr1.2, ctx.hε])
        (by rw [geodesicCoordR_geodesicCoordInv]; linarith [hr2.2, ctx.hε]) heq
      rw [geodesicCoordR_geodesicCoordInv, geodesicCoordR_geodesicCoordInv] at hr_eq
      rw [geodesicCoordS_geodesicCoordInv, geodesicCoordS_geodesicCoordInv] at hn
      have hgt11 := annScale_gt_one_of_mem hz₁
      have hgt12 := annScale_gt_one_of_mem hz₂
      have hsc_pos2 : 0 < annScale z₂ := lt_trans zero_lt_one hgt12
      have hsgn_eq : (z₁.re ≤ 0 ↔ z₂.re ≤ 0) := by
        have hrr := hr_eq
        rw [rAnn_def, rAnn_def] at hrr
        constructor <;> intro h <;> by_contra h'
        · rw [ite_eq_left h, ite_eq_right h'] at hrr
          have h0 : 0 < ctx.ε * (annScale z₁ - 1) + ctx.ε * (annScale z₂ - 1) :=
            add_pos (mul_pos ctx.hε (by linarith)) (mul_pos ctx.hε (by linarith))
          have h1 : ctx.sigma * (ctx.ε * (annScale z₁ - 1) + ctx.ε * (annScale z₂ - 1)) = 0 := by
            linarith
          exact h0.ne' ((mul_eq_zero.mp h1).resolve_left ctx.sigma_ne_zero)
        · rw [ite_eq_right h', ite_eq_left h] at hrr
          have h0 : 0 < ctx.ε * (annScale z₁ - 1) + ctx.ε * (annScale z₂ - 1) :=
            add_pos (mul_pos ctx.hε (by linarith)) (mul_pos ctx.hε (by linarith))
          have h1 : ctx.sigma * (ctx.ε * (annScale z₁ - 1) + ctx.ε * (annScale z₂ - 1)) = 0 := by
            linarith
          exact h0.ne' ((mul_eq_zero.mp h1).resolve_left ctx.sigma_ne_zero)
      have hsc_eq : annScale z₁ = annScale z₂ := by
        have habs := congrArg abs hr_eq
        rw [rAnn_def, rAnn_def, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos ctx.hε,
          abs_of_pos (by linarith : 0 < annScale z₁ - 1),
          abs_of_pos (by linarith : 0 < annScale z₂ - 1)] at habs
        split_ifs at habs <;> simp only [abs_neg, ctx.abs_sigma, one_mul] at habs <;>
          linarith [mul_left_cancel₀ ctx.hε.ne' habs]
      let w₁ : ℂ := ⟨(3 - |z₁.re|) / annScale z₁, z₁.im / annScale z₁⟩
      let w₂ : ℂ := ⟨(3 - |z₂.re|) / annScale z₂, z₂.im / annScale z₂⟩
      have hw_bd : ∀ {z : ℂ}, z ∈ rectModelOne →
          (⟨(3 - |z.re|) / annScale z, z.im / annScale z⟩ : ℂ) ∈ rectBoundary 0 1 1 :=
        fun {z} hz ↦ by
        have hpos : 0 < annScale z := lt_trans zero_lt_one (annScale_gt_one_of_mem hz)
        rw [mem_rectBoundary_one]
        simp only [zero_re, zero_im, sub_zero, div_one, abs_div, abs_of_pos hpos]
        rw [div_eq_mul_inv, div_eq_mul_inv, ← max_mul_of_nonneg _ _ (inv_nonneg.mpr hpos.le),
          ← annScale_def, mul_inv_cancel₀ hpos.ne']
      have hw1 : w₁ ∈ rectBoundary 0 1 1 := hw_bd hz₁
      have hw2 : w₂ ∈ rectBoundary 0 1 1 := hw_bd hz₂
      have hbij := ctx.sALoop_bijective (by linarith [hr1.2, ctx.hε] : |ctx.rAnn z₁| ≤ 2 * ctx.ε)
      have hb1 := hbij.1 w₁ hw1
      have hb2 := hbij.1 w₂ hw2
      change ctx.sALoop (ctx.rAnn z₁) w₁.re w₁.im =
        ctx.sALoop (ctx.rAnn z₂) w₂.re w₂.im + (n : ℝ) * ctx.ℓA at hn
      dsimp only at hr_eq
      rw [← hr_eq] at hn
      have hℓA := hyperbolicTranslationLength_pos g hg γA hγA hneA
      have hn0 : n = 0 := int_eq_of_mul_between_one hℓA
        (by push_cast; linarith [hb1.1, hb1.2, hb2.1, hb2.2])
        (by push_cast; linarith [hb1.1, hb1.2, hb2.1, hb2.2])
      subst hn0
      simp only [Int.cast_zero, zero_mul, add_zero] at hn
      have hw_eq : w₁ = w₂ := hbij.2.1 hw1 hw2 hn
      have hre_abs : |z₁.re| = |z₂.re| := by
        have h := congrArg Complex.re hw_eq
        dsimp only [w₁, w₂] at h
        rw [hsc_eq, div_left_inj₀ hsc_pos2.ne'] at h
        linarith
      have him_eq : z₁.im = z₂.im := by
        have h := congrArg Complex.im hw_eq
        dsimp only [w₁, w₂] at h
        rw [hsc_eq] at h
        exact (div_left_inj₀ hsc_pos2.ne').mp h
      have hre_eq : z₁.re = z₂.re := by
        by_cases hle1 : z₁.re ≤ 0
        · have hle2 : z₂.re ≤ 0 := hsgn_eq.mp hle1
          rw [abs_of_nonpos hle1, abs_of_nonpos hle2] at hre_abs; linarith
        · have hgt1 : 0 < z₁.re := not_le.mp hle1
          have hgt2 : 0 < z₂.re := not_le.mp (mt hsgn_eq.mpr hle1)
          rw [abs_of_pos hgt1, abs_of_pos hgt2] at hre_abs; exact hre_abs
      exact Complex.ext hre_eq him_eq

/-- Exact image of `ctx.psi` on `rectModelOne` is `(U_A(ε) ∪ U_B(δ)) \ A`. -/
theorem image_psi_eq :
    ctx.psi '' rectModelOne =
      (geodesicCollarSet hg hγA hneA ctx.ε ∪ geodesicCollarSet hg hγB hneB ctx.δ) \
        closedGeodesicSet hg γA hγA hneA := by
  have hdisj_A : ∀ {z : ℂ}, z ∈ rectModelOne → ctx.psi z ∉ closedGeodesicSet hg γA hγA hneA := by
    intro z hz hA
    rw [closedGeodesicSet_eq_image_hyperbolicAxis] at hA
    obtain ⟨w, hw, hpw⟩ := hA
    have hwr : geodesicCoordR ctx.hA w = 0 := (mem_range_geodesicLine_iff ctx.hA w).mp hw
    by_cases hre : |z.re| < 1
    · rw [psi_def, ite_eq_left hre.le] at hpw
      have hm := ctx.mid_bridge_bounds hz hre
      dsimp only at hm
      have hgt := ctx.bridge_strict_collarA hm.1 hm.2
        (by rw [hwr, abs_zero]; linarith [ctx.hε]) hpw.symm
      rw [hwr, abs_zero] at hgt
      linarith [ctx.hε]
    · push Not at hre
      rw [ctx.psi_eq_ann_of_abs_re_ge_one hz hre] at hpw
      have hr := ctx.rAnn_abs_bounds hz hre
      have hreq := (ctx.eq_of_proj_collarA
        (by rw [geodesicCoordR_geodesicCoordInv]; linarith [hr.2, ctx.hε])
        (by rw [hwr, abs_zero]; linarith [ctx.hε]) hpw.symm).1
      rw [geodesicCoordR_geodesicCoordInv, hwr] at hreq
      dsimp only at hreq
      rw [hreq, abs_zero] at hr
      exact lt_irrefl 0 hr.1
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨?_, hdisj_A hz⟩
    by_cases hre : |z.re| ≤ 1
    · right
      rw [psi_def, ite_eq_left hre]
      have h0 := mem_rectOpen_one.mp hz.1
      simp only [zero_re, zero_im, sub_zero] at h0
      refine ⟨geodesicCoordInv ctx.hB _, ?_, rfl⟩
      change |geodesicCoordR ctx.hB _| < ctx.δ
      rw [geodesicCoordR_geodesicCoordInv, abs_mul, abs_mul, abs_neg, ctx.abs_sigma, one_mul,
        abs_of_pos (half_pos ctx.hδ)]
      nlinarith [ctx.hδ, h0.2]
    · left
      push Not at hre
      rw [ctx.psi_eq_ann_of_abs_re_ge_one hz hre.le]
      have hgt1 := annScale_gt_one_of_mem hz
      have hlt2 := annScale_lt_two_of_mem hz hre
      refine ⟨geodesicCoordInv ctx.hA _, ?_, rfl⟩
      change |geodesicCoordR ctx.hA _| < ctx.ε
      rw [geodesicCoordR_geodesicCoordInv, rAnn_def, abs_mul, abs_mul, abs_of_pos ctx.hε,
        abs_of_pos (sub_pos.mpr hgt1)]
      split_ifs <;> simp only [abs_neg, ctx.abs_sigma, one_mul] <;> nlinarith [ctx.hε]
  · rintro x ⟨hxAB, hxnotA⟩
    by_cases hxA : x ∈ geodesicCollarSet hg hγA hneA ctx.ε
    · obtain ⟨w, hwr, rfl⟩ := hxA
      have hwr_lt : |geodesicCoordR ctx.hA w| < ctx.ε := hwr
      have hr_ne : geodesicCoordR ctx.hA w ≠ 0 := fun h0 ↦ hxnotA <| by
        rw [closedGeodesicSet_eq_image_hyperbolicAxis]
        exact ⟨w, (mem_range_geodesicLine_iff ctx.hA w).mpr h0, rfl⟩
      have hr_pos : 0 < |geodesicCoordR ctx.hA w| := abs_pos.mpr hr_ne
      set r := geodesicCoordR ctx.hA w
      have hℓA := hyperbolicTranslationLength_pos g hg γA hγA hneA
      set s0 := ctx.sA r (ctx.sigma * ctx.δ)
      let m : ℤ := ⌊(s0 - geodesicCoordS ctx.hA w) / ctx.ℓA⌋ + 1
      have hsm : geodesicCoordS ctx.hA w + (m : ℝ) * ctx.ℓA ∈ Ioc s0 (s0 + ctx.ℓA) := by
        have h1 := (div_lt_iff₀ hℓA).mp
          (Int.lt_floor_add_one ((s0 - geodesicCoordS ctx.hA w) / ctx.ℓA))
        have h2 := (le_div_iff₀ hℓA).mp (Int.floor_le ((s0 - geodesicCoordS ctx.hA w) / ctx.ℓA))
        dsimp only [m]; push_cast; exact ⟨by linarith, by linarith⟩
      obtain ⟨u, hu_bd, hu_eq⟩ :=
        (ctx.sALoop_bijective (by linarith [hwr_lt, ctx.hε] : |r| ≤ 2 * ctx.ε)).2.2 _ hsm
      have hu_norm : max |u.re| |u.im| = 1 := by
        have h := mem_rectBoundary_one.mp hu_bd
        simpa only [zero_re, zero_im, sub_zero, div_one] using h
      have hu_re := abs_le.mp ((le_max_left _ _).trans hu_norm.le)
      let sc : ℝ := 1 + |r| / ctx.ε
      have hsc_gt1 : 1 < sc := by dsimp [sc]; linarith [div_pos hr_pos ctx.hε]
      have hsc_lt2 : sc < 2 := by dsimp [sc]; linarith [(div_lt_one ctx.hε).mpr hwr_lt]
      let leftSign : Bool := decide (0 < ctx.sigma * r)
      let z : ℂ := ⟨(if leftSign then -1 else 1) * (3 - sc * u.re), sc * u.im⟩
      have h3sub_pos : 1 < 3 - sc * u.re := by nlinarith
      have h3sub_lt5 : 3 - sc * u.re < 5 := by nlinarith
      have hz_abs_re : |z.re| = 3 - sc * u.re := by
        dsimp only [z]
        rw [abs_mul, abs_of_pos (by linarith : 0 < 3 - sc * u.re)]
        cases leftSign <;> simp
      have hz_sc : annScale z = sc := by
        rw [annScale_def, hz_abs_re, show 3 - (3 - sc * u.re) = sc * u.re by ring]
        dsimp only [z]
        rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < sc),
          ← mul_max_of_nonneg _ _ (by linarith : 0 ≤ sc), hu_norm, mul_one]
      have hz_mem : z ∈ rectModelOne := by
        refine ⟨by rw [mem_rectOpen_one]; simp only [zero_re, zero_im, sub_zero]
                   refine ⟨by rw [hz_abs_re]; exact h3sub_lt5, ?_⟩
                   dsimp only [z]; rw [abs_mul, abs_of_pos (by linarith : 0 < sc)]
                   have h1 := (le_max_right |u.re| |u.im|).trans hu_norm.le
                   nlinarith, fun h ↦ ?_⟩
        have hle1 : annScale z ≤ 1 := by
          rw [annScale_def]
          rcases h with h1 | h1 <;> rw [mem_rectClosed_one] at h1 <;>
            simp only [neg_re, neg_im, neg_zero, Complex.re_ofNat, Complex.im_ofNat,
              sub_zero] at h1
          · have h1x := abs_le.mp h1.1
            rw [abs_of_nonpos (by linarith : z.re ≤ 0)]
            exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩) h1.2
          · have h1x := abs_le.mp h1.1
            rw [abs_of_nonneg (by linarith : 0 ≤ z.re)]
            exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩) h1.2
        linarith
      have hz_rAnn : ctx.rAnn z = r := by
        rw [rAnn_def, hz_sc]
        have hsc1 : sc - 1 = |r| / ctx.ε := by dsimp [sc]; ring
        rw [hsc1, mul_assoc, mul_div_cancel₀ _ ctx.hε.ne']
        have hsr_ne : ctx.sigma * r ≠ 0 := mul_ne_zero ctx.sigma_ne_zero hr_ne
        have hsr_abs : |r| = |ctx.sigma * r| := by rw [abs_mul, ctx.abs_sigma, one_mul]
        have hre_le_iff : z.re ≤ 0 ↔ 0 < ctx.sigma * r := by
          dsimp only [z, leftSign]
          by_cases hp : 0 < ctx.sigma * r
          · simp only [decide_eq_true_eq.mpr hp, ↓reduceIte, neg_mul, one_mul]
            exact ⟨fun _ ↦ hp, fun _ ↦ by linarith⟩
          · simp only [decide_eq_false_iff_not.mpr hp, Bool.false_eq_true, ↓reduceIte, one_mul]
            exact ⟨fun h ↦ absurd h (not_le.mpr (by linarith)), fun h ↦ absurd h hp⟩
        by_cases hp : 0 < ctx.sigma * r
        · rw [ite_eq_left (hre_le_iff.mpr hp), hsr_abs, abs_of_pos hp, ← mul_assoc,
            ctx.sigma_mul_self, one_mul]
        · rw [ite_eq_right (mt hre_le_iff.mp hp), hsr_abs,
            abs_of_neg (lt_of_le_of_ne (not_lt.mp hp) hsr_ne), mul_neg, neg_mul, neg_neg,
            ← mul_assoc, ctx.sigma_mul_self, one_mul]
      refine ⟨z, hz_mem, ?_⟩
      rw [ctx.psi_eq_ann_of_abs_re_ge_one hz_mem (by rw [hz_abs_re]; linarith), hz_rAnn, hz_sc,
        hz_abs_re]
      have hsc_ne : sc ≠ 0 := by linarith
      rw [show (3 - (3 - sc * u.re)) / sc = u.re by field_simp [hsc_ne]; ring,
        show z.im / sc = u.im by dsimp only [z]; field_simp [hsc_ne], hu_eq]
      change hyperbolicSurfaceProj g hg
        (geodesicCoordInv ctx.hA (geodesicCoordS ctx.hA w + (m : ℝ) * ctx.ℓA,
          geodesicCoordR ctx.hA w)) = _
      rw [geodesicCoordInv_add_zpow_one hg hγA hneA m]
      change hyperbolicSurfaceProj g hg
        ((⟨γA ^ m, Subgroup.zpow_mem _ hγA m⟩ : hyperbolicSurfaceGroup g hg) • _) = _
      rw [hyperbolicSurfaceProj_smul, geodesicCoordInv_geodesicCoord]
    · obtain ⟨w, hwρ, rfl⟩ := hxAB.resolve_left hxA
      have hρ_lt : |geodesicCoordR ctx.hB w| < ctx.δ := hwρ
      set ρ := geodesicCoordR ctx.hB w
      have hℓB := hyperbolicTranslationLength_pos g hg γB hγB hneB
      set s0 := ctx.sB (ctx.sigma * ctx.ε) ρ
      set s1 := ctx.sB (-ctx.sigma * ctx.ε) ρ + ctx.ℓB
      have hsp := ctx.sB_bridge_nonempty (by linarith [hρ_lt, ctx.hδ] : |ρ| ≤ 2 * ctx.δ)
      let m : ℤ := ⌈(s0 - geodesicCoordS ctx.hB w) / ctx.ℓB⌉
      set s := geodesicCoordS ctx.hB w + (m : ℝ) * ctx.ℓB
      have hs_lo : s0 ≤ s := by
        have h1 := (div_le_iff₀ hℓB).mp (Int.le_ceil ((s0 - geodesicCoordS ctx.hB w) / ctx.ℓB))
        dsimp only [s, m]; linarith
      have hs_hi : s < s0 + ctx.ℓB := by
        have h1 := mul_lt_mul_of_pos_right
          (Int.ceil_lt_add_one ((s0 - geodesicCoordS ctx.hB w) / ctx.ℓB)) hℓB
        rw [add_mul, div_mul_cancel₀ _ hℓB.ne', one_mul] at h1
        dsimp only [s, m]; linarith
      have hs_le1 : s ≤ s1 := by
        by_contra hgt
        push Not at hgt
        let gB : ℝ → ℝ := fun r ↦ ctx.sB (ctx.sigma * r) ρ + ctx.ℓB
        have hcont : Continuous gB :=
          (((continuous_fst.comp (geodesicCoordsHomeo (δ₀ * ctx.hB)).continuous).comp
            ctx.Φ.continuous).comp
            ((continuous_const.mul continuous_id).prodMk continuous_const)).add continuous_const
        have hmem_Icc : s ∈ Icc (gB (-ctx.ε)) (gB ctx.ε) :=
          ⟨by dsimp only [gB]; rw [mul_neg, ← neg_mul]; exact hgt.le, hs_hi.le⟩
        obtain ⟨r, hr, hsr⟩ := intermediate_value_Icc (by linarith [ctx.hε] : -ctx.ε ≤ ctx.ε)
          hcont.continuousOn hmem_Icc
        have hr_lt : |r| < ctx.ε := abs_lt.mpr
          ⟨lt_of_le_of_ne hr.1 fun h ↦ by
              dsimp only [gB] at hsr; rw [← h, mul_neg, ← neg_mul] at hsr; linarith,
           lt_of_le_of_ne hr.2 fun h ↦ by dsimp only [gB] at hsr; rw [h] at hsr; linarith⟩
        refine hxA ⟨ctx.Φ (ctx.sigma * r, ρ), ?_, ?_⟩
        · change |geodesicCoordR ctx.hA (ctx.Φ (ctx.sigma * r, ρ))| < ctx.ε
          rw [geodesicCoordR_crossCoordsHomeo_left, abs_mul, ctx.abs_sigma, one_mul]; exact hr_lt
        · rw [← ctx.smul_coordInv_B (ctx.sigma * r) ρ]
          change hyperbolicSurfaceProj g hg ((⟨δ₀, ctx.hδ₀⟩ : hyperbolicSurfaceGroup g hg) • _) = _
          rw [hyperbolicSurfaceProj_smul g hg ⟨δ₀, ctx.hδ₀⟩]
          have h1 : geodesicCoordInv ctx.hB (ctx.sB (ctx.sigma * r) ρ + ctx.ℓB, ρ) =
              γB • geodesicCoordInv ctx.hB (ctx.sB (ctx.sigma * r) ρ, ρ) := by
            have hadd : ctx.sB (ctx.sigma * r) ρ + ctx.ℓB =
                ctx.sB (ctx.sigma * r) ρ + ((1 : ℤ) : ℝ) * ctx.ℓB := by simp
            rw [hadd, geodesicCoordInv_add_zpow_one hg hγB hneB 1, zpow_one]
          rw [← hyperbolicSurfaceProj_smul g hg ⟨γB, hγB⟩]
          change hyperbolicSurfaceProj g hg (γB • _) = _
          rw [← h1]
          dsimp only [gB] at hsr
          rw [hsr]
          change hyperbolicSurfaceProj g hg
            (geodesicCoordInv ctx.hB (geodesicCoordS ctx.hB w + (m : ℝ) * ctx.ℓB,
              geodesicCoordR ctx.hB w)) = _
          rw [geodesicCoordInv_add_zpow_one hg hγB hneB m]
          change hyperbolicSurfaceProj g hg
            ((⟨γB ^ m, Subgroup.zpow_mem _ hγB m⟩ : hyperbolicSurfaceGroup g hg) • _) = _
          rw [hyperbolicSurfaceProj_smul, geodesicCoordInv_geodesicCoord]
      let t := (s - s0) / (s1 - s0)
      have hba : 0 < s1 - s0 := sub_pos.mpr hsp
      have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith) hba.le,
        (div_le_one hba).mpr (by linarith)⟩
      let z : ℂ := ⟨2 * t - 1, -ctx.sigma * (2 / ctx.δ) * ρ⟩
      have hz_re : |z.re| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hz_im : |z.im| < 2 := by
        dsimp only [z]
        rw [abs_mul, abs_mul, abs_neg, ctx.abs_sigma, one_mul,
          abs_of_pos (div_pos (by norm_num) ctx.hδ), div_mul_eq_mul_div,
          div_lt_iff₀ ctx.hδ]
        linarith [hρ_lt]
      have hz_mem : z ∈ rectModelOne := by
        refine ⟨by rw [mem_rectOpen_one]; simp only [zero_re, zero_im, sub_zero]
                   exact ⟨by linarith [hz_re], hz_im⟩, fun h ↦ ?_⟩
        have hre1 := abs_le.mp hz_re
        rcases h with h1 | h1 <;> rw [mem_rectClosed_one] at h1 <;>
          simp only [neg_re, Complex.re_ofNat] at h1 <;>
          have h1x := abs_le.mp h1.1 <;> linarith
      refine ⟨z, hz_mem, ?_⟩
      rw [psi_def, ite_eq_left hz_re]
      have hρ_eq : -ctx.sigma * (ctx.δ / 2) * z.im = ρ := by
        dsimp only [z]
        have h1 : -ctx.sigma * (ctx.δ / 2) * (-ctx.sigma * (2 / ctx.δ) * ρ) =
            (ctx.sigma * ctx.sigma) * ((ctx.δ / 2) * (2 / ctx.δ)) * ρ := by ring
        rw [h1, ctx.sigma_mul_self, one_mul, show (ctx.δ / 2) * (2 / ctx.δ) = 1 by
          field_simp [ctx.hδ.ne'], one_mul]
      have hs_eq : ctx.sBBridge z.re z.im = s := by
        rw [sBBridge_def, hρ_eq]
        have hlin : (z.re + 1) / 2 = t := by dsimp only [z]; ring
        rw [hlin]
        change (1 - (s - s0) / (s1 - s0)) * s0 + ((s - s0) / (s1 - s0)) * s1 = s
        field_simp [hba.ne']; ring
      rw [hρ_eq, hs_eq]
      change hyperbolicSurfaceProj g hg
        (geodesicCoordInv ctx.hB (geodesicCoordS ctx.hB w + (m : ℝ) * ctx.ℓB,
          geodesicCoordR ctx.hB w)) = _
      rw [geodesicCoordInv_add_zpow_one hg hγB hneB m]
      change hyperbolicSurfaceProj g hg
        ((⟨γB ^ m, Subgroup.zpow_mem _ hγB m⟩ : hyperbolicSurfaceGroup g hg) • _) = _
      rw [hyperbolicSurfaceProj_smul, geodesicCoordInv_geodesicCoord]

/-- Open embedding of `ctx.psi` on `rectModelOne`. -/
theorem isOpenEmbedding_psi : Topology.IsOpenEmbedding (rectModelOne.domRestrict ctx.psi) := by
  refine isOpenEmbedding_domRestrict_of_compact_cover ctx.continuousOn_psi
    ctx.injOn_psi rfl fun y hy ↦ ?_
  rw [ctx.image_psi_eq] at hy
  by_cases hyA : y ∈ geodesicCollarSet hg hγA hneA ctx.ε
  · obtain ⟨w, hwr, rfl⟩ := hyA
    have hwr_lt : |geodesicCoordR ctx.hA w| < ctx.ε := hwr
    have hr_ne : geodesicCoordR ctx.hA w ≠ 0 := fun h0 ↦ hy.2 <| by
      rw [closedGeodesicSet_eq_image_hyperbolicAxis]
      exact ⟨w, (mem_range_geodesicLine_iff ctx.hA w).mpr h0, rfl⟩
    set r0 := |geodesicCoordR ctx.hA w|
    have hr0_pos : 0 < r0 := abs_pos.mpr hr_ne
    let r₁ : ℝ := r0 / 2
    let r₂ : ℝ := (r0 + ctx.ε) / 2
    let K : Set ℂ := {z : ℂ | 1 ≤ |z.re| ∧ 1 + r₁ / ctx.ε ≤ annScale z ∧
      annScale z ≤ 1 + r₂ / ctx.ε}
    let W : Set (HyperbolicSurface g hg) := hyperbolicSurfaceProj g hg ''
      {u : ℍ | r₁ < |geodesicCoordR ctx.hA u| ∧ |geodesicCoordR ctx.hA u| < r₂}
    have hK_sub : K ⊆ rectModelOne := fun z hz ↦ by
      have hlt2 : 1 + r₂ / ctx.ε < 2 := by
        dsimp [r₂]; linarith [(div_lt_one ctx.hε).mpr (show (r0 + ctx.ε) / 2 < ctx.ε by linarith)]
      have hgt1 : 1 < 1 + r₁ / ctx.ε := by dsimp [r₁]; linarith [div_pos (half_pos hr0_pos) ctx.hε]
      have hsc_lt2 : annScale z < 2 := lt_of_le_of_lt hz.2.2 hlt2
      have hsc_gt1 : 1 < annScale z := lt_of_lt_of_le hgt1 hz.2.1
      rw [annScale_def] at hsc_lt2 hsc_gt1
      have hre_bd := abs_lt.mp (lt_of_le_of_lt (le_max_left _ _) hsc_lt2)
      have him_bd := lt_of_le_of_lt (le_max_right _ _) hsc_lt2
      refine ⟨by rw [mem_rectOpen_one]; simp only [zero_re, zero_im, sub_zero]
                 exact ⟨by linarith, him_bd⟩, fun h ↦ ?_⟩
      have hle1 : max (abs (3 - |z.re|)) |z.im| ≤ 1 := by
        rcases h with h1 | h1 <;> rw [mem_rectClosed_one] at h1 <;>
          simp only [neg_re, neg_im, neg_zero, Complex.re_ofNat, Complex.im_ofNat, sub_zero] at h1
        · have h1x := abs_le.mp h1.1
          rw [abs_of_nonpos (by linarith : z.re ≤ 0)]
          exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩) h1.2
        · have h1x := abs_le.mp h1.1
          rw [abs_of_nonneg (by linarith : 0 ≤ z.re)]
          exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩) h1.2
      linarith
    have hK_comp : IsCompact K :=
      (isCompact_rectClosed_one 0 5 2).of_isClosed_subset
        ((isClosed_le continuous_const (continuous_abs.comp Complex.continuous_re)).inter
          ((isClosed_le continuous_const continuous_annScale).inter
            (isClosed_le continuous_annScale continuous_const)))
        fun z hz ↦ by
          have ho := mem_rectOpen_one.mp (hK_sub hz).1
          exact mem_rectClosed_one.mpr ⟨ho.1.le, ho.2.le⟩
    have hW_open : IsOpen W := (isCoveringMap_hyperbolicSurfaceProj g hg).isOpenMap _
      ((isOpen_lt continuous_const (continuous_abs.comp (continuous_snd.comp
        (geodesicCoordsHomeo ctx.hA).continuous))).inter
      (isOpen_lt (continuous_abs.comp (continuous_snd.comp (geodesicCoordsHomeo ctx.hA).continuous))
        continuous_const))
    refine ⟨K, W, hK_comp, hK_sub, hW_open, ⟨w, ⟨by dsimp [r₁]; linarith, by dsimp [r₂]; linarith⟩,
      rfl⟩, ?_⟩
    rintro x ⟨u, hu, rfl⟩
    have hu_bd : r₁ < |geodesicCoordR ctx.hA u| ∧ |geodesicCoordR ctx.hA u| < r₂ := hu
    have hr2_lt : r₂ < ctx.ε := by dsimp [r₂]; linarith
    have hx_mem : hyperbolicSurfaceProj g hg u ∈ ctx.psi '' rectModelOne := by
      rw [ctx.image_psi_eq]
      refine ⟨Or.inl ⟨u, by change |geodesicCoordR ctx.hA u| < ctx.ε; linarith [hu_bd.2], rfl⟩,
        fun hA ↦ ?_⟩
      rw [closedGeodesicSet_eq_image_hyperbolicAxis] at hA
      obtain ⟨v, hv, hpv⟩ := hA
      have hvr : geodesicCoordR ctx.hA v = 0 := (mem_range_geodesicLine_iff ctx.hA v).mp hv
      have hreq := (ctx.eq_of_proj_collarA
        (by linarith [hu_bd.2, ctx.hε])
        (by rw [hvr, abs_zero]; linarith [ctx.hε]) hpv.symm).1
      rw [hvr] at hreq; rw [hreq, abs_zero] at hu_bd; dsimp [r₁] at hu_bd; linarith
    obtain ⟨z, hz, hzx⟩ := hx_mem
    have hre1 : 1 ≤ |z.re| := by
      by_contra hlt
      push Not at hlt
      rw [psi_def, ite_eq_left hlt.le] at hzx
      have hm := ctx.mid_bridge_bounds hz hlt
      dsimp only at hm
      have hgt := ctx.bridge_strict_collarA hm.1 hm.2 (by linarith [hu_bd.2, ctx.hε]) hzx
      linarith [hu_bd.2]
    rw [ctx.psi_eq_ann_of_abs_re_ge_one hz hre1] at hzx
    have hrb := ctx.rAnn_abs_bounds hz hre1
    have hreq := (ctx.eq_of_proj_collarA
      (by rw [geodesicCoordR_geodesicCoordInv]; linarith [hrb.2, ctx.hε])
      (by linarith [hu_bd.2, ctx.hε]) hzx).1
    rw [geodesicCoordR_geodesicCoordInv] at hreq
    dsimp only at hreq
    have habs : |geodesicCoordR ctx.hA u| = ctx.ε * (annScale z - 1) := by
      rw [← hreq, rAnn_def, abs_mul, abs_mul, abs_of_pos ctx.hε,
        abs_of_pos (sub_pos.mpr (annScale_gt_one_of_mem hz))]
      split_ifs <;> simp [ctx.abs_sigma]
    have hsc_lo : 1 + r₁ / ctx.ε ≤ annScale z := by
      rw [habs] at hu_bd
      have h1 : r₁ / ctx.ε < annScale z - 1 := (div_lt_iff₀ ctx.hε).mpr (by linarith [hu_bd.1])
      linarith
    have hsc_hi : annScale z ≤ 1 + r₂ / ctx.ε := by
      rw [habs] at hu_bd
      have h1 : annScale z - 1 < r₂ / ctx.ε := (lt_div_iff₀ ctx.hε).mpr (by linarith [hu_bd.2])
      linarith
    refine ⟨z, ⟨hre1, hsc_lo, hsc_hi⟩, ?_⟩
    rw [ctx.psi_eq_ann_of_abs_re_ge_one hz hre1]; exact hzx
  · obtain ⟨w, hwρ, rfl⟩ := hy.1.resolve_left hyA
    have hwρ_lt : |geodesicCoordR ctx.hB w| < ctx.δ := hwρ
    set ρ0 := |geodesicCoordR ctx.hB w|
    let δ' : ℝ := (ρ0 + ctx.δ) / 2
    have hδ'_lt : δ' < ctx.δ := by dsimp [δ']; linarith
    let K_A_cl : Set (HyperbolicSurface g hg) := annularCoverProj hg γA hγA hneA ''
      ((annularCoverHomeo hg γA hγA hneA) ⁻¹' (Set.univ ×ˢ Icc (-(ctx.ε / 2)) (ctx.ε / 2)))
    have hKA_cl : IsClosed K_A_cl := by
      have heq : K_A_cl = (fun p : Circle × ℝ ↦ annularCoverProj hg γA hγA hneA
          ((annularCoverHomeo hg γA hγA hneA).symm p)) ''
          (Set.univ ×ˢ Icc (-(ctx.ε / 2)) (ctx.ε / 2)) := by
        ext x; constructor
        · rintro ⟨q, hq, rfl⟩
          exact ⟨annularCoverHomeo hg γA hγA hneA q, hq, by
            dsimp only; rw [Homeomorph.symm_apply_apply]⟩
        · rintro ⟨p, hp, rfl⟩
          exact ⟨(annularCoverHomeo hg γA hγA hneA).symm p, by
            rw [mem_preimage, Homeomorph.apply_symm_apply]; exact hp, rfl⟩
      rw [heq]
      exact ((isCompact_univ.prod isCompact_Icc).image
        ((isCoveringMap_annularCoverProj hg hγA hneA).continuous.comp
          (annularCoverHomeo hg γA hγA hneA).symm.continuous)).isClosed
    let W : Set (HyperbolicSurface g hg) := geodesicCollarSet hg hγB hneB δ' \ K_A_cl
    have hW_open : IsOpen W :=
      ((isCoveringMap_hyperbolicSurfaceProj g hg).isOpenMap _
        (isOpen_lt (continuous_abs.comp (continuous_snd.comp
          (geodesicCoordsHomeo ctx.hB).continuous)) continuous_const)).sdiff hKA_cl
    let K : Set ℂ := {z : ℂ | |z.re| ≤ 2 ∧ |z.im| ≤ 2 * δ' / ctx.δ ∧ 3 / 2 ≤ annScale z}
    have hK_sub : K ⊆ rectModelOne := fun z hz ↦ by
      have him_lt : 2 * δ' / ctx.δ < 2 := (div_lt_iff₀ ctx.hδ).mpr (by linarith)
      refine ⟨by rw [mem_rectOpen_one]; simp only [zero_re, zero_im, sub_zero]
                 exact ⟨by linarith [hz.1], lt_of_le_of_lt hz.2.1 him_lt⟩, fun h ↦ ?_⟩
      have hle1 : annScale z ≤ 1 := by
        rw [annScale_def]
        rcases h with h1 | h1 <;> rw [mem_rectClosed_one] at h1 <;>
          simp only [neg_re, neg_im, neg_zero, Complex.re_ofNat, Complex.im_ofNat, sub_zero] at h1
        · have h1x := abs_le.mp h1.1
          rw [abs_of_nonpos (by linarith : z.re ≤ 0)]
          exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩) h1.2
        · have h1x := abs_le.mp h1.1
          rw [abs_of_nonneg (by linarith : 0 ≤ z.re)]
          exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩) h1.2
      linarith [hz.2.2]
    have hK_comp : IsCompact K :=
      (isCompact_rectClosed_one 0 2 (2 * δ' / ctx.δ)).of_isClosed_subset
        ((isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const).inter
          ((isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const).inter
            (isClosed_le continuous_const continuous_annScale)))
        fun z hz ↦ by
          rw [mem_rectClosed_one]; simp only [zero_re, zero_im, sub_zero]; exact ⟨hz.1, hz.2.1⟩
    have hyW : hyperbolicSurfaceProj g hg w ∈ W := by
      refine ⟨⟨w, by change |geodesicCoordR ctx.hB w| < δ'; dsimp [δ']; linarith, rfl⟩,
        fun hK ↦ hyA ?_⟩
      obtain ⟨q, hq, hqp⟩ := hK
      obtain ⟨u, hu⟩ := Quotient.exists_rep q
      change annularCoverQuot hg γA hγA hneA u = q at hu
      subst hu
      have hur : |geodesicCoordR ctx.hA u| ≤ ctx.ε / 2 := by
        have h := hq.2; rw [annularCoverHomeo_apply_geodesicCoord] at h; exact abs_le.mpr h
      exact ⟨u, by change |geodesicCoordR ctx.hA u| < ctx.ε; linarith [ctx.hε], hqp⟩
    refine ⟨K, W, hK_comp, hK_sub, hW_open, hyW, ?_⟩
    rintro x ⟨⟨u, huδ', rfl⟩, hxnotKA⟩
    have huδ'_lt : |geodesicCoordR ctx.hB u| < δ' := huδ'
    have hx_mem : hyperbolicSurfaceProj g hg u ∈ ctx.psi '' rectModelOne := by
      rw [ctx.image_psi_eq]
      refine ⟨Or.inr ⟨u, lt_trans huδ'_lt hδ'_lt, rfl⟩, fun hA ↦ hxnotKA ?_⟩
      rw [closedGeodesicSet_eq_image_hyperbolicAxis] at hA
      obtain ⟨v, hv, hpv⟩ := hA
      refine ⟨annularCoverQuot hg γA hγA hneA v, ⟨trivial, ?_⟩, hpv⟩
      rw [annularCoverHomeo_apply_geodesicCoord, (mem_range_geodesicLine_iff ctx.hA v).mp hv]
      exact ⟨by linarith [ctx.hε], by linarith [ctx.hε]⟩
    obtain ⟨z, hz, hzx⟩ := hx_mem
    by_cases hre : |z.re| ≤ 1
    · refine ⟨z, ⟨by linarith, ?_, ?_⟩, hzx⟩
      · rw [psi_def, ite_eq_left hre] at hzx
        have h0 := mem_rectOpen_one.mp hz.1
        simp only [zero_re, zero_im, sub_zero] at h0
        have hρz : |-ctx.sigma * (ctx.δ / 2) * z.im| < ctx.δ := by
          rw [abs_mul, abs_mul, abs_neg, ctx.abs_sigma, one_mul, abs_of_pos (half_pos ctx.hδ)]
          nlinarith [ctx.hδ, h0.2]
        have hreq := (ctx.eq_of_proj_collarB
          (by rw [geodesicCoordR_geodesicCoordInv]; linarith [ctx.hδ])
          (by linarith [huδ'_lt, ctx.hδ]) hzx).1
        rw [geodesicCoordR_geodesicCoordInv] at hreq
        dsimp only at hreq
        have habs : ctx.δ / 2 * |z.im| < δ' := by
          rw [← hreq, abs_mul, abs_mul, abs_neg, ctx.abs_sigma, one_mul,
            abs_of_pos (half_pos ctx.hδ)] at huδ'_lt
          exact huδ'_lt
        exact (le_div_iff₀ ctx.hδ).mpr (by linarith)
      · rw [annScale_def]
        have h1 : 2 ≤ abs (3 - |z.re|) := by rw [abs_of_nonneg (by linarith)]; linarith
        linarith [le_max_left (abs (3 - |z.re|)) |z.im|]
    · push Not at hre
      rw [ctx.psi_eq_ann_of_abs_re_ge_one hz hre.le] at hzx
      have hsc_lt2 := annScale_lt_two_of_mem hz hre
      have hsc_gt1 := annScale_gt_one_of_mem hz
      have hrb := ctx.rAnn_abs_bounds hz hre.le
      have hr_gt_half : ctx.ε / 2 < |ctx.rAnn z| := by
        by_contra hle
        push Not at hle
        refine hxnotKA ⟨annularCoverQuot hg γA hγA hneA
          (geodesicCoordInv ctx.hA (_, ctx.rAnn z)), ⟨trivial, ?_⟩, hzx⟩
        rw [annularCoverHomeo_apply_geodesicCoord, geodesicCoordR_geodesicCoordInv]
        exact abs_le.mp hle
      have hsc_ge32 : 3 / 2 ≤ annScale z := by
        have habs : |ctx.rAnn z| = ctx.ε * (annScale z - 1) := by
          rw [rAnn_def, abs_mul, abs_mul, abs_of_pos ctx.hε, abs_of_pos (sub_pos.mpr hsc_gt1)]
          split_ifs <;> simp [ctx.abs_sigma]
        rw [habs] at hr_gt_half; nlinarith [ctx.hε]
      have hbox : hyperbolicSurfaceProj g hg u ∈
          geodesicCollarSet hg hγA hneA (2 * ctx.ε) ∩ geodesicCollarSet hg hγB hneB (2 * ctx.δ) :=
        ⟨⟨geodesicCoordInv ctx.hA (_, ctx.rAnn z),
            by change |geodesicCoordR ctx.hA _| < 2 * ctx.ε
               rw [geodesicCoordR_geodesicCoordInv]; linarith [hrb.2, ctx.hε], hzx⟩,
          ⟨u, by change |geodesicCoordR ctx.hB u| < 2 * ctx.δ; linarith [huδ'_lt, ctx.hδ], rfl⟩⟩
      rw [ctx.hinter] at hbox
      obtain ⟨_, ⟨p, hp_box, rfl⟩, hpeq⟩ := hbox
      have hp1_eq : ctx.rAnn z = p.1 := by
        have h := (ctx.eq_of_proj_collarA
          (by rw [geodesicCoordR_geodesicCoordInv]; linarith [hrb.2, ctx.hε])
          (by rw [geodesicCoordR_crossCoordsHomeo_left]; exact abs_lt.mpr hp_box.1)
          (hzx.trans hpeq.symm)).1
        rw [geodesicCoordR_geodesicCoordInv, geodesicCoordR_crossCoordsHomeo_left] at h
        exact h
      have hp2_lt : |p.2| < δ' := by
        have hpb : hyperbolicSurfaceProj g hg (geodesicCoordInv ctx.hB (ctx.sB p.1 p.2, p.2)) =
            hyperbolicSurfaceProj g hg u := by
          rw [← hyperbolicSurfaceProj_smul g hg ⟨δ₀, ctx.hδ₀⟩]
          change hyperbolicSurfaceProj g hg (δ₀ • _) = _
          rw [ctx.smul_coordInv_B]; exact hpeq
        have h := (ctx.eq_of_proj_collarB
          (by rw [geodesicCoordR_geodesicCoordInv]; exact abs_lt.mpr hp_box.2)
          (by linarith [huδ'_lt, ctx.hδ]) hpb).1
        rw [geodesicCoordR_geodesicCoordInv] at h
        dsimp only at h
        rwa [h]
      have hpa : hyperbolicSurfaceProj g hg
          (geodesicCoordInv ctx.hA
            (ctx.sALoop (ctx.rAnn z) ((3 - |z.re|) / annScale z) (z.im / annScale z), ctx.rAnn z)) =
          hyperbolicSurfaceProj g hg
            (geodesicCoordInv ctx.hA (ctx.sA (ctx.rAnn z) p.2, ctx.rAnn z)) := by
        rw [ctx.coordInv_A]; have h1 : ctx.Φ (ctx.rAnn z, p.2) = ctx.Φ p := by rw [hp1_eq]
        rw [h1]; exact hzx.trans hpeq.symm
      obtain ⟨_, n, hn⟩ := ctx.eq_of_proj_collarA
        (by rw [geodesicCoordR_geodesicCoordInv]; linarith [hrb.2, ctx.hε])
        (by rw [geodesicCoordR_geodesicCoordInv]; linarith [hrb.2, ctx.hε]) hpa
      rw [geodesicCoordS_geodesicCoordInv, geodesicCoordS_geodesicCoordInv] at hn
      let vp : ℝ := -ctx.sigma * p.2 / ctx.δ
      have hvp_lt : |vp| < δ' / ctx.δ := by
        dsimp [vp]
        rw [abs_div, abs_mul, abs_neg, ctx.abs_sigma, one_mul, abs_of_pos ctx.hδ]
        exact div_lt_div_of_pos_right hp2_lt ctx.hδ
      have hvp_lt1 : |vp| < 1 := lt_trans hvp_lt ((div_lt_one ctx.hδ).mpr hδ'_lt)
      let wp : ℂ := ⟨1, vp⟩
      have hwp_bd : wp ∈ rectBoundary 0 1 1 := by
        rw [mem_rectBoundary_one]; simp only [zero_re, zero_im, sub_zero, div_one, wp, abs_one]
        exact max_eq_left hvp_lt1.le
      have hwp_val : ctx.sALoop (ctx.rAnn z) wp.re wp.im = ctx.sA (ctx.rAnn z) p.2 := by
        rw [sALoop_def, ite_eq_left ⟨rfl, hvp_lt1⟩]
        dsimp only [wp, vp]
        congr 1
        have h1 : -ctx.sigma * ctx.δ * (-ctx.sigma * p.2 / ctx.δ) =
            (ctx.sigma * ctx.sigma) * (ctx.δ / ctx.δ) * p.2 := by ring
        rw [h1, ctx.sigma_mul_self, div_self ctx.hδ.ne', one_mul, one_mul]
      let wz : ℂ := ⟨(3 - |z.re|) / annScale z, z.im / annScale z⟩
      have hwz_bd : wz ∈ rectBoundary 0 1 1 := by
        have hpos : 0 < annScale z := lt_trans zero_lt_one hsc_gt1
        rw [mem_rectBoundary_one]
        simp only [zero_re, zero_im, sub_zero, div_one, wz, abs_div, abs_of_pos hpos]
        rw [div_eq_mul_inv, div_eq_mul_inv, ← max_mul_of_nonneg _ _ (inv_nonneg.mpr hpos.le),
          ← annScale_def, mul_inv_cancel₀ hpos.ne']
      have hbij := ctx.sALoop_bijective (by linarith [hrb.2, ctx.hε] : |ctx.rAnn z| ≤ 2 * ctx.ε)
      have hb1 := hbij.1 wz hwz_bd
      have hb2 := hbij.1 wp hwp_bd
      rw [hwp_val] at hb2
      have hℓA := hyperbolicTranslationLength_pos g hg γA hγA hneA
      have hn0 : n = 0 := int_eq_of_mul_between_one hℓA
        (by push_cast; linarith [hb1.1, hb1.2, hb2.1, hb2.2])
        (by push_cast; linarith [hb1.1, hb1.2, hb2.1, hb2.2])
      subst hn0
      simp only [Int.cast_zero, zero_mul, add_zero] at hn
      have hw_eq : wz = wp := hbij.2.1 hwz_bd hwp_bd (hn.trans hwp_val.symm)
      have hre_z : |z.re| ≤ 2 := by
        have h := congrArg Complex.re hw_eq; dsimp only [wz, wp] at h
        have hsc_pos : 0 < annScale z := lt_trans zero_lt_one hsc_gt1
        have h1 : 3 - |z.re| = annScale z := (div_eq_one_iff_eq hsc_pos.ne').mp h
        linarith
      have him_z : |z.im| ≤ 2 * δ' / ctx.δ := by
        have h := congrArg Complex.im hw_eq; dsimp only [wz, wp] at h
        have hsc_pos : 0 < annScale z := lt_trans zero_lt_one hsc_gt1
        have h1 : z.im = vp * annScale z := (div_eq_iff hsc_pos.ne').mp h
        rw [h1, abs_mul, abs_of_pos hsc_pos]
        have hδ'_nn : 0 ≤ δ' := by
          dsimp [δ']; linarith [abs_nonneg (geodesicCoordR ctx.hB w), ctx.hδ]
        have hmul : |vp| * annScale z ≤ (δ' / ctx.δ) * 2 :=
          mul_le_mul hvp_lt.le hsc_lt2.le hsc_pos.le (div_nonneg hδ'_nn ctx.hδ.le)
        linarith [show (δ' / ctx.δ) * 2 = 2 * δ' / ctx.δ by ring]
      refine ⟨z, ⟨hre_z, him_z, hsc_ge32⟩, ?_⟩
      rw [ctx.psi_eq_ann_of_abs_re_ge_one hz hre.le]; exact hzx

/-- Each inner hole boundary `ctx.psi '' rectBoundary (±3) (5/4) (5/4)` is ambiently isotopic to
`closedGeodesicSet hg γA hγA hneA`. -/
theorem isAmbientlyIsotopicSet_psi_hole (left : Bool) :
    IsAmbientlyIsotopicSet (ctx.psi '' rectBoundary (if left then (-3 : ℂ) else 3) (5 / 4) (5 / 4))
      (closedGeodesicSet hg γA hγA hneA) := by
  let c_h : ℂ := if left then (-3 : ℂ) else 3
  let r₀ : ℝ := (if left then ctx.sigma else -ctx.sigma) * (ctx.ε / 4)
  have hr₀_ne : r₀ ≠ 0 := by
    dsimp [r₀]; cases left
    · exact mul_ne_zero (neg_ne_zero.mpr ctx.sigma_ne_zero) (by linarith [ctx.hε])
    · exact mul_ne_zero ctx.sigma_ne_zero (by linarith [ctx.hε])
  have hr₀_abs : |r₀| = ctx.ε / 4 := by
    dsimp [r₀]; cases left <;>
      simp [abs_mul, ctx.abs_sigma, abs_of_pos (show 0 < ctx.ε / 4 by linarith [ctx.hε])]
  have himg_eq : ctx.psi '' rectBoundary c_h (5 / 4) (5 / 4) =
      annularCoverProj hg γA hγA hneA ''
        ((annularCoverHomeo hg γA hγA hneA) ⁻¹' (Set.univ ×ˢ {r₀})) := by
    ext x; constructor
    · rintro ⟨z, hz, rfl⟩
      have hm := mem_rectBoundary_one.mp hz
      have hsc : annScale z = 5 / 4 ∧ (if left then z.re ≤ -7 / 4 else 7 / 4 ≤ z.re) := by
        dsimp only [c_h] at hm
        cases left <;>
          simp only [Bool.false_eq_true, ↓reduceIte, neg_re, neg_im, neg_zero, Complex.re_ofNat,
            Complex.im_ofNat, sub_zero] at hm ⊢
        · have hx := abs_le.mp ((div_le_one (by norm_num)).mp ((le_max_left _ _).trans hm.le))
          have hre_ge : 7 / 4 ≤ z.re := by linarith
          refine ⟨?_, hre_ge⟩
          rw [annScale_def, abs_of_nonneg (by linarith : 0 ≤ z.re), abs_sub_comm]
          have hd : ∀ a : ℝ, a / (5 / 4) = a * (4 / 5) := fun a ↦ by ring
          rw [hd, hd, ← max_mul_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4 / 5)] at hm
          linarith
        · have hx := abs_le.mp ((div_le_one (by norm_num)).mp ((le_max_left _ _).trans hm.le))
          have hre_le : z.re ≤ -7 / 4 := by linarith
          refine ⟨?_, hre_le⟩
          rw [annScale_def, abs_of_nonpos (by linarith : z.re ≤ 0),
            show 3 - -z.re = z.re - -3 by ring]
          have hd : ∀ a : ℝ, a / (5 / 4) = a * (4 / 5) := fun a ↦ by ring
          rw [hd, hd, ← max_mul_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4 / 5)] at hm
          linarith
      have hz_abs_ge : 7 / 4 ≤ |z.re| := by
        cases left
        · simp only [Bool.false_eq_true, ↓reduceIte] at hsc
          rw [abs_of_nonneg (by linarith [hsc.2])]; exact hsc.2
        · simp only [↓reduceIte] at hsc
          rw [abs_of_nonpos (by linarith [hsc.2])]; linarith [hsc.2]
      have hzM : z ∈ rectModelOne := by
        have hsc' := hsc.1; rw [annScale_def] at hsc'
        have h1 := abs_le.mp ((le_max_left _ _).trans hsc'.le)
        have h2 := (le_max_right _ _).trans hsc'.le
        refine ⟨by rw [mem_rectOpen_one]; simp only [zero_re, zero_im, sub_zero]
                   exact ⟨by linarith, by linarith⟩, fun h ↦ ?_⟩
        have hle1 : annScale z ≤ 1 := by
          rw [annScale_def]
          rcases h with h1 | h1 <;> rw [mem_rectClosed_one] at h1 <;>
            simp only [neg_re, neg_im, neg_zero, Complex.re_ofNat, Complex.im_ofNat, sub_zero] at h1
          · have h1x := abs_le.mp h1.1
            rw [abs_of_nonpos (by linarith : z.re ≤ 0)]
            exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩) h1.2
          · have h1x := abs_le.mp h1.1
            rw [abs_of_nonneg (by linarith : 0 ≤ z.re)]
            exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩) h1.2
        linarith [hsc.1]
      rw [ctx.psi_eq_ann_of_abs_re_ge_one hzM (by linarith)]
      have hr : ctx.rAnn z = r₀ := by
        rw [rAnn_def, hsc.1]
        dsimp [r₀]
        cases left
        · simp only [Bool.false_eq_true, ↓reduceIte] at hsc ⊢
          rw [ite_eq_right (by linarith [hsc.2] : ¬ z.re ≤ 0)]; ring
        · simp only [↓reduceIte] at hsc ⊢
          rw [ite_eq_left (by linarith [hsc.2] : z.re ≤ 0)]; ring
      refine ⟨annularCoverQuot hg γA hγA hneA (geodesicCoordInv ctx.hA _), ?_, rfl⟩
      rw [mem_preimage, annularCoverHomeo_apply_geodesicCoord, geodesicCoordR_geodesicCoordInv, hr]
      exact ⟨trivial, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨w, hw⟩ := Quotient.exists_rep q
      change annularCoverQuot hg γA hγA hneA w = q at hw
      subst hw
      have hwr : geodesicCoordR ctx.hA w = r₀ := by
        have h := hq.2; rw [annularCoverHomeo_apply_geodesicCoord] at h; exact h
      have hℓA := hyperbolicTranslationLength_pos g hg γA hγA hneA
      set s0 := ctx.sA r₀ (ctx.sigma * ctx.δ)
      let m : ℤ := ⌊(s0 - geodesicCoordS ctx.hA w) / ctx.ℓA⌋ + 1
      have hsm : geodesicCoordS ctx.hA w + (m : ℝ) * ctx.ℓA ∈ Ioc s0 (s0 + ctx.ℓA) := by
        have h1 := (div_lt_iff₀ hℓA).mp
          (Int.lt_floor_add_one ((s0 - geodesicCoordS ctx.hA w) / ctx.ℓA))
        have h2 := (le_div_iff₀ hℓA).mp (Int.floor_le ((s0 - geodesicCoordS ctx.hA w) / ctx.ℓA))
        dsimp only [m]; push_cast; exact ⟨by linarith, by linarith⟩
      obtain ⟨u, hu_bd, hu_eq⟩ :=
        (ctx.sALoop_bijective (by rw [hr₀_abs]; linarith [ctx.hε] : |r₀| ≤ 2 * ctx.ε)).2.2 _ hsm
      have hu_norm : max |u.re| |u.im| = 1 := by
        have h := mem_rectBoundary_one.mp hu_bd
        simpa only [zero_re, zero_im, sub_zero, div_one] using h
      have hu_re := abs_le.mp ((le_max_left _ _).trans hu_norm.le)
      let z : ℂ := ⟨(if left then -1 else 1) * (3 - (5 / 4) * u.re), (5 / 4) * u.im⟩
      have hz_bd : z ∈ rectBoundary c_h (5 / 4) (5 / 4) := by
        rw [mem_rectBoundary_one]
        dsimp only [z, c_h]
        cases left <;>
          simp only [Bool.false_eq_true, ↓reduceIte, neg_re, neg_im, neg_zero, Complex.re_ofNat,
            Complex.im_ofNat, sub_zero, one_mul, neg_mul]
        · rw [show 3 - 5 / 4 * u.re - 3 = -(5 / 4 * u.re) by ring, abs_neg, abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4),
            mul_div_cancel_left₀ _ (by norm_num : (5 : ℝ) / 4 ≠ 0),
            mul_div_cancel_left₀ _ (by norm_num : (5 : ℝ) / 4 ≠ 0)]
          exact hu_norm
        · rw [show -(3 - 5 / 4 * u.re) - -3 = 5 / 4 * u.re by ring, abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4),
            mul_div_cancel_left₀ _ (by norm_num : (5 : ℝ) / 4 ≠ 0),
            mul_div_cancel_left₀ _ (by norm_num : (5 : ℝ) / 4 ≠ 0)]
          exact hu_norm
      have hz_abs_re : |z.re| = 3 - (5 / 4) * u.re := by
        dsimp only [z]
        rw [abs_mul, abs_of_pos (by linarith : 0 < 3 - (5 / 4) * u.re)]
        cases left <;> simp
      have hz_sc : annScale z = 5 / 4 := by
        rw [annScale_def, hz_abs_re, show 3 - (3 - (5 / 4) * u.re) = (5 / 4) * u.re by ring]
        dsimp only [z]
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4),
          ← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 5 / 4), hu_norm, mul_one]
      have hzM : z ∈ rectModelOne := by
        refine ⟨by rw [mem_rectOpen_one]; simp only [zero_re, zero_im, sub_zero]
                   refine ⟨by rw [hz_abs_re]; linarith, ?_⟩
                   dsimp only [z]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]
                   have h1 := (le_max_right |u.re| |u.im|).trans hu_norm.le; linarith, fun h ↦ ?_⟩
        have hle1 : annScale z ≤ 1 := by
          rw [annScale_def]
          rcases h with h1 | h1 <;> rw [mem_rectClosed_one] at h1 <;>
            simp only [neg_re, neg_im, neg_zero, Complex.re_ofNat, Complex.im_ofNat, sub_zero] at h1
          · have h1x := abs_le.mp h1.1
            rw [abs_of_nonpos (by linarith : z.re ≤ 0)]
            exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩) h1.2
          · have h1x := abs_le.mp h1.1
            rw [abs_of_nonneg (by linarith : 0 ≤ z.re)]
            exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩) h1.2
        linarith
      have hr : ctx.rAnn z = r₀ := by
        rw [rAnn_def, hz_sc]; dsimp only [z, r₀]
        cases left
        · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
          rw [ite_eq_right (by linarith : ¬ 3 - 5 / 4 * u.re ≤ 0)]; ring
        · simp only [↓reduceIte, neg_mul, one_mul]
          rw [ite_eq_left (by linarith : -(3 - 5 / 4 * u.re) ≤ 0)]; ring
      refine ⟨z, hz_bd, ?_⟩
      rw [ctx.psi_eq_ann_of_abs_re_ge_one hzM (by rw [hz_abs_re]; linarith), hr, hz_sc, hz_abs_re,
        annularCoverProj_quot,
        show (3 - (3 - 5 / 4 * u.re)) / (5 / 4) = u.re by ring,
        show z.im / (5 / 4) = u.im by dsimp only [z]; ring,
        hu_eq, ← hwr, geodesicCoordInv_add_zpow_one hg hγA hneA m]
      change hyperbolicSurfaceProj g hg
        ((⟨γA ^ m, Subgroup.zpow_mem _ hγA m⟩ : hyperbolicSurfaceGroup g hg) • _) = _
      rw [hyperbolicSurfaceProj_smul, geodesicCoordInv_geodesicCoord]
  have hA_eq : closedGeodesicSet hg γA hγA hneA =
      annularCoverProj hg γA hγA hneA ''
        ((annularCoverHomeo hg γA hγA hneA) ⁻¹' (Set.univ ×ˢ {(0 : ℝ)})) := by
    rw [closedGeodesicSet_eq_image_hyperbolicAxis]; ext x; constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨annularCoverQuot hg γA hγA hneA w, ?_, rfl⟩
      rw [mem_preimage, annularCoverHomeo_apply_geodesicCoord]
      exact ⟨trivial, (mem_range_geodesicLine_iff ctx.hA w).mp hw⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨w, hw⟩ := Quotient.exists_rep q
      change annularCoverQuot hg γA hγA hneA w = q at hw
      subst hw
      have hwr : geodesicCoordR ctx.hA w = 0 := by
        have h := hq.2; rw [annularCoverHomeo_apply_geodesicCoord] at h; exact h
      exact ⟨w, (mem_range_geodesicLine_iff ctx.hA w).mpr hwr, rfl⟩
  let eA := annularCoverHomeo hg γA hγA hneA
  let eC := circleProdRealHomeomorphComplZero
  let U_ℂ : Set ℂ := {z : ℂ | Real.exp (-(2 * ctx.ε)) < ‖z‖ ∧ ‖z‖ < Real.exp (2 * ctx.ε)}
  have hU_open : IsOpen U_ℂ :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  let ψ_cyl : ℂ → HyperbolicSurface g hg := fun z ↦
    if hz : z = 0 then hyperbolicSurfaceProj g hg (geodesicLine ctx.hA 0)
    else annularCoverProj hg γA hγA hneA (eA.symm (eC.symm ⟨z, hz⟩))
  have hψ_emb : Topology.IsOpenEmbedding (U_ℂ.domRestrict ψ_cyl) := by
    let g_homeo : U_ℂ ≃ₜ (eA ⁻¹' (Set.univ ×ˢ Set.Ioo (-(2 * ctx.ε)) (2 * ctx.ε))) :=
      { toFun := fun z ↦ ⟨eA.symm (eC.symm ⟨z.1, norm_pos_iff.mp
            (lt_trans (Real.exp_pos _) z.2.1)⟩), by
          rw [mem_preimage, Homeomorph.apply_symm_apply]
          refine ⟨trivial, Real.exp_lt_exp.mp ?_, Real.exp_lt_exp.mp ?_⟩
          · rw [← norm_cylinderMap, ← coe_circleProdRealHomeomorphComplZero,
              Homeomorph.apply_symm_apply]; exact z.2.1
          · rw [← norm_cylinderMap, ← coe_circleProdRealHomeomorphComplZero,
              Homeomorph.apply_symm_apply]; exact z.2.2⟩
        invFun := fun q ↦ ⟨(eC (eA q.1) : ℂ), by
          change Real.exp (-(2 * ctx.ε)) < ‖(eC (eA q.1) : ℂ)‖ ∧
            ‖(eC (eA q.1) : ℂ)‖ < Real.exp (2 * ctx.ε)
          rw [coe_circleProdRealHomeomorphComplZero, norm_cylinderMap]
          exact ⟨Real.exp_lt_exp.mpr q.2.2.1, Real.exp_lt_exp.mpr q.2.2.2⟩⟩
        left_inv := fun z ↦ Subtype.ext (by simp only [Homeomorph.apply_symm_apply])
        right_inv := fun q ↦ Subtype.ext (by
          simp only [Subtype.coe_eta, Homeomorph.symm_apply_apply])
        continuous_toFun := by
          refine Continuous.subtype_mk (eA.symm.continuous.comp (eC.symm.continuous.comp
            (Continuous.subtype_mk continuous_subtype_val _))) _
        continuous_invFun := by
          refine Continuous.subtype_mk (continuous_subtype_val.comp
            (eC.continuous.comp (eA.continuous.comp continuous_subtype_val))) _ }
    have heq_f : U_ℂ.domRestrict ψ_cyl =
        ((eA ⁻¹' (Set.univ ×ˢ Set.Ioo (-(2 * ctx.ε)) (2 * ctx.ε))).domRestrict
          (annularCoverProj hg γA hγA hneA)) ∘ g_homeo := by
      ext z; dsimp [U_ℂ, ψ_cyl, g_homeo]
      rw [dite_eq_right (norm_pos_iff.mp (lt_trans (Real.exp_pos _) z.2.1))]
    rw [heq_f]; exact ctx.hembA.comp g_homeo.isOpenEmbedding
  have hS_img : ∀ r : ℝ, |r| < 2 * ctx.ε →
      ψ_cyl '' sphere (0 : ℂ) (Real.exp r) =
        annularCoverProj hg γA hγA hneA '' (eA ⁻¹' (Set.univ ×ˢ {r})) := by
    intro r _; ext x; constructor
    · rintro ⟨z, hz, rfl⟩
      have hnorm : ‖z‖ = Real.exp r := by simpa [mem_sphere_zero_iff_norm] using hz
      have hne : z ≠ 0 := norm_pos_iff.mp (hnorm ▸ Real.exp_pos r)
      dsimp [ψ_cyl]; rw [dite_eq_right hne]
      refine ⟨eA.symm (eC.symm ⟨z, hne⟩), ?_, rfl⟩
      rw [mem_preimage, Homeomorph.apply_symm_apply]
      refine ⟨trivial, Real.exp_injective ?_⟩
      rw [← norm_cylinderMap, ← coe_circleProdRealHomeomorphComplZero,
        Homeomorph.apply_symm_apply]; exact hnorm
    · rintro ⟨q, hq, rfl⟩
      refine ⟨(eC (eA q) : ℂ), ?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm, coe_circleProdRealHomeomorphComplZero, norm_cylinderMap, hq.2]
      · dsimp [ψ_cyl]
        rw [dite_eq_right (eC (eA q)).2, Subtype.coe_eta, Homeomorph.symm_apply_apply,
          Homeomorph.symm_apply_apply]
  have hpush : ∀ {a b : ℝ}, 0 < a → a < b → Real.exp (-(2 * ctx.ε)) < a → b < Real.exp (2 * ctx.ε) →
      IsAmbientlyIsotopicSet (ψ_cyl '' sphere (0 : ℂ) a) (ψ_cyl '' sphere (0 : ℂ) b) := by
    intro a b ha hab hlo hhi
    have hJa := isJordanCurve_sphere (0 : ℂ) ha
    have hJb := isJordanCurve_sphere (0 : ℂ) (ha.trans hab)
    have hse : JordanStrictlyEncloses (sphere (0 : ℂ) a) (sphere (0 : ℂ) b) := by
      rw [jordanStrictlyEncloses_iff]
      intro z hz
      rw [jordanInside_sphere 0 (ha.trans hab).le, Metric.mem_ball, dist_zero_right,
        mem_sphere_zero_iff_norm.mp hz]
      exact hab
    have hcl_sub : closure (jordanAnnulus (sphere (0 : ℂ) a) (sphere (0 : ℂ) b)) ⊆ U_ℂ := by
      intro z hz
      rw [hse.closure_jordanAnnulus hJa hJb, filledHull_sphere 0 (ha.trans hab).le,
        jordanInside_sphere 0 ha.le] at hz
      have h1 : ‖z‖ ≤ b := by simpa [mem_closedBall_zero_iff] using hz.1
      have h2 : a ≤ ‖z‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hz.2)
      exact ⟨lt_of_lt_of_le hlo h2, lt_of_le_of_lt h1 hhi⟩
    obtain ⟨K, Φ, hK_comp, hK_sub, hsupp, himg⟩ :=
      exists_ambientIsotopy_complex_nested_jordan hU_open hJa hJb hse hcl_sub
    refine ⟨pushAmbientIsotopyOn hU_open hψ_emb hK_comp hK_sub Φ hsupp, ?_⟩
    rw [← himg]; ext x; constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have hzU : z ∈ U_ℂ := by
        rw [mem_sphere_zero_iff_norm] at hz; exact ⟨hz ▸ hlo, hz ▸ hab.trans hhi⟩
      refine ⟨Φ.finalHomeomorph z, ⟨z, hz, rfl⟩, ?_⟩
      rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply,
        AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
      exact (pushAmbientIsotopyOn_apply_of_mem hU_open hψ_emb hK_comp hK_sub Φ hsupp 1 hzU).symm
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have hzU : z ∈ U_ℂ := by
        rw [mem_sphere_zero_iff_norm] at hz; exact ⟨hz ▸ hlo, hz ▸ hab.trans hhi⟩
      refine ⟨ψ_cyl z, ⟨z, hz, rfl⟩, ?_⟩
      rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply,
        AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
      exact pushAmbientIsotopyOn_apply_of_mem hU_open hψ_emb hK_comp hK_sub Φ hsupp 1 hzU
  rw [himg_eq, hA_eq, ← hS_img r₀ (by rw [hr₀_abs]; linarith [ctx.hε]),
    ← hS_img 0 (by rw [abs_zero]; linarith [ctx.hε])]
  rcases lt_or_gt_of_ne hr₀_ne with hneg | hpos
  · exact hpush (Real.exp_pos _) (Real.exp_lt_exp.mpr hneg)
      (Real.exp_lt_exp.mpr (by rw [abs_of_neg hneg] at hr₀_abs; linarith [ctx.hε]))
      (Real.exp_lt_exp.mpr (by linarith [ctx.hε]))
  · exact (hpush (Real.exp_pos _) (Real.exp_lt_exp.mpr hpos)
      (Real.exp_lt_exp.mpr (by linarith [ctx.hε]))
      (Real.exp_lt_exp.mpr (by rw [abs_of_pos hpos] at hr₀_abs; linarith [ctx.hε]))).symm

end OneCrossRibbon

end TopologicalSpace
