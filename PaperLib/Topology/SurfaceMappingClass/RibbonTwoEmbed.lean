module

public import PaperLib.Topology.SurfaceMappingClass.RibbonTwoMap

import PaperLib.Topology.SurfaceMappingClass.AnnulusTheorem
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Open Embeddings and Collar Decomposition for Two Opposite-Sign Crossings

Proves injectivity, openness (`IsOpenEmbedding`), pairwise disjointness, exact union with
`geodesicCollarSet A ε ∪ geodesicCollarSet B δ`, and ambient isotopy of the outer boundary
curve `ψ_± '' rectBoundary 0 (9/2) (3/2)` to `A` for `TwoCrossRibbon.psi`.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup
  TauCeti TauCeti.UpperHalfPlane Topology UpperHalfPlane
open scoped MatrixGroups Pointwise Real unitInterval

namespace TopologicalSpace

namespace TwoCrossRibbon

variable {g : ℕ} {hg : 2 ≤ g} {γA γB : PSL(2, ℝ)}
  {hγA : γA ∈ hyperbolicSurfaceGroup g hg} {hneA : γA ≠ 1}
  {hγB : γB ∈ hyperbolicSurfaceGroup g hg} {hneB : γB ≠ 1}
  {U_avoid : Set (HyperbolicSurface g hg)} {δ₁ δ₂ : PSL(2, ℝ)}
  {hne₁ : Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ≠
    Set.range (geodesicLine (δ₁ * hyperbolicAxisFrame g hg γB hγB hneB))}
  {hint₁ : (Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ∩
    Set.range (geodesicLine (δ₁ * hyperbolicAxisFrame g hg γB hγB hneB))).Nonempty}
  {hne₂ : Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ≠
    Set.range (geodesicLine (δ₂ * hyperbolicAxisFrame g hg γB hγB hneB))}
  {hint₂ : (Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ∩
    Set.range (geodesicLine (δ₂ * hyperbolicAxisFrame g hg γB hγB hneB))).Nonempty}
  (ctx : TwoCrossRibbon hg hγA hneA hγB hneB U_avoid δ₁ δ₂ hne₁ hint₁ hne₂ hint₂)

private lemma int_eq_of_mul_between {n k : ℤ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (h1 : ((k - 1 : ℤ) : ℝ) * ℓ < (n : ℝ) * ℓ) (h2 : (n : ℝ) * ℓ < ((k + 1 : ℤ) : ℝ) * ℓ) :
    n = k := by
  have hk1 : k - 1 < n := by exact_mod_cast lt_of_mul_lt_mul_right h1 hℓ.le
  have hk2 : n < k + 1 := by exact_mod_cast lt_of_mul_lt_mul_right h2 hℓ.le
  omega

private lemma max_div_right {a b c : ℝ} (hc : 0 ≤ c) : max (a / c) (b / c) = max a b / c := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hc)]
  · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hc)]

private lemma proj_smul_mem {γ : PSL(2, ℝ)} (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (z : ℍ) :
    hyperbolicSurfaceProj g hg (γ • z) = hyperbolicSurfaceProj g hg z :=
  hyperbolicSurfaceProj_smul g hg ⟨γ, hγ⟩ z

private lemma rectScale_le_one_of_mem_holes {z : ℂ}
    (h : z ∈ rectClosed (-2) 1 1 ∪ rectClosed 2 1 1) : rectScale z ≤ 1 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp only [neg_re, neg_im, Complex.re_ofNat, Complex.im_ofNat, neg_zero, sub_zero] at h1 h2 <;>
    rw [abs_le] at h1 <;> rw [rectScale_def] <;>
    exact max_le ((div_le_one (by norm_num)).mpr (abs_le.mpr ⟨by linarith, by linarith⟩)) h2

private lemma mem_rectModelTwo_of_scale_Ioo {z : ℂ}
    (h1 : 1 < rectScale z) (h2 : rectScale z < 2) : z ∈ rectModelTwo := by
  refine ⟨by rw [mem_rectOpen_iff]; simp only [zero_re, zero_im, sub_zero]
             have hre := (le_max_left (|z.re| / 3) |z.im|).trans (by rw [← rectScale_def])
             have him := (le_max_right (|z.re| / 3) |z.im|).trans (by rw [← rectScale_def])
             exact ⟨by linarith, by linarith⟩,
    fun h ↦ by linarith [rectScale_le_one_of_mem_holes h]⟩

private lemma cvx_bounds {a b : ℝ} (t : ℝ) (hab : a < b) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    a ≤ (1 - t) * a + t * b ∧ (1 - t) * a + t * b ≤ b := ⟨by nlinarith, by nlinarith⟩

private lemma bridge_strict_of_im_lt_one (pos : Bool) {z : ℂ} (hz : z ∈ rectModelTwo)
    (hs : rectScale z ≤ 1) (hy : |z.im| < 1) :
    if pos then
      ctx.sB1 ctx.ε (-ctx.δ * z.re) < ctx.sBBridge pos z.re z.im ∧
        ctx.sBBridge pos z.re z.im < ctx.sB2 ctx.ε (-ctx.δ * z.re)
    else
      ctx.sB2 (-ctx.ε) (-ctx.δ * z.re) < ctx.sBBridge pos z.re z.im ∧
        ctx.sBBridge pos z.re z.im < ctx.sB1 (-ctx.ε) (-ctx.δ * z.re) + ctx.ℓB := by
  have hx := (rectScale_le_one_iff_of_mem hz).mp hs
  have hρ : |-ctx.δ * z.re| ≤ 2 * ctx.δ := by
    rw [abs_mul, abs_neg, abs_of_pos ctx.hδ]; nlinarith [hx.1, ctx.hδ]
  have hε : |ctx.ε| ≤ 2 * ctx.ε := by rw [abs_of_pos ctx.hε]; linarith [ctx.hε]
  have hnε : |-ctx.ε| ≤ 2 * ctx.ε := by rw [abs_neg, abs_of_pos ctx.hε]; linarith [ctx.hε]
  have hy' := abs_lt.mp hy
  rw [sBBridge_def]; cases pos
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hsep := (ctx.sB_sep hnε hnε hρ).2
    have ht1 : 0 < (z.im + 1) / 2 := by linarith
    have ht2 : (z.im + 1) / 2 < 1 := by linarith
    exact ⟨by nlinarith, by nlinarith⟩
  · simp only [↓reduceIte]
    have hsep := (ctx.sB_sep hε hε hρ).1
    have ht1 : 0 < (1 - z.im) / 2 := by linarith
    have ht2 : (1 - z.im) / 2 < 1 := by linarith
    exact ⟨by nlinarith, by nlinarith⟩

theorem injOn_psi (pos : Bool) : Set.InjOn (ctx.psi pos) rectModelTwo := by
  intro z₁ hz₁ z₂ hz₂ hpeq
  have hlt1 := rectScale_lt_two_of_mem hz₁
  have hlt2 := rectScale_lt_two_of_mem hz₂
  have hr_abs : ∀ {z : ℂ}, z ∈ rectModelTwo → 1 ≤ rectScale z → |ctx.rVal pos z| ≤ ctx.ε := by
    intro z hz hs
    have hlt := rectScale_lt_two_of_mem hz
    rw [rVal_def]; cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, abs_neg, abs_mul,
        abs_of_pos ctx.hε, abs_of_pos (by linarith : 0 < 2 - rectScale z)]
      nlinarith [ctx.hε]
    · simp only [↓reduceIte, one_mul, abs_mul, abs_of_pos ctx.hε,
        abs_of_pos (by linarith : 0 < 2 - rectScale z)]
      nlinarith [ctx.hε]
  have hr_lt : ∀ {z : ℂ}, z ∈ rectModelTwo → 1 < rectScale z → |ctx.rVal pos z| < ctx.ε := by
    intro z hz hs
    have hlt := rectScale_lt_two_of_mem hz
    rw [rVal_def]; cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, abs_neg, abs_mul,
        abs_of_pos ctx.hε, abs_of_pos (by linarith : 0 < 2 - rectScale z)]
      nlinarith [ctx.hε]
    · simp only [↓reduceIte, one_mul, abs_mul, abs_of_pos ctx.hε,
        abs_of_pos (by linarith : 0 < 2 - rectScale z)]
      nlinarith [ctx.hε]
  have hcross : ∀ {a b : ℂ}, a ∈ rectModelTwo → b ∈ rectModelTwo →
      rectScale a ≤ 1 → 1 < rectScale b → ctx.psi pos a = ctx.psi pos b → False := by
    intro a b ha hb hsa hsb hab
    have hrb := hr_lt hb hsb
    have hrb2 : |ctx.rVal pos b| < 2 * ctx.ε := by linarith [ctx.hε]
    rw [ctx.psi_eq_outer_of_scale_ge_one pos hb hsb.le] at hab
    by_cases hym : |a.im| = 1
    · have hsa1 : 1 ≤ rectScale a := le_max_of_le_right hym.ge
      rw [ctx.psi_eq_outer_of_scale_ge_one pos ha hsa1] at hab
      have hra := hr_abs ha hsa1
      have hreq := (ctx.eq_of_proj_collarA
        (by rw [geodesicCoordR_geodesicCoordInv]; linarith [ctx.hε])
        (by rw [geodesicCoordR_geodesicCoordInv]; exact hrb2) hab).1
      rw [geodesicCoordR_geodesicCoordInv, geodesicCoordR_geodesicCoordInv] at hreq
      have ha1 : rectScale a = 1 := le_antisymm hsa hsa1
      rw [rVal_def, rVal_def] at hreq; rw [ha1] at hreq
      cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte] at hreq <;> nlinarith [ctx.hε]
    · have hylt : |a.im| < 1 := lt_of_le_of_ne ((rectScale_le_one_iff_of_mem ha).mp hsa).2 hym
      rw [psi_def] at hab; rw [ite_eq_left hsa] at hab
      have hρ : |-ctx.δ * a.re| < ctx.δ := by
        rw [abs_mul, abs_neg, abs_of_pos ctx.hδ]
        nlinarith [((rectScale_le_one_iff_of_mem ha).mp hsa).1, ctx.hδ]
      have hstr := ctx.bridge_strict_collarA pos hρ
        (ctx.bridge_strict_of_im_lt_one pos ha hsa hylt)
        (by rw [geodesicCoordR_geodesicCoordInv]; exact hrb2) hab
      rw [geodesicCoordR_geodesicCoordInv] at hstr
      cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte] at hstr <;>
        linarith [(abs_lt.mp hrb).1, (abs_lt.mp hrb).2]
  by_cases hs1 : rectScale z₁ ≤ 1
  · by_cases hs2 : rectScale z₂ ≤ 1
    · rw [psi_def, psi_def] at hpeq; rw [ite_eq_left hs1, ite_eq_left hs2] at hpeq
      have hx1 := (rectScale_le_one_iff_of_mem hz₁).mp hs1
      have hx2 := (rectScale_le_one_iff_of_mem hz₂).mp hs2
      obtain ⟨hρ_eq, n, hn⟩ := ctx.eq_of_proj_collarB
        (by rw [geodesicCoordR_geodesicCoordInv, abs_mul, abs_neg, abs_of_pos ctx.hδ]
            nlinarith [hx1.1, ctx.hδ])
        (by rw [geodesicCoordR_geodesicCoordInv, abs_mul, abs_neg, abs_of_pos ctx.hδ]
            nlinarith [hx2.1, ctx.hδ]) hpeq
      rw [geodesicCoordR_geodesicCoordInv, geodesicCoordR_geodesicCoordInv] at hρ_eq
      rw [geodesicCoordS_geodesicCoordInv, geodesicCoordS_geodesicCoordInv] at hn
      have hre : z₁.re = z₂.re := by nlinarith [ctx.hδ]
      rw [← hre] at hn
      have hρ_le : |-ctx.δ * z₁.re| ≤ 2 * ctx.δ := by
        rw [abs_mul, abs_neg, abs_of_pos ctx.hδ]; nlinarith [hx1.1, ctx.hδ]
      have hε_le : |ctx.ε| ≤ 2 * ctx.ε := by rw [abs_of_pos ctx.hε]; linarith [ctx.hε]
      have hnε_le : |-ctx.ε| ≤ 2 * ctx.ε := by rw [abs_neg, abs_of_pos ctx.hε]; linarith [ctx.hε]
      have hℓB := hyperbolicTranslationLength_pos g hg γB hγB hneB
      have hy1 := abs_le.mp hx1.2; have hy2 := abs_le.mp hx2.2
      rw [sBBridge_def, sBBridge_def] at hn; cases pos
      · simp only [Bool.false_eq_true, ↓reduceIte] at hn
        have hsep := ctx.sB_sep hnε_le hnε_le hρ_le
        have hosc1 := abs_lt.mp (ctx.hosc₁ (-ctx.ε, -ctx.δ * z₁.re) hnε_le hρ_le).2
        have hosc2 := abs_lt.mp (ctx.hosc₂ (-ctx.ε, -ctx.δ * z₁.re) hnε_le hρ_le).2
        have hb1 := cvx_bounds ((z₁.im + 1) / 2) hsep.2 (by linarith [hy1.1]) (by linarith [hy1.2])
        have hb2 := cvx_bounds ((z₂.im + 1) / 2) hsep.2 (by linarith [hy2.1]) (by linarith [hy2.2])
        have hn0 : n = 0 := int_eq_of_mul_between (k := 0) hℓB
          (by push_cast; linarith only [hn, hb1.1, hb2.2, hosc1.1, hosc1.2, hosc2.1, hosc2.2,
            ctx.hdB_le1, hℓB])
          (by push_cast; linarith only [hn, hb1.2, hb2.1, hosc1.1, hosc1.2, hosc2.1, hosc2.2,
            ctx.hdB_le1, hℓB])
        rw [hn0, Int.cast_zero, zero_mul, add_zero] at hn
        exact Complex.ext hre (by nlinarith only [hn, hsep.2])
      · simp only [↓reduceIte] at hn
        have hsep := ctx.sB_sep hε_le hε_le hρ_le
        have hosc1 := abs_lt.mp (ctx.hosc₁ (ctx.ε, -ctx.δ * z₁.re) hε_le hρ_le).2
        have hosc2 := abs_lt.mp (ctx.hosc₂ (ctx.ε, -ctx.δ * z₁.re) hε_le hρ_le).2
        have hb1 := cvx_bounds ((1 - z₁.im) / 2) hsep.1 (by linarith [hy1.2]) (by linarith [hy1.1])
        have hb2 := cvx_bounds ((1 - z₂.im) / 2) hsep.1 (by linarith [hy2.2]) (by linarith [hy2.1])
        have hn0 : n = 0 := int_eq_of_mul_between (k := 0) hℓB
          (by push_cast; linarith only [hn, hb1.1, hb2.2, hosc1.1, hosc1.2, hosc2.1, hosc2.2,
            ctx.hdB_le2, hℓB])
          (by push_cast; linarith only [hn, hb1.2, hb2.1, hosc1.1, hosc1.2, hosc2.1, hosc2.2,
            ctx.hdB_le2, hℓB])
        rw [hn0, Int.cast_zero, zero_mul, add_zero] at hn
        exact Complex.ext hre (by nlinarith only [hn, hsep.1])
    · exact absurd hpeq (fun h ↦ hcross hz₁ hz₂ hs1 (not_le.mp hs2) h)
  · by_cases hs2 : rectScale z₂ ≤ 1
    · exact absurd hpeq.symm (fun h ↦ hcross hz₂ hz₁ hs2 (not_le.mp hs1) h)
    · have hgt1 : 1 < rectScale z₁ := not_le.mp hs1
      have hgt2 : 1 < rectScale z₂ := not_le.mp hs2
      rw [ctx.psi_eq_outer_of_scale_ge_one pos hz₁ hgt1.le,
        ctx.psi_eq_outer_of_scale_ge_one pos hz₂ hgt2.le] at hpeq
      have hr1 := hr_lt hz₁ hgt1; have hr2 := hr_lt hz₂ hgt2
      obtain ⟨hr_eq, n, hn⟩ := ctx.eq_of_proj_collarA
        (by rw [geodesicCoordR_geodesicCoordInv]; linarith [ctx.hε])
        (by rw [geodesicCoordR_geodesicCoordInv]; linarith [ctx.hε]) hpeq
      rw [geodesicCoordR_geodesicCoordInv, geodesicCoordR_geodesicCoordInv] at hr_eq
      rw [geodesicCoordS_geodesicCoordInv, geodesicCoordS_geodesicCoordInv] at hn
      dsimp only at hr_eq hn; rw [← hr_eq] at hn
      have hs_eq : rectScale z₁ = rectScale z₂ := by
        rw [rVal_def, rVal_def] at hr_eq
        cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte] at hr_eq <;> nlinarith [ctx.hε]
      have hnorm : ∀ {z : ℂ}, 1 < rectScale z →
          (⟨z.re / rectScale z, z.im / rectScale z⟩ : ℂ) ∈ rectBoundary 0 3 1 := fun {z} hz ↦ by
        change max (|z.re / rectScale z - 0| / 3) (|z.im / rectScale z - 0| / 1) = 1
        simp only [sub_zero, div_one, abs_div, abs_of_pos (by linarith : 0 < rectScale z)]
        rw [div_right_comm, max_div_right (by linarith : 0 ≤ rectScale z), ← rectScale_def]
        exact div_self (by linarith : rectScale z ≠ 0)
      have hbij := ctx.sAOuter_bijective (r := ctx.rVal pos z₁) (by linarith [ctx.hε])
      have hb1 := hbij.1 ⟨z₁.re / rectScale z₁, z₁.im / rectScale z₁⟩ (hnorm hgt1)
      have hb2 := hbij.1 ⟨z₂.re / rectScale z₂, z₂.im / rectScale z₂⟩ (hnorm hgt2)
      have hℓA := hyperbolicTranslationLength_pos g hg γA hγA hneA
      have hn0 : n = 0 := int_eq_of_mul_between (k := 0) hℓA
        (by push_cast; linarith) (by push_cast; linarith)
      rw [hn0, Int.cast_zero, zero_mul, add_zero] at hn
      have hw_eq := hbij.2.1 (hnorm hgt1) (hnorm hgt2) hn
      have hre_div : z₁.re / rectScale z₁ = z₂.re / rectScale z₂ := congrArg Complex.re hw_eq
      have him_div : z₁.im / rectScale z₁ = z₂.im / rectScale z₂ := congrArg Complex.im hw_eq
      rw [hs_eq] at hre_div him_div
      have hs_ne : rectScale z₂ ≠ 0 := by linarith
      exact Complex.ext (by field_simp [hs_ne] at hre_div; exact hre_div)
        (by field_simp [hs_ne] at him_div; exact him_div)

theorem isOpenEmbedding_psi (pos : Bool) :
    Topology.IsOpenEmbedding (rectModelTwo.domRestrict (ctx.psi pos)) := by
  refine isOpenEmbedding_domRestrict_of_compact_cover (ctx.continuousOn_psi pos)
    (ctx.injOn_psi pos) rfl ?_
  rintro _ ⟨z₀, hz₀, rfl⟩
  have hlt0 := rectScale_lt_two_of_mem hz₀
  by_cases hs0 : 1 < rectScale z₀
  · let η := min (rectScale z₀ - 1) (2 - rectScale z₀) / 2
    have hη : 0 < η := by dsimp [η]; positivity
    have hml := min_le_left (rectScale z₀ - 1) (2 - rectScale z₀)
    have hmr := min_le_right (rectScale z₀ - 1) (2 - rectScale z₀)
    have hs_lo : 1 < rectScale z₀ - η := by dsimp [η]; linarith
    have hs_hi : rectScale z₀ + η < 2 := by dsimp [η]; linarith
    let K : Set ℂ := {z : ℂ | rectScale z₀ - η ≤ rectScale z ∧ rectScale z ≤ rectScale z₀ + η}
    have hK_sub : K ⊆ rectModelTwo := fun z hz ↦
      mem_rectModelTwo_of_scale_Ioo (by linarith [hz.1]) (by linarith [hz.2])
    have hK_comp : IsCompact K := (isCompact_rectClosed 0 6 2).of_isClosed_subset
      ((isClosed_le continuous_const continuous_rectScale).inter
        (isClosed_le continuous_rectScale continuous_const))
      (fun z hz ↦ ⟨by change |z.re - 0| ≤ 6; simp only [sub_zero]
                      have := (le_max_left _ _).trans hz.2; linarith,
                   by change |z.im - 0| ≤ 2; simp only [sub_zero]
                      have := (le_max_right _ _).trans hz.2; linarith⟩)
    let r_a := ctx.rVal pos ⟨0, rectScale z₀ + η⟩
    let r_b := ctx.rVal pos ⟨0, rectScale z₀ - η⟩
    let r_lo := min r_a r_b; let r_hi := max r_a r_b
    let W_ℍ : Set ℍ := {w : ℍ | r_lo < geodesicCoordR ctx.hA w ∧ geodesicCoordR ctx.hA w < r_hi}
    have hW_open : IsOpen (hyperbolicSurfaceProj g hg '' W_ℍ) :=
      (isCoveringMap_hyperbolicSurfaceProj g hg).isOpenMap _
        ((isOpen_lt continuous_const
            (continuous_snd.comp (geodesicCoordsHomeo ctx.hA).continuous)).inter
          (isOpen_lt
            (continuous_snd.comp (geodesicCoordsHomeo ctx.hA).continuous) continuous_const))
    have hscale_ab : rectScale ⟨0, rectScale z₀ + η⟩ = rectScale z₀ + η ∧
        rectScale ⟨0, rectScale z₀ - η⟩ = rectScale z₀ - η := by
      constructor <;> rw [rectScale_def] <;> simp only [abs_zero, zero_div] <;>
        rw [abs_of_pos (by linarith), max_eq_right (by linarith)]
    refine ⟨K, hyperbolicSurfaceProj g hg '' W_ℍ, hK_comp, hK_sub, hW_open, ?_, ?_⟩
    · rw [ctx.psi_eq_outer_of_scale_ge_one pos hz₀ hs0.le]
      refine ⟨geodesicCoordInv ctx.hA _, ⟨?_, ?_⟩, rfl⟩
      · rw [geodesicCoordR_geodesicCoordInv]
        dsimp only [r_lo, r_a, r_b]; rw [rVal_def, rVal_def, rVal_def, hscale_ab.1, hscale_ab.2]
        cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte, min_lt_iff]
        · right; nlinarith [ctx.hε]
        · left; nlinarith [ctx.hε]
      · rw [geodesicCoordR_geodesicCoordInv]
        dsimp only [r_hi, r_a, r_b]; rw [rVal_def, rVal_def, rVal_def, hscale_ab.1, hscale_ab.2]
        cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte, lt_max_iff]
        · left; nlinarith [ctx.hε]
        · right; nlinarith [ctx.hε]
    · rintro _ ⟨w, hw, rfl⟩
      set r := geodesicCoordR ctx.hA w
      let s_w : ℝ := 2 - (if pos then 1 else -1) * r / ctx.ε
      have hs_w_mem : rectScale z₀ - η ≤ s_w ∧ s_w ≤ rectScale z₀ + η := by
        have hlo : r_lo < r := hw.1; have hhi : r < r_hi := hw.2
        dsimp only [r_lo, r_hi, r_a, r_b] at hlo hhi
        rw [rVal_def, rVal_def] at hlo hhi; rw [hscale_ab.1, hscale_ab.2] at hlo hhi
        dsimp only [s_w]; cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlo hhi ⊢
        · rw [min_eq_right (by nlinarith [ctx.hε])] at hlo
          rw [max_eq_left (by nlinarith [ctx.hε])] at hhi
          rw [neg_one_mul, neg_div]
          exact ⟨by have : r / ctx.ε ≥ -(2 - (rectScale z₀ - η)) :=
            (le_div_iff₀ ctx.hε).mpr (by nlinarith); linarith,
            by have : r / ctx.ε ≤ -(2 - (rectScale z₀ + η)) :=
            (div_le_iff₀ ctx.hε).mpr (by nlinarith); linarith⟩
        · rw [min_eq_left (by nlinarith [ctx.hε])] at hlo
          rw [max_eq_right (by nlinarith [ctx.hε])] at hhi
          rw [one_mul]
          exact ⟨by have : r / ctx.ε ≤ 2 - (rectScale z₀ - η) :=
            (div_le_iff₀ ctx.hε).mpr (by nlinarith); linarith,
            by have : 2 - (rectScale z₀ + η) ≤ r / ctx.ε :=
            (le_div_iff₀ ctx.hε).mpr (by nlinarith); linarith⟩
      have hr_le2 : |r| ≤ 2 * ctx.ε := by
        have hr_eq : r = (if pos then 1 else -1) * ctx.ε * (2 - s_w) := by
          dsimp only [s_w]; cases pos <;> simp <;> field_simp [ctx.hε.ne']
        rw [hr_eq]; cases pos
        · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, abs_neg, abs_mul,
            abs_of_pos ctx.hε, abs_of_pos (by linarith : 0 < 2 - s_w)]; nlinarith [ctx.hε]
        · simp only [↓reduceIte, one_mul, abs_mul, abs_of_pos ctx.hε,
            abs_of_pos (by linarith : 0 < 2 - s_w)]; nlinarith [ctx.hε]
      have hℓA := hyperbolicTranslationLength_pos g hg γA hγA hneA
      let s0 := ctx.sA1 r ctx.δ
      let m : ℤ := ⌊(s0 - geodesicCoordS ctx.hA w) / ctx.ℓA⌋ + 1
      let s' := geodesicCoordS ctx.hA w + (m : ℝ) * ctx.ℓA
      have hs'_mem : s' ∈ Ioc s0 (s0 + ctx.ℓA) := by
        have hlt := (div_lt_iff₀ hℓA).mp
          (Int.lt_floor_add_one ((s0 - geodesicCoordS ctx.hA w) / ctx.ℓA))
        have hle := (le_div_iff₀ hℓA).mp
          (Int.floor_le ((s0 - geodesicCoordS ctx.hA w) / ctx.ℓA))
        dsimp only [s', m]; push_cast
        exact ⟨by linarith, by linarith⟩
      obtain ⟨u_pt, hu_bd, hu_eq⟩ := (ctx.sAOuter_bijective hr_le2).2.2 s' hs'_mem
      let z_pt : ℂ := ⟨s_w * u_pt.re, s_w * u_pt.im⟩
      have hsc_z : rectScale z_pt = s_w := by
        rw [rectScale_def]; dsimp only [z_pt]
        have hs_pos : 0 < s_w := by linarith
        rw [abs_mul, abs_mul, abs_of_pos hs_pos, mul_div_assoc, ← mul_max_of_nonneg _ _ hs_pos.le]
        have hbd : max (|u_pt.re| / 3) |u_pt.im| = 1 := by
          have h := mem_rectBoundary_iff.mp hu_bd
          simpa only [zero_re, zero_im, sub_zero, div_one] using h
        rw [hbd, mul_one]
      have hzK : z_pt ∈ K := ⟨by rw [hsc_z]; exact hs_w_mem.1, by rw [hsc_z]; exact hs_w_mem.2⟩
      refine ⟨z_pt, hzK, ?_⟩
      rw [ctx.psi_eq_outer_of_scale_ge_one pos (hK_sub hzK) (by rw [hsc_z]; linarith)]
      have hr_z : ctx.rVal pos z_pt = r := by
        rw [rVal_def]; rw [hsc_z]; dsimp only [s_w]; cases pos <;> simp <;>
          field_simp [ctx.hε.ne']
      have hs_ne : s_w ≠ 0 := by linarith
      rw [hsc_z, hr_z, show z_pt.re / s_w = u_pt.re by dsimp [z_pt]; field_simp [hs_ne],
        show z_pt.im / s_w = u_pt.im by dsimp [z_pt]; field_simp [hs_ne], hu_eq]
      dsimp only [s']
      rw [geodesicCoordInv_add_zpow hg hγA hneA m,
        proj_smul_mem (Subgroup.zpow_mem _ hγA m), geodesicCoordInv_geodesicCoord]
  · push Not at hs0
    obtain ⟨hx0, hy0⟩ := (rectScale_le_one_iff_of_mem hz₀).mp hs0
    let xm := (|z₀.re| + 1) / 2
    have hxm_gt : |z₀.re| < xm := by dsimp [xm]; linarith
    have hxm_lt : xm < 1 := by dsimp [xm]; linarith
    have hxm_pos : 0 < xm := lt_of_le_of_lt (abs_nonneg _) hxm_gt
    let K : Set ℂ := {z : ℂ | |z.im| ≤ 3 / 2 ∧ |z.re| ≤ xm * max 1 |z.im|}
    have hK_sub : K ⊆ rectModelTwo := fun z hz ↦ by
      have hmx : max 1 |z.im| ≤ 3 / 2 := max_le (by norm_num) hz.1
      have hre_lt : |z.re| < 3 / 2 := lt_of_le_of_lt hz.2 (by nlinarith)
      refine ⟨⟨by change |z.re - 0| < 6; simp only [sub_zero]; linarith,
               by change |z.im - 0| < 2; simp only [sub_zero]; linarith [hz.1]⟩,
        fun h ↦ ?_⟩
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp only [neg_re, neg_im, Complex.re_ofNat, Complex.im_ofNat, neg_zero,
          sub_zero] at h1 h2 <;>
        have hmx1 : max 1 |z.im| = 1 := max_eq_left h2 <;>
        have hz2 : |z.re| ≤ xm * max 1 |z.im| := hz.2 <;>
        have hre1 : |z.re| < 1 :=
          lt_of_le_of_lt (by rw [hmx1, mul_one] at hz2; exact hz2) hxm_lt <;>
        rw [abs_le] at h1 <;> rw [abs_lt] at hre1 <;> linarith
    have hK_comp : IsCompact K := (isCompact_rectClosed 0 2 2).of_isClosed_subset
      ((isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const).inter
        (isClosed_le (continuous_abs.comp Complex.continuous_re)
          (continuous_const.mul
            (continuous_const.max (continuous_abs.comp Complex.continuous_im)))))
      (fun z hz ↦ ⟨by change |z.re - 0| ≤ 2; simp only [sub_zero]
                      have : max 1 |z.im| ≤ 3 / 2 := max_le (by norm_num) hz.1; nlinarith [hz.2],
                   by change |z.im - 0| ≤ 2; simp only [sub_zero]; linarith [hz.1]⟩)
    let lo : ℝ → ℝ := fun ρ ↦ if pos then ctx.sB1 (ctx.ε / 2) ρ else ctx.sB2 (-ctx.ε / 2) ρ
    let hi : ℝ → ℝ := fun ρ ↦ if pos then ctx.sB2 (ctx.ε / 2) ρ else ctx.sB1 (-ctx.ε / 2) ρ + ctx.ℓB
    have hlo_c : Continuous lo := by
      unfold lo; cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact ((continuous_fst.comp (geodesicCoordsHomeo (δ₂ * ctx.hB)).continuous).comp
          ctx.Φ₂.continuous).comp (continuous_const.prodMk continuous_id)
      · exact ((continuous_fst.comp (geodesicCoordsHomeo (δ₁ * ctx.hB)).continuous).comp
          ctx.Φ₁.continuous).comp (continuous_const.prodMk continuous_id)
    have hhi_c : Continuous hi := by
      unfold hi; cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact (((continuous_fst.comp (geodesicCoordsHomeo (δ₁ * ctx.hB)).continuous).comp
          ctx.Φ₁.continuous).comp (continuous_const.prodMk continuous_id)).add continuous_const
      · exact ((continuous_fst.comp (geodesicCoordsHomeo (δ₂ * ctx.hB)).continuous).comp
          ctx.Φ₂.continuous).comp (continuous_const.prodMk continuous_id)
    let W_ℍ : Set ℍ := {w : ℍ | |geodesicCoordR ctx.hB w| < ctx.δ * xm ∧
      lo (geodesicCoordR ctx.hB w) < geodesicCoordS ctx.hB w ∧
      geodesicCoordS ctx.hB w < hi (geodesicCoordR ctx.hB w)}
    have hW_open : IsOpen (hyperbolicSurfaceProj g hg '' W_ℍ) :=
      (isCoveringMap_hyperbolicSurfaceProj g hg).isOpenMap _
        ((isOpen_lt
            (continuous_abs.comp (continuous_snd.comp (geodesicCoordsHomeo ctx.hB).continuous))
            continuous_const).inter
          ((isOpen_lt (hlo_c.comp (continuous_snd.comp (geodesicCoordsHomeo ctx.hB).continuous))
            (continuous_fst.comp (geodesicCoordsHomeo ctx.hB).continuous)).inter
           (isOpen_lt (continuous_fst.comp (geodesicCoordsHomeo ctx.hB).continuous)
            (hhi_c.comp (continuous_snd.comp (geodesicCoordsHomeo ctx.hB).continuous)))))
    refine ⟨K, hyperbolicSurfaceProj g hg '' W_ℍ, hK_comp, hK_sub, hW_open, ?_, ?_⟩
    · rw [psi_def]; rw [ite_eq_left hs0]
      refine ⟨geodesicCoordInv ctx.hB _, ⟨?_, ?_, ?_⟩, rfl⟩
      · rw [geodesicCoordR_geodesicCoordInv, abs_mul, abs_neg, abs_of_pos ctx.hδ]
        exact mul_lt_mul_of_pos_left hxm_gt ctx.hδ
      · rw [geodesicCoordR_geodesicCoordInv, geodesicCoordS_geodesicCoordInv]
        have hy' := abs_le.mp hy0
        have hρ_le : |-ctx.δ * z₀.re| ≤ 2 * ctx.δ := by
          rw [abs_mul, abs_neg, abs_of_pos ctx.hδ]; nlinarith [hx0, ctx.hδ]
        dsimp only [lo]; rw [sBBridge_def]; cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · have h1 := (strictAnti_geodesicCoordS_right_of_not_crossingSign hne₂ hint₂ ctx.hneg₂
            (-ctx.δ * z₀.re)) (by linarith [ctx.hε] : -ctx.ε < -ctx.ε / 2)
          have hsep := (ctx.sB_sep (by rw [abs_neg, abs_of_pos ctx.hε]; linarith [ctx.hε])
            (by rw [abs_neg, abs_of_pos ctx.hε]; linarith [ctx.hε]) hρ_le).2
          nlinarith only [hy'.1, hy'.2, h1, hsep]
        · have h1 := (strictMono_geodesicCoordS_right_of_crossingSign hne₁ hint₁ ctx.hpos₁
            (-ctx.δ * z₀.re)) (by linarith [ctx.hε] : ctx.ε / 2 < ctx.ε)
          have hsep := (ctx.sB_sep (by rw [abs_of_pos ctx.hε]; linarith [ctx.hε])
            (by rw [abs_of_pos ctx.hε]; linarith [ctx.hε]) hρ_le).1
          nlinarith only [hy'.1, hy'.2, h1, hsep]
      · rw [geodesicCoordR_geodesicCoordInv, geodesicCoordS_geodesicCoordInv]
        have hy' := abs_le.mp hy0
        have hρ_le : |-ctx.δ * z₀.re| ≤ 2 * ctx.δ := by
          rw [abs_mul, abs_neg, abs_of_pos ctx.hδ]; nlinarith [hx0, ctx.hδ]
        dsimp only [hi]; rw [sBBridge_def]; cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · have h1 := (strictMono_geodesicCoordS_right_of_crossingSign hne₁ hint₁ ctx.hpos₁
            (-ctx.δ * z₀.re)) (by linarith [ctx.hε] : -ctx.ε < -ctx.ε / 2)
          have hsep := (ctx.sB_sep (by rw [abs_neg, abs_of_pos ctx.hε]; linarith [ctx.hε])
            (by rw [abs_neg, abs_of_pos ctx.hε]; linarith [ctx.hε]) hρ_le).2
          nlinarith only [hy'.1, hy'.2, h1, hsep]
        · have h1 := (strictAnti_geodesicCoordS_right_of_not_crossingSign hne₂ hint₂ ctx.hneg₂
            (-ctx.δ * z₀.re)) (by linarith [ctx.hε] : ctx.ε / 2 < ctx.ε)
          have hsep := (ctx.sB_sep (by rw [abs_of_pos ctx.hε]; linarith [ctx.hε])
            (by rw [abs_of_pos ctx.hε]; linarith [ctx.hε]) hρ_le).1
          nlinarith only [hy'.1, hy'.2, h1, hsep]
    · rintro _ ⟨w, hw, rfl⟩
      set ρ := geodesicCoordR ctx.hB w; set s := geodesicCoordS ctx.hB w
      let u := -ρ / ctx.δ
      have hu_lt : |u| < xm := by
        dsimp only [u]; rw [abs_div, abs_neg, abs_of_pos ctx.hδ]
        exact (div_lt_iff₀ ctx.hδ).mpr (by linarith [hw.1])
      have hρ_eq : -ctx.δ * u = ρ := by dsimp only [u]; field_simp [ctx.hδ.ne']
      have hρ_le : |ρ| ≤ 2 * ctx.δ := by nlinarith [hw.1, ctx.hδ]
      have htop_hit : ∀ r ∈ Icc (ctx.ε / 2) ctx.ε,
          let y := 2 - r / ctx.ε; let z : ℂ := ⟨u * y, y⟩
          z ∈ K ∧ ctx.psi pos z =
            hyperbolicSurfaceProj g hg (ctx.Φ₁ ((if pos then 1 else -1) * r, ρ)) := by
        intro r hr y z
        have hy_mem : y ∈ Icc (1 : ℝ) (3 / 2) := by
          dsimp only [y]
          exact ⟨by have : r / ctx.ε ≤ 1 := (div_le_one ctx.hε).mpr hr.2; linarith,
                 by have : 1 / 2 ≤ r / ctx.ε :=
                      (le_div_iff₀ ctx.hε).mpr (by linarith [hr.1])
                    linarith⟩
        have hsc : rectScale z = y := by
          rw [rectScale_def]; dsimp only [z]
          rw [abs_mul, abs_of_pos (by linarith [hy_mem.1] : 0 < y), max_eq_right]
          nlinarith [hu_lt, hy_mem.1]
        have hzK : z ∈ K :=
          ⟨by dsimp [z]; rw [abs_of_pos (by linarith [hy_mem.1] : 0 < y)]; exact hy_mem.2,
           by dsimp [z]
              rw [abs_mul, abs_of_pos (by linarith [hy_mem.1] : 0 < y), max_eq_right hy_mem.1]
              exact mul_le_mul_of_nonneg_right hu_lt.le (by linarith [hy_mem.1])⟩
        refine ⟨hzK, ?_⟩
        rw [ctx.psi_eq_outer_of_scale_ge_one pos (hK_sub hzK) (by rw [hsc]; exact hy_mem.1), hsc]
        have hrval : ctx.rVal pos z = (if pos then 1 else -1) * r := by
          rw [rVal_def]; rw [hsc]; dsimp only [y]; field_simp [ctx.hε.ne']; ring
        have hy_ne : y ≠ 0 := by linarith [hy_mem.1]
        rw [hrval, show z.re / y = u by dsimp [z]; field_simp [hy_ne],
          show z.im / y = 1 by dsimp [z]; exact div_self hy_ne]
        rw [sAOuter_def]
        rw [ite_eq_right (by linarith [(abs_lt.mp hu_lt).1]),
          ite_eq_left (by linarith [(abs_lt.mp hu_lt).2]),
          ite_eq_left (by norm_num), hρ_eq, ctx.coordInv_A1]
      have hbot_hit : ∀ r ∈ Icc (ctx.ε / 2) ctx.ε,
          let y := -(2 - r / ctx.ε); let z : ℂ := ⟨u * (-y), y⟩
          z ∈ K ∧ ctx.psi pos z =
            hyperbolicSurfaceProj g hg (ctx.Φ₂ ((if pos then 1 else -1) * r, ρ)) := by
        intro r hr y z
        have hy_mem : -y ∈ Icc (1 : ℝ) (3 / 2) := by
          dsimp only [y]; rw [neg_neg]
          exact ⟨by have : r / ctx.ε ≤ 1 := (div_le_one ctx.hε).mpr hr.2; linarith,
                 by have : 1 / 2 ≤ r / ctx.ε :=
                      (le_div_iff₀ ctx.hε).mpr (by linarith [hr.1])
                    linarith⟩
        have hsc : rectScale z = -y := by
          rw [rectScale_def]; dsimp only [z]
          rw [abs_mul, abs_of_pos (by linarith [hy_mem.1] : 0 < -y),
            abs_of_neg (by linarith [hy_mem.1] : y < 0), max_eq_right]
          nlinarith [hu_lt, hy_mem.1]
        have hzK : z ∈ K :=
          ⟨by dsimp [z]; rw [abs_of_neg (by linarith [hy_mem.1] : y < 0)]; exact hy_mem.2,
           by dsimp [z]; rw [abs_mul, abs_of_pos (by linarith [hy_mem.1] : 0 < -y),
                abs_of_neg (by linarith [hy_mem.1] : y < 0), max_eq_right hy_mem.1]
              exact mul_le_mul_of_nonneg_right hu_lt.le (by linarith [hy_mem.1])⟩
        refine ⟨hzK, ?_⟩
        rw [ctx.psi_eq_outer_of_scale_ge_one pos (hK_sub hzK) (by rw [hsc]; exact hy_mem.1), hsc]
        have hrval : ctx.rVal pos z = (if pos then 1 else -1) * r := by
          rw [rVal_def]; rw [hsc]; dsimp only [y]; field_simp [ctx.hε.ne']; ring
        have hy_ne : -y ≠ 0 := by linarith [hy_mem.1]
        have hy_ne0 : y ≠ 0 := by linarith [hy_mem.1]
        rw [hrval, show z.re / (-y) = u by dsimp [z]; exact mul_div_cancel_right₀ u hy_ne,
          show z.im / (-y) = -1 by dsimp [z]; rw [div_neg, div_self hy_ne0]]
        rw [sAOuter_def]
        rw [ite_eq_right (by linarith [(abs_lt.mp hu_lt).1]),
          ite_eq_left (by linarith [(abs_lt.mp hu_lt).2]),
          ite_eq_right (by norm_num), hρ_eq, ctx.coordInv_A2]
      have hcsB1_r : Continuous (fun r : ℝ ↦ ctx.sB1 r ρ) :=
        ((continuous_fst.comp (geodesicCoordsHomeo (δ₁ * ctx.hB)).continuous).comp
          ctx.Φ₁.continuous).comp (continuous_id.prodMk continuous_const)
      have hcsB2_r : Continuous (fun r : ℝ ↦ ctx.sB2 r ρ) :=
        ((continuous_fst.comp (geodesicCoordsHomeo (δ₂ * ctx.hB)).continuous).comp
          ctx.Φ₂.continuous).comp (continuous_id.prodMk continuous_const)
      have hw' : |ρ| < ctx.δ * xm ∧ lo ρ < s ∧ s < hi ρ := hw
      cases pos
      · dsimp only [lo, hi] at hw'; simp only [Bool.false_eq_true, ↓reduceIte] at hw'
        by_cases h1 : s ≤ ctx.sB2 (-ctx.ε) ρ
        · obtain ⟨r, hr, hsr⟩ := intermediate_value_Icc'
            (by linarith [ctx.hε] : -ctx.ε ≤ -ctx.ε / 2) hcsB2_r.continuousOn ⟨hw'.2.1.le, h1⟩
          obtain ⟨hzK, hpsi⟩ := hbot_hit (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
          refine ⟨_, hzK, ?_⟩
          rw [hpsi]; simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, neg_neg]
          rw [← ctx.smul_coordInv_B2 r ρ, proj_smul_mem ctx.hδ₂]
          dsimp only at hsr; rw [hsr]; dsimp only [s, ρ]; rw [geodesicCoordInv_geodesicCoord]
        · by_cases h2 : s ≤ ctx.sB1 (-ctx.ε) ρ + ctx.ℓB
          · have hsep := (ctx.sB_sep (by rw [abs_neg, abs_of_pos ctx.hε]; linarith [ctx.hε])
              (by rw [abs_neg, abs_of_pos ctx.hε]; linarith [ctx.hε]) hρ_le).2
            let t := (s - ctx.sB2 (-ctx.ε) ρ) / (ctx.sB1 (-ctx.ε) ρ + ctx.ℓB - ctx.sB2 (-ctx.ε) ρ)
            have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith) (by linarith),
              (div_le_one (by linarith)).mpr (by linarith)⟩
            let z : ℂ := ⟨u, 2 * t - 1⟩
            have hzK : z ∈ K := ⟨by
                dsimp [z]; rw [abs_le]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩,
              by dsimp [z]
                 have : |2 * t - 1| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
                 rw [max_eq_left this, mul_one]; exact hu_lt.le⟩
            have hsc_z : rectScale z ≤ 1 := by
              rw [rectScale_def]; exact max_le (by dsimp [z]; linarith)
                (abs_le.mpr ⟨by dsimp [z]; linarith [ht.1], by dsimp [z]; linarith [ht.2]⟩)
            refine ⟨z, hzK, ?_⟩
            rw [psi_def, ite_eq_left hsc_z, sBBridge_def]
            simp only [Bool.false_eq_true, ↓reduceIte, z, hρ_eq]
            rw [show ((2 * t - 1) + 1) / 2 = t by ring,
              show (1 - t) * ctx.sB2 (-ctx.ε) ρ + t * (ctx.sB1 (-ctx.ε) ρ + ctx.ℓB) = s by
                dsimp only [t]; field_simp [(sub_pos.mpr hsep).ne']; ring,
              geodesicCoordInv_geodesicCoord]
          · obtain ⟨r, hr, hsr⟩ := intermediate_value_Icc
              (by linarith [ctx.hε] : -ctx.ε ≤ -ctx.ε / 2)
              (hcsB1_r.add continuous_const).continuousOn ⟨by dsimp; linarith, hw'.2.2.le⟩
            obtain ⟨hzK, hpsi⟩ := htop_hit (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
            refine ⟨_, hzK, ?_⟩
            rw [hpsi]; simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, neg_neg]
            rw [← ctx.smul_coordInv_B1 r ρ, proj_smul_mem ctx.hδ₁, ← proj_smul_mem hγB,
              show γB • geodesicCoordInv ctx.hB (ctx.sB1 r ρ, ρ) =
                  geodesicCoordInv ctx.hB (ctx.sB1 r ρ + ctx.ℓB, ρ) by
                rw [show ctx.sB1 r ρ + ctx.ℓB = ctx.sB1 r ρ + ((1 : ℤ) : ℝ) * ctx.ℓB by simp,
                  geodesicCoordInv_add_zpow hg hγB hneB 1, zpow_one]]
            rw [show ctx.sB1 r ρ + ctx.ℓB = s from hsr]
            exact congrArg _ (geodesicCoordInv_geodesicCoord ctx.hB w)
      · dsimp only [lo, hi] at hw'; simp only [↓reduceIte] at hw'
        by_cases h1 : s ≤ ctx.sB1 ctx.ε ρ
        · obtain ⟨r, hr, hsr⟩ := intermediate_value_Icc (by linarith [ctx.hε] : ctx.ε / 2 ≤ ctx.ε)
            hcsB1_r.continuousOn ⟨hw'.2.1.le, h1⟩
          obtain ⟨hzK, hpsi⟩ := htop_hit r hr
          refine ⟨_, hzK, ?_⟩
          rw [hpsi]; simp only [↓reduceIte, one_mul]
          rw [← ctx.smul_coordInv_B1 r ρ, proj_smul_mem ctx.hδ₁]
          dsimp only at hsr; rw [hsr]; dsimp only [s, ρ]; rw [geodesicCoordInv_geodesicCoord]
        · by_cases h2 : s ≤ ctx.sB2 ctx.ε ρ
          · have hsep := (ctx.sB_sep (by rw [abs_of_pos ctx.hε]; linarith [ctx.hε])
              (by rw [abs_of_pos ctx.hε]; linarith [ctx.hε]) hρ_le).1
            let t := (s - ctx.sB1 ctx.ε ρ) / (ctx.sB2 ctx.ε ρ - ctx.sB1 ctx.ε ρ)
            have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith) (by linarith),
              (div_le_one (by linarith)).mpr (by linarith)⟩
            let z : ℂ := ⟨u, 1 - 2 * t⟩
            have hzK : z ∈ K := ⟨by
                dsimp [z]; rw [abs_le]; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩,
              by dsimp [z]
                 have : |1 - 2 * t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
                 rw [max_eq_left this, mul_one]; exact hu_lt.le⟩
            have hsc_z : rectScale z ≤ 1 := by
              rw [rectScale_def]; exact max_le (by dsimp [z]; linarith)
                (abs_le.mpr ⟨by dsimp [z]; linarith [ht.2], by dsimp [z]; linarith [ht.1]⟩)
            refine ⟨z, hzK, ?_⟩
            rw [psi_def, ite_eq_left hsc_z, sBBridge_def]
            simp only [↓reduceIte, z, hρ_eq]
            rw [show (1 - (1 - 2 * t)) / 2 = t by ring,
              show (1 - t) * ctx.sB1 ctx.ε ρ + t * ctx.sB2 ctx.ε ρ = s by
                dsimp only [t]; field_simp [(sub_pos.mpr hsep).ne']; ring,
              geodesicCoordInv_geodesicCoord]
          · obtain ⟨r, hr, hsr⟩ := intermediate_value_Icc'
              (by linarith [ctx.hε] : ctx.ε / 2 ≤ ctx.ε)
              hcsB2_r.continuousOn ⟨by linarith, hw'.2.2.le⟩
            obtain ⟨hzK, hpsi⟩ := hbot_hit r hr
            refine ⟨_, hzK, ?_⟩
            rw [hpsi]; simp only [↓reduceIte, one_mul]
            rw [← ctx.smul_coordInv_B2 r ρ, proj_smul_mem ctx.hδ₂]
            dsimp only at hsr; rw [hsr]; dsimp only [s, ρ]; rw [geodesicCoordInv_geodesicCoord]

theorem disjoint_psi_true_false :
    Disjoint (ctx.psi true '' rectModelTwo) (ctx.psi false '' rectModelTwo) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hpeq⟩
  have hlt1 := rectScale_lt_two_of_mem hz₁
  have hlt2 := rectScale_lt_two_of_mem hz₂
  have hpos_r : ∀ {z : ℂ}, z ∈ rectModelTwo → 1 ≤ rectScale z →
      0 < ctx.rVal true z ∧ ctx.rVal true z ≤ ctx.ε := by
    intro z hz hs; have hlt := rectScale_lt_two_of_mem hz
    rw [rVal_def]; simp only [↓reduceIte, one_mul]
    exact ⟨by nlinarith [ctx.hε], by nlinarith [ctx.hε]⟩
  have hneg_r : ∀ {z : ℂ}, z ∈ rectModelTwo → 1 ≤ rectScale z →
      -ctx.ε ≤ ctx.rVal false z ∧ ctx.rVal false z < 0 := by
    intro z hz hs; have hlt := rectScale_lt_two_of_mem hz
    rw [rVal_def]; simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
    exact ⟨by nlinarith [ctx.hε], by nlinarith [ctx.hε]⟩
  by_cases hs1 : 1 < rectScale z₁
  · by_cases hs2 : 1 < rectScale z₂
    · rw [ctx.psi_eq_outer_of_scale_ge_one true hz₁ hs1.le,
        ctx.psi_eq_outer_of_scale_ge_one false hz₂ hs2.le] at hpeq
      have hr1 := hpos_r hz₁ hs1.le; have hr2 := hneg_r hz₂ hs2.le
      have hreq := (ctx.eq_of_proj_collarA
        (by rw [geodesicCoordR_geodesicCoordInv, abs_of_pos hr1.1]; linarith [ctx.hε])
        (by rw [geodesicCoordR_geodesicCoordInv, abs_of_neg hr2.2]; linarith [ctx.hε])
        hpeq.symm).1
      rw [geodesicCoordR_geodesicCoordInv, geodesicCoordR_geodesicCoordInv] at hreq
      linarith
    · push Not at hs2
      have hr1 := hpos_r hz₁ hs1.le
      by_cases hym : |z₂.im| = 1
      · have hs2' : 1 ≤ rectScale z₂ := le_max_of_le_right hym.ge
        rw [ctx.psi_eq_outer_of_scale_ge_one true hz₁ hs1.le,
          ctx.psi_eq_outer_of_scale_ge_one false hz₂ hs2'] at hpeq
        have hr2 := hneg_r hz₂ hs2'
        have hreq := (ctx.eq_of_proj_collarA
          (by rw [geodesicCoordR_geodesicCoordInv, abs_of_pos hr1.1]; linarith [ctx.hε])
          (by rw [geodesicCoordR_geodesicCoordInv, abs_of_neg hr2.2]; linarith [ctx.hε])
          hpeq.symm).1
        rw [geodesicCoordR_geodesicCoordInv, geodesicCoordR_geodesicCoordInv] at hreq
        linarith
      · have hylt : |z₂.im| < 1 := lt_of_le_of_ne ((rectScale_le_one_iff_of_mem hz₂).mp hs2).2 hym
        rw [ctx.psi_eq_outer_of_scale_ge_one true hz₁ hs1.le, psi_def, ite_eq_left hs2] at hpeq
        have hρ : |-ctx.δ * z₂.re| < ctx.δ := by
          rw [abs_mul, abs_neg, abs_of_pos ctx.hδ]
          nlinarith [((rectScale_le_one_iff_of_mem hz₂).mp hs2).1, ctx.hδ]
        have hstr := ctx.bridge_strict_collarA false hρ
          (ctx.bridge_strict_of_im_lt_one false hz₂ hs2 hylt)
          (by rw [geodesicCoordR_geodesicCoordInv, abs_of_pos hr1.1]; linarith [ctx.hε]) hpeq
        simp only [Bool.false_eq_true, ↓reduceIte, geodesicCoordR_geodesicCoordInv] at hstr
        linarith [ctx.hε]
  · push Not at hs1
    by_cases hs2 : 1 < rectScale z₂
    · have hr2 := hneg_r hz₂ hs2.le
      by_cases hym : |z₁.im| = 1
      · have hs1' : 1 ≤ rectScale z₁ := le_max_of_le_right hym.ge
        rw [ctx.psi_eq_outer_of_scale_ge_one true hz₁ hs1',
          ctx.psi_eq_outer_of_scale_ge_one false hz₂ hs2.le] at hpeq
        have hr1 := hpos_r hz₁ hs1'
        have hreq := (ctx.eq_of_proj_collarA
          (by rw [geodesicCoordR_geodesicCoordInv, abs_of_pos hr1.1]; linarith [ctx.hε])
          (by rw [geodesicCoordR_geodesicCoordInv, abs_of_neg hr2.2]; linarith [ctx.hε])
          hpeq.symm).1
        rw [geodesicCoordR_geodesicCoordInv, geodesicCoordR_geodesicCoordInv] at hreq
        linarith
      · have hylt : |z₁.im| < 1 := lt_of_le_of_ne ((rectScale_le_one_iff_of_mem hz₁).mp hs1).2 hym
        rw [ctx.psi_eq_outer_of_scale_ge_one false hz₂ hs2.le, psi_def, ite_eq_left hs1] at hpeq
        have hρ : |-ctx.δ * z₁.re| < ctx.δ := by
          rw [abs_mul, abs_neg, abs_of_pos ctx.hδ]
          nlinarith [((rectScale_le_one_iff_of_mem hz₁).mp hs1).1, ctx.hδ]
        have hstr := ctx.bridge_strict_collarA true hρ
          (ctx.bridge_strict_of_im_lt_one true hz₁ hs1 hylt)
          (by rw [geodesicCoordR_geodesicCoordInv, abs_of_neg hr2.2]; linarith [ctx.hε]) hpeq.symm
        simp only [↓reduceIte, geodesicCoordR_geodesicCoordInv] at hstr
        linarith [ctx.hε]
    · push Not at hs2
      rw [psi_def, psi_def, ite_eq_left hs1, ite_eq_left hs2] at hpeq
      have hx1 := (rectScale_le_one_iff_of_mem hz₁).mp hs1
      have hx2 := (rectScale_le_one_iff_of_mem hz₂).mp hs2
      obtain ⟨hρ_eq, n, hn⟩ := ctx.eq_of_proj_collarB
        (by rw [geodesicCoordR_geodesicCoordInv, abs_mul, abs_neg, abs_of_pos ctx.hδ]
            nlinarith [hx1.1, ctx.hδ])
        (by rw [geodesicCoordR_geodesicCoordInv, abs_mul, abs_neg, abs_of_pos ctx.hδ]
            nlinarith [hx2.1, ctx.hδ]) hpeq.symm
      rw [geodesicCoordR_geodesicCoordInv, geodesicCoordR_geodesicCoordInv] at hρ_eq
      rw [geodesicCoordS_geodesicCoordInv, geodesicCoordS_geodesicCoordInv] at hn
      have hre : z₁.re = z₂.re := by nlinarith [ctx.hδ]
      rw [← hre] at hn
      have hρ_le : |-ctx.δ * z₁.re| ≤ 2 * ctx.δ := by
        rw [abs_mul, abs_neg, abs_of_pos ctx.hδ]; nlinarith [hx1.1, ctx.hδ]
      have hε_le : |ctx.ε| ≤ 2 * ctx.ε := by rw [abs_of_pos ctx.hε]; linarith [ctx.hε]
      have hnε_le : |-ctx.ε| ≤ 2 * ctx.ε := by rw [abs_neg, abs_of_pos ctx.hε]; linarith [ctx.hε]
      have hεlt : -ctx.ε < ctx.ε := by linarith [ctx.hε]
      have h1_lt : ctx.sB1 (-ctx.ε) (-ctx.δ * z₁.re) < ctx.sB1 ctx.ε (-ctx.δ * z₁.re) :=
        strictMono_geodesicCoordS_right_of_crossingSign hne₁ hint₁ ctx.hpos₁ _ hεlt
      have h2_lt : ctx.sB2 ctx.ε (-ctx.δ * z₁.re) < ctx.sB2 (-ctx.ε) (-ctx.δ * z₁.re) :=
        strictAnti_geodesicCoordS_right_of_not_crossingSign hne₂ hint₂ ctx.hneg₂ _ hεlt
      have hsep1 := (ctx.sB_sep hε_le hε_le hρ_le).1
      have hsep2 := (ctx.sB_sep hnε_le hnε_le hρ_le).2
      have hy1 := abs_le.mp hx1.2; have hy2 := abs_le.mp hx2.2
      rw [sBBridge_def, sBBridge_def] at hn
      simp only [Bool.false_eq_true, ↓reduceIte] at hn
      have hb1 := cvx_bounds ((1 - z₁.im) / 2) hsep1 (by linarith [hy1.2]) (by linarith [hy1.1])
      have hb2 := cvx_bounds ((z₂.im + 1) / 2) hsep2 (by linarith [hy2.1]) (by linarith [hy2.2])
      have hℓB := hyperbolicTranslationLength_pos g hg γB hγB hneB
      have hlt_neg : (n : ℝ) * ctx.ℓB < 0 := by linarith only [hn, hb1.2, hb2.1, h2_lt]
      have hgt_neg : -ctx.ℓB < (n : ℝ) * ctx.ℓB := by linarith only [hn, hb1.1, hb2.2, h1_lt]
      have hn1 : n < 0 := by
        exact_mod_cast lt_of_mul_lt_mul_right
          (by linarith : (n : ℝ) * ctx.ℓB < (0 : ℝ) * ctx.ℓB) hℓB.le
      have hn2 : (-1 : ℤ) < n := by
        exact_mod_cast lt_of_mul_lt_mul_right
          (by linarith : (-1 : ℝ) * ctx.ℓB < (n : ℝ) * ctx.ℓB) hℓB.le
      omega

theorem disjoint_psi_A (pos : Bool) :
    Disjoint (ctx.psi pos '' rectModelTwo) (closedGeodesicSet hg γA hγA hneA) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ hxA
  rw [closedGeodesicSet_eq_image_hyperbolicAxis] at hxA
  obtain ⟨w, hwA, hpeq⟩ := hxA
  have hwr : geodesicCoordR ctx.hA w = 0 := (mem_range_geodesicLine_iff ctx.hA w).mp hwA
  have hwr_lt : |geodesicCoordR ctx.hA w| < 2 * ctx.ε := by
    rw [hwr, abs_zero]; linarith [ctx.hε]
  by_cases hs : 1 < rectScale z
  · rw [ctx.psi_eq_outer_of_scale_ge_one pos hz hs.le] at hpeq
    have hlt := rectScale_lt_two_of_mem hz
    have hreq := (ctx.eq_of_proj_collarA
      (by rw [geodesicCoordR_geodesicCoordInv, rVal_def]
          cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, abs_neg,
            abs_mul, abs_of_pos ctx.hε, abs_of_pos (by linarith : 0 < 2 - rectScale z)] <;>
            nlinarith [ctx.hε])
      hwr_lt hpeq.symm).1
    rw [geodesicCoordR_geodesicCoordInv, hwr, rVal_def] at hreq
    cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte] at hreq <;> nlinarith [ctx.hε]
  · push Not at hs
    by_cases hym : |z.im| = 1
    · have hs' : 1 ≤ rectScale z := le_max_of_le_right hym.ge
      rw [ctx.psi_eq_outer_of_scale_ge_one pos hz hs'] at hpeq
      have hs1 : rectScale z = 1 := le_antisymm hs hs'
      have hreq := (ctx.eq_of_proj_collarA
        (by rw [geodesicCoordR_geodesicCoordInv, rVal_def, hs1]
            cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul,
              show (2 : ℝ) - 1 = 1 by norm_num, mul_one, abs_neg, abs_of_pos ctx.hε] <;>
              linarith [ctx.hε])
        hwr_lt hpeq.symm).1
      rw [geodesicCoordR_geodesicCoordInv, hwr, rVal_def, hs1] at hreq
      cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte] at hreq <;> nlinarith [ctx.hε]
    · have hylt : |z.im| < 1 := lt_of_le_of_ne ((rectScale_le_one_iff_of_mem hz).mp hs).2 hym
      rw [psi_def, ite_eq_left hs] at hpeq
      have hρ : |-ctx.δ * z.re| < ctx.δ := by
        rw [abs_mul, abs_neg, abs_of_pos ctx.hδ]
        nlinarith [((rectScale_le_one_iff_of_mem hz).mp hs).1, ctx.hδ]
      have hstr := ctx.bridge_strict_collarA pos hρ
        (ctx.bridge_strict_of_im_lt_one pos hz hs hylt) hwr_lt hpeq.symm
      rw [hwr] at hstr
      cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte] at hstr <;> linarith [ctx.hε]

theorem union_psi_eq :
    closedGeodesicSet hg γA hγA hneA ∪
        ctx.psi true '' rectModelTwo ∪ ctx.psi false '' rectModelTwo =
      geodesicCollarSet hg hγA hneA ctx.ε ∪ geodesicCollarSet hg hγB hneB ctx.δ := by
  ext x; constructor
  · have hsub : ∀ pos : Bool, ∀ z ∈ rectModelTwo,
        ctx.psi pos z ∈ geodesicCollarSet hg hγA hneA ctx.ε ∪
          geodesicCollarSet hg hγB hneB ctx.δ := fun pos z hz ↦ by
      by_cases hs : rectScale z ≤ 1
      · right; rw [psi_def, ite_eq_left hs]
        refine ⟨geodesicCoordInv ctx.hB _, ?_, rfl⟩
        change |geodesicCoordR ctx.hB _| < ctx.δ
        rw [geodesicCoordR_geodesicCoordInv, abs_mul, abs_neg, abs_of_pos ctx.hδ]
        nlinarith [((rectScale_le_one_iff_of_mem hz).mp hs).1, ctx.hδ]
      · left; rw [ctx.psi_eq_outer_of_scale_ge_one pos hz (not_le.mp hs).le]
        have hlt := rectScale_lt_two_of_mem hz
        refine ⟨geodesicCoordInv ctx.hA _, ?_, rfl⟩
        change |geodesicCoordR ctx.hA _| < ctx.ε
        rw [geodesicCoordR_geodesicCoordInv, rVal_def]
        cases pos
        · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, abs_neg, abs_mul,
            abs_of_pos ctx.hε, abs_of_pos (by linarith : 0 < 2 - rectScale z)]
          nlinarith [ctx.hε, not_le.mp hs]
        · simp only [↓reduceIte, one_mul, abs_mul, abs_of_pos ctx.hε,
            abs_of_pos (by linarith : 0 < 2 - rectScale z)]
          nlinarith [ctx.hε, not_le.mp hs]
    rintro ((hxA | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩)
    · left; rw [closedGeodesicSet_eq_image_hyperbolicAxis] at hxA
      obtain ⟨w, hw, rfl⟩ := hxA
      exact ⟨w, by
        change |geodesicCoordR ctx.hA w| < ctx.ε
        rw [(mem_range_geodesicLine_iff ctx.hA w).mp hw, abs_zero]; exact ctx.hε, rfl⟩
    · exact hsub true z hz
    · exact hsub false z hz
  · have hcoverA : ∀ y ∈ geodesicCollarSet hg hγA hneA ctx.ε,
        y ∈ closedGeodesicSet hg γA hγA hneA ∪
          ctx.psi true '' rectModelTwo ∪ ctx.psi false '' rectModelTwo := by
      rintro _ ⟨w, hw, rfl⟩
      set r := geodesicCoordR ctx.hA w
      have hw' : |r| < ctx.ε := hw
      have hℓA := hyperbolicTranslationLength_pos g hg γA hγA hneA
      have hr_le2 : |r| ≤ 2 * ctx.ε := by linarith [hw', ctx.hε]
      have hhit : ∀ (pos : Bool), (if pos then 0 < r else r < 0) →
          hyperbolicSurfaceProj g hg w ∈ ctx.psi pos '' rectModelTwo := by
        intro pos hsign
        let s_w := 2 - (if pos then 1 else -1) * r / ctx.ε
        have hs1 : 1 < s_w := by
          dsimp [s_w]; cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsign ⊢
          · have : -1 < r / ctx.ε := (lt_div_iff₀ ctx.hε).mpr (by linarith [(abs_lt.mp hw').1])
            rw [neg_one_mul, neg_div]; linarith
          · have : r / ctx.ε < 1 := (div_lt_one ctx.hε).mpr (abs_lt.mp hw').2
            rw [one_mul]; linarith
        have hs2 : s_w < 2 := by
          dsimp [s_w]; cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsign ⊢
          · rw [neg_one_mul, neg_div]; linarith [div_neg_of_neg_of_pos hsign ctx.hε]
          · rw [one_mul]; linarith [div_pos hsign ctx.hε]
        let s0 := ctx.sA1 r ctx.δ
        let m : ℤ := ⌊(s0 - geodesicCoordS ctx.hA w) / ctx.ℓA⌋ + 1
        have hsm : geodesicCoordS ctx.hA w + (m : ℝ) * ctx.ℓA ∈ Ioc s0 (s0 + ctx.ℓA) := by
          have h1 := (div_lt_iff₀ hℓA).mp
            (Int.lt_floor_add_one ((s0 - geodesicCoordS ctx.hA w) / ctx.ℓA))
          have h2 := (le_div_iff₀ hℓA).mp (Int.floor_le ((s0 - geodesicCoordS ctx.hA w) / ctx.ℓA))
          dsimp [m]; push_cast; exact ⟨by linarith, by linarith⟩
        obtain ⟨u, hu_bd, hu_eq⟩ := (ctx.sAOuter_bijective hr_le2).2.2 _ hsm
        let z : ℂ := ⟨s_w * u.re, s_w * u.im⟩
        have hsc : rectScale z = s_w := by
          rw [rectScale_def]; dsimp only [z]
          rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < s_w), mul_div_assoc,
            ← mul_max_of_nonneg _ _ (by linarith : 0 ≤ s_w)]
          have h := mem_rectBoundary_iff.mp hu_bd
          simp only [zero_re, zero_im, sub_zero, div_one] at h; rw [h, mul_one]
        have hz : z ∈ rectModelTwo :=
          mem_rectModelTwo_of_scale_Ioo (by linarith) (by linarith)
        refine ⟨z, hz, ?_⟩
        rw [ctx.psi_eq_outer_of_scale_ge_one pos hz (by rw [hsc]; exact hs1.le), hsc]
        have hr_z : ctx.rVal pos z = r := by
          rw [rVal_def, hsc]; dsimp [s_w]; cases pos <;> simp <;> field_simp [ctx.hε.ne']
        have hsne : s_w ≠ 0 := by linarith
        rw [hr_z, show z.re / s_w = u.re by dsimp [z]; field_simp [hsne],
          show z.im / s_w = u.im by dsimp [z]; field_simp [hsne], hu_eq,
          geodesicCoordInv_add_zpow hg hγA hneA m,
          proj_smul_mem (Subgroup.zpow_mem _ hγA m), geodesicCoordInv_geodesicCoord]
      rcases lt_trichotomy r 0 with hr_neg | hr_zero | hr_pos
      · exact Or.inr (hhit false hr_neg)
      · exact Or.inl (Or.inl (by rw [closedGeodesicSet_eq_image_hyperbolicAxis]
                                 exact ⟨w, (mem_range_geodesicLine_iff ctx.hA w).mpr hr_zero, rfl⟩))
      · exact Or.inl (Or.inr (hhit true hr_pos))
    rintro (hxA | ⟨w, hw, rfl⟩)
    · exact hcoverA _ hxA
    · set ρ := geodesicCoordR ctx.hB w
      have hw' : |ρ| < ctx.δ := hw
      have hℓB := hyperbolicTranslationLength_pos g hg γB hγB hneB
      have hρ_le : |ρ| ≤ 2 * ctx.δ := by linarith [hw', ctx.hδ]
      let x0 := -ρ / ctx.δ
      have hx0 : |x0| < 1 := by
        dsimp [x0]; rw [abs_div, abs_neg, abs_of_pos ctx.hδ]; exact (div_lt_one ctx.hδ).mpr hw'
      have hρ_eq : -ctx.δ * x0 = ρ := by dsimp [x0]; field_simp [ctx.hδ.ne']
      let s0 := ctx.sB1 (-ctx.ε) ρ
      let m : ℤ := ⌊(geodesicCoordS ctx.hB w - s0) / ctx.ℓB⌋
      let s' := geodesicCoordS ctx.hB w - (m : ℝ) * ctx.ℓB
      have hs'_ge : s0 ≤ s' := by
        have := (le_div_iff₀ hℓB).mp (Int.floor_le ((geodesicCoordS ctx.hB w - s0) / ctx.ℓB))
        dsimp [s']; linarith
      have hs'_lt : s' < s0 + ctx.ℓB := by
        have := (div_lt_iff₀ hℓB).mp
          (Int.lt_floor_add_one ((geodesicCoordS ctx.hB w - s0) / ctx.ℓB))
        dsimp [s']; linarith
      have hproj_s' : hyperbolicSurfaceProj g hg (geodesicCoordInv ctx.hB (s', ρ)) =
          hyperbolicSurfaceProj g hg w := by
        have : s' = geodesicCoordS ctx.hB w + ((-m : ℤ) : ℝ) * ctx.ℓB := by
          dsimp [s']; push_cast; ring
        rw [this, geodesicCoordInv_add_zpow hg hγB hneB (-m),
          proj_smul_mem (Subgroup.zpow_mem _ hγB (-m)), geodesicCoordInv_geodesicCoord]
      have hcsB1_r : Continuous (fun r : ℝ ↦ ctx.sB1 r ρ) :=
        ((continuous_fst.comp (geodesicCoordsHomeo (δ₁ * ctx.hB)).continuous).comp
          ctx.Φ₁.continuous).comp (continuous_id.prodMk continuous_const)
      have hcsB2_r : Continuous (fun r : ℝ ↦ ctx.sB2 r ρ) :=
        ((continuous_fst.comp (geodesicCoordsHomeo (δ₂ * ctx.hB)).continuous).comp
          ctx.Φ₂.continuous).comp (continuous_id.prodMk continuous_const)
      have hbr_mem : ∀ y : ℝ, |y| ≤ 1 → (⟨x0, y⟩ : ℂ) ∈ rectModelTwo := fun y hy ↦ by
        refine ⟨by rw [mem_rectOpen_iff]; simp only [zero_re, zero_im, sub_zero]
                   exact ⟨by linarith, by linarith⟩, fun h ↦ ?_⟩
        rcases h with h1 | h1 <;> rw [mem_rectClosed_iff] at h1 <;>
          simp only [neg_re, neg_im, Complex.re_ofNat, Complex.im_ofNat, sub_zero] at h1 <;>
          rw [abs_le] at h1 <;> rw [abs_lt] at hx0 <;> linarith
      by_cases h0 : s' = s0
      · right; refine ⟨⟨x0, 1⟩, hbr_mem 1 (by norm_num), ?_⟩
        rw [psi_def, ite_eq_left ((rectScale_le_one_iff_of_mem (hbr_mem 1 (by norm_num))).mpr
          ⟨hx0, by norm_num⟩), sBBridge_def]
        simp only [Bool.false_eq_true, ↓reduceIte, hρ_eq]
        dsimp only [s0] at h0
        rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, sub_self, zero_mul, zero_add, one_mul,
          show ctx.sB1 (-ctx.ε) ρ + ctx.ℓB = ctx.sB1 (-ctx.ε) ρ + ((1 : ℤ) : ℝ) * ctx.ℓB by simp,
          geodesicCoordInv_add_zpow hg hγB hneB 1, zpow_one,
          proj_smul_mem hγB, ← h0, hproj_s']
      · have hs'_gt : s0 < s' := lt_of_le_of_ne hs'_ge (Ne.symm h0)
        by_cases h1 : s' < ctx.sB1 ctx.ε ρ
        · obtain ⟨r, hr, hsr⟩ := intermediate_value_Icc (by linarith [ctx.hε] : -ctx.ε ≤ ctx.ε)
            hcsB1_r.continuousOn ⟨hs'_ge, h1.le⟩
          dsimp only at hsr
          have hr_lt : |r| < ctx.ε := abs_lt.mpr
            ⟨lt_of_le_of_ne hr.1 fun h ↦ by rw [← h] at hsr; exact hs'_gt.ne' hsr.symm,
             lt_of_le_of_ne hr.2 fun h ↦ by rw [h] at hsr; exact h1.ne hsr.symm⟩
          refine hcoverA _ ⟨ctx.Φ₁ (r, ρ), by
            change |geodesicCoordR ctx.hA _| < ctx.ε
            rw [geodesicCoordR_crossCoordsHomeo_left]; exact hr_lt, ?_⟩
          rw [← ctx.smul_coordInv_B1 r ρ, proj_smul_mem ctx.hδ₁, hsr, hproj_s']
        · by_cases h2 : s' ≤ ctx.sB2 ctx.ε ρ
          · left; right
            have hsep := (ctx.sB_sep (by rw [abs_of_pos ctx.hε]; linarith [ctx.hε])
              (by rw [abs_of_pos ctx.hε]; linarith [ctx.hε]) hρ_le).1
            let t := (s' - ctx.sB1 ctx.ε ρ) / (ctx.sB2 ctx.ε ρ - ctx.sB1 ctx.ε ρ)
            have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith) (by linarith),
              (div_le_one (by linarith)).mpr (by linarith)⟩
            have hy : |1 - 2 * t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
            refine ⟨⟨x0, 1 - 2 * t⟩, hbr_mem _ hy, ?_⟩
            rw [psi_def, ite_eq_left ((rectScale_le_one_iff_of_mem (hbr_mem _ hy)).mpr ⟨hx0, hy⟩),
              sBBridge_def]
            simp only [↓reduceIte, hρ_eq]
            rw [show (1 - (1 - 2 * t)) / 2 = t by ring,
              show (1 - t) * ctx.sB1 ctx.ε ρ + t * ctx.sB2 ctx.ε ρ = s' by
                dsimp [t]; field_simp [(sub_pos.mpr hsep).ne']; ring, hproj_s']
          · by_cases h3 : s' < ctx.sB2 (-ctx.ε) ρ
            · obtain ⟨r, hr, hsr⟩ := intermediate_value_Icc' (by linarith [ctx.hε] : -ctx.ε ≤ ctx.ε)
                hcsB2_r.continuousOn ⟨(not_le.mp h2).le, h3.le⟩
              dsimp only at hsr
              have hr_lt : |r| < ctx.ε := abs_lt.mpr
                ⟨lt_of_le_of_ne hr.1 fun h ↦ by rw [← h] at hsr; exact h3.ne hsr.symm,
                 lt_of_le_of_ne hr.2 fun h ↦ by rw [h] at hsr; exact (not_le.mp h2).ne' hsr.symm⟩
              refine hcoverA _ ⟨ctx.Φ₂ (r, ρ), by
                change |geodesicCoordR ctx.hA _| < ctx.ε
                rw [geodesicCoordR_crossCoordsHomeo_left]; exact hr_lt, ?_⟩
              rw [← ctx.smul_coordInv_B2 r ρ, proj_smul_mem ctx.hδ₂, hsr, hproj_s']
            · right
              have hsep := (ctx.sB_sep (by rw [abs_neg, abs_of_pos ctx.hε]; linarith [ctx.hε])
                (by rw [abs_neg, abs_of_pos ctx.hε]; linarith [ctx.hε]) hρ_le).2
              let t := (s' - ctx.sB2 (-ctx.ε) ρ) /
                (ctx.sB1 (-ctx.ε) ρ + ctx.ℓB - ctx.sB2 (-ctx.ε) ρ)
              have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith) (by linarith),
                (div_le_one (by linarith)).mpr (by linarith)⟩
              have hy : |2 * t - 1| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
              refine ⟨⟨x0, 2 * t - 1⟩, hbr_mem _ hy, ?_⟩
              rw [psi_def, ite_eq_left ((rectScale_le_one_iff_of_mem (hbr_mem _ hy)).mpr ⟨hx0, hy⟩),
                sBBridge_def]
              simp only [Bool.false_eq_true, ↓reduceIte, hρ_eq]
              rw [show ((2 * t - 1) + 1) / 2 = t by ring,
                show (1 - t) * ctx.sB2 (-ctx.ε) ρ + t * (ctx.sB1 (-ctx.ε) ρ + ctx.ℓB) = s' by
                  dsimp [t]; field_simp [(sub_pos.mpr hsep).ne']; ring, hproj_s']

theorem isAmbientlyIsotopicSet_psi_Jout (pos : Bool) :
    IsAmbientlyIsotopicSet (ctx.psi pos '' rectBoundary 0 (9 / 2) (3 / 2))
      (closedGeodesicSet hg γA hγA hneA) := by
  let r₀ : ℝ := if pos then ctx.ε / 2 else -ctx.ε / 2
  have hr₀_abs : |r₀| = ctx.ε / 2 := by
    dsimp only [r₀]; cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte, abs_div, abs_neg, abs_of_pos ctx.hε,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    · simp only [↓reduceIte, abs_div, abs_of_pos ctx.hε, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have himg_eq : ctx.psi pos '' rectBoundary 0 (9 / 2) (3 / 2) =
      annularCoverProj hg γA hγA hneA ''
        ((annularCoverHomeo hg γA hγA hneA) ⁻¹' (Set.univ ×ˢ {r₀})) := by
    ext x; constructor
    · rintro ⟨z, hz, rfl⟩
      have hsc : rectScale z = 3 / 2 := by
        have hm := mem_rectBoundary_iff.mp hz
        simp only [zero_re, zero_im, sub_zero] at hm
        rw [rectScale_def]
        have h1 : |z.re| / (9 / 2) = (|z.re| / 3) / (3 / 2) := by ring
        rw [h1, max_div_right (by norm_num : (0 : ℝ) ≤ 3 / 2)] at hm
        exact (div_eq_one_iff_eq (by norm_num : (3 : ℝ) / 2 ≠ 0)).mp hm
      have hzM : z ∈ rectModelTwo :=
        mem_rectModelTwo_of_scale_Ioo (by linarith) (by linarith)
      rw [ctx.psi_eq_outer_of_scale_ge_one pos hzM (by linarith)]
      have hr : ctx.rVal pos z = r₀ := by
        rw [rVal_def, hsc]; dsimp [r₀]; cases pos <;> simp <;> ring
      refine ⟨annularCoverQuot hg γA hγA hneA (geodesicCoordInv ctx.hA _), ?_, rfl⟩
      rw [mem_preimage, annularCoverHomeo_apply_geodesicCoord, geodesicCoordR_geodesicCoordInv, hr]
      exact ⟨trivial, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨w, rfl⟩ := Quotient.exists_rep q
      have hwr : geodesicCoordR ctx.hA w = r₀ := by
        have h := hq.2
        change (annularCoverHomeo hg γA hγA hneA (annularCoverQuot hg γA hγA hneA w)).2 = r₀ at h
        rw [annularCoverHomeo_apply_geodesicCoord] at h; exact h
      have hℓA := hyperbolicTranslationLength_pos g hg γA hγA hneA
      have hr_le2 : |r₀| ≤ 2 * ctx.ε := by linarith [hr₀_abs, ctx.hε]
      let s0 := ctx.sA1 r₀ ctx.δ
      let m : ℤ := ⌊(s0 - geodesicCoordS ctx.hA w) / ctx.ℓA⌋ + 1
      have hsm : geodesicCoordS ctx.hA w + (m : ℝ) * ctx.ℓA ∈ Ioc s0 (s0 + ctx.ℓA) := by
        have h1 := (div_lt_iff₀ hℓA).mp
          (Int.lt_floor_add_one ((s0 - geodesicCoordS ctx.hA w) / ctx.ℓA))
        have h2 := (le_div_iff₀ hℓA).mp (Int.floor_le ((s0 - geodesicCoordS ctx.hA w) / ctx.ℓA))
        dsimp [m]; push_cast; exact ⟨by linarith, by linarith⟩
      obtain ⟨u, hu_bd, hu_eq⟩ := (ctx.sAOuter_bijective hr_le2).2.2 _ hsm
      let z : ℂ := ⟨(3 / 2) * u.re, (3 / 2) * u.im⟩
      have hu_norm : max (|u.re| / 3) |u.im| = 1 := by
        have h := mem_rectBoundary_iff.mp hu_bd
        simpa only [zero_re, zero_im, sub_zero, div_one] using h
      have hz_bd : z ∈ rectBoundary 0 (9 / 2) (3 / 2) := by
        rw [mem_rectBoundary_iff]; simp only [zero_re, zero_im, sub_zero, z, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
        rw [show (3 / 2) * |u.re| / (9 / 2) = |u.re| / 3 by ring,
          mul_div_cancel_left₀ _ (by norm_num : (3 : ℝ) / 2 ≠ 0)]; exact hu_norm
      have hsc : rectScale z = 3 / 2 := by
        rw [rectScale_def]; dsimp only [z]
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), mul_div_assoc,
          ← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3 / 2), hu_norm, mul_one]
      have hzM : z ∈ rectModelTwo :=
        mem_rectModelTwo_of_scale_Ioo (by linarith) (by linarith)
      refine ⟨z, hz_bd, ?_⟩
      change ctx.psi pos z = annularCoverProj hg γA hγA hneA (annularCoverQuot hg γA hγA hneA w)
      rw [ctx.psi_eq_outer_of_scale_ge_one pos hzM (by linarith), hsc, annularCoverProj_quot]
      have hr : ctx.rVal pos z = r₀ := by
        rw [rVal_def, hsc]; dsimp [r₀]; cases pos <;> simp <;> ring
      rw [hr, show z.re / (3 / 2) = u.re by dsimp [z]; ring,
        show z.im / (3 / 2) = u.im by dsimp [z]; ring, hu_eq, ← hwr,
        geodesicCoordInv_add_zpow hg hγA hneA m,
        proj_smul_mem (Subgroup.zpow_mem _ hγA m), geodesicCoordInv_geodesicCoord]
  have hA_eq : closedGeodesicSet hg γA hγA hneA =
      annularCoverProj hg γA hγA hneA ''
        ((annularCoverHomeo hg γA hγA hneA) ⁻¹' (Set.univ ×ˢ {(0 : ℝ)})) := by
    rw [closedGeodesicSet_eq_image_hyperbolicAxis]; ext x; constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨annularCoverQuot hg γA hγA hneA w, ?_, rfl⟩
      rw [mem_preimage, annularCoverHomeo_apply_geodesicCoord]
      exact ⟨trivial, (mem_range_geodesicLine_iff ctx.hA w).mp hw⟩
    · rintro ⟨q, hq, rfl⟩; obtain ⟨w, rfl⟩ := Quotient.exists_rep q
      have hwr : geodesicCoordR ctx.hA w = 0 := by
        have h := hq.2
        change (annularCoverHomeo hg γA hγA hneA (annularCoverQuot hg γA hγA hneA w)).2 = 0 at h
        rw [annularCoverHomeo_apply_geodesicCoord] at h; exact h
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
          have hnorm_eq : Real.exp (eC.symm ⟨z.1, norm_pos_iff.mp
              (lt_trans (Real.exp_pos _) z.2.1)⟩).2 = ‖z.1‖ := by
            rw [← norm_cylinderMap, ← coe_circleProdRealHomeomorphComplZero,
              Homeomorph.apply_symm_apply]
          exact ⟨trivial, Real.exp_lt_exp.mp (hnorm_eq.symm ▸ z.2.1),
            Real.exp_lt_exp.mp (hnorm_eq.symm ▸ z.2.2)⟩⟩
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
    intro r hr; ext x; constructor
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
      rw [jordanStrictlyEncloses_iff, jordanInside_sphere 0 (ha.trans hab).le]
      intro z hz; rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz]; exact hab
    have hcl_sub : closure (jordanAnnulus (sphere (0 : ℂ) a) (sphere (0 : ℂ) b)) ⊆ U_ℂ := by
      intro z hz
      rw [hse.closure_jordanAnnulus hJa hJb, filledHull_sphere (0 : ℂ) (ha.trans hab).le,
        jordanInside_sphere (0 : ℂ) ha.le] at hz
      have hle : ‖z‖ ≤ b := by simpa [mem_closedBall_zero_iff] using hz.1
      have hge : a ≤ ‖z‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hz.2)
      exact ⟨hlo.trans_le hge, hle.trans_lt hhi⟩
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
  rw [himg_eq, hA_eq, ← hS_img r₀ (by linarith [hr₀_abs, ctx.hε]),
    ← hS_img 0 (by simp; linarith [ctx.hε])]
  cases pos
  · have hr₀_eq : r₀ = -ctx.ε / 2 := rfl
    rw [hr₀_eq]
    exact hpush (Real.exp_pos _) (Real.exp_lt_exp.mpr (by linarith [ctx.hε]))
      (Real.exp_lt_exp.mpr (by linarith [ctx.hε])) (Real.exp_lt_exp.mpr (by linarith [ctx.hε]))
  · have hr₀_eq : r₀ = ctx.ε / 2 := rfl
    rw [hr₀_eq]
    exact (hpush (Real.exp_pos _) (Real.exp_lt_exp.mpr (by linarith [ctx.hε]))
      (Real.exp_lt_exp.mpr (by linarith [ctx.hε]))
      (Real.exp_lt_exp.mpr (by linarith [ctx.hε]))).symm

theorem psi_notMem_B_of_re_ne_zero (pos : Bool) {z : ℂ} (hz : z ∈ rectModelTwo)
    (hre : z.re ≠ 0) : ctx.psi pos z ∉ closedGeodesicSet hg γB hγB hneB := by
  intro hxB
  rw [closedGeodesicSet_eq_image_hyperbolicAxis] at hxB
  obtain ⟨w, hwB, hpeq⟩ := hxB
  have hwr : geodesicCoordR ctx.hB w = 0 := (mem_range_geodesicLine_iff ctx.hB w).mp hwB
  by_cases hs : rectScale z ≤ 1
  · rw [psi_def, ite_eq_left hs] at hpeq
    have hx := (rectScale_le_one_iff_of_mem hz).mp hs
    have hreq := (ctx.eq_of_proj_collarB
      (by rw [geodesicCoordR_geodesicCoordInv, abs_mul, abs_neg, abs_of_pos ctx.hδ]
          nlinarith [hx.1, ctx.hδ])
      (by rw [hwr, abs_zero]; linarith [ctx.hδ]) hpeq.symm).1
    rw [geodesicCoordR_geodesicCoordInv, hwr] at hreq
    exact hre (by nlinarith [ctx.hδ])
  · have hgt : 1 < rectScale z := not_le.mp hs
    have hlt := rectScale_lt_two_of_mem hz
    rw [ctx.psi_eq_outer_of_scale_ge_one pos hz hgt.le] at hpeq
    have hr_lt : |ctx.rVal pos z| < ctx.ε := by
      rw [rVal_def]; cases pos
      · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, abs_neg, abs_mul,
          abs_of_pos ctx.hε, abs_of_pos (by linarith : 0 < 2 - rectScale z)]; nlinarith [ctx.hε]
      · simp only [↓reduceIte, one_mul, abs_mul, abs_of_pos ctx.hε,
          abs_of_pos (by linarith : 0 < 2 - rectScale z)]; nlinarith [ctx.hε]
    have hmem : hyperbolicSurfaceProj g hg w ∈
        geodesicCollarSet hg hγA hneA (2 * ctx.ε) ∩ geodesicCollarSet hg hγB hneB (2 * ctx.δ) :=
      ⟨⟨geodesicCoordInv ctx.hA _, by
          change |geodesicCoordR ctx.hA _| < 2 * ctx.ε
          rw [geodesicCoordR_geodesicCoordInv]; linarith [ctx.hε],
        hpeq.symm⟩, ⟨w, by change |geodesicCoordR ctx.hB w| < 2 * ctx.δ; rw [hwr, abs_zero]
                           linarith [ctx.hδ], rfl⟩⟩
    rw [ctx.hinter_eq] at hmem
    have hnorm : (⟨z.re / rectScale z, z.im / rectScale z⟩ : ℂ) ∈ rectBoundary 0 3 1 := by
      rw [mem_rectBoundary_iff]; simp only [zero_re, zero_im, sub_zero, div_one, abs_div,
        abs_of_pos (by linarith : 0 < rectScale z)]
      rw [div_right_comm, max_div_right (by linarith : 0 ≤ rectScale z), ← rectScale_def]
      exact div_self (by linarith)
    have hbij := ctx.sAOuter_bijective (r := ctx.rVal pos z) (by linarith [ctx.hε])
    have hℓA := hyperbolicTranslationLength_pos g hg γA hγA hneA
    have hint_eq : ∀ {n : ℤ} {a b : ℝ}, ctx.sA1 (ctx.rVal pos z) ctx.δ < a →
        a ≤ ctx.sA1 (ctx.rVal pos z) ctx.δ + ctx.ℓA →
        ctx.sA1 (ctx.rVal pos z) ctx.δ < b →
        b ≤ ctx.sA1 (ctx.rVal pos z) ctx.δ + ctx.ℓA →
        a = b + (n : ℝ) * ctx.ℓA → a = b := fun {n a b} ha1 ha2 hb1 hb2 h ↦ by
      have hn0 : n = 0 := int_eq_of_mul_between (k := 0) hℓA
        (by push_cast; linarith) (by push_cast; linarith)
      rw [hn0, Int.cast_zero, zero_mul, add_zero] at h; exact h
    rcases hmem with ⟨_, ⟨p, hp_box, rfl⟩, hp_eq⟩ | ⟨_, ⟨p, hp_box, rfl⟩, hp_eq⟩
    · have hp_ρ : p.2 = 0 := by
        have hpB : hyperbolicSurfaceProj g hg (geodesicCoordInv ctx.hB (ctx.sB1 p.1 p.2, p.2)) =
            hyperbolicSurfaceProj g hg w := by
          rw [← proj_smul_mem ctx.hδ₁, ctx.smul_coordInv_B1]; exact hp_eq
        have := (ctx.eq_of_proj_collarB
          (by rw [geodesicCoordR_geodesicCoordInv]; exact abs_lt.mpr hp_box.2)
          (by rw [hwr, abs_zero]; linarith [ctx.hδ]) hpB).1
        rw [geodesicCoordR_geodesicCoordInv, hwr] at this; exact this
      obtain ⟨hr_eq, n, hn⟩ := ctx.eq_of_proj_collarA
        (by rw [geodesicCoordR_geodesicCoordInv]; linarith [ctx.hε])
        (by rw [geodesicCoordR_crossCoordsHomeo_left]; exact abs_lt.mpr hp_box.1)
        (hpeq.symm.trans hp_eq.symm)
      rw [geodesicCoordR_geodesicCoordInv, geodesicCoordR_crossCoordsHomeo_left] at hr_eq
      rw [geodesicCoordS_geodesicCoordInv] at hn; dsimp only at hr_eq hn
      rw [show p = (p.1, p.2) from rfl, ← hr_eq, hp_ρ] at hn
      have h0bd : (⟨0, 1⟩ : ℂ) ∈ rectBoundary 0 3 1 := by rw [mem_rectBoundary_iff]; simp
      have hs0 : ctx.sAOuter (ctx.rVal pos z) 0 1 = ctx.sA1 (ctx.rVal pos z) 0 := by
        rw [sAOuter_def, ite_eq_right (by norm_num), ite_eq_left (by norm_num),
          ite_eq_left (by norm_num), mul_zero]
      have h0b := hbij.1 _ h0bd; rw [hs0] at h0b
      have hs_eq := hint_eq (hbij.1 _ hnorm).1 (hbij.1 _ hnorm).2 h0b.1 h0b.2 hn
      have hre0 : z.re / rectScale z = 0 :=
        congrArg Complex.re (hbij.2.1 hnorm h0bd (hs_eq.trans hs0.symm))
      exact hre ((div_eq_zero_iff.mp hre0).resolve_right (by linarith))
    · have hp_ρ : p.2 = 0 := by
        have hpB : hyperbolicSurfaceProj g hg (geodesicCoordInv ctx.hB (ctx.sB2 p.1 p.2, p.2)) =
            hyperbolicSurfaceProj g hg w := by
          rw [← proj_smul_mem ctx.hδ₂, ctx.smul_coordInv_B2]; exact hp_eq
        have := (ctx.eq_of_proj_collarB
          (by rw [geodesicCoordR_geodesicCoordInv]; exact abs_lt.mpr hp_box.2)
          (by rw [hwr, abs_zero]; linarith [ctx.hδ]) hpB).1
        rw [geodesicCoordR_geodesicCoordInv, hwr] at this; exact this
      obtain ⟨hr_eq, n, hn⟩ := ctx.eq_of_proj_collarA
        (by rw [geodesicCoordR_geodesicCoordInv]; linarith [ctx.hε])
        (by rw [geodesicCoordR_crossCoordsHomeo_left]; exact abs_lt.mpr hp_box.1)
        (hpeq.symm.trans hp_eq.symm)
      rw [geodesicCoordR_geodesicCoordInv, geodesicCoordR_crossCoordsHomeo_left] at hr_eq
      rw [geodesicCoordS_geodesicCoordInv] at hn; dsimp only at hr_eq hn
      rw [show p = (p.1, p.2) from rfl, ← hr_eq, hp_ρ] at hn
      have h0bd : (⟨0, -1⟩ : ℂ) ∈ rectBoundary 0 3 1 := by rw [mem_rectBoundary_iff]; simp
      have hs0 : ctx.sAOuter (ctx.rVal pos z) 0 (-1) = ctx.sA2 (ctx.rVal pos z) 0 := by
        rw [sAOuter_def, ite_eq_right (by norm_num), ite_eq_left (by norm_num),
          ite_eq_right (by norm_num), mul_zero]
      have h0b := hbij.1 _ h0bd; rw [hs0] at h0b
      have hs_eq := hint_eq (hbij.1 _ hnorm).1 (hbij.1 _ hnorm).2 h0b.1 h0b.2 hn
      have hre0 : z.re / rectScale z = 0 :=
        congrArg Complex.re (hbij.2.1 hnorm h0bd (hs_eq.trans hs0.symm))
      exact hre ((div_eq_zero_iff.mp hre0).resolve_right (by linarith))

end TwoCrossRibbon

/-- Arclength-parametrized clockwise loop `I → ℂ` around `rectBoundary 2 (5/4) (5/4)`
starting at `(3/4, 1)`: `[0, 4/5]` lies in the outer annulus and `[4/5, 1]` climbs the bridge. -/
def loopJ2 (t : ℝ) : ℂ :=
  let s := 10 * t
  if s ≤ 1 / 4 then ⟨3 / 4, 1 + s⟩
  else if s ≤ 11 / 4 then ⟨1 / 2 + s, 5 / 4⟩
  else if s ≤ 21 / 4 then ⟨13 / 4, 4 - s⟩
  else if s ≤ 31 / 4 then ⟨17 / 2 - s, -5 / 4⟩
  else ⟨3 / 4, s - 9⟩

@[simp] theorem loopJ2_zero : loopJ2 0 = ⟨3 / 4, 1⟩ := by
  unfold loopJ2; dsimp; rw [ite_eq_left (by norm_num)]; exact Complex.ext rfl (by norm_num)

theorem continuous_loopJ2 : Continuous loopJ2 := by
  have hmk : ∀ (f g : ℝ → ℝ), Continuous f → Continuous g →
      Continuous (fun t : ℝ ↦ (⟨f t, g t⟩ : ℂ)) := fun _ _ hf hg ↦
    Complex.equivRealProdCLM.toHomeomorph.symm.continuous.comp (hf.prodMk hg)
  have hs : Continuous (fun t : ℝ ↦ 10 * t) := continuous_const.mul continuous_id
  unfold loopJ2
  refine Continuous.if_le (hmk _ _ continuous_const (continuous_const.add hs)) ?_ hs
    continuous_const (fun t ht ↦ ?_)
  · refine Continuous.if_le (hmk _ _ (continuous_const.add hs) continuous_const) ?_ hs
      continuous_const (fun t ht ↦ ?_)
    · refine Continuous.if_le (hmk _ _ continuous_const (continuous_const.sub hs)) ?_ hs
        continuous_const (fun t ht ↦ ?_)
      · refine Continuous.if_le (hmk _ _ (continuous_const.sub hs) continuous_const)
          (hmk _ _ continuous_const (hs.sub continuous_const)) hs continuous_const (fun t ht ↦ ?_)
        exact Complex.ext (by dsimp; linarith) (by dsimp; linarith)
      · rw [ite_eq_left (by linarith)]; exact Complex.ext (by dsimp; linarith) (by dsimp; linarith)
    · rw [ite_eq_left (by linarith)]; exact Complex.ext (by dsimp; linarith) (by dsimp; linarith)
  · rw [ite_eq_left (by linarith)]; exact Complex.ext (by dsimp; linarith) (by dsimp; linarith)

theorem image_loopJ2_Icc : loopJ2 '' Icc (0 : ℝ) 1 = rectBoundary 2 (5 / 4) (5 / 4) := by
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    rw [mem_rectBoundary_iff]; unfold loopJ2; dsimp only
    split_ifs <;> simp only [Complex.re_ofNat, Complex.im_ofNat, sub_zero]
    · rw [show |(3 : ℝ) / 4 - 2| / (5 / 4) = 1 by norm_num]
      exact max_eq_left
        ((div_le_one (by norm_num)).mpr (abs_le.mpr ⟨by linarith [ht.1], by linarith⟩))
    · rw [show |(5 : ℝ) / 4| / (5 / 4) = 1 by norm_num]
      exact max_eq_right ((div_le_one (by norm_num)).mpr (abs_le.mpr ⟨by linarith, by linarith⟩))
    · rw [show |(13 : ℝ) / 4 - 2| / (5 / 4) = 1 by norm_num]
      exact max_eq_left ((div_le_one (by norm_num)).mpr (abs_le.mpr ⟨by linarith, by linarith⟩))
    · rw [show |-(5 : ℝ) / 4| / (5 / 4) = 1 by norm_num]
      exact max_eq_right ((div_le_one (by norm_num)).mpr (abs_le.mpr ⟨by linarith, by linarith⟩))
    · rw [show |(3 : ℝ) / 4 - 2| / (5 / 4) = 1 by norm_num]
      exact max_eq_left
        ((div_le_one (by norm_num)).mpr (abs_le.mpr ⟨by linarith, by linarith [ht.2]⟩))
  · intro z hz
    have hmax : max (|z.re - 2| / (5 / 4)) (|z.im| / (5 / 4)) = 1 := by
      have h := mem_rectBoundary_iff.mp hz
      simpa only [Complex.re_ofNat, Complex.im_ofNat, sub_zero] using h
    have hx_le := abs_le.mp ((div_le_one (by norm_num)).mp ((le_max_left _ _).trans hmax.le))
    have hy_le := abs_le.mp ((div_le_one (by norm_num)).mp ((le_max_right _ _).trans hmax.le))
    rcases max_eq_iff.mp hmax with ⟨hx1, _⟩ | ⟨hy1, _⟩
    · rcases eq_or_eq_neg_of_abs_eq ((div_eq_one_iff_eq (by norm_num)).mp hx1) with hxr | hxl
      · refine ⟨(4 - z.im) / 10, ⟨by linarith, by linarith⟩, ?_⟩; unfold loopJ2; dsimp only
        by_cases h : z.im = 5 / 4
        · rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
          exact Complex.ext (by linarith) (by linarith)
        · have hlt : z.im < 5 / 4 := lt_of_le_of_ne hy_le.2 h
          rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith)]
          exact Complex.ext (by linarith) (by linarith)
      · by_cases hy1 : 1 ≤ z.im
        · refine ⟨(z.im - 1) / 10, ⟨by linarith, by linarith⟩, ?_⟩
          unfold loopJ2; dsimp only; rw [ite_eq_left (by linarith)]
          exact Complex.ext (by linarith) (by linarith)
        · refine ⟨(z.im + 9) / 10, ⟨by linarith, by linarith⟩, ?_⟩; unfold loopJ2; dsimp only
          by_cases h : z.im = -5 / 4
          · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
              ite_eq_left (by linarith)]; exact Complex.ext (by linarith) (by linarith)
          · have hgt : -5 / 4 < z.im := lt_of_le_of_ne (by linarith [hy_le.1]) (Ne.symm h)
            rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
              ite_eq_right (by linarith)]; exact Complex.ext (by linarith) (by linarith)
    · rcases eq_or_eq_neg_of_abs_eq ((div_eq_one_iff_eq (by norm_num)).mp hy1) with hyt | hyb
      · refine ⟨(z.re - 1 / 2) / 10, ⟨by linarith, by linarith⟩, ?_⟩; unfold loopJ2; dsimp only
        by_cases h : z.re = 3 / 4
        · rw [ite_eq_left (by linarith)]; exact Complex.ext (by linarith) (by linarith)
        · have hgt : 3 / 4 < z.re := lt_of_le_of_ne (by linarith [hx_le.1]) (Ne.symm h)
          rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
          exact Complex.ext (by linarith) (by linarith)
      · refine ⟨(17 / 2 - z.re) / 10, ⟨by linarith, by linarith⟩, ?_⟩; unfold loopJ2; dsimp only
        by_cases h : z.re = 13 / 4
        · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith)]
          exact Complex.ext (by linarith) (by linarith)
        · have hlt : z.re < 13 / 4 := lt_of_le_of_ne (by linarith [hx_le.2]) h
          rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
            ite_eq_left (by linarith)]; exact Complex.ext (by linarith) (by linarith)

theorem loopJ2_inj_Icc {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hlt : s < t) (heq : loopJ2 s = loopJ2 t) : s = 0 ∧ t = 1 := by
  have hre := congrArg Complex.re heq; have him := congrArg Complex.im heq
  unfold loopJ2 at hre him; dsimp only at hre him
  split_ifs at hre him <;> simp only at hre him <;> try linarith [hs.1, hs.2, ht.1, ht.2]
  exact ⟨by linarith [hs.1, ht.2], by linarith [hs.1, ht.2]⟩

theorem loopJ2_outer_props {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (4 / 5)) :
    1 ≤ rectScale (loopJ2 t) ∧ 0 < (loopJ2 t).re := by
  unfold loopJ2; dsimp only; split_ifs <;> rw [rectScale_def] <;> simp only
  · exact ⟨le_max_of_le_right (by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1]),
      by norm_num⟩
  · exact ⟨le_max_of_le_right (by norm_num), by linarith⟩
  · exact ⟨le_max_of_le_left (by norm_num), by norm_num⟩
  · exact ⟨le_max_of_le_right (by norm_num), by linarith⟩
  · exact ⟨le_max_of_le_right (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2]),
      by norm_num⟩

theorem loopJ2_bridge_props {t : ℝ} (ht : t ∈ Icc (4 / 5 : ℝ) 1) :
    (loopJ2 t).re = 3 / 4 ∧ (loopJ2 t).im = 10 * t - 9 := by
  unfold loopJ2; dsimp only
  rw [ite_eq_right (by linarith [ht.1]), ite_eq_right (by linarith [ht.1]),
    ite_eq_right (by linarith [ht.1]), ite_eq_right (by linarith [ht.1])]
  exact ⟨rfl, rfl⟩

theorem neg_image_loopJ2_Icc :
    (fun t ↦ -loopJ2 t) '' Icc (0 : ℝ) 1 = rectBoundary (-2) (5 / 4) (5 / 4) := by
  rw [show (fun t ↦ -loopJ2 t) '' Icc (0 : ℝ) 1 = Neg.neg '' (loopJ2 '' Icc (0 : ℝ) 1) by
    ext z; simp only [mem_image]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨loopJ2 x, ⟨x, hx, rfl⟩, h⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, h⟩⟩, image_loopJ2_Icc]
  ext z; simp only [mem_image, mem_rectBoundary_iff, neg_re, neg_im, Complex.re_ofNat,
    Complex.im_ofNat, neg_zero, sub_zero]
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa only [neg_re, neg_im, sub_neg_eq_add, abs_neg,
      show -w.re + 2 = -(w.re - 2) by ring] using hw
  · intro hz; refine ⟨-z, ?_, neg_neg z⟩
    simpa only [neg_re, neg_im, abs_neg,
      show -z.re - 2 = -(z.re - -2) by ring] using hz

theorem rectBoundary_hole_subset_model (s : ℤ) (hs : s = 2 ∨ s = -2) :
    rectBoundary (s : ℂ) (5 / 4) (5 / 4) ⊆ rectModelTwo := by
  intro z hz
  have hm := mem_rectBoundary_iff.mp hz
  have hx := abs_le.mp ((div_le_one (by norm_num)).mp ((le_max_left _ _).trans hm.le))
  have hy := abs_le.mp ((div_le_one (by norm_num)).mp ((le_max_right _ _).trans hm.le))
  rcases hs with rfl | rfl <;>
    simp only [Int.cast_ofNat, Int.cast_neg, Complex.re_ofNat, Complex.im_ofNat, neg_re, neg_im,
      neg_zero, sub_zero] at hx hy hm
  · refine ⟨by rw [mem_rectOpen_iff]; simp only [zero_re, zero_im, sub_zero]
               exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩,
      fun h ↦ ?_⟩
    rcases h with h1 | h1 <;> rw [mem_rectClosed_iff] at h1 <;>
      simp only [neg_re, neg_im, Complex.re_ofNat, Complex.im_ofNat, neg_zero, sub_zero] at h1
    · rw [abs_le] at h1; linarith [h1.1, hx.1]
    · have hlt : max (|z.re - 2| / (5 / 4)) (|z.im| / (5 / 4)) < 1 :=
        max_lt ((div_lt_one (by norm_num)).mpr (by linarith [h1.1]))
          ((div_lt_one (by norm_num)).mpr (by linarith [h1.2]))
      linarith
  · refine ⟨by rw [mem_rectOpen_iff]; simp only [zero_re, zero_im, sub_zero]
               exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩,
      fun h ↦ ?_⟩
    rcases h with h1 | h1 <;> rw [mem_rectClosed_iff] at h1 <;>
      simp only [neg_re, neg_im, Complex.re_ofNat, Complex.im_ofNat, neg_zero, sub_zero] at h1
    · have hlt : max (|z.re - -2| / (5 / 4)) (|z.im| / (5 / 4)) < 1 :=
        max_lt ((div_lt_one (by norm_num)).mpr (by linarith [h1.1]))
          ((div_lt_one (by norm_num)).mpr (by linarith [h1.2]))
      linarith
    · rw [abs_le] at h1; linarith [h1.1, hx.2]

end TopologicalSpace
