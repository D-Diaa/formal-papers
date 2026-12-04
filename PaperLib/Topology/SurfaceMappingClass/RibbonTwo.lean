module

public import PaperLib.Topology.SurfaceMappingClass.RibbonTwoEmbed

import PaperLib.Topology.SurfaceMappingClass.HyperbolicPrimitive
import PaperLib.Topology.SurfaceMappingClass.PlanarThreeHole

/-!
# Tubular Ribbon Neighborhood for Two Opposite-Sign Intersecting Geodesics

Constructs the four explicit boundary curves with nontrivial equivariant hyperbolic lifts,
the inner sub-ribbon `N`, the outer collars `O r`, the one-sided open-collar extensions
`N ∪ Set.range (f r) ∪ O r`, and the two-sided collar split `R_open \ A = W true ∪ W false`
for `exists_ribbon_inter_eq_two_opposite_raw`.

## Main declarations

- `TopologicalSpace.exists_ribbon_inter_eq_two_opposite_raw`
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup
  TauCeti TauCeti.UpperHalfPlane Topology UpperHalfPlane
open scoped MatrixGroups Pointwise Real unitInterval

namespace TopologicalSpace

/-! ### Section 1: Planar Model Partition and Closure Helpers -/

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

private lemma rectBoundary_hole_sub {c : ℂ} (hc : c = 2 ∨ c = -2) :
    rectBoundary c (5 / 4) (5 / 4) ⊆ rectModelTwo := by
  rcases hc with rfl | rfl
  · simpa only [Int.cast_ofNat] using rectBoundary_hole_subset_model 2 (Or.inl rfl)
  · simpa only [Int.cast_neg, Int.cast_ofNat] using
      rectBoundary_hole_subset_model (-2) (Or.inr rfl)

private lemma rectCollar_hole_sub {c : ℂ} (hc : c = 2 ∨ c = -2) :
    rectModelTwoCollar c ⊆ rectModelTwo := fun z hz ↦ by
  have ho := mem_rectOpen_iff.mp hz.1
  rcases hc with rfl | rfl <;>
    simp only [Complex.re_ofNat, Complex.im_ofNat, neg_re, neg_im, neg_zero, sub_zero] at ho <;>
    refine ⟨by rw [mem_rectOpen_iff]; simp only [zero_re, zero_im, sub_zero]
               have hre := abs_lt.mp ho.1; have him := abs_lt.mp ho.2
               exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩,
                 abs_lt.mpr ⟨by linarith, by linarith⟩⟩, fun h ↦ ?_⟩
  · rcases h with h1 | h2
    · rw [mem_rectClosed_iff] at h1
      simp only [neg_re, neg_im, Complex.re_ofNat, Complex.im_ofNat, neg_zero, sub_zero] at h1
      have hre1 := abs_le.mp h1.1; have hre2 := abs_lt.mp ho.1; linarith
    · exact hz.2 h2
  · rcases h with h1 | h2
    · exact hz.2 h1
    · rw [mem_rectClosed_iff] at h2
      simp only [Complex.re_ofNat, Complex.im_ofNat, sub_zero] at h2
      have hre2 := abs_le.mp h2.1; have hre1 := abs_lt.mp ho.1; linarith

private lemma rectModelTwoInner_sub : rectModelTwoInner ⊆ rectModelTwo := fun z hz ↦
  ⟨hz.1, fun h ↦ hz.2 (h.imp
    (fun h1 ↦ by rw [mem_rectClosed_iff] at h1 ⊢; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩)
    (fun h2 ↦ by rw [mem_rectClosed_iff] at h2 ⊢; exact ⟨by linarith [h2.1], by linarith [h2.2]⟩))⟩

private lemma mem_rectBoundary_of_closed_not_open {c : ℂ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {z : ℂ} (h1 : z ∈ rectClosed c a b) (h2 : z ∉ rectOpen c a b) : z ∈ rectBoundary c a b := by
  rw [mem_rectClosed_iff] at h1; rw [mem_rectOpen_iff] at h2; rw [mem_rectBoundary_iff]
  refine le_antisymm (max_le ((div_le_one ha).mpr h1.1) ((div_le_one hb).mpr h1.2)) ?_
  by_contra hlt; push Not at hlt
  exact h2 ⟨(div_lt_one ha).mp (lt_of_le_of_lt (le_max_left _ _) hlt),
    (div_lt_one hb).mp (lt_of_le_of_lt (le_max_right _ _) hlt)⟩

private lemma rectModelTwo_partition :
    rectModelTwo = rectModelTwoInner ∪ rectBoundary (-2) (5 / 4) (5 / 4) ∪
      rectBoundary 2 (5 / 4) (5 / 4) ∪ rectModelTwoCollar (-2) ∪ rectModelTwoCollar 2 := by
  ext z; constructor
  · intro hz
    by_cases h1 : z ∈ rectClosed (-2) (5 / 4) (5 / 4)
    · by_cases h1o : z ∈ rectOpen (-2) (5 / 4) (5 / 4)
      · exact Or.inl (Or.inr ⟨h1o, fun hc ↦ hz.2 (Or.inl hc)⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inr
          (mem_rectBoundary_of_closed_not_open (by norm_num) (by norm_num) h1 h1o))))
    · by_cases h2 : z ∈ rectClosed 2 (5 / 4) (5 / 4)
      · by_cases h2o : z ∈ rectOpen 2 (5 / 4) (5 / 4)
        · exact Or.inr ⟨h2o, fun hc ↦ hz.2 (Or.inr hc)⟩
        · exact Or.inl (Or.inl (Or.inr
            (mem_rectBoundary_of_closed_not_open (by norm_num) (by norm_num) h2 h2o)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hz.1, fun h ↦ h.elim h1 h2⟩)))
  · rintro ((((hz | hz) | hz) | hz) | hz)
    · exact rectModelTwoInner_sub hz
    · exact rectBoundary_hole_sub (Or.inr rfl) hz
    · exact rectBoundary_hole_sub (Or.inl rfl) hz
    · exact rectCollar_hole_sub (Or.inr rfl) hz
    · exact rectCollar_hole_sub (Or.inl rfl) hz

private lemma rectBoundary_subset_closure_inner {c : ℂ} (hc : c = 2 ∨ c = -2) :
    rectBoundary c (5 / 4) (5 / 4) ⊆ closure rectModelTwoInner := fun z hz ↦ by
  rw [Metric.mem_closure_iff]
  intro ε' hε'
  have hm := mem_rectBoundary_iff.mp hz
  let t := min (ε' / 4) (1 / 8)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have ht_le : t ≤ 1 / 8 := min_le_right _ _
  let w : ℂ := c + ((1 + t : ℝ) : ℂ) * (z - c)
  have hw_in : w ∈ rectModelTwoInner := by
    have hre_w : w.re - c.re = (1 + t) * (z.re - c.re) := by simp [w]
    have him_w : w.im - c.im = (1 + t) * (z.im - c.im) := by simp [w]
    have hmx : max (|w.re - c.re| / (5 / 4)) (|w.im - c.im| / (5 / 4)) = 1 + t := by
      rw [hre_w, him_w, abs_mul, abs_mul, abs_of_pos (by linarith), mul_div_assoc,
        mul_div_assoc, ← mul_max_of_nonneg _ _ (by linarith : 0 ≤ 1 + t), hm, mul_one]
    have hx := abs_le.mp ((div_le_one (by norm_num)).mp ((le_max_left _ _).trans hm.le))
    have hy := abs_le.mp ((div_le_one (by norm_num)).mp ((le_max_right _ _).trans hm.le))
    rcases hc with rfl | rfl <;>
      simp only [Complex.re_ofNat, Complex.im_ofNat, neg_re, neg_im, neg_zero,
        sub_zero] at hx hy hre_w him_w hmx <;>
      refine ⟨by rw [mem_rectOpen_iff]; simp only [zero_re, zero_im, sub_zero]
                 exact ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩,
                   abs_lt.mpr ⟨by nlinarith, by nlinarith⟩⟩, fun h ↦ ?_⟩ <;>
      (rcases h with h1 | h1 <;> rw [mem_rectClosed_iff] at h1 <;>
        simp only [neg_re, neg_im, Complex.re_ofNat, Complex.im_ofNat, neg_zero, sub_zero] at h1)
    · have h1r := abs_le.mp h1.1; nlinarith [h1r.2, hx.1]
    · have := max_le ((div_le_one (by norm_num)).mpr h1.1) ((div_le_one (by norm_num)).mpr h1.2)
      linarith
    · have := max_le ((div_le_one (by norm_num)).mpr h1.1) ((div_le_one (by norm_num)).mpr h1.2)
      linarith
    · have h1r := abs_le.mp h1.1; nlinarith [h1r.1, hx.2]
  refine ⟨w, hw_in, ?_⟩
  rw [Complex.dist_eq, show z - w = -((t : ℂ) * (z - c)) by simp [w]; ring,
    norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have hnorm : ‖z - c‖ ≤ 5 / 2 := by
    have hx := (div_le_one (by norm_num)).mp ((le_max_left _ _).trans hm.le)
    have hy := (div_le_one (by norm_num)).mp ((le_max_right _ _).trans hm.le)
    calc ‖z - c‖ ≤ |(z - c).re| + |(z - c).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = |z.re - c.re| + |z.im - c.im| := rfl
      _ ≤ 5 / 4 + 5 / 4 := add_le_add hx hy
      _ = 5 / 2 := by norm_num
  have ht_le' : t ≤ ε' / 4 := min_le_left _ _
  nlinarith

/-! ### Section 2: Boundary Curves, Sub-Ribbon Decomposition, and Two-Sided Split -/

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

private def innerN : Set (HyperbolicSurface g hg) :=
  closedGeodesicSet hg γA hγA hneA ∪ ctx.psi true '' rectModelTwoInner ∪
    ctx.psi false '' rectModelTwoInner

private def outerO : Fin 4 → Set (HyperbolicSurface g hg) :=
  ![ctx.psi true '' rectModelTwoCollar (-2), ctx.psi true '' rectModelTwoCollar 2,
    ctx.psi false '' rectModelTwoCollar (-2), ctx.psi false '' rectModelTwoCollar 2]

private def bdrySet : Fin 4 → Set (HyperbolicSurface g hg) :=
  ![ctx.psi true '' rectBoundary (-2) (5 / 4) (5 / 4),
    ctx.psi true '' rectBoundary 2 (5 / 4) (5 / 4),
    ctx.psi false '' rectBoundary (-2) (5 / 4) (5 / 4),
    ctx.psi false '' rectBoundary 2 (5 / 4) (5 / 4)]

private lemma psi_isOpen_of_sub (pos : Bool) {U : Set ℂ} (hU : U ⊆ rectModelTwo)
    (hUo : IsOpen U) : IsOpen (ctx.psi pos '' U) := by
  have heq : ctx.psi pos '' U = (rectModelTwo.domRestrict (ctx.psi pos)) '' ((↑) ⁻¹' U) := by
    ext x; exact ⟨fun ⟨z, hz, h⟩ ↦ ⟨⟨z, hU hz⟩, hz, h⟩, fun ⟨z, hz, h⟩ ↦ ⟨z.1, hz, h⟩⟩
  rw [heq]; exact (ctx.isOpenEmbedding_psi pos).isOpenMap _ (hUo.preimage continuous_subtype_val)

private lemma disj_psi_plane {U V : Set ℂ} (hU : U ⊆ rectModelTwo) (hV : V ⊆ rectModelTwo)
    (hUV : Disjoint U V) (pos : Bool) : Disjoint (ctx.psi pos '' U) (ctx.psi pos '' V) := by
  rw [Set.disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
  exact Set.disjoint_left.mp hUV hz₁ (ctx.injOn_psi pos (hU hz₁) (hV hz₂) heq.symm ▸ hz₂)

private lemma bridge_strict_of_im_lt_one (pos : Bool) {z : ℂ} (hz : z ∈ rectModelTwo)
    (hs : rectScale z ≤ 1) (hy : |z.im| < 1) :
    if pos then
      ctx.sB1 ctx.ε (-ctx.δ * z.re) < ctx.sBBridge pos z.re z.im ∧
        ctx.sBBridge pos z.re z.im < ctx.sB2 ctx.ε (-ctx.δ * z.re)
    else
      ctx.sB2 (-ctx.ε) (-ctx.δ * z.re) < ctx.sBBridge pos z.re z.im ∧
        ctx.sBBridge pos z.re z.im < ctx.sB1 (-ctx.ε) (-ctx.δ * z.re) + ctx.ℓB := by
  have hx := (rectScale_le_one_iff_of_mem hz).mp hs
  have hρ_le : |-ctx.δ * z.re| ≤ 2 * ctx.δ := by
    rw [abs_mul, abs_neg, abs_of_pos ctx.hδ]; nlinarith [hx.1, ctx.hδ]
  have hy' := abs_lt.mp hy
  rw [sBBridge_def]; cases pos
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hsep := (ctx.sB_sep (by rw [abs_neg, abs_of_pos ctx.hε]; linarith [ctx.hε])
      (by rw [abs_neg, abs_of_pos ctx.hε]; linarith [ctx.hε]) hρ_le).2
    exact ⟨by nlinarith, by nlinarith⟩
  · simp only [↓reduceIte]
    have hsep := (ctx.sB_sep (by rw [abs_of_pos ctx.hε]; linarith [ctx.hε])
      (by rw [abs_of_pos ctx.hε]; linarith [ctx.hε]) hρ_le).1
    exact ⟨by nlinarith, by nlinarith⟩

include ctx in
private lemma deck_ne_one_of_sign (k m : ℤ) :
    (γA ^ k) * δ₁ * (γB ^ m) * δ₂⁻¹ ≠ 1 := by
  intro heq
  have hδ₂_eq : δ₂ = (γA ^ k) * δ₁ * (γB ^ m) := (eq_of_mul_inv_eq_one heq).symm
  have hsign : crossingSign (hyperbolicAxisFrame g hg γA hγA hneA)
      (δ₂ * hyperbolicAxisFrame g hg γB hγB hneB) ↔
      crossingSign (hyperbolicAxisFrame g hg γA hγA hneA)
      (δ₁ * hyperbolicAxisFrame g hg γB hγB hneB) := by
    rw [hδ₂_eq, mul_assoc, mul_assoc, zpow_mul_axisFrame hg hγB hneB m, ← mul_assoc, ← mul_assoc,
      crossingSign_mul_dilation_right, ← crossingSign_mul_left (γA ^ (-k)),
      show (γA ^ (-k)) * ((γA ^ k) * δ₁ * hyperbolicAxisFrame g hg γB hγB hneB) =
        δ₁ * hyperbolicAxisFrame g hg γB hγB hneB by group,
      zpow_mul_axisFrame hg hγA hneA (-k), crossingSign_mul_dilation_left]
  exact ctx.hneg₂ (hsign.mpr ctx.hpos₁)

include ctx in
private lemma deck_ne_one_J2 (m : ℤ) : δ₂ * (γB ^ m) * δ₁⁻¹ ≠ 1 := by
  intro heq
  have h1 : (γA ^ (0 : ℤ)) * δ₁ * (γB ^ (-m)) * δ₂⁻¹ = 1 := by
    have hδ₂ : δ₂ * (γB ^ m) = δ₁ := eq_of_mul_inv_eq_one heq
    rw [zpow_zero, one_mul, zpow_neg, ← hδ₂]; group
  exact ctx.deck_ne_one_of_sign 0 (-m) h1

private lemma continuous_sBBridge_y (pos : Bool) (x : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun t : ℝ ↦ ctx.sBBridge pos x (f t)) := by
  have heq : (fun t : ℝ ↦ ctx.sBBridge pos x (f t)) = fun t : ℝ ↦
      if pos then (1 - (1 - f t) / 2) * ctx.sB1 ctx.ε (-ctx.δ * x) +
        ((1 - f t) / 2) * ctx.sB2 ctx.ε (-ctx.δ * x)
      else (1 - (f t + 1) / 2) * ctx.sB2 (-ctx.ε) (-ctx.δ * x) +
        ((f t + 1) / 2) * (ctx.sB1 (-ctx.ε) (-ctx.δ * x) + ctx.ℓB) := by
    ext t; exact ctx.sBBridge_def pos _ _
  rw [heq]; cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact ((continuous_const.sub ((hf.add continuous_const).div_const 2)).mul
      continuous_const).add (((hf.add continuous_const).div_const 2).mul continuous_const)
  · exact ((continuous_const.sub ((continuous_const.sub hf).div_const 2)).mul
      continuous_const).add (((continuous_const.sub hf).div_const 2).mul continuous_const)

private lemma exists_boundary_curve_J2 (pos : Bool) :
    let γ : hyperbolicSurfaceGroup g hg :=
      if pos then ⟨δ₂ * δ₁⁻¹, Subgroup.mul_mem _ ctx.hδ₂ (Subgroup.inv_mem _ ctx.hδ₁)⟩
      else ⟨δ₂ * γB * δ₁⁻¹, Subgroup.mul_mem _ (Subgroup.mul_mem _ ctx.hδ₂ hγB)
        (Subgroup.inv_mem _ ctx.hδ₁)⟩
    ∃ (c : C(ℝ, ℍ)) (f : C(Circle, HyperbolicSurface g hg)),
      (γ : PSL(2, ℝ)) ≠ 1 ∧ Function.Injective f ∧
      (∀ t : ℝ, hyperbolicSurfaceProj g hg (c t) = f (Circle.exp (2 * Real.pi * t))) ∧
      (∀ t : ℝ, c (t + 1) = γ • c t) ∧
      Set.range f = ctx.psi pos '' rectBoundary 2 (5 / 4) (5 / 4) := by
  intro γ
  have hne : (γ : PSL(2, ℝ)) ≠ 1 := by
    dsimp [γ]; cases pos
    · simpa only [Bool.false_eq_true, ↓reduceIte, zpow_one] using ctx.deck_ne_one_J2 1
    · simpa only [↓reduceIte, zpow_zero, mul_one] using ctx.deck_ne_one_J2 0
  let c₀ : ℝ → ℍ := fun t ↦
    if t ≤ 4 / 5 then
      geodesicCoordInv ctx.hA (ctx.sAOuter (ctx.rVal pos (loopJ2 t))
        ((loopJ2 t).re / rectScale (loopJ2 t)) ((loopJ2 t).im / rectScale (loopJ2 t)),
        ctx.rVal pos (loopJ2 t))
    else
      δ₂ • geodesicCoordInv ctx.hB (ctx.sBBridge pos (3 / 4) (10 * t - 9), -ctx.δ * (3 / 4))
  have hc₀_proj : ∀ t ∈ Icc (0 : ℝ) 1,
      hyperbolicSurfaceProj g hg (c₀ t) = ctx.psi pos (loopJ2 t) := by
    intro t ht
    have hzM : loopJ2 t ∈ rectModelTwo :=
      rectBoundary_hole_sub (Or.inl rfl) (image_loopJ2_Icc ▸ ⟨t, ht, rfl⟩)
    dsimp only [c₀]; split_ifs with hle
    · exact (ctx.psi_eq_outer_of_scale_ge_one pos hzM (loopJ2_outer_props ⟨ht.1, hle⟩).1).symm
    · have hgt : 4 / 5 ≤ t := (not_le.mp hle).le
      obtain ⟨hre, him⟩ := loopJ2_bridge_props ⟨hgt, ht.2⟩
      have hsc_le : rectScale (loopJ2 t) ≤ 1 := by
        rw [rectScale_def, hre, him]
        exact max_le (by norm_num) (abs_le.mpr ⟨by linarith, by linarith [ht.2]⟩)
      rw [psi_def, ite_eq_left hsc_le, hre, him]
      exact hyperbolicSurfaceProj_smul g hg ⟨δ₂, ctx.hδ₂⟩ _
  have hc₀_cont : ContinuousOn c₀ (Icc 0 1) := by
    have hcA := (geodesicCoordsHomeo ctx.hA).symm.continuous
    have hcB := (geodesicCoordsHomeo ctx.hB).symm.continuous
    have hbr_c : Continuous (fun t : ℝ ↦
        δ₂ • geodesicCoordInv ctx.hB
          (ctx.sBBridge pos (3 / 4) (10 * t - 9), -ctx.δ * (3 / 4))) :=
      (continuous_const_smul δ₂).comp (hcB.comp ((ctx.continuous_sBBridge_y pos (3 / 4)
        ((continuous_const.mul continuous_id).sub continuous_const)).prodMk continuous_const))
    have hout_c : ContinuousOn (fun t : ℝ ↦ geodesicCoordInv ctx.hA
        (ctx.sAOuter (ctx.rVal pos (loopJ2 t)) ((loopJ2 t).re / rectScale (loopJ2 t))
          ((loopJ2 t).im / rectScale (loopJ2 t)), ctx.rVal pos (loopJ2 t))) (Icc 0 (4 / 5)) :=
      hcA.comp_continuousOn (((ctx.continuousOn_sAOuter_right pos).comp
        continuous_loopJ2.continuousOn
        fun t ht ↦ ⟨(loopJ2_outer_props ht).1, (loopJ2_outer_props ht).2.le⟩).prodMk
        ((continuous_const.mul (continuous_const.sub continuous_rectScale)).comp
          continuous_loopJ2).continuousOn)
    refine continuousOn_of_closed_cover (isClosed_le continuous_id continuous_const)
      (isClosed_le continuous_const continuous_id)
      (fun t _ ↦ le_total t (4 / 5))
      ((hout_c.mono fun t (ht : t ∈ Icc 0 1 ∩ {t | t ≤ 4 / 5}) ↦ ⟨ht.1.1, ht.2⟩).congr
        fun t (ht : t ∈ Icc 0 1 ∩ {t | t ≤ 4 / 5}) ↦ by
          dsimp [c₀]; exact ite_eq_left (ht.2 : t ≤ 4 / 5)) ?_
    refine hbr_c.continuousOn.congr fun t (ht : t ∈ Icc 0 1 ∩ {t | 4 / 5 ≤ t}) ↦ ?_
    dsimp only [c₀]; split_ifs with hle
    · have ht4 : t = 4 / 5 := le_antisymm hle ht.2
      subst ht4
      have hl := loopJ2_bridge_props ⟨le_rfl, by norm_num⟩
      have hsc1 : rectScale (loopJ2 (4 / 5)) = 1 := by rw [rectScale_def, hl.1, hl.2]; norm_num
      have hr : ctx.rVal pos (loopJ2 (4 / 5)) = if pos then ctx.ε else -ctx.ε := by
        rw [rVal_def, hsc1]; cases pos <;> simp <;> ring
      rw [hsc1, div_one, div_one, hl.1, hl.2, hr, sAOuter_def, sBBridge_def]
      rw [ite_eq_right (by norm_num), ite_eq_left (by norm_num), ite_eq_right (by norm_num)]
      cases pos
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show (10 * ((4 : ℝ) / 5) - 9 + 1) / 2 = 0 by norm_num, sub_zero, one_mul, zero_mul,
          add_zero, ctx.coordInv_A2, ctx.smul_coordInv_B2]
      · simp only [↓reduceIte]
        rw [show (1 - (10 * ((4 : ℝ) / 5) - 9)) / 2 = 1 by norm_num, sub_self, zero_mul, zero_add,
          one_mul, ctx.coordInv_A2, ctx.smul_coordInv_B2]
    · rfl
  have hc₀_end : c₀ 1 = γ • c₀ 0 := by
    have hl0 : loopJ2 0 = ⟨3 / 4, 1⟩ := loopJ2_zero
    have hsc0 : rectScale (loopJ2 0) = 1 := by rw [hl0, rectScale_def]; norm_num
    have hr0 : ctx.rVal pos (loopJ2 0) = if pos then ctx.ε else -ctx.ε := by
      rw [rVal_def, hsc0]; cases pos <;> simp <;> ring
    have hc0_eq : c₀ 0 = ctx.Φ₁ (if pos then ctx.ε else -ctx.ε, -ctx.δ * (3 / 4)) := by
      dsimp only [c₀]
      rw [ite_eq_left (by norm_num : (0 : ℝ) ≤ 4 / 5), hsc0, div_one, div_one, hr0, hl0,
        sAOuter_def]
      dsimp only
      rw [ite_eq_right (by norm_num), ite_eq_left (by norm_num), ite_eq_left (by norm_num)]
      exact ctx.coordInv_A1 _ _
    rw [hc0_eq]; dsimp only [c₀]
    rw [ite_eq_right (by norm_num : ¬((1 : ℝ) ≤ 4 / 5)), sBBridge_def]
    dsimp only [γ]; cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte, Subgroup.smul_def]
      rw [show (10 * (1 : ℝ) - 9 + 1) / 2 = 1 by norm_num, sub_self, zero_mul, zero_add, one_mul,
        show ctx.sB1 (-ctx.ε) (-ctx.δ * (3 / 4)) + ctx.ℓB =
          ctx.sB1 (-ctx.ε) (-ctx.δ * (3 / 4)) + ((1 : ℤ) : ℝ) * ctx.ℓB by simp,
        geodesicCoordInv_add_zpow hg hγB hneB 1, zpow_one, ← mul_smul, ← ctx.smul_coordInv_B1,
        ← mul_smul]; congr 1; group
    · simp only [↓reduceIte, Subgroup.smul_def]
      rw [show (1 - (10 * (1 : ℝ) - 9)) / 2 = 0 by norm_num, sub_zero, one_mul, zero_mul, add_zero,
        ← ctx.smul_coordInv_B1, ← mul_smul]; congr 1; group
  have hc₀_inj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s < t →
      hyperbolicSurfaceProj g hg (c₀ s) = hyperbolicSurfaceProj g hg (c₀ t) → s = 0 ∧ t = 1 := by
    intro s hs t ht hlt hp
    rw [hc₀_proj s hs, hc₀_proj t ht] at hp
    have hzs : loopJ2 s ∈ rectModelTwo :=
      rectBoundary_hole_sub (Or.inl rfl) (image_loopJ2_Icc ▸ ⟨s, hs, rfl⟩)
    have hzt : loopJ2 t ∈ rectModelTwo :=
      rectBoundary_hole_sub (Or.inl rfl) (image_loopJ2_Icc ▸ ⟨t, ht, rfl⟩)
    exact loopJ2_inj_Icc hs ht hlt (ctx.injOn_psi pos hzs hzt hp)
  obtain ⟨c, f, hf_inj, hproj, hper, hrng⟩ :=
    equivariantLift_of_unitPath hg hc₀_cont hc₀_end hc₀_inj
  refine ⟨c, f, hne, hf_inj, hproj, hper, ?_⟩
  rw [hrng, ← image_loopJ2_Icc]; ext x; constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨loopJ2 t, ⟨t, ht, rfl⟩, (hc₀_proj t ht).symm⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨c₀ t, ⟨t, ht, rfl⟩, hc₀_proj t ht⟩

private lemma exists_boundary_curve_J1 (pos : Bool) :
    let γ : hyperbolicSurfaceGroup g hg :=
      if pos then ⟨γA * δ₁ * δ₂⁻¹, Subgroup.mul_mem _ (Subgroup.mul_mem _ hγA ctx.hδ₁)
        (Subgroup.inv_mem _ ctx.hδ₂)⟩
      else ⟨γA * δ₁ * γB⁻¹ * δ₂⁻¹, Subgroup.mul_mem _
        (Subgroup.mul_mem _ (Subgroup.mul_mem _ hγA ctx.hδ₁) (Subgroup.inv_mem _ hγB))
        (Subgroup.inv_mem _ ctx.hδ₂)⟩
    ∃ (c : C(ℝ, ℍ)) (f : C(Circle, HyperbolicSurface g hg)),
      (γ : PSL(2, ℝ)) ≠ 1 ∧ Function.Injective f ∧
      (∀ t : ℝ, hyperbolicSurfaceProj g hg (c t) = f (Circle.exp (2 * Real.pi * t))) ∧
      (∀ t : ℝ, c (t + 1) = γ • c t) ∧
      Set.range f = ctx.psi pos '' rectBoundary (-2) (5 / 4) (5 / 4) := by
  intro γ
  have hne : (γ : PSL(2, ℝ)) ≠ 1 := by
    dsimp [γ]; cases pos
    · simpa only [Bool.false_eq_true, ↓reduceIte, zpow_one, zpow_neg] using
        ctx.deck_ne_one_of_sign 1 (-1)
    · simpa only [↓reduceIte, zpow_one, zpow_zero, mul_one] using ctx.deck_ne_one_of_sign 1 0
  let p_br : PSL(2, ℝ) := if pos then γA * δ₁ else γA * δ₁ * γB⁻¹
  have hp_br : p_br ∈ hyperbolicSurfaceGroup g hg := by
    dsimp [p_br]; cases pos
    · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hγA ctx.hδ₁) (Subgroup.inv_mem _ hγB)
    · exact Subgroup.mul_mem _ hγA ctx.hδ₁
  let c₀ : ℝ → ℍ := fun t ↦
    if t ≤ 4 / 5 then
      geodesicCoordInv ctx.hA (ctx.sAOuterJ1 (ctx.rVal pos (-loopJ2 t))
        ((-loopJ2 t).re / rectScale (-loopJ2 t)) ((-loopJ2 t).im / rectScale (-loopJ2 t)),
        ctx.rVal pos (-loopJ2 t))
    else
      p_br • geodesicCoordInv ctx.hB (ctx.sBBridge pos (-3 / 4) (9 - 10 * t), -ctx.δ * (-3 / 4))
  have hc₀_proj : ∀ t ∈ Icc (0 : ℝ) 1,
      hyperbolicSurfaceProj g hg (c₀ t) = ctx.psi pos (-loopJ2 t) := by
    intro t ht
    have hzM : -loopJ2 t ∈ rectModelTwo :=
      rectBoundary_hole_sub (Or.inr rfl) (neg_image_loopJ2_Icc ▸ ⟨t, ht, rfl⟩)
    dsimp only [c₀]; split_ifs with hle
    · have hprop := loopJ2_outer_props ⟨ht.1, hle⟩
      rw [ctx.psi_eq_outer_of_scale_ge_one pos hzM (by rw [rectScale_neg]; exact hprop.1)]
      have hu_neg : (-loopJ2 t).re / rectScale (-loopJ2 t) < 0 :=
        div_neg_of_neg_of_pos (by simp; linarith [hprop.2])
          (by rw [rectScale_neg]; linarith [hprop.1])
      rw [sAOuterJ1_def, sAOuter_def]
      by_cases h1 : (-loopJ2 t).re / rectScale (-loopJ2 t) ≤ -1
      · rw [ite_eq_left h1, ite_eq_left h1]
      · rw [ite_eq_right h1, ite_eq_right h1,
          ite_eq_left (by linarith [hu_neg] : (-loopJ2 t).re / rectScale (-loopJ2 t) ≤ 1)]
        by_cases h2 : 0 ≤ (-loopJ2 t).im / rectScale (-loopJ2 t)
        · rw [ite_eq_left h2, ite_eq_left h2,
            show ctx.sA1 (ctx.rVal pos (-loopJ2 t))
                (-ctx.δ * ((-loopJ2 t).re / rectScale (-loopJ2 t))) + ctx.ℓA =
              ctx.sA1 (ctx.rVal pos (-loopJ2 t))
                (-ctx.δ * ((-loopJ2 t).re / rectScale (-loopJ2 t))) + ((1 : ℤ) : ℝ) * ctx.ℓA by
              simp,
            geodesicCoordInv_add_zpow hg hγA hneA 1, zpow_one]
          exact hyperbolicSurfaceProj_smul g hg ⟨γA, hγA⟩ _
        · rw [ite_eq_right h2, ite_eq_right h2]
    · have hgt : 4 / 5 ≤ t := (not_le.mp hle).le
      obtain ⟨hre, him⟩ := loopJ2_bridge_props ⟨hgt, ht.2⟩
      have hre' : (-loopJ2 t).re = -3 / 4 := by rw [neg_re, hre]; ring
      have him' : (-loopJ2 t).im = 9 - 10 * t := by rw [neg_im, him]; ring
      have hsc_le : rectScale (-loopJ2 t) ≤ 1 := by
        rw [rectScale_def, hre', him']
        exact max_le (by norm_num) (abs_le.mpr ⟨by linarith [ht.2], by linarith⟩)
      rw [psi_def, ite_eq_left hsc_le, hre', him']
      exact hyperbolicSurfaceProj_smul g hg ⟨p_br, hp_br⟩ _
  have hc₀_cont : ContinuousOn c₀ (Icc 0 1) := by
    have hcA := (geodesicCoordsHomeo ctx.hA).symm.continuous
    have hcB := (geodesicCoordsHomeo ctx.hB).symm.continuous
    have hbr_c : Continuous (fun t : ℝ ↦
        p_br • geodesicCoordInv ctx.hB
          (ctx.sBBridge pos (-3 / 4) (9 - 10 * t), -ctx.δ * (-3 / 4))) :=
      (continuous_const_smul p_br).comp (hcB.comp ((ctx.continuous_sBBridge_y pos (-3 / 4)
        (continuous_const.sub (continuous_const.mul continuous_id))).prodMk continuous_const))
    have hout_c : ContinuousOn (fun t : ℝ ↦ geodesicCoordInv ctx.hA
        (ctx.sAOuterJ1 (ctx.rVal pos (-loopJ2 t)) ((-loopJ2 t).re / rectScale (-loopJ2 t))
          ((-loopJ2 t).im / rectScale (-loopJ2 t)), ctx.rVal pos (-loopJ2 t))) (Icc 0 (4 / 5)) :=
      hcA.comp_continuousOn (((ctx.continuousOn_sAOuterJ1_left pos).comp
        continuous_loopJ2.neg.continuousOn fun t ht ↦
          ⟨by change 1 ≤ rectScale (-loopJ2 t)
              rw [rectScale_neg]; exact (loopJ2_outer_props ht).1,
           by simp; linarith [(loopJ2_outer_props ht).2]⟩).prodMk
        ((continuous_const.mul (continuous_const.sub continuous_rectScale)).comp
          continuous_loopJ2.neg).continuousOn)
    refine continuousOn_of_closed_cover (isClosed_le continuous_id continuous_const)
      (isClosed_le continuous_const continuous_id)
      (fun t _ ↦ le_total t (4 / 5))
      ((hout_c.mono fun t (ht : t ∈ Icc 0 1 ∩ {t | t ≤ 4 / 5}) ↦ ⟨ht.1.1, ht.2⟩).congr
        fun t (ht : t ∈ Icc 0 1 ∩ {t | t ≤ 4 / 5}) ↦ by
          dsimp [c₀]; exact ite_eq_left (ht.2 : t ≤ 4 / 5)) ?_
    refine hbr_c.continuousOn.congr fun t (ht : t ∈ Icc 0 1 ∩ {t | 4 / 5 ≤ t}) ↦ ?_
    dsimp only [c₀]; split_ifs with hle
    · have ht4 : t = 4 / 5 := le_antisymm hle ht.2
      subst ht4
      have hl := loopJ2_bridge_props ⟨le_rfl, by norm_num⟩
      have hre' : (-loopJ2 (4 / 5)).re = -3 / 4 := by rw [neg_re, hl.1]; ring
      have him' : (-loopJ2 (4 / 5)).im = 1 := by rw [neg_im, hl.2]; norm_num
      have hsc1 : rectScale (-loopJ2 (4 / 5)) = 1 := by rw [rectScale_def, hre', him']; norm_num
      have hr : ctx.rVal pos (-loopJ2 (4 / 5)) = if pos then ctx.ε else -ctx.ε := by
        rw [rVal_def, hsc1]; cases pos <;> simp <;> ring
      rw [hsc1, div_one, div_one, hre', him', hr, sAOuterJ1_def, sBBridge_def]
      rw [ite_eq_right (by norm_num), ite_eq_left (by norm_num)]
      dsimp only [p_br]; cases pos
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show (9 - 10 * ((4 : ℝ) / 5) + 1) / 2 = 1 by norm_num, sub_self, zero_mul, zero_add,
          one_mul,
          show ctx.sA1 (-ctx.ε) (-ctx.δ * (-3 / 4)) + ctx.ℓA =
            ctx.sA1 (-ctx.ε) (-ctx.δ * (-3 / 4)) + ((1 : ℤ) : ℝ) * ctx.ℓA by simp,
          geodesicCoordInv_add_zpow hg hγA hneA 1, zpow_one, ctx.coordInv_A1,
          show ctx.sB1 (-ctx.ε) (-ctx.δ * (-3 / 4)) + ctx.ℓB =
            ctx.sB1 (-ctx.ε) (-ctx.δ * (-3 / 4)) + ((1 : ℤ) : ℝ) * ctx.ℓB by simp,
          geodesicCoordInv_add_zpow hg hγB hneB 1, zpow_one, ← mul_smul, ← ctx.smul_coordInv_B1,
          ← mul_smul]; congr 1; group
      · simp only [↓reduceIte]
        rw [show (1 - (9 - 10 * ((4 : ℝ) / 5))) / 2 = 0 by norm_num, sub_zero, one_mul, zero_mul,
          add_zero,
          show ctx.sA1 ctx.ε (-ctx.δ * (-3 / 4)) + ctx.ℓA =
            ctx.sA1 ctx.ε (-ctx.δ * (-3 / 4)) + ((1 : ℤ) : ℝ) * ctx.ℓA by simp,
          geodesicCoordInv_add_zpow hg hγA hneA 1, zpow_one, ctx.coordInv_A1,
          ← ctx.smul_coordInv_B1, ← mul_smul]
    · rfl
  have hc₀_end : c₀ 1 = γ • c₀ 0 := by
    have hl0 : -loopJ2 0 = ⟨-3 / 4, -1⟩ := by
      rw [loopJ2_zero]; exact Complex.ext (by norm_num) (by norm_num)
    have hsc0 : rectScale (-loopJ2 0) = 1 := by rw [hl0, rectScale_def]; norm_num
    have hr0 : ctx.rVal pos (-loopJ2 0) = if pos then ctx.ε else -ctx.ε := by
      rw [rVal_def, hsc0]; cases pos <;> simp <;> ring
    have hc0_eq : c₀ 0 = ctx.Φ₂ (if pos then ctx.ε else -ctx.ε, -ctx.δ * (-3 / 4)) := by
      dsimp only [c₀]
      rw [ite_eq_left (by norm_num : (0 : ℝ) ≤ 4 / 5), hsc0, div_one, div_one, hr0, hl0,
        sAOuterJ1_def]
      dsimp only; rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
      exact ctx.coordInv_A2 _ _
    rw [hc0_eq]; dsimp only [c₀]
    rw [ite_eq_right (by norm_num : ¬((1 : ℝ) ≤ 4 / 5)), sBBridge_def]
    dsimp only [γ, p_br]; cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte, Subgroup.smul_def]
      rw [show ((9 - 10 * (1 : ℝ)) + 1) / 2 = 0 by norm_num, sub_zero, one_mul, zero_mul, add_zero,
        ← ctx.smul_coordInv_B2, ← mul_smul]; congr 1; group
    · simp only [↓reduceIte, Subgroup.smul_def]
      rw [show (1 - (9 - 10 * (1 : ℝ))) / 2 = 1 by norm_num, sub_self, zero_mul, zero_add, one_mul,
        ← ctx.smul_coordInv_B2, ← mul_smul]; congr 1; group
  have hc₀_inj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s < t →
      hyperbolicSurfaceProj g hg (c₀ s) = hyperbolicSurfaceProj g hg (c₀ t) → s = 0 ∧ t = 1 := by
    intro s hs t ht hlt hp
    rw [hc₀_proj s hs, hc₀_proj t ht] at hp
    have hzs : -loopJ2 s ∈ rectModelTwo :=
      rectBoundary_hole_sub (Or.inr rfl) (neg_image_loopJ2_Icc ▸ ⟨s, hs, rfl⟩)
    have hzt : -loopJ2 t ∈ rectModelTwo :=
      rectBoundary_hole_sub (Or.inr rfl) (neg_image_loopJ2_Icc ▸ ⟨t, ht, rfl⟩)
    exact loopJ2_inj_Icc hs ht hlt (neg_injective (ctx.injOn_psi pos hzs hzt hp))
  obtain ⟨c, f, hf_inj, hproj, hper, hrng⟩ :=
    equivariantLift_of_unitPath hg hc₀_cont hc₀_end hc₀_inj
  refine ⟨c, f, hne, hf_inj, hproj, hper, ?_⟩
  rw [hrng, ← neg_image_loopJ2_Icc]; ext x; constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨-loopJ2 t, ⟨t, ht, rfl⟩, (hc₀_proj t ht).symm⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨c₀ t, ⟨t, ht, rfl⟩, hc₀_proj t ht⟩

private lemma col_half_sub_innerN {r_max : ℝ} (hr_max : r_max ≤ ctx.ε / 2) :
    annularCoverProj hg γA hγA hneA ''
      ((annularCoverHomeo hg γA hγA hneA) ⁻¹' (Set.univ ×ˢ Icc (-r_max) r_max)) ⊆ ctx.innerN := by
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨w, rfl⟩ := Quotient.exists_rep q
  have hwr : |geodesicCoordR ctx.hA w| ≤ r_max := by
    have h := hq.2; change (annularCoverHomeo hg γA hγA hneA
      (annularCoverQuot hg γA hγA hneA w)).2 ∈ Icc (-r_max) r_max at h
    rw [annularCoverHomeo_apply_geodesicCoord] at h; exact abs_le.mpr h
  have hw_mem : hyperbolicSurfaceProj g hg w ∈
      geodesicCollarSet hg hγA hneA ctx.ε ∪ geodesicCollarSet hg hγB hneB ctx.δ :=
    Or.inl ⟨w, lt_of_le_of_lt hwr (by linarith [ctx.hε]), rfl⟩
  rw [← ctx.union_psi_eq] at hw_mem
  have hge32 : ∀ (pos : Bool) {z : ℂ}, z ∈ rectModelTwo →
      ctx.psi pos z = hyperbolicSurfaceProj g hg w → z ∈ rectModelTwoInner := by
    intro pos z hz hpeq
    have hsc_gt : 3 / 2 ≤ rectScale z := by
      by_contra hlt; push Not at hlt
      by_cases hs1 : rectScale z ≤ 1
      · by_cases hym : |z.im| = 1
        · have hs1' : rectScale z = 1 := le_antisymm hs1 (le_max_of_le_right hym.ge)
          rw [ctx.psi_eq_outer_of_scale_ge_one pos hz hs1'.ge] at hpeq
          have hreq := (ctx.eq_of_proj_collarA
            (by rw [geodesicCoordR_geodesicCoordInv, rVal_def, hs1',
                  show (2 : ℝ) - 1 = 1 by norm_num, mul_one]
                cases pos <;> simp [abs_of_pos ctx.hε] <;> linarith [ctx.hε])
            (by linarith [ctx.hε]) hpeq).1
          rw [geodesicCoordR_geodesicCoordInv, rVal_def, hs1'] at hreq
          have habs := abs_le.mp hwr
          cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte] at hreq <;> linarith [ctx.hε]
        · have hylt : |z.im| < 1 :=
            lt_of_le_of_ne ((rectScale_le_one_iff_of_mem hz).mp hs1).2 hym
          rw [psi_def, ite_eq_left hs1] at hpeq
          have hρ : |-ctx.δ * z.re| < ctx.δ := by
            rw [abs_mul, abs_neg, abs_of_pos ctx.hδ]
            nlinarith [((rectScale_le_one_iff_of_mem hz).mp hs1).1, ctx.hδ]
          have hstr := ctx.bridge_strict_collarA pos hρ
            (ctx.bridge_strict_of_im_lt_one pos hz hs1 hylt) (by linarith [ctx.hε]) hpeq
          have habs := abs_le.mp hwr
          cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte] at hstr <;> linarith [ctx.hε]
      · rw [ctx.psi_eq_outer_of_scale_ge_one pos hz (not_le.mp hs1).le] at hpeq
        have hlt2 := rectScale_lt_two_of_mem hz
        have hreq := (ctx.eq_of_proj_collarA
          (by rw [geodesicCoordR_geodesicCoordInv, rVal_def]
              cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, abs_neg,
                abs_mul, abs_of_pos ctx.hε, abs_of_pos (by linarith : 0 < 2 - rectScale z)] <;>
                nlinarith [ctx.hε])
          (by linarith [ctx.hε]) hpeq).1
        rw [geodesicCoordR_geodesicCoordInv, rVal_def] at hreq
        have habs := abs_le.mp hwr
        cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte] at hreq <;> nlinarith [ctx.hε]
    refine ⟨hz.1, fun h ↦ ?_⟩
    have hsc_le : rectScale z ≤ 5 / 4 := by
      rcases h with h1 | h1 <;> rw [mem_rectClosed_iff] at h1 <;>
        simp only [neg_re, neg_im, Complex.re_ofNat, Complex.im_ofNat, neg_zero,
          sub_zero] at h1 <;>
        have hr := abs_le.mp h1.1 <;> rw [rectScale_def] <;>
        exact max_le ((div_le_iff₀ (by norm_num)).mpr
          (abs_le.mpr ⟨by linarith, by linarith⟩)) h1.2
    linarith
  rcases hw_mem with (hxA | ⟨z, hz, hpeq⟩) | ⟨z, hz, hpeq⟩
  · exact Or.inl (Or.inl hxA)
  · exact Or.inl (Or.inr ⟨z, hge32 true hz hpeq, hpeq⟩)
  · exact Or.inr ⟨z, hge32 false hz hpeq, hpeq⟩

private lemma innerN_props :
    IsOpen ctx.innerN ∧ IsConnected ctx.innerN ∧
      closedGeodesicSet hg γA hγA hneA ∪ closedGeodesicSet hg γB hγB hneB ⊆ ctx.innerN ∧
      ctx.innerN ⊆ geodesicCollarSet hg hγA hneA ctx.ε ∪ geodesicCollarSet hg hγB hneB ctx.δ := by
  have hU_half_sub : geodesicCollarSet hg hγA hneA (ctx.ε / 2) ⊆ ctx.innerN := by
    rintro _ ⟨w, hw, rfl⟩
    exact ctx.col_half_sub_innerN le_rfl ⟨annularCoverQuot hg γA hγA hneA w,
      ⟨trivial, by rw [annularCoverHomeo_apply_geodesicCoord]; exact abs_le.mp hw.le⟩, rfl⟩
  have hN_eq_open : ctx.innerN = geodesicCollarSet hg hγA hneA (ctx.ε / 2) ∪
      ctx.psi true '' rectModelTwoInner ∪ ctx.psi false '' rectModelTwoInner := by
    apply Subset.antisymm
    · rintro x ((hxA | hx1) | hx2)
      · left; left; rw [closedGeodesicSet_eq_image_hyperbolicAxis] at hxA
        obtain ⟨w, hw, rfl⟩ := hxA
        exact ⟨w, by
          change |geodesicCoordR ctx.hA w| < ctx.ε / 2
          rw [(mem_range_geodesicLine_iff ctx.hA w).mp hw, abs_zero]; linarith [ctx.hε], rfl⟩
      · exact Or.inl (Or.inr hx1)
      · exact Or.inr hx2
    · rintro x ((hx | hx) | hx)
      · exact hU_half_sub hx
      · exact Or.inl (Or.inr hx)
      · exact Or.inr hx
  have hN_open : IsOpen ctx.innerN := by
    rw [hN_eq_open]
    have hU_open : IsOpen (geodesicCollarSet hg hγA hneA (ctx.ε / 2)) :=
      (isCoveringMap_hyperbolicSurfaceProj g hg).isOpenMap _
        (isOpen_lt (continuous_abs.comp
          (continuous_snd.comp (geodesicCoordsHomeo ctx.hA).continuous)) continuous_const)
    exact (hU_open.union (ctx.psi_isOpen_of_sub true rectModelTwoInner_sub
      isOpen_rectModelTwoInner)).union
      (ctx.psi_isOpen_of_sub false rectModelTwoInner_sub isOpen_rectModelTwoInner)
  have hN_conn : IsConnected ctx.innerN := by
    rw [hN_eq_open]
    have hU_conn : IsConnected (geodesicCollarSet hg hγA hneA (ctx.ε / 2)) := by
      have heq : geodesicCollarSet hg hγA hneA (ctx.ε / 2) =
          (fun p : Circle × ℝ ↦ annularCoverProj hg γA hγA hneA
            ((annularCoverHomeo hg γA hγA hneA).symm p)) ''
            (Set.univ ×ˢ Set.Ioo (-(ctx.ε / 2)) (ctx.ε / 2)) := by
        ext x; constructor
        · rintro ⟨w, hw, rfl⟩
          refine ⟨annularCoverHomeo hg γA hγA hneA (annularCoverQuot hg γA hγA hneA w),
            ⟨trivial, by rw [annularCoverHomeo_apply_geodesicCoord]; exact abs_lt.mp hw⟩, ?_⟩
          change annularCoverProj hg γA hγA hneA ((annularCoverHomeo hg γA hγA hneA).symm
            (annularCoverHomeo hg γA hγA hneA (annularCoverQuot hg γA hγA hneA w))) = _
          rw [Homeomorph.symm_apply_apply]; rfl
        · rintro ⟨p, hp, rfl⟩
          obtain ⟨w, hw⟩ := Quotient.exists_rep ((annularCoverHomeo hg γA hγA hneA).symm p)
          refine ⟨w, ?_, ?_⟩
          · have h1 : annularCoverHomeo hg γA hγA hneA (annularCoverQuot hg γA hγA hneA w) = p := by
              change annularCoverHomeo hg γA hγA hneA ⟦w⟧ = p
              rw [hw, Homeomorph.apply_symm_apply]
            have h2 := congrArg Prod.snd h1; rw [annularCoverHomeo_apply_geodesicCoord] at h2
            exact abs_lt.mpr (h2.symm ▸ hp.2)
          · change hyperbolicSurfaceProj g hg w = annularCoverProj hg γA hγA hneA _
            rw [← hw]; rfl
      rw [heq]
      exact (isConnected_univ.prod (isConnected_Ioo (by linarith [ctx.hε]))).image _
        ((isCoveringMap_annularCoverProj hg hγA hneA).continuous.comp
          (annularCoverHomeo hg γA hγA hneA).symm.continuous).continuousOn
    have hpsi_conn : ∀ pos : Bool, IsConnected (ctx.psi pos '' rectModelTwoInner) := fun pos ↦
      isConnected_rectModelTwoInner.image _ ((ctx.continuousOn_psi pos).mono rectModelTwoInner_sub)
    have hpt_mem : ∀ pos : Bool, ctx.psi pos ⟨0, 7 / 4⟩ ∈
        geodesicCollarSet hg hγA hneA (ctx.ε / 2) ∩ (ctx.psi pos '' rectModelTwoInner) :=
      fun pos ↦ by
        have hzI : (⟨0, 7 / 4⟩ : ℂ) ∈ rectModelTwoInner := by
          refine ⟨by rw [mem_rectOpen_iff]; simp; norm_num, fun h ↦ ?_⟩
          rcases h with h1 | h1 <;> rw [mem_rectClosed_iff] at h1 <;>
            simp only [neg_re, neg_im, Complex.re_ofNat, Complex.im_ofNat, neg_zero,
              sub_zero] at h1 <;> norm_num at h1
        have hsc : rectScale (⟨0, 7 / 4⟩ : ℂ) = 7 / 4 := by rw [rectScale_def]; norm_num
        refine ⟨?_, ⟨0, 7 / 4⟩, hzI, rfl⟩
        rw [ctx.psi_eq_outer_of_scale_ge_one pos (rectModelTwoInner_sub hzI)
          (by rw [hsc]; norm_num)]
        refine ⟨geodesicCoordInv ctx.hA _, ?_, rfl⟩
        change |geodesicCoordR ctx.hA _| < ctx.ε / 2
        rw [geodesicCoordR_geodesicCoordInv, rVal_def, hsc]
        cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, abs_neg, abs_mul,
          abs_of_pos ctx.hε] <;> norm_num <;> linarith [ctx.hε]
    exact (hU_conn.union ⟨_, (hpt_mem true).1, (hpt_mem true).2⟩ (hpsi_conn true)).union
      ⟨_, Or.inl (hpt_mem false).1, (hpt_mem false).2⟩ (hpsi_conn false)
  have hAB_sub_N : closedGeodesicSet hg γA hγA hneA ∪ closedGeodesicSet hg γB hγB hneB ⊆
      ctx.innerN := by
    rintro x (hxA | hxB)
    · exact Or.inl (Or.inl hxA)
    · have hxR : x ∈ geodesicCollarSet hg hγA hneA ctx.ε ∪ geodesicCollarSet hg hγB hneB ctx.δ :=
        Or.inr <| by
          rw [closedGeodesicSet_eq_image_hyperbolicAxis] at hxB
          obtain ⟨w, hw, rfl⟩ := hxB
          exact ⟨w, by
            change |geodesicCoordR ctx.hB w| < ctx.δ
            rw [(mem_range_geodesicLine_iff ctx.hB w).mp hw, abs_zero]; exact ctx.hδ, rfl⟩
      rw [← ctx.union_psi_eq] at hxR
      rcases hxR with (hxA | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
      · exact Or.inl (Or.inl hxA)
      · have hre0 : z.re = 0 := by_contra fun h ↦ ctx.psi_notMem_B_of_re_ne_zero true hz h hxB
        refine Or.inl (Or.inr ⟨z, ⟨hz.1, fun h ↦ ?_⟩, rfl⟩)
        rcases h with h1 | h1 <;> rw [mem_rectClosed_iff] at h1 <;>
          simp only [neg_re, neg_im, Complex.re_ofNat, Complex.im_ofNat, neg_zero, sub_zero,
            hre0] at h1 <;> norm_num at h1
      · have hre0 : z.re = 0 := by_contra fun h ↦ ctx.psi_notMem_B_of_re_ne_zero false hz h hxB
        refine Or.inr ⟨z, ⟨hz.1, fun h ↦ ?_⟩, rfl⟩
        rcases h with h1 | h1 <;> rw [mem_rectClosed_iff] at h1 <;>
          simp only [neg_re, neg_im, Complex.re_ofNat, Complex.im_ofNat, neg_zero, sub_zero,
            hre0] at h1 <;> norm_num at h1
  have hN_sub_R : ctx.innerN ⊆
      geodesicCollarSet hg hγA hneA ctx.ε ∪ geodesicCollarSet hg hγB hneB ctx.δ := by
    rw [← ctx.union_psi_eq]
    rintro x ((hx | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩)
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr ⟨z, rectModelTwoInner_sub hz, rfl⟩)
    · exact Or.inr ⟨z, rectModelTwoInner_sub hz, rfl⟩
  exact ⟨hN_open, hN_conn, hAB_sub_N, hN_sub_R⟩

private lemma frontier_innerN {f : Fin 4 → C(Circle, HyperbolicSurface g hg)}
    (hrng : ∀ r : Fin 4, Set.range (f r) = ctx.bdrySet r) :
    frontier ctx.innerN = ⋃ r : Fin 4, Set.range (f r) := by
  have hN_open := ctx.innerN_props.1
  have hNF_closed : IsClosed (ctx.innerN ∪ ⋃ r : Fin 4, Set.range (f r)) := by
    let K0 : Set (HyperbolicSurface g hg) := annularCoverProj hg γA hγA hneA ''
      ((annularCoverHomeo hg γA hγA hneA) ⁻¹' (Set.univ ×ˢ Icc (-(ctx.ε / 2)) (ctx.ε / 2)))
    let Kc : Set ℂ := rectClosed 0 (9 / 2) (3 / 2) \
      (rectOpen (-2) (5 / 4) (5 / 4) ∪ rectOpen 2 (5 / 4) (5 / 4))
    have hK0_comp : IsCompact K0 := by
      have heq : K0 = (fun p : Circle × ℝ ↦ annularCoverProj hg γA hγA hneA
          ((annularCoverHomeo hg γA hγA hneA).symm p)) ''
          (Set.univ ×ˢ Icc (-(ctx.ε / 2)) (ctx.ε / 2)) := by
        ext x; constructor
        · rintro ⟨q, hq, rfl⟩
          refine ⟨annularCoverHomeo hg γA hγA hneA q, hq, ?_⟩
          change annularCoverProj hg γA hγA hneA ((annularCoverHomeo hg γA hγA hneA).symm
            (annularCoverHomeo hg γA hγA hneA q)) = _
          rw [Homeomorph.symm_apply_apply]
        · rintro ⟨p, hp, rfl⟩
          exact ⟨(annularCoverHomeo hg γA hγA hneA).symm p, by
            rw [mem_preimage, Homeomorph.apply_symm_apply]; exact hp, rfl⟩
      rw [heq]
      exact (isCompact_univ.prod isCompact_Icc).image
        ((isCoveringMap_annularCoverProj hg hγA hneA).continuous.comp
          (annularCoverHomeo hg γA hγA hneA).symm.continuous)
    have hKc_sub : Kc ⊆ rectModelTwo := fun z hz ↦ by
      have hc := mem_rectClosed_iff.mp hz.1; simp only [zero_re, zero_im, sub_zero] at hc
      refine ⟨by rw [mem_rectOpen_iff]; simp only [zero_re, zero_im, sub_zero]
                 exact ⟨by linarith [hc.1], by linarith [hc.2]⟩, fun h ↦ hz.2 (h.imp
        (fun h1 ↦ by rw [mem_rectClosed_iff] at h1; rw [mem_rectOpen_iff]
                     exact ⟨by linarith [h1.1], by linarith [h1.2]⟩)
        (fun h2 ↦ by rw [mem_rectClosed_iff] at h2; rw [mem_rectOpen_iff]
                     exact ⟨by linarith [h2.1], by linarith [h2.2]⟩))⟩
    have hKc_comp : IsCompact Kc :=
      (isCompact_rectClosed 0 (9 / 2) (3 / 2)).diff
        ((isOpen_rectOpen (-2) (by norm_num) (by norm_num)).union
          (isOpen_rectOpen 2 (by norm_num) (by norm_num)))
    have heq_comp : ctx.innerN ∪ ⋃ r : Fin 4, Set.range (f r) =
        K0 ∪ ctx.psi true '' Kc ∪ ctx.psi false '' Kc := by
      apply Subset.antisymm
      · intro x hx
        have hpiece : ∀ (pos : Bool) {z : ℂ}, z ∈ rectModelTwo →
            z ∉ rectOpen (-2) (5 / 4) (5 / 4) ∪ rectOpen 2 (5 / 4) (5 / 4) →
            ctx.psi pos z ∈ K0 ∪ ctx.psi true '' Kc ∪ ctx.psi false '' Kc :=
          fun pos z hz hno ↦ by
            by_cases hsc : rectScale z ≤ 3 / 2
            · have hzK : z ∈ Kc := by
                refine ⟨by rw [mem_rectClosed_iff]; simp only [zero_re, zero_im, sub_zero]
                           rw [rectScale_def] at hsc
                           exact ⟨by linarith [le_max_left (|z.re| / 3) |z.im|],
                             by linarith [le_max_right (|z.re| / 3) |z.im|]⟩, hno⟩
              cases pos
              · exact Or.inr ⟨z, hzK, rfl⟩
              · exact Or.inl (Or.inr ⟨z, hzK, rfl⟩)
            · left; left; push Not at hsc
              rw [ctx.psi_eq_outer_of_scale_ge_one pos hz (by linarith)]
              have hlt2 := rectScale_lt_two_of_mem hz
              refine ⟨annularCoverQuot hg γA hγA hneA (geodesicCoordInv ctx.hA _),
                ⟨trivial, ?_⟩, rfl⟩
              rw [annularCoverHomeo_apply_geodesicCoord, geodesicCoordR_geodesicCoordInv, rVal_def]
              cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] <;>
                exact ⟨by nlinarith [ctx.hε], by nlinarith [ctx.hε]⟩
        rcases hx with ((hxA | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩) | hxF
        · left; left; rw [closedGeodesicSet_eq_image_hyperbolicAxis] at hxA
          obtain ⟨w, hw, rfl⟩ := hxA
          exact ⟨annularCoverQuot hg γA hγA hneA w, ⟨trivial, by
            rw [annularCoverHomeo_apply_geodesicCoord, (mem_range_geodesicLine_iff ctx.hA w).mp hw]
            exact ⟨by linarith [ctx.hε], by linarith [ctx.hε]⟩⟩, rfl⟩
        · exact hpiece true (rectModelTwoInner_sub hz) fun h ↦ hz.2 (h.imp
            (fun h1 ↦ by
              rw [mem_rectOpen_iff] at h1; rw [mem_rectClosed_iff]; exact ⟨h1.1.le, h1.2.le⟩)
            (fun h2 ↦ by
              rw [mem_rectOpen_iff] at h2; rw [mem_rectClosed_iff]; exact ⟨h2.1.le, h2.2.le⟩))
        · exact hpiece false (rectModelTwoInner_sub hz) fun h ↦ hz.2 (h.imp
            (fun h1 ↦ by
              rw [mem_rectOpen_iff] at h1; rw [mem_rectClosed_iff]; exact ⟨h1.1.le, h1.2.le⟩)
            (fun h2 ↦ by
              rw [mem_rectOpen_iff] at h2; rw [mem_rectClosed_iff]; exact ⟨h2.1.le, h2.2.le⟩))
        · obtain ⟨r, hr⟩ := mem_iUnion.mp hxF
          have hno_bd : ∀ {c : ℂ}, c = 2 ∨ c = -2 → ∀ z ∈ rectBoundary c (5 / 4) (5 / 4),
              z ∉ rectOpen (-2) (5 / 4) (5 / 4) ∪ rectOpen 2 (5 / 4) (5 / 4) :=
            fun {c} hc z hz h ↦ by
              have hm := mem_rectBoundary_iff.mp hz
              have hx' := abs_le.mp ((div_le_one (by norm_num)).mp
                ((le_max_left _ _).trans hm.le))
              rcases hc with rfl | rfl <;>
                simp only [Complex.re_ofNat, Complex.im_ofNat, neg_re, neg_im, neg_zero,
                  sub_zero] at hm hx' <;>
                rcases h with h1 | h1 <;> rw [mem_rectOpen_iff] at h1 <;>
                simp only [neg_re, neg_im, Complex.re_ofNat, Complex.im_ofNat, neg_zero,
                  sub_zero] at h1
              · have h1r := abs_lt.mp h1.1; linarith [h1r.2, hx'.1]
              · have := max_lt ((div_lt_one (by norm_num)).mpr h1.1)
                  ((div_lt_one (by norm_num)).mpr h1.2)
                linarith
              · have := max_lt ((div_lt_one (by norm_num)).mpr h1.1)
                  ((div_lt_one (by norm_num)).mpr h1.2)
                linarith
              · have h1r := abs_lt.mp h1.1; linarith [h1r.1, hx'.2]
          fin_cases r <;> rw [hrng] at hr <;> dsimp [bdrySet] at hr <;> obtain ⟨z, hz, rfl⟩ := hr
          · exact hpiece true (rectBoundary_hole_sub (Or.inr rfl) hz) (hno_bd (Or.inr rfl) z hz)
          · exact hpiece true (rectBoundary_hole_sub (Or.inl rfl) hz) (hno_bd (Or.inl rfl) z hz)
          · exact hpiece false (rectBoundary_hole_sub (Or.inr rfl) hz) (hno_bd (Or.inr rfl) z hz)
          · exact hpiece false (rectBoundary_hole_sub (Or.inl rfl) hz) (hno_bd (Or.inl rfl) z hz)
      · rintro x ((hx0 | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩)
        · exact Or.inl (ctx.col_half_sub_innerN le_rfl hx0)
        · have hzM := hKc_sub hz; rw [rectModelTwo_partition] at hzM
          rcases hzM with ((((h1 | h2) | h3) | h4) | h5)
          · exact Or.inl (Or.inl (Or.inr ⟨z, h1, rfl⟩))
          · exact Or.inr (mem_iUnion.mpr ⟨0, by rw [hrng]; exact ⟨z, h2, rfl⟩⟩)
          · exact Or.inr (mem_iUnion.mpr ⟨1, by rw [hrng]; exact ⟨z, h3, rfl⟩⟩)
          · exact absurd (Or.inl h4.1) hz.2
          · exact absurd (Or.inr h5.1) hz.2
        · have hzM := hKc_sub hz; rw [rectModelTwo_partition] at hzM
          rcases hzM with ((((h1 | h2) | h3) | h4) | h5)
          · exact Or.inl (Or.inr ⟨z, h1, rfl⟩)
          · exact Or.inr (mem_iUnion.mpr ⟨2, by rw [hrng]; exact ⟨z, h2, rfl⟩⟩)
          · exact Or.inr (mem_iUnion.mpr ⟨3, by rw [hrng]; exact ⟨z, h3, rfl⟩⟩)
          · exact absurd (Or.inl h4.1) hz.2
          · exact absurd (Or.inr h5.1) hz.2
    rw [heq_comp]
    exact ((hK0_comp.union (hKc_comp.image_of_continuousOn
      ((ctx.continuousOn_psi true).mono hKc_sub))).union
      (hKc_comp.image_of_continuousOn ((ctx.continuousOn_psi false).mono hKc_sub))).isClosed
  have hF_disj_N : Disjoint (⋃ r : Fin 4, Set.range (f r)) ctx.innerN := by
    rw [Set.disjoint_left]; intro x hxF hxN
    obtain ⟨r, hr⟩ := mem_iUnion.mp hxF
    have hbd_disj_in : ∀ {c : ℂ}, c = 2 ∨ c = -2 →
        Disjoint (rectBoundary c (5 / 4) (5 / 4)) rectModelTwoInner := fun {c} hc ↦
      Set.disjoint_left.mpr fun z hz1 hz2 ↦ by
        have hm := mem_rectBoundary_iff.mp hz1
        have h1 := (div_le_one (by norm_num)).mp ((le_max_left _ _).trans hm.le)
        have h2 := (div_le_one (by norm_num)).mp ((le_max_right _ _).trans hm.le)
        rcases hc with rfl | rfl
        · exact hz2.2 (Or.inr (mem_rectClosed_iff.mpr ⟨h1, h2⟩))
        · exact hz2.2 (Or.inl (mem_rectClosed_iff.mpr ⟨h1, h2⟩))
    have hdisj_one : ∀ (pos : Bool) {c : ℂ} (hc : c = 2 ∨ c = -2),
        Disjoint (ctx.psi pos '' rectBoundary c (5 / 4) (5 / 4)) ctx.innerN := fun pos c hc ↦
      Set.disjoint_left.mpr fun _ hx hxN ↦ by
        have hsub := rectBoundary_hole_sub hc
        rcases hxN with (hxA | hx1) | hx2
        · exact Set.disjoint_left.mp (ctx.disjoint_psi_A pos) (Set.image_mono hsub hx) hxA
        · cases pos
          · exact Set.disjoint_left.mp ctx.disjoint_psi_true_false.symm
              (Set.image_mono hsub hx) (Set.image_mono rectModelTwoInner_sub hx1)
          · exact Set.disjoint_left.mp
              (ctx.disj_psi_plane hsub rectModelTwoInner_sub (hbd_disj_in hc) true) hx hx1
        · cases pos
          · exact Set.disjoint_left.mp
              (ctx.disj_psi_plane hsub rectModelTwoInner_sub (hbd_disj_in hc) false) hx hx2
          · exact Set.disjoint_left.mp ctx.disjoint_psi_true_false
              (Set.image_mono hsub hx) (Set.image_mono rectModelTwoInner_sub hx2)
    fin_cases r <;> rw [hrng] at hr <;> dsimp [bdrySet] at hr
    · exact Set.disjoint_left.mp (hdisj_one true (Or.inr rfl)) hr hxN
    · exact Set.disjoint_left.mp (hdisj_one true (Or.inl rfl)) hr hxN
    · exact Set.disjoint_left.mp (hdisj_one false (Or.inr rfl)) hr hxN
    · exact Set.disjoint_left.mp (hdisj_one false (Or.inl rfl)) hr hxN
  apply Subset.antisymm
  · intro x hx
    rw [frontier, hN_open.interior_eq] at hx
    exact (closure_minimal Set.subset_union_left hNF_closed hx.1).resolve_left hx.2
  · intro x hxF
    rw [frontier, hN_open.interior_eq]
    refine ⟨?_, Set.disjoint_left.mp hF_disj_N hxF⟩
    obtain ⟨r, hr⟩ := mem_iUnion.mp hxF
    have himg_cl : ∀ (pos : Bool) {c : ℂ} (hc : c = 2 ∨ c = -2),
        ctx.psi pos '' rectBoundary c (5 / 4) (5 / 4) ⊆ closure ctx.innerN := by
      rintro pos c hc _ ⟨z, hz, rfl⟩
      have hcont : ContinuousAt (ctx.psi pos) z :=
        (ctx.continuousOn_psi pos z (rectBoundary_hole_sub hc hz)).continuousAt
          (isOpen_rectModelTwo.mem_nhds (rectBoundary_hole_sub hc hz))
      have hsub : ctx.psi pos '' rectModelTwoInner ⊆ ctx.innerN := by
        cases pos
        · exact Set.subset_union_right
        · exact Set.subset_union_right.trans Set.subset_union_left
      exact closure_mono hsub (mem_closure_image hcont (rectBoundary_subset_closure_inner hc hz))
    fin_cases r <;> rw [hrng] at hr <;> dsimp [bdrySet] at hr
    · exact himg_cl true (Or.inr rfl) hr
    · exact himg_cl true (Or.inl rfl) hr
    · exact himg_cl false (Or.inr rfl) hr
    · exact himg_cl false (Or.inl rfl) hr

private lemma outerO_and_NFO_props {f : Fin 4 → C(Circle, HyperbolicSurface g hg)}
    (hrng : ∀ r : Fin 4, Set.range (f r) = ctx.bdrySet r) :
    let R_open := geodesicCollarSet hg hγA hneA ctx.ε ∪ geodesicCollarSet hg hγB hneB ctx.δ
    (∀ r : Fin 4, IsOpen (ctx.outerO r) ∧ IsConnected (ctx.outerO r) ∧ ctx.outerO r ⊆ R_open ∧
      Disjoint (ctx.outerO r) ctx.innerN ∧
      ∀ r' : Fin 4, Disjoint (ctx.outerO r) (Set.range (f r'))) ∧
    Pairwise (fun r₁ r₂ ↦ Disjoint (ctx.outerO r₁) (ctx.outerO r₂)) ∧
    Pairwise (fun r₁ r₂ ↦ Disjoint (Set.range (f r₁)) (Set.range (f r₂))) ∧
    (∀ r : Fin 4, IsOpen (ctx.innerN ∪ Set.range (f r) ∪ ctx.outerO r)) := by
  intro R_open
  have hO_props : ∀ r : Fin 4, IsOpen (ctx.outerO r) ∧ IsConnected (ctx.outerO r) ∧
      ctx.outerO r ⊆ R_open ∧ Disjoint (ctx.outerO r) ctx.innerN ∧
      ∀ r' : Fin 4, Disjoint (ctx.outerO r) (Set.range (f r')) := by
    have hO_one : ∀ (pos : Bool) {c : ℂ} (hc : c = 2 ∨ c = -2),
        IsOpen (ctx.psi pos '' rectModelTwoCollar c) ∧
        IsConnected (ctx.psi pos '' rectModelTwoCollar c) ∧
        ctx.psi pos '' rectModelTwoCollar c ⊆ R_open ∧
        Disjoint (ctx.psi pos '' rectModelTwoCollar c) ctx.innerN ∧
        ∀ r' : Fin 4, Disjoint (ctx.psi pos '' rectModelTwoCollar c) (Set.range (f r')) := by
      intro pos c hc
      have hsubM := rectCollar_hole_sub hc
      have hopen := ctx.psi_isOpen_of_sub pos hsubM (isOpen_rectModelTwoCollar _)
      have hconn : IsConnected (ctx.psi pos '' rectModelTwoCollar c) :=
        (isConnected_rectModelTwoCollar _).image _ ((ctx.continuousOn_psi pos).mono hsubM)
      have hsubR : ctx.psi pos '' rectModelTwoCollar c ⊆ R_open := by
        rintro _ ⟨z, hz, rfl⟩; dsimp only [R_open]; rw [← ctx.union_psi_eq]; cases pos
        · exact Or.inr ⟨z, hsubM hz, rfl⟩
        · exact Or.inl (Or.inr ⟨z, hsubM hz, rfl⟩)
      have hdisj_in : Disjoint (rectModelTwoCollar c) rectModelTwoInner :=
        Set.disjoint_left.mpr fun z hz1 hz2 ↦ by
          have ho := mem_rectOpen_iff.mp hz1.1
          rcases hc with rfl | rfl
          · exact hz2.2 (Or.inr (mem_rectClosed_iff.mpr ⟨ho.1.le, ho.2.le⟩))
          · exact hz2.2 (Or.inl (mem_rectClosed_iff.mpr ⟨ho.1.le, ho.2.le⟩))
      have hdisj_bd : ∀ {c' : ℂ}, c' = 2 ∨ c' = -2 →
          Disjoint (rectModelTwoCollar c) (rectBoundary c' (5 / 4) (5 / 4)) := by
        intro c' hc'; refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
        have ho := mem_rectOpen_iff.mp hz1.1; have hm := mem_rectBoundary_iff.mp hz2
        rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl <;>
          simp only [Complex.re_ofNat, Complex.im_ofNat, neg_re, neg_im, neg_zero,
            sub_zero] at ho hm
        · have := max_lt ((div_lt_one (by norm_num)).mpr ho.1) ((div_lt_one (by norm_num)).mpr ho.2)
          linarith
        · have hx := abs_le.mp ((div_le_one (by norm_num)).mp ((le_max_left _ _).trans hm.le))
          have hr := abs_lt.mp ho.1; linarith [hr.1, hx.2]
        · have hx := abs_le.mp ((div_le_one (by norm_num)).mp ((le_max_left _ _).trans hm.le))
          have hr := abs_lt.mp ho.1; linarith [hr.2, hx.1]
        · have := max_lt ((div_lt_one (by norm_num)).mpr ho.1) ((div_lt_one (by norm_num)).mpr ho.2)
          linarith
      refine ⟨hopen, hconn, hsubR, Set.disjoint_left.mpr fun x hxO hxN ↦ ?_, fun r' ↦ ?_⟩
      · rcases hxN with (hxA | hx1) | hx2
        · exact Set.disjoint_left.mp (ctx.disjoint_psi_A pos) (Set.image_mono hsubM hxO) hxA
        · cases pos
          · exact Set.disjoint_left.mp ctx.disjoint_psi_true_false.symm
              (Set.image_mono hsubM hxO) (Set.image_mono rectModelTwoInner_sub hx1)
          · exact Set.disjoint_left.mp
              (ctx.disj_psi_plane hsubM rectModelTwoInner_sub hdisj_in true) hxO hx1
        · cases pos
          · exact Set.disjoint_left.mp
              (ctx.disj_psi_plane hsubM rectModelTwoInner_sub hdisj_in false) hxO hx2
          · exact Set.disjoint_left.mp ctx.disjoint_psi_true_false
              (Set.image_mono hsubM hxO) (Set.image_mono rectModelTwoInner_sub hx2)
      · have hF : ∀ (pos' : Bool) {c' : ℂ} (hc' : c' = 2 ∨ c' = -2),
            Disjoint (ctx.psi pos '' rectModelTwoCollar c)
              (ctx.psi pos' '' rectBoundary c' (5 / 4) (5 / 4)) := fun pos' {_} hc' ↦ by
          cases pos <;> cases pos'
          · exact ctx.disj_psi_plane hsubM (rectBoundary_hole_sub hc') (hdisj_bd hc') false
          · exact ctx.disjoint_psi_true_false.symm.mono (Set.image_mono hsubM)
              (Set.image_mono (rectBoundary_hole_sub hc'))
          · exact ctx.disjoint_psi_true_false.mono (Set.image_mono hsubM)
              (Set.image_mono (rectBoundary_hole_sub hc'))
          · exact ctx.disj_psi_plane hsubM (rectBoundary_hole_sub hc') (hdisj_bd hc') true
        fin_cases r' <;> rw [hrng] <;> dsimp [bdrySet]
        · exact hF true (Or.inr rfl)
        · exact hF true (Or.inl rfl)
        · exact hF false (Or.inr rfl)
        · exact hF false (Or.inl rfl)
    intro r; fin_cases r <;> dsimp [outerO]
    · exact hO_one true (Or.inr rfl)
    · exact hO_one true (Or.inl rfl)
    · exact hO_one false (Or.inr rfl)
    · exact hO_one false (Or.inl rfl)
  have hcol_disj_lr : Disjoint (rectModelTwoCollar (-2)) (rectModelTwoCollar 2) :=
    Set.disjoint_left.mpr fun z h1 h2 ↦ by
      have ho1 := mem_rectOpen_iff.mp h1.1; have ho2 := mem_rectOpen_iff.mp h2.1
      simp only [neg_re, Complex.re_ofNat] at ho1 ho2
      have r1 := abs_lt.mp ho1.1; have r2 := abs_lt.mp ho2.1; linarith
  have hbd_disj_lr :
      Disjoint (rectBoundary (-2) (5 / 4) (5 / 4)) (rectBoundary 2 (5 / 4) (5 / 4)) :=
    Set.disjoint_left.mpr fun z h1 h2 ↦ by
      have hx1 := abs_le.mp ((div_le_one (by norm_num)).mp
        ((le_max_left _ _).trans (mem_rectBoundary_iff.mp h1).le))
      have hx2 := abs_le.mp ((div_le_one (by norm_num)).mp
        ((le_max_left _ _).trans (mem_rectBoundary_iff.mp h2).le))
      simp only [neg_re, Complex.re_ofNat] at hx1 hx2; linarith [hx1.2, hx2.1]
  have hpair4 : ∀ {U₁ U₂ : Set ℂ}, U₁ ⊆ rectModelTwo → U₂ ⊆ rectModelTwo → Disjoint U₁ U₂ →
      Pairwise (fun r₁ r₂ : Fin 4 ↦ Disjoint
        (![ctx.psi true '' U₁, ctx.psi true '' U₂, ctx.psi false '' U₁, ctx.psi false '' U₂] r₁)
        (![ctx.psi true '' U₁, ctx.psi true '' U₂, ctx.psi false '' U₁, ctx.psi false '' U₂] r₂)) :=
    by
      intro U₁ U₂ h1 h2 h12 r₁ r₂ hne
      fin_cases r₁ <;> fin_cases r₂ <;> first
        | exact absurd rfl hne
        | exact ctx.disj_psi_plane h1 h2 h12 _
        | exact ctx.disj_psi_plane h2 h1 h12.symm _
        | exact ctx.disjoint_psi_true_false.mono (Set.image_mono (by first | exact h1 | exact h2))
            (Set.image_mono (by first | exact h1 | exact h2))
        | exact ctx.disjoint_psi_true_false.symm.mono
            (Set.image_mono (by first | exact h1 | exact h2))
            (Set.image_mono (by first | exact h1 | exact h2))
  have hO_pair : Pairwise (fun r₁ r₂ ↦ Disjoint (ctx.outerO r₁) (ctx.outerO r₂)) :=
    hpair4 (rectCollar_hole_sub (Or.inr rfl)) (rectCollar_hole_sub (Or.inl rfl)) hcol_disj_lr
  have hF_pair : Pairwise (fun r₁ r₂ ↦ Disjoint (Set.range (f r₁)) (Set.range (f r₂))) := by
    intro r₁ r₂ hne; rw [hrng, hrng]
    exact hpair4 (rectBoundary_hole_sub (Or.inr rfl)) (rectBoundary_hole_sub (Or.inl rfl))
      hbd_disj_lr hne
  have hNFO_open : ∀ r : Fin 4, IsOpen (ctx.innerN ∪ Set.range (f r) ∪ ctx.outerO r) := by
    have hone : ∀ (pos : Bool) {c c' : ℂ}, (c = -2 ∧ c' = 2) ∨ (c = 2 ∧ c' = -2) →
        IsOpen (ctx.innerN ∪ ctx.psi pos '' rectBoundary c (5 / 4) (5 / 4) ∪
          ctx.psi pos '' rectModelTwoCollar c) := by
      intro pos c c' hcc'
      let V : Set ℂ := rectModelTwo \ rectClosed c' (5 / 4) (5 / 4)
      have hV_open : IsOpen (ctx.psi pos '' V) :=
        ctx.psi_isOpen_of_sub pos Set.sdiff_subset
          (isOpen_rectModelTwo.sdiff (isClosed_rectClosed c' (by norm_num) (by norm_num)))
      have hnot_other : ∀ {z : ℂ}, |z.re - c.re| ≤ 5 / 4 → z ∉ rectClosed c' (5 / 4) (5 / 4) := by
        intro z hz hcl; rw [mem_rectClosed_iff] at hcl
        rcases hcc' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp only [Complex.re_ofNat, neg_re] at hz hcl <;>
          have r1 := abs_le.mp hz <;> have r2 := abs_le.mp hcl.1 <;> linarith
      have heq_V : ctx.innerN ∪ ctx.psi pos '' rectBoundary c (5 / 4) (5 / 4) ∪
          ctx.psi pos '' rectModelTwoCollar c = ctx.innerN ∪ ctx.psi pos '' V := by
        apply Subset.antisymm
        · rintro x ((hxN | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩)
          · exact Or.inl hxN
          · have hc : c = 2 ∨ c = -2 := hcc'.elim (fun h ↦ Or.inr h.1) (fun h ↦ Or.inl h.1)
            have hle := (div_le_one (by norm_num)).mp
              ((le_max_left _ _).trans (mem_rectBoundary_iff.mp hz).le)
            exact Or.inr ⟨z, ⟨rectBoundary_hole_sub hc hz, hnot_other hle⟩, rfl⟩
          · have hc : c = 2 ∨ c = -2 := hcc'.elim (fun h ↦ Or.inr h.1) (fun h ↦ Or.inl h.1)
            exact Or.inr ⟨z, ⟨rectCollar_hole_sub hc hz,
              hnot_other (mem_rectOpen_iff.mp hz.1).1.le⟩, rfl⟩
        · rintro x (hxN | ⟨z, ⟨hzM, hnot⟩, rfl⟩)
          · exact Or.inl (Or.inl hxN)
          · rw [rectModelTwo_partition] at hzM
            have hbd_cl' : ∀ {d : ℂ},
                rectBoundary d (5 / 4) (5 / 4) ⊆ rectClosed d (5 / 4) (5 / 4) := by
              intro d w hw
              have hm := mem_rectBoundary_iff.mp hw
              exact mem_rectClosed_iff.mpr
                ⟨(div_le_one (by norm_num)).mp ((le_max_left _ _).trans hm.le),
                 (div_le_one (by norm_num)).mp ((le_max_right _ _).trans hm.le)⟩
            have hcol_cl' : ∀ {d : ℂ}, rectModelTwoCollar d ⊆ rectClosed d (5 / 4) (5 / 4) := by
              intro d w hw
              have ho := mem_rectOpen_iff.mp hw.1
              exact mem_rectClosed_iff.mpr ⟨ho.1.le, ho.2.le⟩
            have hInN : z ∈ rectModelTwoInner → ctx.psi pos z ∈ ctx.innerN := fun h ↦ by
              cases pos
              · exact Or.inr ⟨z, h, rfl⟩
              · exact Or.inl (Or.inr ⟨z, h, rfl⟩)
            rcases hcc' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              rcases hzM with ((((h1 | h2) | h3) | h4) | h5)
            · exact Or.inl (Or.inl (hInN h1))
            · exact Or.inl (Or.inr ⟨z, h2, rfl⟩)
            · exact absurd (hbd_cl' h3) hnot
            · exact Or.inr ⟨z, h4, rfl⟩
            · exact absurd (hcol_cl' h5) hnot
            · exact Or.inl (Or.inl (hInN h1))
            · exact absurd (hbd_cl' h2) hnot
            · exact Or.inl (Or.inr ⟨z, h3, rfl⟩)
            · exact absurd (hcol_cl' h4) hnot
            · exact Or.inr ⟨z, h5, rfl⟩
      rw [heq_V]; exact ctx.innerN_props.1.union hV_open
    intro r; fin_cases r <;> rw [hrng] <;> dsimp [bdrySet, outerO]
    · exact hone true (Or.inl ⟨rfl, rfl⟩)
    · exact hone true (Or.inr ⟨rfl, rfl⟩)
    · exact hone false (Or.inl ⟨rfl, rfl⟩)
    · exact hone false (Or.inr ⟨rfl, rfl⟩)
  exact ⟨hO_props, hO_pair, hF_pair, hNFO_open⟩

private lemma essential_classify_and_split {f : Fin 4 → C(Circle, HyperbolicSurface g hg)}
    (hrng : ∀ r : Fin 4, Set.range (f r) = ctx.bdrySet r) :
    let R_open := geodesicCollarSet hg hγA hneA ctx.ε ∪ geodesicCollarSet hg hγB hneB ctx.δ
    let A := closedGeodesicSet hg γA hγA hneA
    (∀ D : Set (HyperbolicSurface g hg), IsEssentialSimpleClosedCurve D → D ⊆ R_open \ A →
      IsAmbientlyIsotopicSet D A ∨ ∃ r : Fin 4, IsAmbientlyIsotopicSet D (Set.range (f r))) ∧
    (∃ (W : Bool → Set (HyperbolicSurface g hg)) (η : ℝ),
      0 < η ∧ IsOpen (W true) ∧ IsOpen (W false) ∧ Disjoint (W true) (W false) ∧
      R_open \ A = W true ∪ W false ∧ ctx.outerO 0 ∪ ctx.outerO 1 ⊆ W true ∧
      ctx.outerO 2 ∪ ctx.outerO 3 ⊆ W false ∧
      (∀ z : ℍ, 0 < geodesicCoordR ctx.hA z → geodesicCoordR ctx.hA z < η →
        hyperbolicSurfaceProj g hg z ∈ W true) ∧
      (∀ z : ℍ, -η < geodesicCoordR ctx.hA z → geodesicCoordR ctx.hA z < 0 →
        hyperbolicSurfaceProj g hg z ∈ W false)) := by
  intro R_open A
  have hdiff_eq : R_open \ A = ctx.psi true '' rectModelTwo ∪ ctx.psi false '' rectModelTwo := by
    dsimp only [R_open, A]; rw [← ctx.union_psi_eq]; ext x; constructor
    · rintro ⟨(hxA | hx1) | hx2, hnotA⟩
      · exact absurd hxA hnotA
      · exact Or.inl hx1
      · exact Or.inr hx2
    · rintro (hx1 | hx2)
      · exact ⟨Or.inl (Or.inr hx1), Set.disjoint_left.mp (ctx.disjoint_psi_A true) hx1⟩
      · exact ⟨Or.inr hx2, Set.disjoint_left.mp (ctx.disjoint_psi_A false) hx2⟩
  have hW_open : ∀ pos : Bool, IsOpen (ctx.psi pos '' rectModelTwo) := fun pos ↦
    ctx.psi_isOpen_of_sub pos Subset.rfl isOpen_rectModelTwo
  have hess : ∀ D : Set (HyperbolicSurface g hg), IsEssentialSimpleClosedCurve D → D ⊆ R_open \ A →
      IsAmbientlyIsotopicSet D A ∨ ∃ r : Fin 4, IsAmbientlyIsotopicSet D (Set.range (f r)) := by
    intro D hD hD_sub
    have hD_conn : IsConnected D := by
      obtain ⟨e⟩ := hD.1
      have h := isConnected_univ.image (fun u ↦ (e u : HyperbolicSurface g hg))
        (continuous_subtype_val.comp e.continuous).continuousOn
      rwa [show (fun u ↦ (e u : HyperbolicSurface g hg)) '' Set.univ = D by
        ext x; exact ⟨fun ⟨u, _, hu⟩ ↦ hu ▸ (e u).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, trivial, by simp⟩⟩]
        at h
    have hD_side : D ⊆ ctx.psi true '' rectModelTwo ∨ D ⊆ ctx.psi false '' rectModelTwo := by
      rw [hdiff_eq] at hD_sub
      by_cases h1 : (D ∩ ctx.psi true '' rectModelTwo).Nonempty
      · left; intro x hx; by_contra h2
        have hsep := hD_conn.isPreconnected _ _ (hW_open true) (hW_open false) hD_sub h1
          ⟨x, hx, (hD_sub hx).resolve_left h2⟩
        obtain ⟨y, _, hy1, hy2⟩ := hsep
        exact Set.disjoint_left.mp ctx.disjoint_psi_true_false hy1 hy2
      · right; intro x hx; exact (hD_sub hx).resolve_left fun hx1 ↦ h1 ⟨x, hx, hx1⟩
    have hclassify : ∀ pos : Bool, D ⊆ ctx.psi pos '' rectModelTwo →
        IsAmbientlyIsotopicSet D (ctx.psi pos '' rectBoundary (-2) (5 / 4) (5 / 4)) ∨
        IsAmbientlyIsotopicSet D (ctx.psi pos '' rectBoundary 2 (5 / 4) (5 / 4)) ∨
        IsAmbientlyIsotopicSet D A := fun pos hsub ↦ by
      have hJout_sub : rectBoundary 0 (9 / 2) (3 / 2) ⊆ rectModelTwo := fun z hz ↦ by
        have hm := mem_rectBoundary_iff.mp hz; simp only [zero_re, zero_im, sub_zero] at hm
        have hsc : rectScale z = 3 / 2 := by
          rw [rectScale_def]
          have h1 : (2 / 3) * max (|z.re| / 3) |z.im| = 1 := by
            rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2 / 3)]
            convert hm using 2 <;> ring
          linarith
        exact mem_rectModelTwo_of_scale_Ioo (by linarith) (by linarith)
      have hdisj_LR : Disjoint (filledHull (rectBoundary (-2) (5 / 4) (5 / 4)))
          (filledHull (rectBoundary 2 (5 / 4) (5 / 4))) := by
        rw [filledHull_rectBoundary (-2) (by norm_num) (by norm_num),
          filledHull_rectBoundary 2 (by norm_num) (by norm_num)]
        exact Set.disjoint_left.mpr fun z h1 h2 ↦ by
          rw [mem_rectClosed_iff] at h1 h2; simp only [neg_re, Complex.re_ofNat] at h1 h2
          have r1 := abs_le.mp h1.1; have r2 := abs_le.mp h2.1; linarith
      have hfh_sub : ∀ c : ℂ, filledHull (rectBoundary c 1 1) ⊆
          filledHull (rectBoundary c (5 / 4) (5 / 4)) := fun c z hz ↦ by
        rw [filledHull_rectBoundary c (by norm_num) (by norm_num)] at hz ⊢
        rw [mem_rectClosed_iff] at hz ⊢; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have henc : ∀ {c₁ c₂ : ℂ} {a₁ b₁ a₂ b₂ : ℝ}, 0 < a₁ → 0 < b₁ → 0 < a₂ → 0 < b₂ →
          |c₁.re - c₂.re| + a₁ < a₂ → |c₁.im - c₂.im| + b₁ < b₂ →
          JordanStrictlyEncloses (rectBoundary c₁ a₁ b₁) (rectBoundary c₂ a₂ b₂) :=
        fun ha₁ hb₁ ha₂ hb₂ hre him ↦
          jordanStrictlyEncloses_rectBoundary ha₂ hb₂
            (rectBoundary_subset_rectOpen ha₁ hb₁ hre him)
      have htri := planarThreeHole_openEmbedding_essentialCurve_eq
        (isJordanCurve_rectBoundary (-2) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1))
        (isJordanCurve_rectBoundary 2 (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1))
        (isJordanCurve_rectBoundary 0 (by norm_num : (0 : ℝ) < 6) (by norm_num : (0 : ℝ) < 2))
        (isJordanCurve_rectBoundary (-2) (by norm_num : (0 : ℝ) < 5 / 4)
          (by norm_num : (0 : ℝ) < 5 / 4))
        (isJordanCurve_rectBoundary 2 (by norm_num : (0 : ℝ) < 5 / 4)
          (by norm_num : (0 : ℝ) < 5 / 4))
        (isJordanCurve_rectBoundary 0 (by norm_num : (0 : ℝ) < 9 / 2)
          (by norm_num : (0 : ℝ) < 3 / 2))
        (by rw [← rectModelTwo_eq_threeHole]; exact rectBoundary_hole_sub (Or.inr rfl))
        (henc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by simp; norm_num) (by simp; norm_num))
        (hdisj_LR.symm.mono_left (hfh_sub 2))
        (by rw [← rectModelTwo_eq_threeHole]; exact rectBoundary_hole_sub (Or.inl rfl))
        (henc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by simp; norm_num) (by simp; norm_num))
        (hdisj_LR.mono_left (hfh_sub (-2)))
        (by rw [← rectModelTwo_eq_threeHole]; exact hJout_sub)
        (henc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by simp; norm_num) (by simp; norm_num))
        (henc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by simp; norm_num) (by simp; norm_num))
        (rectModelTwo_eq_threeHole ▸ ctx.isOpenEmbedding_psi pos) hD
        (by rw [← rectModelTwo_eq_threeHole]; exact hsub)
      exact htri.imp id (Or.imp id fun h ↦ h.trans (ctx.isAmbientlyIsotopicSet_psi_Jout pos))
    rcases hD_side with hT | hF
    · rcases hclassify true hT with h1 | h2 | h3
      · exact Or.inr ⟨0, by rw [hrng]; exact h1⟩
      · exact Or.inr ⟨1, by rw [hrng]; exact h2⟩
      · exact Or.inl h3
    · rcases hclassify false hF with h1 | h2 | h3
      · exact Or.inr ⟨2, by rw [hrng]; exact h1⟩
      · exact Or.inr ⟨3, by rw [hrng]; exact h2⟩
      · exact Or.inl h3
  have hside_hit : ∀ (pos : Bool) (w : ℍ),
      (if pos then 0 < geodesicCoordR ctx.hA w ∧ geodesicCoordR ctx.hA w < ctx.ε
       else -ctx.ε < geodesicCoordR ctx.hA w ∧ geodesicCoordR ctx.hA w < 0) →
      hyperbolicSurfaceProj g hg w ∈ ctx.psi pos '' rectModelTwo := by
    intro pos w hr_int
    set r := geodesicCoordR ctx.hA w
    have hℓA := hyperbolicTranslationLength_pos g hg γA hγA hneA
    have hr_le2 : |r| ≤ 2 * ctx.ε := by
      cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte] at hr_int <;>
        rw [abs_le] <;> exact ⟨by linarith [ctx.hε], by linarith [ctx.hε]⟩
    let s_w := 2 - (if pos then 1 else -1) * r / ctx.ε
    have hs1 : 1 < s_w := by
      dsimp [s_w]; cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte] at hr_int ⊢
      · have : -1 < r / ctx.ε := (lt_div_iff₀ ctx.hε).mpr (by linarith [hr_int.1])
        rw [neg_one_mul, neg_div]; linarith
      · have : r / ctx.ε < 1 := (div_lt_one ctx.hε).mpr hr_int.2
        rw [one_mul]; linarith
    have hs2 : s_w < 2 := by
      dsimp [s_w]; cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte] at hr_int ⊢
      · rw [neg_one_mul, neg_div]; linarith [div_neg_of_neg_of_pos hr_int.2 ctx.hε]
      · rw [one_mul]; linarith [div_pos hr_int.1 ctx.hε]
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
    have hz : z ∈ rectModelTwo := mem_rectModelTwo_of_scale_Ioo (by linarith) (by linarith)
    refine ⟨z, hz, ?_⟩
    rw [ctx.psi_eq_outer_of_scale_ge_one pos hz (by rw [hsc]; exact hs1.le), hsc]
    have hr_z : ctx.rVal pos z = r := by
      rw [rVal_def, hsc]; dsimp [s_w]; cases pos <;> simp <;> field_simp [ctx.hε.ne']
    have hsne : s_w ≠ 0 := by linarith
    rw [hr_z, show z.re / s_w = u.re by dsimp [z]; field_simp [hsne],
      show z.im / s_w = u.im by dsimp [z]; field_simp [hsne], hu_eq,
      geodesicCoordInv_add_zpow hg hγA hneA m, geodesicCoordInv_geodesicCoord]
    exact hyperbolicSurfaceProj_smul g hg ⟨γA ^ m, Subgroup.zpow_mem _ hγA m⟩ w
  refine ⟨hess, fun pos ↦ ctx.psi pos '' rectModelTwo, ctx.ε, ctx.hε, hW_open true, hW_open false,
    ctx.disjoint_psi_true_false, hdiff_eq, ?_, ?_,
    fun z h1 h2 ↦ hside_hit true z ⟨h1, h2⟩, fun z h1 h2 ↦ hside_hit false z ⟨h1, h2⟩⟩
  · exact Set.union_subset (Set.image_mono (rectCollar_hole_sub (Or.inr rfl)))
      (Set.image_mono (rectCollar_hole_sub (Or.inl rfl)))
  · exact Set.union_subset (Set.image_mono (rectCollar_hole_sub (Or.inr rfl)))
      (Set.image_mono (rectCollar_hole_sub (Or.inl rfl)))

private lemma exists_boundary_curves_and_part :
    let R_open := geodesicCollarSet hg hγA hneA ctx.ε ∪ geodesicCollarSet hg hγB hneB ctx.δ
    let A := closedGeodesicSet hg γA hγA hneA
    let B := closedGeodesicSet hg γB hγB hneB
    let γ : Fin 4 → hyperbolicSurfaceGroup g hg :=
      ![⟨γA * δ₁ * δ₂⁻¹, Subgroup.mul_mem _ (Subgroup.mul_mem _ hγA ctx.hδ₁)
          (Subgroup.inv_mem _ ctx.hδ₂)⟩,
        ⟨δ₂ * δ₁⁻¹, Subgroup.mul_mem _ ctx.hδ₂ (Subgroup.inv_mem _ ctx.hδ₁)⟩,
        ⟨γA * δ₁ * γB⁻¹ * δ₂⁻¹, Subgroup.mul_mem _
          (Subgroup.mul_mem _ (Subgroup.mul_mem _ hγA ctx.hδ₁) (Subgroup.inv_mem _ hγB))
          (Subgroup.inv_mem _ ctx.hδ₂)⟩,
        ⟨δ₂ * γB * δ₁⁻¹, Subgroup.mul_mem _ (Subgroup.mul_mem _ ctx.hδ₂ hγB)
          (Subgroup.inv_mem _ ctx.hδ₁)⟩]
    ∃ (f : Fin 4 → C(Circle, HyperbolicSurface g hg)) (c : Fin 4 → C(ℝ, ℍ)),
      (∀ r : Fin 4, Set.range (f r) = ctx.bdrySet r) ∧
      (∀ r : Fin 4, ((γ r : PSL(2, ℝ)) ≠ 1) ∧ Function.Injective (f r) ∧
        (∀ t : ℝ, hyperbolicSurfaceProj g hg (c r t) = f r (Circle.exp (2 * Real.pi * t))) ∧
        (∀ t : ℝ, c r (t + 1) = γ r • c r t) ∧
        Set.range (f r) ⊆ R_open ∧ Disjoint (Set.range (f r)) (A ∪ B)) ∧
      R_open = ctx.innerN ∪ (⋃ r, Set.range (f r)) ∪ (⋃ r, ctx.outerO r) := by
  intro R_open A B γ
  obtain ⟨c0, f0, hne0, hinj0, hpr0, hpe0, hrng0⟩ := ctx.exists_boundary_curve_J1 true
  obtain ⟨c1, f1, hne1, hinj1, hpr1, hpe1, hrng1⟩ := ctx.exists_boundary_curve_J2 true
  obtain ⟨c2, f2, hne2, hinj2, hpr2, hpe2, hrng2⟩ := ctx.exists_boundary_curve_J1 false
  obtain ⟨c3, f3, hne3, hinj3, hpr3, hpe3, hrng3⟩ := ctx.exists_boundary_curve_J2 false
  let f : Fin 4 → C(Circle, HyperbolicSurface g hg) := ![f0, f1, f2, f3]
  let c : Fin 4 → C(ℝ, ℍ) := ![c0, c1, c2, c3]
  have hrng : ∀ r : Fin 4, Set.range (f r) = ctx.bdrySet r := fun r ↦ by
    fin_cases r <;> dsimp [f, bdrySet] <;> assumption
  have hre_ne_hole : ∀ {d : ℂ}, d = 2 ∨ d = -2 →
      ∀ z ∈ rectBoundary d (5 / 4) (5 / 4), z.re ≠ 0 := fun {d} hd z hz h0 ↦ by
    have hx := abs_le.mp ((div_le_one (by norm_num)).mp
      ((le_max_left _ _).trans (mem_rectBoundary_iff.mp hz).le))
    rcases hd with rfl | rfl <;>
      simp only [Complex.re_ofNat, neg_re, h0] at hx <;> norm_num at hx
  have hf_props : ∀ r : Fin 4, ((γ r : PSL(2, ℝ)) ≠ 1) ∧ Function.Injective (f r) ∧
      (∀ t : ℝ, hyperbolicSurfaceProj g hg (c r t) = f r (Circle.exp (2 * Real.pi * t))) ∧
      (∀ t : ℝ, c r (t + 1) = γ r • c r t) ∧
      Set.range (f r) ⊆ R_open ∧ Disjoint (Set.range (f r)) (A ∪ B) := fun r ↦ by
    have hdisjAB : ∀ (pos : Bool) {d : ℂ} (hd : d = 2 ∨ d = -2),
        ctx.psi pos '' rectBoundary d (5 / 4) (5 / 4) ⊆ R_open ∧
        Disjoint (ctx.psi pos '' rectBoundary d (5 / 4) (5 / 4)) (A ∪ B) := fun pos d hd ↦
      ⟨by rintro _ ⟨z, hz, rfl⟩; dsimp only [R_open]; rw [← ctx.union_psi_eq]; cases pos
          · exact Or.inr ⟨z, rectBoundary_hole_sub hd hz, rfl⟩
          · exact Or.inl (Or.inr ⟨z, rectBoundary_hole_sub hd hz, rfl⟩),
       Set.disjoint_left.mpr (by
         rintro _ ⟨z, hz, rfl⟩ (hxA | hxB)
         · exact Set.disjoint_left.mp (ctx.disjoint_psi_A pos)
             ⟨z, rectBoundary_hole_sub hd hz, rfl⟩ hxA
         · exact ctx.psi_notMem_B_of_re_ne_zero pos (rectBoundary_hole_sub hd hz)
             (hre_ne_hole hd z hz) hxB)⟩
    fin_cases r
    · exact ⟨hne0, hinj0, hpr0, hpe0, hrng0 ▸ (hdisjAB true (Or.inr rfl)).1,
        hrng0 ▸ (hdisjAB true (Or.inr rfl)).2⟩
    · exact ⟨hne1, hinj1, hpr1, hpe1, hrng1 ▸ (hdisjAB true (Or.inl rfl)).1,
        hrng1 ▸ (hdisjAB true (Or.inl rfl)).2⟩
    · exact ⟨hne2, hinj2, hpr2, hpe2, hrng2 ▸ (hdisjAB false (Or.inr rfl)).1,
        hrng2 ▸ (hdisjAB false (Or.inr rfl)).2⟩
    · exact ⟨hne3, hinj3, hpr3, hpe3, hrng3 ▸ (hdisjAB false (Or.inl rfl)).1,
        hrng3 ▸ (hdisjAB false (Or.inl rfl)).2⟩
  refine ⟨f, c, hrng, hf_props, Subset.antisymm ?_ ?_⟩
  · intro x hx; dsimp only [R_open] at hx; rw [← ctx.union_psi_eq] at hx
    rcases hx with (hxA | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl hxA)))
    · rw [rectModelTwo_partition] at hz; rcases hz with ((((h1 | h2) | h3) | h4) | h5)
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨z, h1, rfl⟩)))
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨0, by rw [hrng]; exact ⟨z, h2, rfl⟩⟩))
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨1, by rw [hrng]; exact ⟨z, h3, rfl⟩⟩))
      · exact Or.inr (mem_iUnion.mpr ⟨0, ⟨z, h4, rfl⟩⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨1, ⟨z, h5, rfl⟩⟩)
    · rw [rectModelTwo_partition] at hz; rcases hz with ((((h1 | h2) | h3) | h4) | h5)
      · exact Or.inl (Or.inl (Or.inr ⟨z, h1, rfl⟩))
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨2, by rw [hrng]; exact ⟨z, h2, rfl⟩⟩))
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨3, by rw [hrng]; exact ⟨z, h3, rfl⟩⟩))
      · exact Or.inr (mem_iUnion.mpr ⟨2, ⟨z, h4, rfl⟩⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨3, ⟨z, h5, rfl⟩⟩)
  · rintro x ((hx | hx) | hx)
    · exact ctx.innerN_props.2.2.2 hx
    · obtain ⟨r, hr⟩ := mem_iUnion.mp hx; exact (hf_props r).2.2.2.2.1 hr
    · obtain ⟨r, hr⟩ := mem_iUnion.mp hx
      exact ((ctx.outerO_and_NFO_props hrng).1 r).2.2.1 hr

end TwoCrossRibbon

/-! ### Section 3: Main Raw Opposite-Sign Ribbon Theorem -/

section MainTheorems

/-- **Raw opposite-sign two-crossing ribbon theorem**: given simple closed geodesics `A, B`
meeting at exactly two points of opposite crossing sign and an open neighborhood `U_avoid ⊇ A ∪ B`,
builds a ribbon `R_open ⊆ U_avoid` with inner sub-ribbon `N`, four explicit boundary curves `f r`
with equivariant lifts `c r` and nontrivial deck elements `γ r ≠ 1` (depending only on the
normalized crossing lifts, not on `U_avoid`), outer collars `O r`, open one-sided extensions
`N ∪ Set.range (f r) ∪ O r`, and the two-sided collar split `R_open \ A = W true ∪ W false`. -/
theorem exists_ribbon_inter_eq_two_opposite_raw {g : ℕ} (hg : 2 ≤ g) {γA γB : PSL(2, ℝ)}
    (hγA : γA ∈ hyperbolicSurfaceGroup g hg) (hneA : γA ≠ 1) (hprimA : IsPrimitiveHyp g hg γA)
    (hdisjA : ∀ η ∈ hyperbolicSurfaceGroup g hg,
      η • hyperbolicAxis g hg γA hγA hneA = hyperbolicAxis g hg γA hγA hneA ∨
        Disjoint (η • hyperbolicAxis g hg γA hγA hneA) (hyperbolicAxis g hg γA hγA hneA))
    (hγB : γB ∈ hyperbolicSurfaceGroup g hg) (hneB : γB ≠ 1) (hprimB : IsPrimitiveHyp g hg γB)
    (hdisjB : ∀ η ∈ hyperbolicSurfaceGroup g hg,
      η • hyperbolicAxis g hg γB hγB hneB = hyperbolicAxis g hg γB hγB hneB ∨
        Disjoint (η • hyperbolicAxis g hg γB hγB hneB) (hyperbolicAxis g hg γB hγB hneB))
    {δ₁ δ₂ : PSL(2, ℝ)}
    (hδ₁ : δ₁ ∈ hyperbolicSurfaceGroup g hg) (hδ₂ : δ₂ ∈ hyperbolicSurfaceGroup g hg)
    (hne₁ : Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ≠
      Set.range (geodesicLine (δ₁ * hyperbolicAxisFrame g hg γB hγB hneB)))
    (hint₁ : (Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ∩
      Set.range (geodesicLine (δ₁ * hyperbolicAxisFrame g hg γB hγB hneB))).Nonempty)
    (hne₂ : Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ≠
      Set.range (geodesicLine (δ₂ * hyperbolicAxisFrame g hg γB hγB hneB)))
    (hint₂ : (Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ∩
      Set.range (geodesicLine (δ₂ * hyperbolicAxisFrame g hg γB hγB hneB))).Nonempty)
    (hpos₁ : crossingSign (hyperbolicAxisFrame g hg γA hγA hneA)
      (δ₁ * hyperbolicAxisFrame g hg γB hγB hneB))
    (hneg₂ : ¬ crossingSign (hyperbolicAxisFrame g hg γA hγA hneA)
      (δ₂ * hyperbolicAxisFrame g hg γB hγB hneB))
    (hpx_ne : hyperbolicSurfaceProj g hg
        (crossCoordsHomeo (hyperbolicAxisFrame g hg γA hγA hneA)
          (δ₁ * hyperbolicAxisFrame g hg γB hγB hneB) hne₁ hint₁ (0, 0)) ≠
      hyperbolicSurfaceProj g hg
        (crossCoordsHomeo (hyperbolicAxisFrame g hg γA hγA hneA)
          (δ₂ * hyperbolicAxisFrame g hg γB hγB hneB) hne₂ hint₂ (0, 0)))
    (hcover : closedGeodesicSet hg γA hγA hneA ∩ closedGeodesicSet hg γB hγB hneB ⊆
      {hyperbolicSurfaceProj g hg (crossCoordsHomeo (hyperbolicAxisFrame g hg γA hγA hneA)
          (δ₁ * hyperbolicAxisFrame g hg γB hγB hneB) hne₁ hint₁ (0, 0)),
       hyperbolicSurfaceProj g hg (crossCoordsHomeo (hyperbolicAxisFrame g hg γA hγA hneA)
          (δ₂ * hyperbolicAxisFrame g hg γB hγB hneB) hne₂ hint₂ (0, 0))}) :
    let A := closedGeodesicSet hg γA hγA hneA
    let B := closedGeodesicSet hg γB hγB hneB
    ∃ (γ : Fin 4 → hyperbolicSurfaceGroup g hg), (∀ r : Fin 4, (γ r : PSL(2, ℝ)) ≠ 1) ∧
      ∀ {U_avoid : Set (HyperbolicSurface g hg)}, IsOpen U_avoid → A ∪ B ⊆ U_avoid →
        ∃ (R_open N : Set (HyperbolicSurface g hg))
          (f : Fin 4 → C(Circle, HyperbolicSurface g hg))
          (c : Fin 4 → C(ℝ, ℍ))
          (O : Fin 4 → Set (HyperbolicSurface g hg)),
          IsOpen R_open ∧ R_open ⊆ U_avoid ∧
          IsOpen N ∧ IsConnected N ∧ A ∪ B ⊆ N ∧ N ⊆ R_open ∧
          (∀ r : Fin 4, Function.Injective (f r) ∧
            (∀ t : ℝ, hyperbolicSurfaceProj g hg (c r t) = f r (Circle.exp (2 * Real.pi * t))) ∧
            (∀ t : ℝ, c r (t + 1) = γ r • c r t) ∧
            Set.range (f r) ⊆ R_open ∧ Disjoint (Set.range (f r)) (A ∪ B)) ∧
          frontier N = ⋃ r : Fin 4, Set.range (f r) ∧
          (∀ r : Fin 4, IsOpen (O r) ∧ IsConnected (O r) ∧ O r ⊆ R_open ∧
            Disjoint (O r) N ∧ ∀ r' : Fin 4, Disjoint (O r) (Set.range (f r'))) ∧
          Pairwise (fun r₁ r₂ ↦ Disjoint (O r₁) (O r₂)) ∧
          Pairwise (fun r₁ r₂ ↦ Disjoint (Set.range (f r₁)) (Set.range (f r₂))) ∧
          R_open = N ∪ (⋃ r : Fin 4, Set.range (f r)) ∪ (⋃ r : Fin 4, O r) ∧
          (∀ D : Set (HyperbolicSurface g hg), IsEssentialSimpleClosedCurve D → D ⊆ R_open \ A →
            IsAmbientlyIsotopicSet D A ∨
              ∃ r : Fin 4, IsAmbientlyIsotopicSet D (Set.range (f r))) ∧
          (∀ r : Fin 4, IsOpen (N ∪ Set.range (f r) ∪ O r)) ∧
          (∃ (W : Bool → Set (HyperbolicSurface g hg)) (η : ℝ),
            0 < η ∧ IsOpen (W true) ∧ IsOpen (W false) ∧ Disjoint (W true) (W false) ∧
            R_open \ A = W true ∪ W false ∧ O 0 ∪ O 1 ⊆ W true ∧ O 2 ∪ O 3 ⊆ W false ∧
            (∀ z : ℍ, 0 < geodesicCoordR (hyperbolicAxisFrame g hg γA hγA hneA) z →
              geodesicCoordR (hyperbolicAxisFrame g hg γA hγA hneA) z < η →
              hyperbolicSurfaceProj g hg z ∈ W true) ∧
            (∀ z : ℍ, -η < geodesicCoordR (hyperbolicAxisFrame g hg γA hγA hneA) z →
              geodesicCoordR (hyperbolicAxisFrame g hg γA hγA hneA) z < 0 →
              hyperbolicSurfaceProj g hg z ∈ W false)) := by
  intro A B
  obtain ⟨δ₂', hδ₂', hne₂', hint₂', hneg₂', hproj₂', hsA₁₂, hsA₂₁, hsB₁₂, hsB₂₁⟩ :=
    normalize_opposite_crossings hg hγA hneA hγB hneB hδ₁ hδ₂ hne₁ hint₁ hne₂ hint₂ hneg₂ hpx_ne
  let γ : Fin 4 → hyperbolicSurfaceGroup g hg :=
    ![⟨γA * δ₁ * δ₂'⁻¹, Subgroup.mul_mem _ (Subgroup.mul_mem _ hγA hδ₁)
        (Subgroup.inv_mem _ hδ₂')⟩,
      ⟨δ₂' * δ₁⁻¹, Subgroup.mul_mem _ hδ₂' (Subgroup.inv_mem _ hδ₁)⟩,
      ⟨γA * δ₁ * γB⁻¹ * δ₂'⁻¹, Subgroup.mul_mem _
        (Subgroup.mul_mem _ (Subgroup.mul_mem _ hγA hδ₁) (Subgroup.inv_mem _ hγB))
        (Subgroup.inv_mem _ hδ₂')⟩,
      ⟨δ₂' * γB * δ₁⁻¹, Subgroup.mul_mem _ (Subgroup.mul_mem _ hδ₂' hγB)
        (Subgroup.inv_mem _ hδ₁)⟩]
  have hmk : ∀ {U_avoid : Set (HyperbolicSurface g hg)}, IsOpen U_avoid → A ∪ B ⊆ U_avoid →
      Nonempty (TwoCrossRibbon hg hγA hneA hγB hneB U_avoid δ₁ δ₂' hne₁ hint₁ hne₂' hint₂') :=
    fun hU hAB ↦ TwoCrossRibbon.exists_ofNormalized hg hγA hneA hprimA hdisjA hγB hneB hprimB
      hdisjB hU hAB hδ₁ hδ₂' hne₁ hint₁ hne₂' hint₂' hpos₁ hneg₂' (hproj₂'.symm ▸ hpx_ne)
      (hproj₂'.symm ▸ hcover) hsA₁₂ hsA₂₁ hsB₁₂ hsB₂₁
  obtain ⟨ctx₀⟩ := hmk isOpen_univ (Set.subset_univ _)
  obtain ⟨_, _, _, hf₀, _⟩ := ctx₀.exists_boundary_curves_and_part
  refine ⟨γ, fun r ↦ (hf₀ r).1, fun {U_avoid} hU hAB ↦ ?_⟩
  obtain ⟨ctx⟩ := hmk hU hAB
  obtain ⟨f, c, hrng, hf, hpart⟩ := ctx.exists_boundary_curves_and_part
  obtain ⟨hNo, hNc, hAB_N, hNR⟩ := ctx.innerN_props
  obtain ⟨hO, hOp, hFp, hNFO⟩ := ctx.outerO_and_NFO_props hrng
  obtain ⟨hess, hW⟩ := ctx.essential_classify_and_split hrng
  have hR_open :
      IsOpen (geodesicCollarSet hg hγA hneA ctx.ε ∪ geodesicCollarSet hg hγB hneB ctx.δ) :=
    ((isCoveringMap_hyperbolicSurfaceProj g hg).isOpenMap _
      (isOpen_lt (continuous_abs.comp (continuous_snd.comp (geodesicCoordsHomeo ctx.hA).continuous))
        continuous_const)).union
    ((isCoveringMap_hyperbolicSurfaceProj g hg).isOpenMap _
      (isOpen_lt (continuous_abs.comp (continuous_snd.comp (geodesicCoordsHomeo ctx.hB).continuous))
        continuous_const))
  have hR_sub :
      geodesicCollarSet hg hγA hneA ctx.ε ∪ geodesicCollarSet hg hγB hneB ctx.δ ⊆ U_avoid :=
    Set.union_subset
      (fun _ ⟨w, hw, h⟩ ↦ ctx.hUA ⟨w, by
        change |geodesicCoordR ctx.hA w| < ctx.ε at hw
        change |geodesicCoordR ctx.hA w| < 2 * ctx.ε; linarith [hw, ctx.hε], h⟩)
      (fun _ ⟨w, hw, h⟩ ↦ ctx.hUB ⟨w, by
        change |geodesicCoordR ctx.hB w| < ctx.δ at hw
        change |geodesicCoordR ctx.hB w| < 2 * ctx.δ; linarith [hw, ctx.hδ], h⟩)
  exact ⟨_, ctx.innerN, f, c, ctx.outerO, hR_open, hR_sub, hNo, hNc, hAB_N, hNR, fun r ↦ (hf r).2,
    ctx.frontier_innerN hrng, hO, hOp, hFp, hpart, hess, hNFO, hW⟩

end MainTheorems

end TopologicalSpace
