module

public import PaperLib.KnotTheory.Concordance.ConnectedSum.Concordance
public import TauCeti.Analysis.InnerProductSpace.PlaneRotation

import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Inner
import TauCeti.Geometry.Manifold.SmoothIsotopy.Trans

/-!
# Planar Sliding, Cap Superposition, and Smooth-Isotopy Associativity of Connected Sums

Public theory of planar sliding (`PaperLib.SmoothCircleEmbedding.planeSlide`), small-cap
concentration (`PaperLib.SmoothCircleEmbedding.IsCapPosition`), disjoint $m$-cap configurations
(`PaperLib.SmoothCircleEmbedding.IsCapConfiguration`), and cap superposition
(`PaperLib.SmoothCircleEmbedding.capSum`) for knots in the unit sphere of $E$
($\dim_{\mathbb{R}} E = n + 1$) along `TauCeti.SmoothCircleEmbedding.greatCircle ι`
($\iota : \mathbb{C} \hookrightarrow E$), upgrading connected-sum associativity to
`TauCeti.SmoothIsotopic` and `TauCeti.SmoothEmbedding.SmoothAmbientIsotopic`:

Covers planar sliding (`planeSlide`, `planeSlideEquiv`), small-cap concentration (`IsCapPosition`)
via large boosts, disjoint $m$-cap configurations (`IsCapConfiguration`, `capSum`) with pairwise
disjoint arcs/caps and 3-cap decompositions, and smooth-isotopy / ambient-isotopy associativity via
uniform-in-time boost isotopies (`smoothIsotopic_connectedSum_boost`).

## Main declarations

* `PaperLib.SmoothCircleEmbedding.planeSlide`,
  `PaperLib.SmoothCircleEmbedding.planeSlideEquiv`,
  `PaperLib.SmoothCircleEmbedding.smoothIsotopic_planeSlide`,
  `PaperLib.SmoothCircleEmbedding.smoothAmbientIsotopic_planeSlide`,
  `PaperLib.SmoothCircleEmbedding.concordant_planeSlide`,
  `PaperLib.SmoothCircleEmbedding.IsCapPosition`,
  `PaperLib.SmoothCircleEmbedding.IsConnectedSumPosition.eventually_isCapPosition_boost`,
  `PaperLib.SmoothCircleEmbedding.IsCapConfiguration`,
  `PaperLib.SmoothCircleEmbedding.IsCapConfiguration.pairwise_disjoint_arc`,
  `PaperLib.SmoothCircleEmbedding.IsCapConfiguration.pairwise_disjoint_cap`,
  `PaperLib.SmoothCircleEmbedding.capSum`,
  `PaperLib.SmoothCircleEmbedding.smoothIsotopic_capSum`,
  `PaperLib.SmoothCircleEmbedding.smoothAmbientIsotopic_capSum`,
  `PaperLib.SmoothCircleEmbedding.concordant_capSum`,
  `PaperLib.SmoothCircleEmbedding.connectedSum_eq_capSum`,
  `PaperLib.SmoothCircleEmbedding.connectedSum_capSum_eq`,
  `PaperLib.SmoothCircleEmbedding.connectedSum_capSum_eq'`,
  `PaperLib.SmoothCircleEmbedding.smoothIsotopic_connectedSum_boost`,
  `PaperLib.SmoothCircleEmbedding.smoothAmbientIsotopic_connectedSum_boost`,
  `PaperLib.SmoothCircleEmbedding.exists_smoothIsotopic_connectedSum_assoc`,
  `PaperLib.SmoothCircleEmbedding.exists_smoothAmbientIsotopic_connectedSum_assoc`,
  `PaperLib.SmoothCircleEmbedding.exists_concordant_connectedSum_assoc`,
  `PaperLib.SmoothCircleEmbedding.exists_connectedSum_assoc`.

## References

* W. B. R. Lickorish, *An Introduction to Knot Theory*, Graduate Texts in Mathematics **175**,
  Springer-Verlag, New York, 1997, Chapters 1 and 2, `doi:10.1007/978-1-4612-0691-0`,
  ISBN 0-387-98254-X.
* D. Rolfsen, *Knots and Links*, Mathematics Lecture Series **7**, Publish or Perish, 1976,
  ISBN 0-914098-16-0.
* G. Burde and H. Zieschang, *Knots*, 2nd ed., De Gruyter Studies in Mathematics **5**,
  Walter de Gruyter, Berlin, 2003, `doi:10.1515/9783110198034`, ISBN 3-11-017005-1.
-/

public section

noncomputable section

open Metric Module Set Filter Topology Real Manifold
open scoped Manifold ContDiff RealInnerProductSpace

namespace PaperLib.SmoothCircleEmbedding

open TauCeti TauCeti.SmoothCircleEmbedding

attribute [local instance] finrank_real_complex_fact'

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] {ι : ℂ →ₗᵢ[ℝ] E}

private theorem toSmoothAmbientIsotopic {K K' : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}
    (h : SmoothIsotopic K.toContMDiffMap K'.toContMDiffMap) : K.SmoothAmbientIsotopic K' := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  exact SmoothEmbedding.smoothAmbientIsotopic_iff_toContMDiffMap.mpr h.smoothAmbientIsotopic

/-! ### Planar sliding along a great circle -/

section PlaneSlide

variable (ι)

/-- **Planar sliding of a knot along a great circle.** Rotates the ambient sphere by
`ι.planeRotation c` in `ι ℂ` and reparametrizes the source circle by `c⁻¹`. -/
def planeSlide (c : Circle) (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1) :=
  (K.rotate c⁻¹).transDiffeomorph ((ι.planeRotation c).unitSphereDiffeomorph (n := n) (k := n) ∞)

/-- Explicit unfolding formula for `planeSlide`. -/
theorem planeSlide_def (c : Circle) (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    planeSlide ι c K = (K.rotate c⁻¹).transDiffeomorph
      ((ι.planeRotation c).unitSphereDiffeomorph (n := n) (k := n) ∞) := by rfl

/-- Ambient evaluation of `planeSlide ι c K` at `z`. -/
@[simp, grind =]
theorem coe_planeSlide_apply (c : Circle) (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1))
    (z : Circle) : (planeSlide ι c K z : E) = ι.planeRotation c (K (c⁻¹ * z)) := by
  rw [planeSlide_def, SmoothEmbedding.transDiffeomorph_apply,
    LinearIsometryEquiv.coe_unitSphereDiffeomorph_apply, rotate_apply]

/-- Sliding by `1` leaves a knot unchanged. -/
@[simp] theorem planeSlide_one (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    planeSlide ι 1 K = K := SmoothEmbedding.ext fun z ↦ Subtype.ext <| by simp

/-- Sliding by a product `a * b` composes the individual planar slides. -/
@[simp] theorem planeSlide_mul (a b : Circle) (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    planeSlide ι (a * b) K = planeSlide ι a (planeSlide ι b K) :=
  SmoothEmbedding.ext fun z ↦ Subtype.ext <| by
    rw [coe_planeSlide_apply, coe_planeSlide_apply, coe_planeSlide_apply, map_mul,
      LinearIsometryEquiv.coe_mul, Function.comp_apply, mul_inv_rev, mul_assoc]

/-- Planar sliding by `c ∈ S¹` as a self-equivalence of smooth knots with inverse `c⁻¹`. -/
def planeSlideEquiv (c : Circle) :
    SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1) ≃
      SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1) where
  toFun := planeSlide ι c
  invFun := planeSlide ι c⁻¹
  left_inv K := by rw [← planeSlide_mul, inv_mul_cancel, planeSlide_one]
  right_inv K := by rw [← planeSlide_mul, mul_inv_cancel, planeSlide_one]

/-- Explicit unfolding equation for `planeSlideEquiv`. -/
theorem planeSlideEquiv_def (c : Circle) :
    planeSlideEquiv (n := n) ι c = ⟨planeSlide ι c, planeSlide ι c⁻¹,
      fun K ↦ by rw [← planeSlide_mul, inv_mul_cancel, planeSlide_one],
      fun K ↦ by rw [← planeSlide_mul, mul_inv_cancel, planeSlide_one]⟩ := by rfl

/-- Applying `planeSlideEquiv ι c` evaluates `planeSlide ι c`. -/
@[simp, grind =] theorem planeSlideEquiv_apply (c : Circle)
    (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    planeSlideEquiv ι c K = planeSlide ι c K := by rfl

/-- Applying `(planeSlideEquiv ι c).symm` evaluates `planeSlide ι c⁻¹`. -/
@[simp, grind =] theorem planeSlideEquiv_symm_apply (c : Circle)
    (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    (planeSlideEquiv ι c).symm K = planeSlide ι c⁻¹ K := by rfl

/-- At `1 ∈ S¹`, `planeSlideEquiv` is the identity equivalence. -/
@[simp] theorem planeSlideEquiv_one : planeSlideEquiv (n := n) ι 1 = Equiv.refl _ :=
  Equiv.ext (planeSlide_one ι)

/-- Multiplication in `S¹` acts contravariantly in `Equiv.trans` order on `planeSlideEquiv`. -/
theorem planeSlideEquiv_mul (a b : Circle) :
    planeSlideEquiv (n := n) ι (a * b) = (planeSlideEquiv ι b).trans (planeSlideEquiv ι a) :=
  Equiv.ext (planeSlide_mul ι a b)

/-- Sliding by `-1` is the half-turn turnover `turnOver ι K`. -/
theorem planeSlide_neg_one (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    planeSlide ι (-1) K = turnOver ι K :=
  SmoothEmbedding.ext fun z ↦ Subtype.ext <| by
    have hz : (-1 : Circle)⁻¹ * z = -z := Subtype.ext <| by simp
    rw [coe_planeSlide_apply, coe_turnOver_apply, ι.planeRotation_neg_one, hz]

/-- Planar sliding fixes the reference great circle `greatCircle ι` pointwise. -/
@[simp] theorem planeSlide_greatCircle (c : Circle) :
    planeSlide ι c (greatCircle (n := n) ι) = greatCircle (n := n) ι :=
  SmoothEmbedding.ext fun z ↦ Subtype.ext <| by
    rw [coe_planeSlide_apply, coe_greatCircle_apply, LinearIsometry.planeRotation_apply_map,
      coe_greatCircle_apply, ← Circle.coe_mul, mul_inv_cancel_left]

/-- Reflecting a slid knot across `ι.rangeᗮ` at `-z` slides it by `-c`. -/
theorem reflection_planeSlide_neg (c : Circle)
    (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) (z : Circle) :
    (LinearMap.range ι.toLinearMap)ᗮ.reflection (planeSlide ι c K (-z) : E) =
      planeSlide ι (-c) K z := by
  have hz : c⁻¹ * -z = (-c)⁻¹ * z := Subtype.ext <| by
    simp only [Circle.coe_mul, Circle.coe_inv, Circle.coe_neg, inv_neg, neg_mul, mul_neg]
  have hR : ι.planeRotation (-c) = ι.planeRotation (-1) * ι.planeRotation c := by
    rw [← map_mul, neg_one_mul]
  rw [coe_planeSlide_apply, coe_planeSlide_apply, ← ι.planeRotation_neg_one, hz, hR,
    LinearIsometryEquiv.coe_mul, Function.comp_apply]

private theorem contMDiff_coe_planeSlide {γ : unitInterval → Circle}
    (hγ : ContMDiff (𝓡∂ 1) (𝓡 1) ∞ γ) (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, E) ∞
      fun p : unitInterval × Circle ↦ (planeSlide ι (γ p.1) K p.2 : E) := by
  simp_rw [coe_planeSlide_apply]
  have hγp : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) (𝓡 1) ∞ fun p : unitInterval × Circle ↦ γ p.1 :=
    hγ.comp contMDiff_fst
  exact ι.contMDiff_planeRotation.comp (hγp.prodMk (contMDiff_coe_sphere.comp
    (K.contMDiff.comp (hγp.inv.mul contMDiff_snd))))

/-- **Planar sliding is a smooth isotopy.** Any knot `K` is smoothly isotopic to `planeSlide ι c K`
by interpolating the rotation angle along `Circle.exp`. -/
theorem smoothIsotopic_planeSlide (c : Circle)
    (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    SmoothIsotopic K.toContMDiffMap (planeSlide ι c K).toContMDiffMap := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective c
  let γ : unitInterval → Circle := fun t ↦ Circle.exp (θ * t)
  have hγ : ContMDiff (𝓡∂ 1) (𝓡 1) ∞ γ :=
    contMDiff_circleExp.comp (contMDiff_const.mul (contMDiff_subtypeVal_Icc (x := 0) (y := 1)))
  let F : unitInterval × Circle → sphere (0 : E) 1 := fun p ↦ planeSlide ι (γ p.1) K p.2
  have hF : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) (𝓡 n) ∞ F :=
    (contMDiff_coe_planeSlide ι hγ K).codRestrict_sphere fun p ↦ (F p).2
  refine smoothIsotopic_def.mpr ⟨{
    toContMDiffMap := ⟨F, hF⟩
    map_zero_left := fun z ↦ by simp [F, γ]
    map_one_left := fun z ↦ by simp [F, γ]
    isSmoothEmbedding := fun t ↦ (planeSlide ι (γ t) K).isSmoothEmbedding }⟩

/-- **Planar sliding is a smooth ambient isotopy.** -/
theorem smoothAmbientIsotopic_planeSlide (c : Circle)
    (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    K.SmoothAmbientIsotopic (planeSlide ι c K) :=
  toSmoothAmbientIsotopic (smoothIsotopic_planeSlide ι c K)

/-- **Planar sliding preserves smooth concordance.** -/
theorem concordant_planeSlide (c : Circle)
    (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    SmoothEmbedding.Concordant K (planeSlide ι c K) :=
  SmoothEmbedding.Concordant.of_smoothIsotopic (smoothIsotopic_planeSlide ι c K) (by simp) le_rfl

end PlaneSlide

/-! ### Small-cap position -/

section CapPosition

section ExplicitIota

variable (ι) {r : ℝ}

/-- A knot `K` is in **`r`-cap position** for `ι` when it agrees with `greatCircle ι` for
`Im z ≤ r` and maps the open arc `Im z > r` into the open spherical cap `⟪x, ι i⟫ > r`. -/
def IsCapPosition (r : ℝ) (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) : Prop :=
  (∀ z : Circle, (z : ℂ).im ≤ r → K z = greatCircle (n := n) ι z) ∧
    ∀ z : Circle, r < (z : ℂ).im → r < ⟪(K z : E), ι Complex.I⟫

/-- Explicit unfolding formula for `IsCapPosition`. -/
theorem isCapPosition_def (r : ℝ) (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    IsCapPosition ι r K = ((∀ z : Circle, (z : ℂ).im ≤ r → K z = greatCircle (n := n) ι z) ∧
      ∀ z : Circle, r < (z : ℂ).im → r < ⟪(K z : E), ι Complex.I⟫) := by rfl

/-- Logical characterization of `IsCapPosition ι r K`. -/
@[grind =] theorem isCapPosition_iff {K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)} :
    IsCapPosition ι r K ↔ (∀ z : Circle, (z : ℂ).im ≤ r → K z = greatCircle (n := n) ι z) ∧
      ∀ z : Circle, r < (z : ℂ).im → r < ⟪(K z : E), ι Complex.I⟫ := by rfl

/-- The reference great circle `greatCircle ι` is in `r`-cap position for every threshold `r`. -/
theorem isCapPosition_greatCircle (r : ℝ) : IsCapPosition ι r (greatCircle (n := n) ι) :=
  ⟨fun _ _ ↦ rfl, fun z hz ↦ by
    rwa [coe_greatCircle_apply, ι.inner_map_map, Complex.real_inner_I_right]⟩

/-- The reversed great circle is not in `r`-cap position for `r ∈ [-1, 1)`. -/
theorem not_isCapPosition_reverse_greatCircle (hr₀ : -1 ≤ r) (hr₁ : r < 1) :
    ¬ IsCapPosition ι r (greatCircle (n := n) ι).reverse := fun h ↦ by
  let z₀ : Circle := ⟨Complex.I, by simp [Submonoid.unitSphere]⟩
  have hlt := h.2 z₀ (by simpa [z₀] using hr₁)
  rw [reverse_apply, coe_greatCircle_apply, ι.inner_map_map, Complex.real_inner_I_right,
    Circle.coe_inv_eq_conj] at hlt
  simp only [z₀, Complex.conj_I, Complex.neg_im, Complex.I_im] at hlt; linarith

/-- For `r ∈ [-1, 1)`, `IsCapPosition ι r` is neither vacuous nor tautological. -/
theorem exists_isCapPosition_and_not (hr₀ : -1 ≤ r) (hr₁ : r < 1) :
    (∃ K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1), IsCapPosition ι r K) ∧
      ∃ K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1), ¬ IsCapPosition ι r K :=
  ⟨⟨greatCircle ι, isCapPosition_greatCircle ι r⟩,
    ⟨(greatCircle ι).reverse, not_isCapPosition_reverse_greatCircle ι hr₀ hr₁⟩⟩

end ExplicitIota

variable {r r' : ℝ} {K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}

/-- For `(z : ℂ).im ≤ r`, a knot in `r`-cap position agrees with `greatCircle ι`. -/
theorem IsCapPosition.apply_eq (hK : IsCapPosition ι r K) {z : Circle} (hz : (z : ℂ).im ≤ r) :
    K z = greatCircle (n := n) ι z := hK.1 z hz

/-- For `r < (z : ℂ).im`, a knot in `r`-cap position lies in the open cap `⟪x, ι i⟫ > r`. -/
theorem IsCapPosition.lt_inner (hK : IsCapPosition ι r K) {z : Circle} (hz : r < (z : ℂ).im) :
    r < ⟪(K z : E), ι Complex.I⟫ := hK.2 z hz

/-- **Antitonicity of cap position.** If `K` is in `r'`-cap position and `r ≤ r'`, then `K` is in
`r`-cap position. -/
theorem IsCapPosition.mono (hK : IsCapPosition ι r' K) (hrr' : r ≤ r') :
    IsCapPosition ι r K := by
  refine ⟨fun z hz ↦ hK.apply_eq (hz.trans hrr'), fun z hz ↦ ?_⟩
  rcases le_or_gt (z : ℂ).im r' with hz' | hz'
  · rwa [hK.apply_eq hz', coe_greatCircle_apply, ι.inner_map_map, Complex.real_inner_I_right]
  · exact hrr'.trans_lt (hK.lt_inner hz')

/-- A knot in `r`-cap position for `r > 0` is in connected-sum position. -/
theorem IsCapPosition.isConnectedSumPosition (hK : IsCapPosition ι r K) (hr : 0 < r) :
    IsConnectedSumPosition ι K where
  eventuallyEq_greatCircle {z} hz := by
    filter_upwards [(Complex.continuous_im.comp continuous_subtype_val).continuousAt.eventually
      (gt_mem_nhds (hz.trans_lt hr))] with w hw using hK.apply_eq hw.le
  inner_pos {z} hz := by
    rcases le_or_gt (z : ℂ).im r with h | h
    · rwa [hK.apply_eq h, coe_greatCircle_apply, ι.inner_map_map, Complex.real_inner_I_right]
    · exact hr.trans (hK.lt_inner h)

/-- Outside its rotated arc `⟪z, c i⟫ > r`, a slid knot in `r`-cap position evaluates to `ι z`. -/
theorem IsCapPosition.coe_planeSlide_apply_of_le (hK : IsCapPosition ι r K) {c z : Circle}
    (hz : ⟪(z : ℂ), (c : ℂ) * Complex.I⟫ ≤ r) : (planeSlide ι c K z : E) = ι z := by
  rw [coe_planeSlide_apply, hK.apply_eq (by rwa [Circle.im_inv_mul_eq_inner]),
    coe_greatCircle_apply, LinearIsometry.planeRotation_apply_map, ← Circle.coe_mul,
    mul_inv_cancel_left]

/-- A slid knot in `r`-cap position lies in the cap `⟪x, ι (c i)⟫ > r` iff `⟪z, c i⟫ > r`. -/
theorem IsCapPosition.lt_inner_planeSlide_iff (hK : IsCapPosition ι r K) (c z : Circle) :
    r < ⟪(planeSlide ι c K z : E), ι ((c : ℂ) * Complex.I)⟫ ↔
      r < ⟪(z : ℂ), (c : ℂ) * Complex.I⟫ := by
  rw [coe_planeSlide_apply, ← LinearIsometry.planeRotation_apply_map,
    LinearIsometryEquiv.inner_map_map, ← Circle.im_inv_mul_eq_inner]
  refine ⟨fun h ↦ not_le.1 fun h' ↦ h.not_ge ?_, fun h ↦ hK.lt_inner h⟩
  rwa [hK.apply_eq h', coe_greatCircle_apply, ι.inner_map_map, Complex.real_inner_I_right]

/-- **Boosting into a small cap.** For `r < 1`, sufficiently large boosts toward `ι i` put any knot
in connected-sum position into `r`-cap position. -/
theorem IsConnectedSumPosition.eventually_isCapPosition_boost
    (hK : IsConnectedSumPosition ι K) (hr : r < 1) :
    ∀ᶠ a in atTop, IsCapPosition ι r (TauCeti.SmoothCircleEmbedding.boost ι a K) := by
  set U := {z : Circle | ⇑K =ᶠ[𝓝 z] ⇑(greatCircle (n := n) ι)}
  have hUo : IsOpen U := isOpen_setOfPred_eventually_nhds
  let z₀ : Circle := ⟨-Complex.I, by simp [Submonoid.unitSphere]⟩
  have hC : IsCompact ((fun z ↦ (K z : E)) '' Uᶜ) :=
    hUo.isClosed_compl.isCompact.image (continuous_subtype_val.comp K.contMDiff.continuous)
  have hCv : -ι Complex.I ∉ (fun z ↦ (K z : E)) '' Uᶜ := by
    rintro ⟨z, hz, hzv⟩
    have h := hK.inner_pos (not_le.1 fun h' ↦ hz (hK.eventuallyEq_greatCircle h'))
    simp only at hzv; rw [hzv, inner_neg_left, real_inner_self_eq_norm_sq, ι.norm_map_I] at h
    norm_num at h
  filter_upwards [hC.eventually_forall_lt_inner_sphereBoost ι.norm_map_I
      (by rintro _ ⟨z, -, rfl⟩; exact norm_eq_of_mem_sphere (K z)) hCv hr,
    eventually_forall_lt_im_of_circleBoostDiffeotopy_final_notMem (m := ∞)
      (hUo.mem_nhds (hK.eventuallyEq_greatCircle (z := z₀) (by simp [z₀]))) (z₀ := z₀) rfl hr]
    with a ha hparam
  set ψ := (circleBoostDiffeotopy (m := ∞) (-a)).final
  have hstd {w : Circle} (hw : ψ w ∈ U) :
      TauCeti.SmoothCircleEmbedding.boost ι a K w = greatCircle (n := n) ι w :=
    Subtype.ext <| by
      rw [coe_boost_apply, hw.eq_of_nhds, coe_greatCircle_apply, coe_greatCircle_apply,
        LinearIsometry.sphereBoost_map, sphereBoost_circleBoostDiffeotopy_final_neg]
  refine ⟨fun w hw ↦ hstd (not_not.1 fun h ↦ (hparam w h).not_ge hw), fun w hw ↦ ?_⟩
  by_cases hψ : ψ w ∈ U
  · rwa [hstd hψ, coe_greatCircle_apply, ι.inner_map_map, Complex.real_inner_I_right]
  · rw [coe_boost_apply]; exact ha _ ⟨_, hψ, rfl⟩

private theorem eventually_isCapPosition_boost_of_pos
    (hK : IsConnectedSumPosition ι K) (hr : r < 1) :
    ∀ᶠ a in atTop, IsCapPosition ι r (TauCeti.SmoothCircleEmbedding.boost ι a K) :=
  IsConnectedSumPosition.eventually_isCapPosition_boost hK hr

/-- For `r < 1` and `K` in connected-sum position, some rapidity `a ≥ 0` puts `boost ι a K` into
`r`-cap position. -/
theorem IsConnectedSumPosition.exists_isCapPosition_boost
    (hK : IsConnectedSumPosition ι K) (hr : r < 1) :
    ∃ a : ℝ, 0 ≤ a ∧ IsCapPosition ι r (TauCeti.SmoothCircleEmbedding.boost ι a K) :=
  let ⟨a, ha₁, ha₀⟩ :=
    ((eventually_isCapPosition_boost_of_pos hK hr).and (eventually_ge_atTop 0)).exists
  ⟨a, ha₀, ha₁⟩

end CapPosition

/-! ### Disjoint cap configurations and cap superposition -/

section CapSum

variable {m : ℕ} {r : ℝ} {c : Fin m → Circle}
  {Ks : Fin m → SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}

section ExplicitIota

variable (ι)

private def capSumFun (c : Fin m → Circle)
    (Ks : Fin m → SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) (z : Circle) : E :=
  ι z + ∑ j, ((planeSlide ι (c j) (Ks j) z : E) - ι z)

/-- An **`m`-cap configuration** at threshold `r`: `0 < r`, every `Ks j` is in `r`-cap position,
and distinct centers satisfy `⟪c j, c k⟫ < 2 r² - 1`. -/
def IsCapConfiguration {m : ℕ} (r : ℝ) (c : Fin m → Circle)
    (Ks : Fin m → SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) : Prop :=
  0 < r ∧ (∀ j : Fin m, IsCapPosition ι r (Ks j)) ∧
    Pairwise fun j k ↦ ⟪(c j : ℂ), (c k : ℂ)⟫ < 2 * r ^ 2 - 1

/-- Explicit unfolding formula for `IsCapConfiguration`. -/
theorem isCapConfiguration_def {m : ℕ} (r : ℝ) (c : Fin m → Circle)
    (Ks : Fin m → SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    IsCapConfiguration ι r c Ks = (0 < r ∧ (∀ j : Fin m, IsCapPosition ι r (Ks j)) ∧
      Pairwise fun j k ↦ ⟪(c j : ℂ), (c k : ℂ)⟫ < 2 * r ^ 2 - 1) := by rfl

/-- Logical characterization of `IsCapConfiguration ι r c Ks`. -/
@[grind =] theorem isCapConfiguration_iff :
    IsCapConfiguration ι r c Ks ↔ 0 < r ∧ (∀ j : Fin m, IsCapPosition ι r (Ks j)) ∧
      Pairwise fun j k ↦ ⟪(c j : ℂ), (c k : ℂ)⟫ < 2 * r ^ 2 - 1 := by rfl

/-- Two knots in `r`-cap position (`r > 0`) at `1` and `-1` form a valid 2-cap configuration. -/
theorem isCapConfiguration_pair_one_neg_one (hr : 0 < r)
    {K₁ K₂ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}
    (h₁ : IsCapPosition ι r K₁) (h₂ : IsCapPosition ι r K₂) :
    IsCapConfiguration ι r ![1, -1] ![K₁, K₂] := by
  refine ⟨hr, fun j ↦ by fin_cases j <;> assumption, fun j k hjk ↦ ?_⟩
  fin_cases j <;> fin_cases k <;> simp only [ne_eq, not_true_eq_false] at hjk <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Circle.coe_one, Circle.coe_neg, inner_neg_left, inner_neg_right,
      real_inner_self_eq_norm_sq, norm_one] <;> nlinarith

/-- Coincident cap centers `fun _ : Fin 2 ↦ c₀` never form a 2-cap configuration when `r ≤ 1`. -/
theorem not_isCapConfiguration_const_of_le_one (hr : r ≤ 1) (c₀ : Circle)
    (Ks : Fin 2 → SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    ¬ IsCapConfiguration ι r (fun _ ↦ c₀) Ks := fun h ↦ by
  have hlt : ⟪(c₀ : ℂ), (c₀ : ℂ)⟫ < 2 * r ^ 2 - 1 := h.2.2 (by decide : (0 : Fin 2) ≠ 1)
  rw [real_inner_self_eq_norm_sq, Circle.norm_coe, one_pow] at hlt; nlinarith [h.1]

/-- For `r ∈ (0, 1]`, 2-cap `IsCapConfiguration ι r` is neither vacuous nor tautological. -/
theorem exists_isCapConfiguration_and_not (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    (∃ (c : Fin 2 → Circle) (Ks : Fin 2 → SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)),
        IsCapConfiguration ι r c Ks) ∧
      ∃ (c : Fin 2 → Circle) (Ks : Fin 2 → SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)),
        ¬ IsCapConfiguration ι r c Ks :=
  ⟨⟨![1, -1], ![greatCircle ι, greatCircle ι], isCapConfiguration_pair_one_neg_one ι hr₀
      (isCapPosition_greatCircle ι r) (isCapPosition_greatCircle ι r)⟩,
    ⟨fun _ ↦ 1, fun _ ↦ greatCircle ι, not_isCapConfiguration_const_of_le_one ι hr₁ 1 _⟩⟩

end ExplicitIota

/-- The cap threshold `r` of a cap configuration is positive. -/
theorem IsCapConfiguration.pos (h : IsCapConfiguration ι r c Ks) : 0 < r := h.1

/-- Each knot `Ks j` in a cap configuration is in `r`-cap position. -/
theorem IsCapConfiguration.isCapPosition (h : IsCapConfiguration ι r c Ks) (j : Fin m) :
    IsCapPosition ι r (Ks j) := h.2.1 j

/-- Distinct cap centers in a cap configuration satisfy `⟪c j, c k⟫ < 2 r² - 1`. -/
theorem IsCapConfiguration.inner_lt (h : IsCapConfiguration ι r c Ks) {j k : Fin m}
    (hjk : j ≠ k) : ⟪(c j : ℂ), (c k : ℂ)⟫ < 2 * r ^ 2 - 1 := h.2.2 hjk

/-- Points in the `j`-th closed parameter arc `⟪z, c j i⟫ ≥ r` lie strictly outside the `k`-th
closed parameter arc for `j ≠ k`. -/
theorem IsCapConfiguration.inner_lt_of_le (h : IsCapConfiguration ι r c Ks)
    {j k : Fin m} (hjk : j ≠ k) {z : Circle} (hz : r ≤ ⟪(z : ℂ), (c j : ℂ) * Complex.I⟫) :
    ⟪(z : ℂ), (c k : ℂ) * Complex.I⟫ < r :=
  inner_lt_of_le_inner (Circle.norm_coe z) (by simp) (by simp) h.pos
    (by rw [mul_comm _ Complex.I, mul_comm _ Complex.I,
      Complex.inner_mul_mul_of_norm_eq_one Complex.norm_I]; exact h.inner_lt hjk) hz

/-- Unit vectors in the `j`-th closed spherical cap `⟪x, ι (c j i)⟫ ≥ r` lie strictly outside the
`k`-th closed spherical cap for `j ≠ k`. -/
theorem IsCapConfiguration.inner_lt_of_le' (h : IsCapConfiguration ι r c Ks)
    {j k : Fin m} (hjk : j ≠ k) {x : E} (hx : ‖x‖ = 1)
    (hxj : r ≤ ⟪x, ι ((c j : ℂ) * Complex.I)⟫) : ⟪x, ι ((c k : ℂ) * Complex.I)⟫ < r :=
  inner_lt_of_le_inner hx (by simp) (by simp) h.pos
    (by rw [ι.inner_map_map, mul_comm _ Complex.I, mul_comm _ Complex.I,
      Complex.inner_mul_mul_of_norm_eq_one Complex.norm_I]; exact h.inner_lt hjk) hxj

/-- The closed parameter arcs `{z ∈ S¹ | r ≤ ⟪z, c j i⟫}` of a cap configuration are pairwise
disjoint. -/
theorem IsCapConfiguration.pairwise_disjoint_arc (h : IsCapConfiguration ι r c Ks) :
    Pairwise fun j k ↦ Disjoint {z : Circle | r ≤ ⟪(z : ℂ), (c j : ℂ) * Complex.I⟫}
      {z : Circle | r ≤ ⟪(z : ℂ), (c k : ℂ) * Complex.I⟫} :=
  fun _ _ hjk ↦ Set.disjoint_left.2 fun _ hzj hzk ↦ (h.inner_lt_of_le hjk hzj).not_ge hzk

/-- The closed spherical caps `{x ∈ S(E) | r ≤ ⟪x, ι (c j i)⟫}` of a cap configuration are
pairwise disjoint. -/
theorem IsCapConfiguration.pairwise_disjoint_cap (h : IsCapConfiguration ι r c Ks) :
    Pairwise fun j k ↦ Disjoint {x : sphere (0 : E) 1 | r ≤ ⟪(x : E), ι ((c j : ℂ) * Complex.I)⟫}
      {x : sphere (0 : E) 1 | r ≤ ⟪(x : E), ι ((c k : ℂ) * Complex.I)⟫} :=
  fun _ _ hjk ↦ Set.disjoint_left.2 fun x hxj hxk ↦
    (h.inner_lt_of_le' hjk (norm_eq_of_mem_sphere x) hxj).not_ge hxk

private theorem IsCapConfiguration.capSumFun_eq_planeSlide (h : IsCapConfiguration ι r c Ks)
    (j : Fin m) {z : Circle} (hz : ∀ k, k ≠ j → ⟪(z : ℂ), (c k : ℂ) * Complex.I⟫ ≤ r) :
    capSumFun ι c Ks z = planeSlide ι (c j) (Ks j) z := by
  rw [capSumFun, Finset.sum_eq_single j (fun k _ hk ↦ by
    rw [(h.isCapPosition k).coe_planeSlide_apply_of_le (hz k hk), sub_self]) (by simp)]; abel

private theorem IsCapConfiguration.capSumFun_eq (h : IsCapConfiguration ι r c Ks) {z : Circle}
    (hz : ∀ k, ⟪(z : ℂ), (c k : ℂ) * Complex.I⟫ ≤ r) : capSumFun ι c Ks z = ι z := by
  rw [capSumFun, Finset.sum_eq_zero (fun k _ ↦ by
    rw [(h.isCapPosition k).coe_planeSlide_apply_of_le (hz k), sub_self]), add_zero]

private theorem IsCapConfiguration.eventually_capSumFun_eq (h : IsCapConfiguration ι r c Ks)
    {z : Circle} (hz : ∀ k, ⟪(z : ℂ), (c k : ℂ) * Complex.I⟫ < r) :
    ∀ᶠ w in 𝓝 z, capSumFun ι c Ks w = greatCircle (n := n) ι w := by
  filter_upwards [eventually_all.2 fun k ↦
    (continuous_subtype_val.inner continuous_const).continuousAt.eventually
      (gt_mem_nhds (hz k))] with w hw using
    (h.capSumFun_eq fun k ↦ (hw k).le).trans (coe_greatCircle_apply ι w).symm

private theorem IsCapConfiguration.exists_eventually_capSumFun_eq
    (h : IsCapConfiguration ι r c Ks) (z : Circle) :
    ∃ G : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1),
      ∀ᶠ w in 𝓝 z, capSumFun ι c Ks w = G w := by
  by_cases hj : ∃ j, r ≤ ⟪(z : ℂ), (c j : ℂ) * Complex.I⟫
  · obtain ⟨j, hj⟩ := hj; refine ⟨planeSlide ι (c j) (Ks j), ?_⟩
    filter_upwards [eventually_all.2 fun k : Fin m ↦ eventually_imp_distrib_left.2 fun hkj ↦
      (continuous_subtype_val.inner continuous_const).continuousAt.eventually
        (gt_mem_nhds (h.inner_lt_of_le (Ne.symm hkj) hj))] with w hw
      using h.capSumFun_eq_planeSlide j fun k hk ↦ (hw k hk).le
  · push Not at hj; exact ⟨greatCircle ι, h.eventually_capSumFun_eq hj⟩

private theorem IsCapConfiguration.capSumFun_mem_sphere (h : IsCapConfiguration ι r c Ks)
    (z : Circle) : capSumFun ι c Ks z ∈ sphere (0 : E) 1 :=
  let ⟨G, hG⟩ := h.exists_eventually_capSumFun_eq z; hG.self_of_nhds.symm ▸ (G z).2

private theorem IsCapConfiguration.lt_inner_capSumFun_iff (h : IsCapConfiguration ι r c Ks)
    (j : Fin m) (z : Circle) :
    r < ⟪capSumFun ι c Ks z, ι ((c j : ℂ) * Complex.I)⟫ ↔
      r < ⟪(z : ℂ), (c j : ℂ) * Complex.I⟫ := by
  by_cases hk : ∃ k, r ≤ ⟪(z : ℂ), (c k : ℂ) * Complex.I⟫
  · obtain ⟨k, hk⟩ := hk
    rw [h.capSumFun_eq_planeSlide k fun l hl ↦ (h.inner_lt_of_le (Ne.symm hl) hk).le]
    rcases eq_or_ne j k with rfl | hjk
    · exact (h.isCapPosition j).lt_inner_planeSlide_iff _ _
    refine iff_of_false (fun hlt ↦ ?_) (h.inner_lt_of_le (Ne.symm hjk) hk).not_gt
    by_cases hs : r ≤ ⟪(planeSlide ι (c k) (Ks k) z : E), ι ((c k : ℂ) * Complex.I)⟫
    · exact (h.inner_lt_of_le' (Ne.symm hjk) (norm_eq_of_mem_sphere _) hs).not_gt hlt
    · rw [(h.isCapPosition k).coe_planeSlide_apply_of_le (not_lt.1 fun h' ↦
          hs ((h.isCapPosition k).lt_inner_planeSlide_iff _ _ |>.2 h').le),
        ι.inner_map_map] at hlt
      exact (h.inner_lt_of_le (Ne.symm hjk) hk).not_gt hlt
  · push Not at hk; rw [h.capSumFun_eq fun k ↦ (hk k).le, ι.inner_map_map]

private theorem IsCapConfiguration.injective_capSumFun (h : IsCapConfiguration ι r c Ks) :
    Function.Injective (capSumFun ι c Ks) := fun z w hzw ↦ by
  by_cases hj : ∃ j, r < ⟪(z : ℂ), (c j : ℂ) * Complex.I⟫
  · obtain ⟨j, hj⟩ := hj
    have hj' : r < ⟪(w : ℂ), (c j : ℂ) * Complex.I⟫ :=
      (h.lt_inner_capSumFun_iff j w).1 (hzw ▸ (h.lt_inner_capSumFun_iff j z).2 hj)
    rw [h.capSumFun_eq_planeSlide j fun k hk ↦ (h.inner_lt_of_le (Ne.symm hk) hj.le).le,
      h.capSumFun_eq_planeSlide j fun k hk ↦ (h.inner_lt_of_le (Ne.symm hk) hj'.le).le] at hzw
    exact (planeSlide ι (c j) (Ks j)).isEmbedding.injective (Subtype.ext hzw)
  · push Not at hj
    have hj' : ∀ k, ⟪(w : ℂ), (c k : ℂ) * Complex.I⟫ ≤ r := fun k ↦ not_lt.1 fun h' ↦
      (hj k).not_gt ((h.lt_inner_capSumFun_iff k z).1 (hzw ▸ (h.lt_inner_capSumFun_iff k w).2 h'))
    rw [h.capSumFun_eq hj, h.capSumFun_eq hj'] at hzw; exact Subtype.ext (ι.injective hzw)

private def capSumSphere (h : IsCapConfiguration ι r c Ks) (z : Circle) : sphere (0 : E) 1 :=
  ⟨capSumFun ι c Ks z, h.capSumFun_mem_sphere z⟩

private theorem isSmoothEmbedding_capSumSphere (h : IsCapConfiguration ι r c Ks) :
    IsSmoothEmbedding (𝓡 1) (𝓡 n) ∞ (capSumSphere h) := by
  have hloc (z : Circle) : ∃ G : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1),
      capSumSphere h =ᶠ[𝓝 z] ⇑G :=
    (h.exists_eventually_capSumFun_eq z).imp fun _ hG ↦ hG.mono fun _ hw ↦ Subtype.ext hw
  have hsmooth : ContMDiff (𝓡 1) (𝓡 n) ∞ (capSumSphere h) := fun z ↦
    let ⟨G, hG⟩ := hloc z; G.contMDiff.contMDiffAt.congr_of_eventuallyEq hG
  exact ⟨isImmersion_iff_forall_isImmersionAt.2 fun z ↦
    let ⟨G, hG⟩ := hloc z; (G.isImmersion.isImmersionAt z).congr_of_eventuallyEq hG.symm,
    (hsmooth.continuous.isClosedEmbedding fun _ _ hzw ↦
      h.injective_capSumFun (congrArg Subtype.val hzw)).isEmbedding⟩

/-- **The cap sum of a disjoint cap configuration.** Superposes the displacements of the slid knots
`planeSlide ι (c j) (Ks j)` from `greatCircle ι` into a single smooth circle embedding. -/
def capSum (h : IsCapConfiguration ι r c Ks) :
    SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1) :=
  SmoothEmbedding.ofIsSmoothEmbedding _ (isSmoothEmbedding_capSumSphere h)

/-- Ambient evaluation of `capSum h` at `z`. -/
@[simp, grind =] theorem coe_capSum_apply (h : IsCapConfiguration ι r c Ks) (z : Circle) :
    (capSum h z : E) = ι z + ∑ j, ((planeSlide ι (c j) (Ks j) z : E) - ι z) := by
  rw [capSum, SmoothEmbedding.ofIsSmoothEmbedding_apply]; rfl

/-- Off the closed arcs around `c k i` (`k ≠ j`), `capSum h` agrees with
`planeSlide ι (c j) (Ks j)`. -/
theorem capSum_apply_eq_planeSlide (h : IsCapConfiguration ι r c Ks) (j : Fin m) {z : Circle}
    (hz : ∀ k, k ≠ j → ⟪(z : ℂ), (c k : ℂ) * Complex.I⟫ ≤ r) :
    capSum h z = planeSlide ι (c j) (Ks j) z :=
  Subtype.ext ((coe_capSum_apply h z).trans (h.capSumFun_eq_planeSlide j hz))

/-- Off all closed arcs `⟪z, c k i⟫ > r`, `capSum h` evaluates in `E` to `ι z`. -/
theorem coe_capSum_apply_of_forall_le (h : IsCapConfiguration ι r c Ks) {z : Circle}
    (hz : ∀ k, ⟪(z : ℂ), (c k : ℂ) * Complex.I⟫ ≤ r) : (capSum h z : E) = ι z :=
  (coe_capSum_apply h z).trans (h.capSumFun_eq hz)

/-- Off all closed arcs `⟪z, c k i⟫ > r`, `capSum h` agrees with `greatCircle ι`. -/
theorem capSum_apply_of_forall_le (h : IsCapConfiguration ι r c Ks) {z : Circle}
    (hz : ∀ k, ⟪(z : ℂ), (c k : ℂ) * Complex.I⟫ ≤ r) : capSum h z = greatCircle (n := n) ι z :=
  Subtype.ext ((coe_capSum_apply_of_forall_le h hz).trans (coe_greatCircle_apply ι z).symm)

/-- `capSum h z` lies in the open cap `⟪x, ι (c j i)⟫ > r` iff `z` lies in `⟪z, c j i⟫ > r`. -/
theorem lt_inner_capSum_iff (h : IsCapConfiguration ι r c Ks) (j : Fin m) (z : Circle) :
    r < ⟪(capSum h z : E), ι ((c j : ℂ) * Complex.I)⟫ ↔
      r < ⟪(z : ℂ), (c j : ℂ) * Complex.I⟫ := by
  rw [coe_capSum_apply]; exact h.lt_inner_capSumFun_iff j z

/-- The cap sum of copies of `greatCircle ι` is `greatCircle ι`. -/
@[simp] theorem capSum_greatCircle
    (h : IsCapConfiguration ι r c (fun _ : Fin m ↦ greatCircle (n := n) ι)) :
    capSum h = greatCircle (n := n) ι := SmoothEmbedding.ext fun z ↦ Subtype.ext <| by simp

/-- **Upper-hemisphere cap sums are in connected-sum position.** -/
theorem IsCapConfiguration.isConnectedSumPosition_capSum (h : IsCapConfiguration ι r c Ks)
    (hc : ∀ j, 0 ≤ (c j : ℂ).re) (hc' : ∀ j, 1 - (c j : ℂ).re ^ 2 < r ^ 2) :
    IsConnectedSumPosition ι (capSum h) := by
  have hcu (j : Fin m) : ⟪ι ((c j : ℂ) * Complex.I), ι Complex.I⟫ = (c j : ℂ).re := by
    rw [ι.inner_map_map, Complex.real_inner_I_right]; simp
  refine ⟨fun {z} hz ↦ ?_, fun {z} hz ↦ ?_⟩
  · filter_upwards [h.eventually_capSumFun_eq fun k ↦ not_le.1 fun h' ↦
      (Circle.im_pos_of_le_inner h.pos (hc k) (hc' k) h').not_ge hz] with w hw
      using Subtype.ext ((coe_capSum_apply h w).trans hw)
  · by_cases hj : ∃ j, r < ⟪(z : ℂ), (c j : ℂ) * Complex.I⟫
    · obtain ⟨j, hj⟩ := hj
      exact inner_pos_of_le_inner (u := ι Complex.I)
        (norm_eq_of_mem_sphere (capSum h z)) (by simp) (by simp) h.pos
        (by rw [hcu]; exact hc j) (by rw [hcu]; exact hc' j) ((lt_inner_capSum_iff h j z).2 hj).le
    · push Not at hj
      rwa [coe_capSum_apply_of_forall_le h hj, ι.inner_map_map, Complex.real_inner_I_right]

/-- **Deforming disjoint cap centers is a smooth isotopy.** -/
theorem smoothIsotopic_capSum {c : unitInterval → Fin m → Circle}
    (hc : ∀ j, ContMDiff (𝓡∂ 1) (𝓡 1) ∞ fun t ↦ c t j)
    (h : ∀ t, IsCapConfiguration ι r (c t) Ks) :
    SmoothIsotopic (capSum (h 0)).toContMDiffMap (capSum (h 1)).toContMDiffMap := by
  let F : unitInterval × Circle → sphere (0 : E) 1 := fun p ↦ capSumSphere (h p.1) p.2
  have hι : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, E) ∞
      fun p : unitInterval × Circle ↦ ι (p.2 : ℂ) :=
    ι.toContinuousLinearMap.contDiff.contMDiff.comp (contMDiff_coe_sphere.comp contMDiff_snd)
  have hsum : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, E) ∞
      fun p : unitInterval × Circle ↦ capSumFun ι (c p.1) Ks p.2 :=
    hι.add (ContMDiff.sum fun j _ ↦ (contMDiff_coe_planeSlide ι (hc j) (Ks j)).sub hι)
  exact smoothIsotopic_def.mpr ⟨{
    toContMDiffMap := ⟨F, hsum.codRestrict_sphere fun p ↦ (h p.1).capSumFun_mem_sphere p.2⟩
    map_zero_left := fun z ↦ Subtype.ext (coe_capSum_apply (h 0) z).symm
    map_one_left := fun z ↦ Subtype.ext (coe_capSum_apply (h 1) z).symm
    isSmoothEmbedding := fun t ↦ isSmoothEmbedding_capSumSphere (h t) }⟩

/-- **Deforming disjoint cap centers is a smooth ambient isotopy.** -/
theorem smoothAmbientIsotopic_capSum {c : unitInterval → Fin m → Circle}
    (hc : ∀ j, ContMDiff (𝓡∂ 1) (𝓡 1) ∞ fun t ↦ c t j)
    (h : ∀ t, IsCapConfiguration ι r (c t) Ks) :
    (capSum (h 0)).SmoothAmbientIsotopic (capSum (h 1)) :=
  toSmoothAmbientIsotopic (smoothIsotopic_capSum hc h)

/-- **Deforming disjoint cap centers preserves smooth concordance.** -/
theorem concordant_capSum {c : unitInterval → Fin m → Circle}
    (hc : ∀ j, ContMDiff (𝓡∂ 1) (𝓡 1) ∞ fun t ↦ c t j)
    (h : ∀ t, IsCapConfiguration ι r (c t) Ks) :
    SmoothEmbedding.Concordant (capSum (h 0)) (capSum (h 1)) :=
  SmoothEmbedding.Concordant.of_smoothIsotopic (smoothIsotopic_capSum hc h) (by simp) le_rfl

private theorem inner_neg_one_mul_I (z : ℂ) :
    ⟪z, ((-1 : Circle) : ℂ) * Complex.I⟫ = -z.im := by simp
variable {K₁ K₂ K₃ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}

/-- **Binary connected sum as a 2-cap sum.** The connected sum of two knots in `r`-cap position is
their 2-cap sum at `1` and `-1`. -/
theorem connectedSum_eq_capSum {c : Fin 2 → Circle} (h : IsCapConfiguration ι r c ![K₁, K₂])
    (hc₀ : c 0 = 1) (hc₁ : c 1 = -1) (h₁ : IsConnectedSumPosition ι K₁)
    (h₂ : IsConnectedSumPosition ι K₂) : connectedSum K₁ K₂ h₁ h₂ = capSum h := by
  ext z : 2; rcases le_or_gt 0 (z : ℂ).im with hz | hz
  · rw [connectedSum_apply_of_im_nonneg _ _ hz, capSum_apply_eq_planeSlide h 0 fun k hk ↦ ?_]
    · simp [hc₀]
    · obtain rfl : k = 1 := by omega
      rw [hc₁, inner_neg_one_mul_I]; linarith [h.pos]
  · rw [coe_connectedSum_apply_of_im_neg _ _ hz, capSum_apply_eq_planeSlide h 1 fun k hk ↦ ?_]
    · rw [hc₁, ← reflection_planeSlide_neg, planeSlide_one]; simp
    · obtain rfl : k = 0 := by omega
      rw [hc₀]; simpa [Complex.real_inner_I_right] using hz.le.trans h.pos.le

/-- **Left 3-cap decomposition**: summing an upper-hemisphere 2-cap sum on the left with `K₃`
equals the 3-cap sum at `(c 0, c 1, -1)`. -/
theorem connectedSum_capSum_eq {c : Fin 2 → Circle} {c' : Fin 3 → Circle}
    (h : IsCapConfiguration ι r c ![K₁, K₂]) (h' : IsCapConfiguration ι r c' ![K₁, K₂, K₃])
    (hc₀ : c' 0 = c 0) (hc₁ : c' 1 = c 1) (hc₂ : c' 2 = -1)
    (hc : ∀ j, 0 ≤ (c j : ℂ).re) (hc' : ∀ j, 1 - (c j : ℂ).re ^ 2 < r ^ 2)
    (hP : IsConnectedSumPosition ι (capSum h)) (h₃ : IsConnectedSumPosition ι K₃) :
    connectedSum (capSum h) K₃ hP h₃ = capSum h' := by
  ext z : 2; rcases le_or_gt 0 (z : ℂ).im with hz | hz
  · rw [connectedSum_apply_of_im_nonneg _ _ hz, coe_capSum_apply, coe_capSum_apply,
      Fin.sum_univ_two, Fin.sum_univ_three, hc₀, hc₁, hc₂]
    have h₃' := IsCapPosition.coe_planeSlide_apply_of_le (h'.isCapPosition 2) (c := -1) (z := z)
      (by rw [inner_neg_one_mul_I]; linarith [h.pos])
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h₃' ⊢; rw [h₃', sub_self, add_zero]
  · rw [coe_connectedSum_apply_of_im_neg _ _ hz, capSum_apply_eq_planeSlide h' 2 fun k hk ↦ ?_]
    · rw [hc₂, ← reflection_planeSlide_neg, planeSlide_one]; simp
    · have hk' : c' k = c 0 ∨ c' k = c 1 := by fin_cases k <;> simp_all
      rcases hk' with hk' | hk' <;> rw [hk'] <;> exact not_lt.1 fun h'' ↦
        hz.not_ge (Circle.im_pos_of_le_inner h.pos (hc _) (hc' _) h''.le).le

/-- **Right 3-cap decomposition**: summing `K₁` on the left with an upper-hemisphere 2-cap sum
equals the 3-cap sum at `(1, -c 0, -c 1)`. -/
theorem connectedSum_capSum_eq' {c : Fin 2 → Circle} {c' : Fin 3 → Circle}
    (h : IsCapConfiguration ι r c ![K₂, K₃]) (h' : IsCapConfiguration ι r c' ![K₁, K₂, K₃])
    (hc₀ : c' 0 = 1) (hc₁ : c' 1 = -c 0) (hc₂ : c' 2 = -c 1)
    (hc : ∀ j, 0 ≤ (c j : ℂ).re) (hc' : ∀ j, 1 - (c j : ℂ).re ^ 2 < r ^ 2)
    (h₁ : IsConnectedSumPosition ι K₁) (hQ : IsConnectedSumPosition ι (capSum h)) :
    connectedSum K₁ (capSum h) h₁ hQ = capSum h' := by
  ext z : 2
  have hneg (j : Fin 2) : ⟪(z : ℂ), (-(c j : ℂ)) * Complex.I⟫ =
      ⟪((-z : Circle) : ℂ), (c j : ℂ) * Complex.I⟫ := by
    rw [Circle.coe_neg, neg_mul, inner_neg_right, inner_neg_left]
  rcases le_or_gt 0 (z : ℂ).im with hz | hz
  · rw [connectedSum_apply_of_im_nonneg _ _ hz, capSum_apply_eq_planeSlide h' 0 fun k hk ↦ ?_]
    · simp [hc₀]
    · have hk' : c' k = -c 0 ∨ c' k = -c 1 := by fin_cases k <;> simp_all
      have himz : ((-z : Circle) : ℂ).im ≤ 0 := by simpa using hz
      rcases hk' with hk' | hk' <;> rw [hk', Circle.coe_neg, hneg] <;> exact not_lt.1 fun h'' ↦
        himz.not_gt (Circle.im_pos_of_le_inner h.pos (hc _) (hc' _) h''.le)
  · rw [coe_connectedSum_apply_of_im_neg _ _ hz, coe_capSum_apply, coe_capSum_apply,
      Fin.sum_univ_two, Fin.sum_univ_three, hc₀, hc₁, hc₂]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have h₁' : (planeSlide ι 1 K₁ z : E) = ι z := by
      have hK₁ := (h'.isCapPosition 0).apply_eq (z := z) (by simpa using hz.le.trans h.pos.le)
      simp only [Matrix.cons_val_zero] at hK₁; rw [planeSlide_one, hK₁, coe_greatCircle_apply]
    rw [h₁', map_add, map_add, map_sub, map_sub, reflection_planeSlide_neg,
      reflection_planeSlide_neg, ← coe_greatCircle_apply (n := n) ι (-z),
      ← reflection_greatCircle_neg (ι := ι) (n := n) z]
    abel

end CapSum

/-! ### Smooth isotopy of boosted connected sums and associativity -/

section BoostConnectedSum

variable {K K₁ K₂ K₃ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}

private theorem connectedSum_congr {K₁' K₂' : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}
    {h₁ : IsConnectedSumPosition ι K₁} {h₂ : IsConnectedSumPosition ι K₂}
    {h₁' : IsConnectedSumPosition ι K₁'} {h₂' : IsConnectedSumPosition ι K₂'}
    (e₁ : K₁ = K₁') (e₂ : K₂ = K₂') :
    connectedSum K₁ K₂ h₁ h₂ = connectedSum K₁' K₂' h₁' h₂' := by subst e₁ e₂; rfl

private theorem im_circleBoostDiffeotopy_nonpos {c : ℝ} (hc : 0 ≤ c) (t : unitInterval)
    {w : Circle} (hw : (w : ℂ).im ≤ 0) :
    ((circleBoostDiffeotopy (m := ∞) (-c) (t, w) : Circle) : ℂ).im ≤ 0 := by
  have hm := monotone_inner_sphereBoost (v := Complex.I) (x := (w : ℂ)) (by simp)
    (Circle.norm_coe w) (by nlinarith [t.2.1] : -c * (t : ℝ) ≤ 0)
  simp only [sphereBoost_zero, id_eq, Complex.real_inner_I_right] at hm
  rw [coe_circleBoostDiffeotopy_apply]; linarith

/-- **Boosting both summands of a connected sum by nonnegative rapidities is a smooth isotopy.** -/
theorem smoothIsotopic_connectedSum_boost_boost (h₁ : IsConnectedSumPosition ι K₁)
    (h₂ : IsConnectedSumPosition ι K₂) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    SmoothIsotopic (connectedSum K₁ K₂ h₁ h₂).toContMDiffMap
      (connectedSum (boost ι a K₁) (boost ι b K₂)
        (IsConnectedSumPosition.boost h₁ ha)
        (IsConnectedSumPosition.boost h₂ hb)).toContMDiffMap := by
  let h₁t (t : unitInterval) := IsConnectedSumPosition.boost h₁ (mul_nonneg ha t.2.1)
  let h₂t (t : unitInterval) := IsConnectedSumPosition.boost h₂ (mul_nonneg hb t.2.1)
  let F : unitInterval × Circle → sphere (0 : E) 1 := fun p ↦
    connectedSum (boost ι (a * p.1) K₁) (boost ι (b * p.1) K₂) (h₁t p.1) (h₂t p.1) p.2
  let ρ := (LinearMap.range ι.toLinearMap)ᗮ.reflection.unitSphereDiffeomorph (n := n) (k := n) ∞
  let G (c : ℝ) (L : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1))
      (p : unitInterval × Circle) : sphere (0 : E) 1 :=
    sphereBoostDiffeotopy (n := n) (m := ∞) ι.norm_map_I c
      (p.1, L (circleBoostDiffeotopy (m := ∞) (-c) p))
  have hG_smooth (c : ℝ) (L : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
      ContMDiff ((𝓡∂ 1).prod (𝓡 1)) (𝓡 n) ∞ (G c L) :=
    (sphereBoostDiffeotopy (n := n) (m := ∞) ι.norm_map_I c).contMDiff.comp
      (contMDiff_fst.prodMk (L.contMDiff.comp (circleBoostDiffeotopy (m := ∞) (-c)).contMDiff))
  have hF₂_smooth : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) (𝓡 n) ∞
      (fun p : unitInterval × Circle ↦ ρ (G b K₂ (p.1, circleRotationHom (-1) p.2))) :=
    ρ.contMDiff.comp ((hG_smooth b K₂).comp
      (contMDiff_fst.prodMk ((circleRotationHom (-1)).contMDiff.comp contMDiff_snd)))
  have hΨ_eq (c : ℝ) (t : unitInterval) (w : Circle) :
      (circleBoostDiffeotopy (m := ∞) (-(c * t))).final w =
        circleBoostDiffeotopy (m := ∞) (-c) (t, w) := Subtype.ext <| by
    rw [coe_circleBoostDiffeotopy_final_apply, coe_circleBoostDiffeotopy_apply, neg_mul]
  have hF_nonneg {p : unitInterval × Circle} (hp : 0 ≤ (p.2 : ℂ).im) : F p = G a K₁ p := by
    dsimp only [F, G]; rw [connectedSum_apply_of_im_nonneg _ _ hp]
    exact Subtype.ext (by rw [coe_boost_apply, hΨ_eq, coe_sphereBoostDiffeotopy_apply])
  have hF_neg {p : unitInterval × Circle} (hp : (p.2 : ℂ).im < 0) :
      F p = ρ (G b K₂ (p.1, circleRotationHom (-1) p.2)) := Subtype.ext <| by
    dsimp only [F, G, ρ]
    rw [coe_connectedSum_apply_of_im_neg _ _ hp, coe_boost_apply, hΨ_eq,
      circleRotationHom_apply_apply, neg_one_mul,
      LinearIsometryEquiv.coe_unitSphereDiffeomorph_apply, coe_sphereBoostDiffeotopy_apply]
  have hs : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) (𝓡 n) ∞ F := fun p₀ ↦ by
    have him : Continuous fun p : unitInterval × Circle ↦ (p.2 : ℂ).im :=
      Complex.continuous_im.comp (continuous_subtype_val.comp continuous_snd)
    rcases lt_trichotomy (p₀.2 : ℂ).im 0 with hp₀ | hp₀ | hp₀
    · refine hF₂_smooth.contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt him continuous_const).mem_nhds hp₀] with _ hp using hF_neg hp
    · refine ((greatCircle (n := n) ι).contMDiff.comp contMDiff_snd).contMDiffAt
        |>.congr_of_eventuallyEq ?_
      set U₁ := {z : Circle | ⇑K₁ =ᶠ[𝓝 z] ⇑(greatCircle (n := n) ι)}
      set U₂ := {z : Circle | ⇑K₂ =ᶠ[𝓝 z] ⇑(greatCircle (n := n) ι)}
      have hU₁ : IsOpen U₁ := isOpen_setOfPred_eventually_nhds
      have hU₂ : IsOpen U₂ := isOpen_setOfPred_eventually_nhds
      have hg₁ := (circleBoostDiffeotopy (m := ∞) (-a)).contMDiff.continuous
      have hg₂ : Continuous
          (fun p : unitInterval × Circle ↦ circleBoostDiffeotopy (m := ∞) (-b) (p.1, -p.2)) :=
        (circleBoostDiffeotopy (m := ∞) (-b)).contMDiff.continuous.comp
          (continuous_fst.prodMk (continuous_neg.comp continuous_snd))
      filter_upwards [(hU₁.preimage hg₁).mem_nhds
          (h₁.eventuallyEq_greatCircle (im_circleBoostDiffeotopy_nonpos ha p₀.1 hp₀.le)),
        (hU₂.preimage hg₂).mem_nhds
          (h₂.eventuallyEq_greatCircle (im_circleBoostDiffeotopy_nonpos hb p₀.1 (by simp [hp₀])))]
        with p hp₁ hp₂
      rcases le_or_gt 0 (p.2 : ℂ).im with hp | hp
      · rw [hF_nonneg hp]
        change sphereBoostDiffeotopy (n := n) (m := ∞) ι.norm_map_I a
          (p.1, K₁ (circleBoostDiffeotopy (m := ∞) (-a) (p.1, p.2))) = greatCircle (n := n) ι p.2
        rw [EventuallyEq.eq_of_nhds hp₁, sphereBoostDiffeotopy_greatCircle_circleBoostDiffeotopy]
      · rw [hF_neg hp]; apply Subtype.ext
        change (ρ (sphereBoostDiffeotopy (n := n) (m := ∞) ι.norm_map_I b
          (p.1, K₂ (circleBoostDiffeotopy (m := ∞) (-b) (p.1, circleRotationHom (-1) p.2)))) : E) =
          (greatCircle (n := n) ι p.2 : E)
        rw [circleRotationHom_apply_apply, neg_one_mul, EventuallyEq.eq_of_nhds hp₂,
          sphereBoostDiffeotopy_greatCircle_circleBoostDiffeotopy,
          LinearIsometryEquiv.coe_unitSphereDiffeomorph_apply, reflection_greatCircle_neg,
          coe_greatCircle_apply]
    · refine (hG_smooth a K₁).contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const him).mem_nhds hp₀] with _ hp using hF_nonneg hp.le
  exact smoothIsotopic_def.mpr ⟨{
    toContMDiffMap := ⟨F, hs⟩
    map_zero_left := fun z ↦ by
      dsimp only [ContMDiffMap.coeFn_mk, F, SmoothEmbedding.coe_toContMDiffMap]
      rw [connectedSum_congr (by simp [boost_zero]) (by simp [boost_zero]) (h₁' := h₁) (h₂' := h₂)]
    map_one_left := fun z ↦ by
      dsimp only [ContMDiffMap.coeFn_mk, F, SmoothEmbedding.coe_toContMDiffMap]
      rw [connectedSum_congr (by simp) (by simp)
        (h₁' := IsConnectedSumPosition.boost h₁ ha)
        (h₂' := IsConnectedSumPosition.boost h₂ hb)]
    isSmoothEmbedding := fun t ↦ (connectedSum _ _ (h₁t t) (h₂t t)).isSmoothEmbedding }⟩

/-- **Boosting both summands of a connected sum by `a ≥ 0` is a smooth isotopy.** -/
theorem smoothIsotopic_connectedSum_boost (h₁ : IsConnectedSumPosition ι K₁)
    (h₂ : IsConnectedSumPosition ι K₂) {a : ℝ} (ha : 0 ≤ a) :
    SmoothIsotopic (connectedSum K₁ K₂ h₁ h₂).toContMDiffMap
      (connectedSum (boost ι a K₁) (boost ι a K₂)
        (IsConnectedSumPosition.boost h₁ ha)
        (IsConnectedSumPosition.boost h₂ ha)).toContMDiffMap :=
  smoothIsotopic_connectedSum_boost_boost h₁ h₂ ha ha

/-- **Boosting the first summand of a connected sum by `a ≥ 0` is a smooth isotopy.** -/
theorem smoothIsotopic_connectedSum_boost_left (h₁ : IsConnectedSumPosition ι K₁)
    (h₂ : IsConnectedSumPosition ι K₂) {a : ℝ} (ha : 0 ≤ a) :
    SmoothIsotopic (connectedSum K₁ K₂ h₁ h₂).toContMDiffMap
      (connectedSum (boost ι a K₁) K₂ (IsConnectedSumPosition.boost h₁ ha) h₂).toContMDiffMap :=
  connectedSum_congr rfl (boost_zero ι K₂)
      (h₁' := IsConnectedSumPosition.boost h₁ ha) (h₂' := h₂) ▸
    smoothIsotopic_connectedSum_boost_boost h₁ h₂ ha le_rfl

/-- **Boosting the second summand of a connected sum by `a ≥ 0` is a smooth isotopy.** -/
theorem smoothIsotopic_connectedSum_boost_right (h₁ : IsConnectedSumPosition ι K₁)
    (h₂ : IsConnectedSumPosition ι K₂) {a : ℝ} (ha : 0 ≤ a) :
    SmoothIsotopic (connectedSum K₁ K₂ h₁ h₂).toContMDiffMap
      (connectedSum K₁ (boost ι a K₂) h₁ (IsConnectedSumPosition.boost h₂ ha)).toContMDiffMap :=
  connectedSum_congr (boost_zero ι K₁) rfl
      (h₁' := h₁) (h₂' := IsConnectedSumPosition.boost h₂ ha) ▸
    smoothIsotopic_connectedSum_boost_boost h₁ h₂ le_rfl ha

/-- **Boosting both summands of a connected sum by `a ≥ 0` is a smooth ambient isotopy.** -/
theorem smoothAmbientIsotopic_connectedSum_boost (h₁ : IsConnectedSumPosition ι K₁)
    (h₂ : IsConnectedSumPosition ι K₂) {a : ℝ} (ha : 0 ≤ a) :
    (connectedSum K₁ K₂ h₁ h₂).SmoothAmbientIsotopic
      (connectedSum (boost ι a K₁) (boost ι a K₂)
        (IsConnectedSumPosition.boost h₁ ha) (IsConnectedSumPosition.boost h₂ ha)) :=
  toSmoothAmbientIsotopic (smoothIsotopic_connectedSum_boost h₁ h₂ ha)

/-- **Boosting the first summand of a connected sum by `a ≥ 0` is a smooth ambient isotopy.** -/
theorem smoothAmbientIsotopic_connectedSum_boost_left (h₁ : IsConnectedSumPosition ι K₁)
    (h₂ : IsConnectedSumPosition ι K₂) {a : ℝ} (ha : 0 ≤ a) :
    (connectedSum K₁ K₂ h₁ h₂).SmoothAmbientIsotopic
      (connectedSum (boost ι a K₁) K₂ (IsConnectedSumPosition.boost h₁ ha) h₂) :=
  toSmoothAmbientIsotopic (smoothIsotopic_connectedSum_boost_left h₁ h₂ ha)

/-- **Boosting the second summand of a connected sum by `a ≥ 0` is a smooth ambient isotopy.** -/
theorem smoothAmbientIsotopic_connectedSum_boost_right (h₁ : IsConnectedSumPosition ι K₁)
    (h₂ : IsConnectedSumPosition ι K₂) {a : ℝ} (ha : 0 ≤ a) :
    (connectedSum K₁ K₂ h₁ h₂).SmoothAmbientIsotopic
      (connectedSum K₁ (boost ι a K₂) h₁ (IsConnectedSumPosition.boost h₂ ha)) :=
  toSmoothAmbientIsotopic (smoothIsotopic_connectedSum_boost_right h₁ h₂ ha)

/-! ### Smooth-isotopy and ambient-isotopy associativity -/

private abbrev capRadius : ℝ := 19 / 20

private abbrev capPoint : Circle := Circle.exp (7 * π / 4)

private theorem circleExp_pi_add_three_pi_div_four : Circle.exp (π + 3 * π / 4) = capPoint := by
  rw [capPoint]; congr 1; ring

private def pathTwo (t : unitInterval) : Fin 2 → Circle :=
  ![Circle.exp 0, Circle.exp (π + 3 * π / 4 * t)]

private def pathThree (t : unitInterval) : Fin 3 → Circle :=
  ![Circle.exp 0, Circle.exp (π + 3 * π / 4 * t), Circle.exp (3 * π / 4 + π / 4 * t)]

private theorem pathTwo_zero : pathTwo 0 = ![1, -1] := by
  funext j; fin_cases j <;> simp [pathTwo, Circle.exp_pi]

private theorem pathTwo_one : pathTwo 1 = ![1, capPoint] := by
  funext j; fin_cases j
  exacts [by simp [pathTwo],
    by simp only [pathTwo, Set.Icc.coe_one, mul_one]; exact circleExp_pi_add_three_pi_div_four]

private theorem pathThree_zero : pathThree 0 = ![1, -1, -capPoint] := by
  have h3 : Circle.exp (3 * π / 4) = -capPoint := by
    rw [← circleExp_pi_add_three_pi_div_four, Circle.exp_add, Circle.exp_pi, neg_mul, one_mul,
      neg_neg]
  funext j; fin_cases j <;> simp [pathThree, Circle.exp_pi, h3]

private theorem pathThree_one : pathThree 1 = ![1, capPoint, -1] := by
  funext j; fin_cases j
  exacts [by simp [pathThree],
    by simp only [pathThree, Set.Icc.coe_one, mul_one]; exact circleExp_pi_add_three_pi_div_four,
    by simp [pathThree, show 3 * π / 4 + π / 4 = π by ring, Circle.exp_pi]]

private theorem re_pathTwo_one (j : Fin 2) :
    0 ≤ (pathTwo 1 j : ℂ).re ∧ 1 - (pathTwo 1 j : ℂ).re ^ 2 < capRadius ^ 2 := by
  rw [pathTwo_one]; fin_cases j
  · simp [capRadius]
  · change 0 ≤ (capPoint : ℂ).re ∧ 1 - (capPoint : ℂ).re ^ 2 < capRadius ^ 2
    rw [capPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      show 7 * π / 4 = -(π / 4) + 2 * π by ring, cos_add_two_pi, cos_neg, cos_pi_div_four]
    refine ⟨by positivity, ?_⟩; rw [div_pow, sq_sqrt (by norm_num)]; norm_num [capRadius]

private theorem contMDiff_circleExp_linear (a b : ℝ) :
    ContMDiff (𝓡∂ 1) (𝓡 1) ∞ fun t : unitInterval ↦ Circle.exp (a + b * t) :=
  contMDiff_circleExp.comp
    (contMDiff_const.add (contMDiff_const.mul (contMDiff_subtypeVal_Icc (x := 0) (y := 1))))

private theorem contMDiff_pathTwo (j : Fin 2) :
    ContMDiff (𝓡∂ 1) (𝓡 1) ∞ fun t ↦ pathTwo t j := by
  fin_cases j; exacts [contMDiff_const, contMDiff_circleExp_linear _ _]

private theorem contMDiff_pathThree (j : Fin 3) :
    ContMDiff (𝓡∂ 1) (𝓡 1) ∞ fun t ↦ pathThree t j := by
  fin_cases j
  exacts [contMDiff_const, contMDiff_circleExp_linear _ _, contMDiff_circleExp_linear _ _]

private theorem inner_circleExp_lt {a b : ℝ}
    (h : π / 4 ≤ a - b ∧ a - b ≤ 7 * π / 4 ∨ π / 4 ≤ b - a ∧ b - a ≤ 7 * π / 4) :
    ⟪(Circle.exp a : ℂ), (Circle.exp b : ℂ)⟫ < 2 * capRadius ^ 2 - 1 := by
  have hcos {x : ℝ} (hx : π / 4 ≤ x) (hx' : x ≤ 7 * π / 4) : cos x < 2 * capRadius ^ 2 - 1 := by
    have hle : cos x ≤ cos (π / 4) := by
      rcases le_or_gt x π with hπ | hπ
      · exact cos_le_cos_of_nonneg_of_le_pi (by positivity) hπ hx
      · rw [← cos_two_pi_sub]
        exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
    rw [cos_pi_div_four] at hle
    have hsqrt : √2 < 161 / 100 := by rw [sqrt_lt' (by norm_num)]; norm_num
    norm_num [capRadius]; linarith
  rw [Circle.inner_exp_exp]
  rcases h with h | h
  exacts [hcos h.1 h.2, by rw [← cos_neg, neg_sub]; exact hcos h.1 h.2]

private theorem inner_pathTwo_lt (t : unitInterval) :
    Pairwise fun j k : Fin 2 ↦ ⟪(pathTwo t j : ℂ), (pathTwo t k : ℂ)⟫ < 2 * capRadius ^ 2 - 1 := by
  intro j k hjk; obtain ⟨t, ht₀, ht₁⟩ := t
  fin_cases j <;> fin_cases k <;> simp only [ne_eq, not_true_eq_false] at hjk <;>
    simp only [pathTwo, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  exacts [inner_circleExp_lt (Or.inr ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩),
    inner_circleExp_lt (Or.inl ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩)]

private theorem inner_pathThree_lt (t : unitInterval) :
    Pairwise fun j k : Fin 3 ↦
      ⟪(pathThree t j : ℂ), (pathThree t k : ℂ)⟫ < 2 * capRadius ^ 2 - 1 := by
  intro j k hjk; obtain ⟨t, ht₀, ht₁⟩ := t
  fin_cases j <;> fin_cases k <;> simp only [ne_eq, not_true_eq_false] at hjk <;>
    simp only [pathThree, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    exact inner_circleExp_lt (by
      first
      | exact Or.inl ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
      | exact Or.inr ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩)

/-- **The connected sum of knots is associative up to smooth isotopy.** For knots `K₁`, `K₂`, `K₃`
in connected-sum position for `ι`, there exist knots `P` and `Q` in connected-sum position,
smoothly isotopic to `K₁ # K₂` and to `K₂ # K₃`, with `P # K₃` smoothly isotopic to `K₁ # Q`. -/
theorem exists_smoothIsotopic_connectedSum_assoc (h₁ : IsConnectedSumPosition ι K₁)
    (h₂ : IsConnectedSumPosition ι K₂) (h₃ : IsConnectedSumPosition ι K₃) :
    ∃ (P Q : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1))
      (hP : IsConnectedSumPosition ι P) (hQ : IsConnectedSumPosition ι Q),
      SmoothIsotopic (connectedSum K₁ K₂ h₁ h₂).toContMDiffMap P.toContMDiffMap ∧
        SmoothIsotopic (connectedSum K₂ K₃ h₂ h₃).toContMDiffMap Q.toContMDiffMap ∧
        SmoothIsotopic (connectedSum P K₃ hP h₃).toContMDiffMap
          (connectedSum K₁ Q h₁ hQ).toContMDiffMap := by
  have hr : (0 : ℝ) < capRadius := by norm_num [capRadius]
  have hr₁ : capRadius < 1 := by norm_num [capRadius]
  obtain ⟨a, ha₁, ha₂, ha₃, ha⟩ :=
    ((eventually_isCapPosition_boost_of_pos h₁ hr₁).and
      ((eventually_isCapPosition_boost_of_pos h₂ hr₁).and
        ((eventually_isCapPosition_boost_of_pos h₃ hr₁).and
          (eventually_ge_atTop 0)))).exists
  set L₁ := boost ι a K₁; set L₂ := boost ι a K₂; set L₃ := boost ι a K₃
  have hcap₂ (L L' : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1))
      (hL : IsCapPosition ι capRadius L) (hL' : IsCapPosition ι capRadius L') (t : unitInterval) :
      IsCapConfiguration ι capRadius (pathTwo t) ![L, L'] :=
    ⟨hr, fun j ↦ by fin_cases j <;> assumption, inner_pathTwo_lt t⟩
  have hcap₃ (t : unitInterval) : IsCapConfiguration ι capRadius (pathThree t) ![L₁, L₂, L₃] :=
    ⟨hr, fun j ↦ by fin_cases j <;> assumption, inner_pathThree_lt t⟩
  have hpos := fun j ↦ (re_pathTwo_one j).1; have hpos' := fun j ↦ (re_pathTwo_one j).2
  set P := capSum (hcap₂ L₁ L₂ ha₁ ha₂ 1); set Q := capSum (hcap₂ L₂ L₃ ha₂ ha₃ 1)
  have hP : IsConnectedSumPosition ι P :=
    (hcap₂ L₁ L₂ ha₁ ha₂ 1).isConnectedSumPosition_capSum hpos hpos'
  have hQ : IsConnectedSumPosition ι Q :=
    (hcap₂ L₂ L₃ ha₂ ha₃ 1).isConnectedSumPosition_capSum hpos hpos'
  have hslide₂ (L L' : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1))
      (hL : IsCapPosition ι capRadius L) (hL' : IsCapPosition ι capRadius L')
      (hL₀ : IsConnectedSumPosition ι L) (hL'₀ : IsConnectedSumPosition ι L') :
      SmoothIsotopic (connectedSum L L' hL₀ hL'₀).toContMDiffMap
        (capSum (hcap₂ L L' hL hL' 1)).toContMDiffMap := by
    rw [connectedSum_eq_capSum (hcap₂ L L' hL hL' 0) (by simp [pathTwo_zero])
      (by simp [pathTwo_zero])]
    exact smoothIsotopic_capSum contMDiff_pathTwo (hcap₂ L L' hL hL')
  refine ⟨P, Q, hP, hQ,
    (smoothIsotopic_connectedSum_boost h₁ h₂ ha).trans
      (hslide₂ L₁ L₂ ha₁ ha₂ (IsConnectedSumPosition.boost h₁ ha)
        (IsConnectedSumPosition.boost h₂ ha)) le_rfl,
    (smoothIsotopic_connectedSum_boost h₂ h₃ ha).trans
      (hslide₂ L₂ L₃ ha₂ ha₃ (IsConnectedSumPosition.boost h₂ ha)
        (IsConnectedSumPosition.boost h₃ ha)) le_rfl, ?_⟩
  have hA : connectedSum P L₃ hP (IsConnectedSumPosition.boost h₃ ha) = capSum (hcap₃ 1) :=
    connectedSum_capSum_eq (hcap₂ L₁ L₂ ha₁ ha₂ 1) (hcap₃ 1)
      (by simp [pathThree_one, pathTwo_one]) (by simp [pathThree_one, pathTwo_one])
      (by simp [pathThree_one]) hpos hpos' hP _
  have hB : connectedSum L₁ Q (IsConnectedSumPosition.boost h₁ ha) hQ = capSum (hcap₃ 0) :=
    connectedSum_capSum_eq' (hcap₂ L₂ L₃ ha₂ ha₃ 1) (hcap₃ 0) (by simp [pathThree_zero])
      (by simp [pathThree_zero, pathTwo_one]) (by simp [pathThree_zero, pathTwo_one]) hpos
      hpos' _ hQ
  have hmid : SmoothIsotopic
      (connectedSum P L₃ hP (IsConnectedSumPosition.boost h₃ ha)).toContMDiffMap
      (connectedSum L₁ Q (IsConnectedSumPosition.boost h₁ ha) hQ).toContMDiffMap := by
    rw [hA, hB]; exact (smoothIsotopic_capSum contMDiff_pathThree hcap₃).symm
  exact ((smoothIsotopic_connectedSum_boost_right hP h₃ ha).trans hmid le_rfl).trans
    (smoothIsotopic_connectedSum_boost_left h₁ hQ ha).symm le_rfl

/-- **The connected sum of knots is associative up to smooth ambient isotopy.** For knots `K₁`,
`K₂`, `K₃` in connected-sum position for `ι`, there exist knots `P` and `Q` in connected-sum
position, smoothly ambient isotopic to `K₁ # K₂` and to `K₂ # K₃`, with `P # K₃` smoothly ambient
isotopic to `K₁ # Q`. -/
theorem exists_smoothAmbientIsotopic_connectedSum_assoc (h₁ : IsConnectedSumPosition ι K₁)
    (h₂ : IsConnectedSumPosition ι K₂) (h₃ : IsConnectedSumPosition ι K₃) :
    ∃ (P Q : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1))
      (hP : IsConnectedSumPosition ι P) (hQ : IsConnectedSumPosition ι Q),
      (connectedSum K₁ K₂ h₁ h₂).SmoothAmbientIsotopic P ∧
        (connectedSum K₂ K₃ h₂ h₃).SmoothAmbientIsotopic Q ∧
        (connectedSum P K₃ hP h₃).SmoothAmbientIsotopic (connectedSum K₁ Q h₁ hQ) :=
  let ⟨P, Q, hP, hQ, h₁₂, h₂₃, hPQ⟩ := exists_smoothIsotopic_connectedSum_assoc h₁ h₂ h₃
  ⟨P, Q, hP, hQ, toSmoothAmbientIsotopic h₁₂, toSmoothAmbientIsotopic h₂₃,
    toSmoothAmbientIsotopic hPQ⟩

/-- **The connected sum of knots is associative up to smooth concordance.** For knots `K₁`, `K₂`,
`K₃` in connected-sum position for `ι`, there exist knots `P` and `Q` in connected-sum position,
smoothly concordant to `K₁ # K₂` and to `K₂ # K₃`, with `P # K₃` smoothly concordant to
`K₁ # Q`. -/
theorem exists_concordant_connectedSum_assoc (h₁ : IsConnectedSumPosition ι K₁)
    (h₂ : IsConnectedSumPosition ι K₂) (h₃ : IsConnectedSumPosition ι K₃) :
    ∃ (P Q : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1))
      (hP : IsConnectedSumPosition ι P) (hQ : IsConnectedSumPosition ι Q),
      SmoothEmbedding.Concordant (connectedSum K₁ K₂ h₁ h₂) P ∧
        SmoothEmbedding.Concordant (connectedSum K₂ K₃ h₂ h₃) Q ∧
        SmoothEmbedding.Concordant (connectedSum P K₃ hP h₃) (connectedSum K₁ Q h₁ hQ) :=
  let ⟨P, Q, hP, hQ, h₁₂, h₂₃, hPQ⟩ := exists_smoothIsotopic_connectedSum_assoc h₁ h₂ h₃
  ⟨P, Q, hP, hQ,
    SmoothEmbedding.Concordant.of_smoothIsotopic h₁₂ (by simp) le_rfl,
    SmoothEmbedding.Concordant.of_smoothIsotopic h₂₃ (by simp) le_rfl,
    SmoothEmbedding.Concordant.of_smoothIsotopic hPQ (by simp) le_rfl⟩

/-- **Simultaneous associativity of connected sums** up to smooth isotopy, smooth ambient isotopy,
and smooth concordance for a single witness pair `(P, Q)` in connected-sum position. -/
theorem exists_connectedSum_assoc (h₁ : IsConnectedSumPosition ι K₁)
    (h₂ : IsConnectedSumPosition ι K₂) (h₃ : IsConnectedSumPosition ι K₃) :
    ∃ (P Q : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1))
      (hP : IsConnectedSumPosition ι P) (hQ : IsConnectedSumPosition ι Q),
      (SmoothIsotopic (connectedSum K₁ K₂ h₁ h₂).toContMDiffMap P.toContMDiffMap ∧
        (connectedSum K₁ K₂ h₁ h₂).SmoothAmbientIsotopic P ∧
        SmoothEmbedding.Concordant (connectedSum K₁ K₂ h₁ h₂) P) ∧
      (SmoothIsotopic (connectedSum K₂ K₃ h₂ h₃).toContMDiffMap Q.toContMDiffMap ∧
        (connectedSum K₂ K₃ h₂ h₃).SmoothAmbientIsotopic Q ∧
        SmoothEmbedding.Concordant (connectedSum K₂ K₃ h₂ h₃) Q) ∧
      (SmoothIsotopic (connectedSum P K₃ hP h₃).toContMDiffMap
          (connectedSum K₁ Q h₁ hQ).toContMDiffMap ∧
        (connectedSum P K₃ hP h₃).SmoothAmbientIsotopic (connectedSum K₁ Q h₁ hQ) ∧
        SmoothEmbedding.Concordant (connectedSum P K₃ hP h₃) (connectedSum K₁ Q h₁ hQ)) :=
  let ⟨P, Q, hP, hQ, h₁₂, h₂₃, hPQ⟩ := exists_smoothIsotopic_connectedSum_assoc h₁ h₂ h₃
  ⟨P, Q, hP, hQ,
    ⟨h₁₂, toSmoothAmbientIsotopic h₁₂,
      SmoothEmbedding.Concordant.of_smoothIsotopic h₁₂ (by simp) le_rfl⟩,
    ⟨h₂₃, toSmoothAmbientIsotopic h₂₃,
      SmoothEmbedding.Concordant.of_smoothIsotopic h₂₃ (by simp) le_rfl⟩,
    ⟨hPQ, toSmoothAmbientIsotopic hPQ,
      SmoothEmbedding.Concordant.of_smoothIsotopic hPQ (by simp) le_rfl⟩⟩

end BoostConnectedSum

end PaperLib.SmoothCircleEmbedding

end
