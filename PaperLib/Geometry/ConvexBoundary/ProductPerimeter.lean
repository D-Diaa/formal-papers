module

public import PaperLib.Geometry.ConvexBoundary.ConvexPerimeter
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Convex.Measure
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.BoundedVariation.Convex
import TauCeti.Analysis.BoundedVariation.Dilation
import TauCeti.Analysis.BoundedVariation.Isometry
import TauCeti.Analysis.BoundedVariation.ParallelVolume
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Product Perimeter Formula, Orthogonal Ratio Additivity, and Convex Surface-Area Bounds

This module proves the exact De Giorgi perimeter formula for products of open finite-volume sets
in Euclidean $L^2$ products `WithLp 2 (E₁ × E₂)`, deduces orthogonal subspace perimeter and
surface-area-to-volume ratio additivity, establishes the linear-equivalence distortion bound for
surface-area-to-volume ratios, and proves the inradius upper bound `P(K) / vol(K) ≤ dim E / R`
for compact convex sets containing a ball of radius `R`.

## Main declarations

- `MeasureTheory.perimeter_prod`: exact product perimeter formula
  `P(O × G) = P(O) * vol(G) + vol(O) * P(G)` for open finite-volume sets `O ⊆ E₁`, `G ⊆ E₂`.
- `MeasureTheory.perimeter_add_of_orthogonal`: orthogonal subspace decomposition of perimeter for
  open finite-volume subsets of `Vᗮ` and `V`.
- `MeasureTheory.volume_add_of_orthogonal`: volume factorization for orthogonal sums of subsets
  of `Vᗮ` and `V`.
- `Convex.perimeter_toReal_div_volumeReal_add_of_orthogonal` and
  `Convex.euclideanHausdorffMeasure_frontier_add_of_orthogonal`: exact additivity of the
  perimeter-to-volume and boundary-Hausdorff-to-volume ratios for orthogonal sums of convex bodies
  with nonempty interior.
- `MeasureTheory.perimeter_image_continuousLinearEquiv_mul_le`: perimeter distortion under any
  continuous linear equivalence `T : E₁ ≃L[ℝ] E₂`.
- `Convex.perimeter_toReal_div_volumeReal_linearEquiv_le` and
  `Convex.euclideanHausdorffMeasure_frontier_div_volumeReal_linearEquiv_le`: ratio distortion
  bounds under `T : E₁ ≃L[ℝ] E₂`.
- `Convex.perimeter_toReal_div_volumeReal_le_of_closedBall_subset` and
  `Convex.euclideanHausdorffMeasure_frontier_div_volumeReal_le_of_closedBall_subset`: inradius
  surface-area ratio bound `P(K) / vol(K) ≤ dim E / R`.
- `MeasureTheory.perimeter_prod_rectangle_witness` and
  `MeasureTheory.not_perimeter_prod_of_infinite_volume`: non-vacuity and sharpness witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TestFunction TopologicalSpace
open scoped Distributions ENNReal NNReal Pointwise RealInnerProductSpace Topology

/-! ### 1. Product Perimeter Formula -/

namespace MeasureTheory

section ProductPerimeter

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂]

/-- Coordinatewise `E₁`-slice `x ↦ (Φ (toLp 2 (x, y))).fst` of a test vector field on
`WithLp 2 (E₁ × E₂)`. -/
private def sliceFst (Φ : 𝓓((⊤ : Opens (WithLp 2 (E₁ × E₂))), WithLp 2 (E₁ × E₂))) (y : E₂) :
    𝓓((⊤ : Opens E₁), E₁) :=
  let f : E₁ → E₁ := fun x ↦ (Φ (WithLp.toLp 2 (x, y))).fst
  have hcont : ContDiff ℝ (⊤ : ℕ∞) f :=
    (WithLp.fstL 2 ℝ E₁ E₂).contDiff.comp <| Φ.contDiff.comp <|
      (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.contDiff.comp
        (contDiff_id.prodMk contDiff_const)
  have hsupp : HasCompactSupport f := by
    have hK : IsCompact (Prod.fst '' (WithLp.ofLp '' tsupport (Φ : WithLp 2 (E₁ × E₂) → _))) :=
      (Φ.hasCompactSupport.isCompact.image (WithLp.prod_continuous_ofLp 2 E₁ E₂)).image
        continuous_fst
    refine HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ ?_
    refine ⟨(x, y), ⟨WithLp.toLp 2 (x, y), ?_, rfl⟩, rfl⟩
    refine subset_tsupport _ fun h0 ↦ hx ?_
    simp [f, h0]
  ⟨f, hcont, hsupp, by simp⟩

omit [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁]
  [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] in
@[simp]
private lemma sliceFst_apply (Φ : 𝓓((⊤ : Opens (WithLp 2 (E₁ × E₂))), WithLp 2 (E₁ × E₂)))
    (y : E₂) (x : E₁) : sliceFst Φ y x = (Φ (WithLp.toLp 2 (x, y))).fst :=
  rfl

/-- Coordinatewise `E₂`-slice `y ↦ (Φ (toLp 2 (x, y))).snd` of a test vector field on
`WithLp 2 (E₁ × E₂)`. -/
private def sliceSnd (Φ : 𝓓((⊤ : Opens (WithLp 2 (E₁ × E₂))), WithLp 2 (E₁ × E₂))) (x : E₁) :
    𝓓((⊤ : Opens E₂), E₂) :=
  let f : E₂ → E₂ := fun y ↦ (Φ (WithLp.toLp 2 (x, y))).snd
  have hcont : ContDiff ℝ (⊤ : ℕ∞) f :=
    (WithLp.sndL 2 ℝ E₁ E₂).contDiff.comp <| Φ.contDiff.comp <|
      (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.contDiff.comp
        (contDiff_const.prodMk contDiff_id)
  have hsupp : HasCompactSupport f := by
    have hK : IsCompact (Prod.snd '' (WithLp.ofLp '' tsupport (Φ : WithLp 2 (E₁ × E₂) → _))) :=
      (Φ.hasCompactSupport.isCompact.image (WithLp.prod_continuous_ofLp 2 E₁ E₂)).image
        continuous_snd
    refine HasCompactSupport.of_support_subset_isCompact hK fun y hy ↦ ?_
    refine ⟨(x, y), ⟨WithLp.toLp 2 (x, y), ?_, rfl⟩, rfl⟩
    refine subset_tsupport _ fun h0 ↦ hy ?_
    simp [f, h0]
  ⟨f, hcont, hsupp, by simp⟩

omit [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁]
  [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] in
@[simp]
private lemma sliceSnd_apply (Φ : 𝓓((⊤ : Opens (WithLp 2 (E₁ × E₂))), WithLp 2 (E₁ × E₂)))
    (x : E₁) (y : E₂) : sliceSnd Φ x y = (Φ (WithLp.toLp 2 (x, y))).snd :=
  rfl

omit [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace E₂] [BorelSpace E₂] in
/-- Pointwise divergence splitting on `WithLp 2 (E₁ × E₂)`:
`div Φ (toLp 2 (x, y)) = div₁ (sliceFst Φ y) x + div₂ (sliceSnd Φ x) y`. -/
private lemma divergenceCLM_toLp_eq_add
    (Φ : 𝓓((⊤ : Opens (WithLp 2 (E₁ × E₂))), WithLp 2 (E₁ × E₂))) (x : E₁) (y : E₂) :
    divergenceCLM Φ (WithLp.toLp 2 (x, y)) =
      divergenceCLM (sliceFst Φ y) x + divergenceCLM (sliceSnd Φ x) y := by
  let b₁ : Module.Basis (Fin (finrank ℝ E₁)) ℝ E₁ := (stdOrthonormalBasis ℝ E₁).toBasis
  let b₂ : Module.Basis (Fin (finrank ℝ E₂)) ℝ E₂ := (stdOrthonormalBasis ℝ E₂).toBasis
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toLinearEquiv
  let b : Module.Basis (Fin (finrank ℝ E₁) ⊕ Fin (finrank ℝ E₂)) ℝ (WithLp 2 (E₁ × E₂)) :=
    (b₁.prod b₂).map e
  rw [divergenceCLM_apply_eq_sum b, divergenceCLM_apply_eq_sum b₁, divergenceCLM_apply_eq_sum b₂,
    Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbi : b (Sum.inl i) = WithLp.toLp 2 (b₁ i, (0 : E₂)) := by
      simp [b, e]
    have hfun : (fun t : ℝ ↦ b.repr (Φ (WithLp.toLp 2 (x, y) + t • b (Sum.inl i))) (Sum.inl i)) =
        fun t : ℝ ↦ b₁.repr (sliceFst Φ y (x + t • b₁ i)) i := by
      ext t
      have hp : WithLp.toLp 2 (x, y) + t • b (Sum.inl i) =
          WithLp.toLp 2 (x + t • b₁ i, y) := by
        rw [hbi]
        apply (WithLp.equiv 2 (E₁ × E₂)).injective
        simp
      rw [hp]
      simp [b, e]
    simp only [lineDeriv, deriv, hfun]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hbj : b (Sum.inr j) = WithLp.toLp 2 ((0 : E₁), b₂ j) := by
      simp [b, e]
    have hfun : (fun t : ℝ ↦ b.repr (Φ (WithLp.toLp 2 (x, y) + t • b (Sum.inr j))) (Sum.inr j)) =
        fun t : ℝ ↦ b₂.repr (sliceSnd Φ x (y + t • b₂ j)) j := by
      ext t
      have hp : WithLp.toLp 2 (x, y) + t • b (Sum.inr j) =
          WithLp.toLp 2 (x, y + t • b₂ j) := by
        rw [hbj]
        apply (WithLp.equiv 2 (E₁ × E₂)).injective
        simp
      rw [hp]
      simp [b, e]
    simp only [lineDeriv, deriv, hfun]

omit [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁]
  [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] in
/-- `‖sliceFst Φ y x‖ ≤ ‖Φ (toLp 2 (x, y))‖`. -/
private lemma norm_sliceFst_le
    (Φ : 𝓓((⊤ : Opens (WithLp 2 (E₁ × E₂))), WithLp 2 (E₁ × E₂))) (x : E₁) (y : E₂) :
    ‖sliceFst Φ y x‖ ≤ ‖Φ (WithLp.toLp 2 (x, y))‖ :=
  WithLp.norm_fst_le (p := 2) (α := E₁) (β := E₂) (Φ (WithLp.toLp 2 (x, y)))

omit [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁]
  [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] in
/-- `‖sliceSnd Φ x y‖ ≤ ‖Φ (toLp 2 (x, y))‖`. -/
private lemma norm_sliceSnd_le
    (Φ : 𝓓((⊤ : Opens (WithLp 2 (E₁ × E₂))), WithLp 2 (E₁ × E₂))) (x : E₁) (y : E₂) :
    ‖sliceSnd Φ x y‖ ≤ ‖Φ (WithLp.toLp 2 (x, y))‖ :=
  WithLp.norm_snd_le (p := 2) (α := E₁) (β := E₂) (Φ (WithLp.toLp 2 (x, y)))

omit [MeasurableSpace E₁] [BorelSpace E₁] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] in
/-- The first-coordinate divergence `(x, y) ↦ div₁ (sliceFst Φ y) x` is continuous on `E₁ × E₂`. -/
private lemma continuous_divergenceCLM_sliceFst
    (Φ : 𝓓((⊤ : Opens (WithLp 2 (E₁ × E₂))), WithLp 2 (E₁ × E₂))) :
    Continuous (fun p : E₁ × E₂ ↦ divergenceCLM (sliceFst Φ p.2) p.1) := by
  let b₁ : Module.Basis (Fin (finrank ℝ E₁)) ℝ E₁ := (stdOrthonormalBasis ℝ E₁).toBasis
  let toL : E₁ × E₂ →L[ℝ] WithLp 2 (E₁ × E₂) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toContinuousLinearMap
  have hfun : (fun p : E₁ × E₂ ↦ divergenceCLM (sliceFst Φ p.2) p.1) =
      fun p : E₁ × E₂ ↦ ∑ i,
        b₁.repr (WithLp.fstL 2 ℝ E₁ E₂
          (fderiv ℝ (Φ : WithLp 2 (E₁ × E₂) → _) (toL p) (toL (b₁ i, 0)))) i := by
    ext ⟨x, y⟩
    rw [divergenceCLM_apply_eq_sum b₁]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdΦ := (Φ.contDiff.differentiable (by simp) (toL (x, y))).hasFDerivAt
    have hdL : HasFDerivAt (fun x' : E₁ ↦ toL (x', y))
        (toL.comp (ContinuousLinearMap.inl ℝ E₁ E₂)) x :=
      toL.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)
    have hds : HasFDerivAt (sliceFst Φ y : E₁ → E₁)
        ((WithLp.fstL 2 ℝ E₁ E₂).comp
          ((fderiv ℝ (Φ : WithLp 2 (E₁ × E₂) → _) (toL (x, y))).comp
            (toL.comp (ContinuousLinearMap.inl ℝ E₁ E₂)))) x :=
      (WithLp.fstL 2 ℝ E₁ E₂).hasFDerivAt.comp x (hdΦ.comp x hdL)
    have hdc := (LinearMap.toContinuousLinearMap (b₁.coord i)).hasFDerivAt.comp x hds
    change lineDeriv ℝ (⇑(LinearMap.toContinuousLinearMap (b₁.coord i)) ∘ ⇑(sliceFst Φ y))
      x (b₁ i) = _
    rw [(hdc.hasLineDerivAt (b₁ i)).lineDeriv]
    simp
  rw [hfun]
  have hfd : Continuous (fun p : E₁ × E₂ ↦
      fderiv ℝ (Φ : WithLp 2 (E₁ × E₂) → _) (toL p)) :=
    (Φ.contDiff.continuous_fderiv (by simp)).comp toL.continuous
  classical
  induction (Finset.univ : Finset (Fin (finrank ℝ E₁))) using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    refine Continuous.add ?_ ih
    exact (LinearMap.toContinuousLinearMap (b₁.coord i)).continuous.comp <|
      (WithLp.fstL 2 ℝ E₁ E₂).continuous.comp (hfd.clm_apply continuous_const)

omit [MeasurableSpace E₁] [BorelSpace E₁] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] in
/-- The first-coordinate divergence `(x, y) ↦ div₁ (sliceFst Φ y) x` has compact support. -/
private lemma hasCompactSupport_divergenceCLM_sliceFst
    (Φ : 𝓓((⊤ : Opens (WithLp 2 (E₁ × E₂))), WithLp 2 (E₁ × E₂))) :
    HasCompactSupport (fun p : E₁ × E₂ ↦ divergenceCLM (sliceFst Φ p.2) p.1) := by
  have hK : IsCompact (WithLp.ofLp '' tsupport (Φ : WithLp 2 (E₁ × E₂) → _)) :=
    Φ.hasCompactSupport.isCompact.image (WithLp.prod_continuous_ofLp 2 E₁ E₂)
  refine HasCompactSupport.of_support_subset_isCompact hK fun ⟨x, y⟩ hxy ↦ ?_
  by_contra hnot
  refine hxy ?_
  have hnot' : WithLp.toLp 2 (x, y) ∉ tsupport (Φ : WithLp 2 (E₁ × E₂) → _) := fun hmem ↦
    hnot ⟨WithLp.toLp 2 (x, y), hmem, rfl⟩
  have hnhds : (tsupport (Φ : WithLp 2 (E₁ × E₂) → _))ᶜ ∈ 𝓝 (WithLp.toLp 2 (x, y)) :=
    (isClosed_tsupport _).isOpen_compl.mem_nhds hnot'
  have hloc : (sliceFst Φ y : E₁ → E₁) =ᶠ[𝓝 x] 0 := by
    have hcont : ContinuousAt (fun x' : E₁ ↦ WithLp.toLp 2 (x', y)) x :=
      ((WithLp.prod_continuous_toLp 2 E₁ E₂).comp
        (continuous_id.prodMk continuous_const)).continuousAt
    filter_upwards [hcont.preimage_mem_nhds hnhds] with x' hx'
    have h0 : Φ (WithLp.toLp 2 (x', y)) = 0 := image_eq_zero_of_notMem_tsupport hx'
    rw [sliceFst_apply, h0]
    simp
  change divergenceCLM (sliceFst Φ y) x = 0
  rw [divergenceCLM_apply, hloc.fderiv_eq]
  simp

/-- Upper bound in the product perimeter formula for any measurable sets of finite volume. -/
private lemma perimeter_prod_le {O : Set E₁} {G : Set E₂}
    (hOm : MeasurableSet O) (hGm : MeasurableSet G)
    (hOfin : volume O ≠ ∞) (hGfin : volume G ≠ ∞) :
    TauCeti.perimeter volume ⊤ (WithLp.toLp 2 '' (O ×ˢ G)) ≤
      TauCeti.perimeter volume ⊤ O * volume G + volume O * TauCeti.perimeter volume ⊤ G := by
  have hemb : MeasurableEmbedding (WithLp.toLp 2 : E₁ × E₂ → WithLp 2 (E₁ × E₂)) :=
    (MeasurableEquiv.toLp 2 (E₁ × E₂)).measurableEmbedding
  have hprod_meas : MeasurableSet (WithLp.toLp 2 '' (O ×ˢ G)) :=
    hemb.measurableSet_image.2 (hOm.prod hGm)
  rw [TauCeti.perimeter_eq_iSup hprod_meas.nullMeasurableSet]
  refine iSup₂_le fun Φ hΦ ↦ ?_
  have hint_prod : IntegrableOn (fun p : E₁ × E₂ ↦ divergenceCLM Φ (WithLp.toLp 2 p)) (O ×ˢ G)
      (volume.prod volume) := by
    have hcont : Continuous (fun p : E₁ × E₂ ↦ divergenceCLM Φ (WithLp.toLp 2 p)) :=
      (divergenceCLM Φ).continuous.comp (WithLp.prod_continuous_toLp 2 E₁ E₂)
    have hsupp : HasCompactSupport (fun p : E₁ × E₂ ↦ divergenceCLM Φ (WithLp.toLp 2 p)) :=
      (divergenceCLM Φ).hasCompactSupport.comp_homeomorph
        (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toHomeomorph
    exact (hcont.integrable_of_hasCompactSupport hsupp).integrableOn
  -- Split `div Φ` into `div₁ (sliceFst Φ y) x + div₂ (sliceSnd Φ x) y` on `O ×ˢ G`.
  have hcomp_eq : ∫ z in WithLp.toLp 2 '' (O ×ˢ G), divergenceCLM Φ z =
      ∫ p in O ×ˢ G, divergenceCLM Φ (WithLp.toLp 2 p) ∂(volume.prod volume) := by
    have hmp : MeasurePreserving (WithLp.toLp 2 : E₁ × E₂ → WithLp 2 (E₁ × E₂))
        (volume.prod volume) volume := WithLp.volume_preserving_toLp E₁ E₂
    have hpre : (WithLp.toLp 2 : E₁ × E₂ → WithLp 2 (E₁ × E₂)) ⁻¹'
        (WithLp.toLp 2 '' (O ×ˢ G)) = O ×ˢ G :=
      preimage_image_eq _ (WithLp.equiv 2 (E₁ × E₂)).symm.injective
    have h := hmp.setIntegral_preimage_emb hemb (divergenceCLM Φ) (WithLp.toLp 2 '' (O ×ˢ G))
    rw [hpre] at h
    exact h.symm
  have hint1 : IntegrableOn (fun p : E₁ × E₂ ↦ divergenceCLM (sliceFst Φ p.2) p.1) (O ×ˢ G)
      (volume.prod volume) :=
    ((continuous_divergenceCLM_sliceFst Φ).integrable_of_hasCompactSupport
      (hasCompactSupport_divergenceCLM_sliceFst Φ)).integrableOn
  have hint2 : IntegrableOn (fun p : E₁ × E₂ ↦ divergenceCLM (sliceSnd Φ p.1) p.2) (O ×ˢ G)
      (volume.prod volume) := by
    have heq : (fun p : E₁ × E₂ ↦ divergenceCLM (sliceSnd Φ p.1) p.2) =
        fun p : E₁ × E₂ ↦
          divergenceCLM Φ (WithLp.toLp 2 p) - divergenceCLM (sliceFst Φ p.2) p.1 := by
      ext ⟨x, y⟩
      linarith [divergenceCLM_toLp_eq_add Φ x y]
    rw [heq]
    exact hint_prod.sub hint1
  have hsplit : ∫ p in O ×ˢ G, divergenceCLM Φ (WithLp.toLp 2 p) ∂(volume.prod volume) =
      (∫ p in O ×ˢ G, divergenceCLM (sliceFst Φ p.2) p.1 ∂(volume.prod volume)) +
        ∫ p in O ×ˢ G, divergenceCLM (sliceSnd Φ p.1) p.2 ∂(volume.prod volume) := by
    rw [← integral_add hint1 hint2]
    refine setIntegral_congr_fun (hOm.prod hGm) fun ⟨x, y⟩ _ ↦ ?_
    exact divergenceCLM_toLp_eq_add Φ x y
  -- Bound the first integral via Fubini (`integral_prod_symm`).
  have hterm1 : ENNReal.ofReal
      (∫ p in O ×ˢ G, divergenceCLM (sliceFst Φ p.2) p.1 ∂(volume.prod volume)) ≤
      TauCeti.perimeter volume ⊤ O * volume G := by
    have hint1' : Integrable (fun p : E₁ × E₂ ↦ divergenceCLM (sliceFst Φ p.2) p.1)
        ((volume.restrict O).prod (volume.restrict G)) := by
      rwa [Measure.prod_restrict]
    rw [← Measure.prod_restrict, integral_prod_symm _ hint1']
    rcases eq_or_ne (TauCeti.perimeter volume ⊤ O) ∞ with hPtop | hPfin
    · rcases eq_or_ne (volume G) 0 with hG0 | hG0
      · have h0 : ∫ y in G, ∫ x in O, divergenceCLM (sliceFst Φ y) x = 0 := by
          rw [Measure.restrict_eq_zero.2 hG0, integral_zero_measure]
        rw [h0]
        simp
      · rw [hPtop, ENNReal.top_mul hG0]
        exact le_top
    · have hle_each (y : E₂) :
          ∫ x in O, divergenceCLM (sliceFst Φ y) x ≤ (TauCeti.perimeter volume ⊤ O).toReal := by
        have h1 : ENNReal.ofReal (∫ x in O, divergenceCLM (sliceFst Φ y) x) ≤
            TauCeti.perimeter volume ⊤ O := by
          rw [TauCeti.perimeter_eq_iSup hOm.nullMeasurableSet]
          exact le_iSup₂_of_le (sliceFst Φ y)
            (fun x ↦ (norm_sliceFst_le Φ x y).trans (hΦ _)) le_rfl
        exact (ENNReal.ofReal_le_iff_le_toReal hPfin).1 h1
      have hint_y : IntegrableOn (fun y : E₂ ↦ ∫ x in O, divergenceCLM (sliceFst Φ y) x) G volume :=
        hint1'.integral_prod_right
      have hmono : ∫ y in G, ∫ x in O, divergenceCLM (sliceFst Φ y) x ≤
          ∫ _ in G, (TauCeti.perimeter volume ⊤ O).toReal :=
        integral_mono_ae hint_y (integrableOn_const hGfin) (Eventually.of_forall hle_each)
      rw [setIntegral_const, smul_eq_mul, mul_comm] at hmono
      calc ENNReal.ofReal (∫ y in G, ∫ x in O, divergenceCLM (sliceFst Φ y) x)
          ≤ ENNReal.ofReal ((TauCeti.perimeter volume ⊤ O).toReal * volume.real G) :=
            ENNReal.ofReal_le_ofReal hmono
        _ = ENNReal.ofReal (TauCeti.perimeter volume ⊤ O).toReal *
              ENNReal.ofReal (volume.real G) :=
            ENNReal.ofReal_mul ENNReal.toReal_nonneg
        _ = TauCeti.perimeter volume ⊤ O * volume G := by
            rw [ENNReal.ofReal_toReal hPfin, ofReal_measureReal hGfin]
  -- Bound the second integral via Fubini (`integral_prod`).
  have hterm2 : ENNReal.ofReal
      (∫ p in O ×ˢ G, divergenceCLM (sliceSnd Φ p.1) p.2 ∂(volume.prod volume)) ≤
      volume O * TauCeti.perimeter volume ⊤ G := by
    have hint2' : Integrable (fun p : E₁ × E₂ ↦ divergenceCLM (sliceSnd Φ p.1) p.2)
        ((volume.restrict O).prod (volume.restrict G)) := by
      rwa [Measure.prod_restrict]
    rw [← Measure.prod_restrict, integral_prod _ hint2']
    rcases eq_or_ne (TauCeti.perimeter volume ⊤ G) ∞ with hPtop | hPfin
    · rcases eq_or_ne (volume O) 0 with hO0 | hO0
      · have h0 : ∫ x in O, ∫ y in G, divergenceCLM (sliceSnd Φ x) y = 0 := by
          rw [Measure.restrict_eq_zero.2 hO0, integral_zero_measure]
        rw [h0]
        simp
      · rw [hPtop, ENNReal.mul_top hO0]
        exact le_top
    · have hle_each (x : E₁) :
          ∫ y in G, divergenceCLM (sliceSnd Φ x) y ≤ (TauCeti.perimeter volume ⊤ G).toReal := by
        have h1 : ENNReal.ofReal (∫ y in G, divergenceCLM (sliceSnd Φ x) y) ≤
            TauCeti.perimeter volume ⊤ G := by
          rw [TauCeti.perimeter_eq_iSup hGm.nullMeasurableSet]
          exact le_iSup₂_of_le (sliceSnd Φ x)
            (fun y ↦ (norm_sliceSnd_le Φ x y).trans (hΦ _)) le_rfl
        exact (ENNReal.ofReal_le_iff_le_toReal hPfin).1 h1
      have hint_x : IntegrableOn (fun x : E₁ ↦ ∫ y in G, divergenceCLM (sliceSnd Φ x) y) O volume :=
        hint2'.integral_prod_left
      have hmono : ∫ x in O, ∫ y in G, divergenceCLM (sliceSnd Φ x) y ≤
          ∫ _ in O, (TauCeti.perimeter volume ⊤ G).toReal :=
        integral_mono_ae hint_x (integrableOn_const hOfin) (Eventually.of_forall hle_each)
      rw [setIntegral_const, smul_eq_mul] at hmono
      calc ENNReal.ofReal (∫ x in O, ∫ y in G, divergenceCLM (sliceSnd Φ x) y)
          ≤ ENNReal.ofReal (volume.real O * (TauCeti.perimeter volume ⊤ G).toReal) :=
            ENNReal.ofReal_le_ofReal hmono
        _ = ENNReal.ofReal (volume.real O) * ENNReal.ofReal (TauCeti.perimeter volume ⊤ G).toReal :=
            ENNReal.ofReal_mul measureReal_nonneg
        _ = volume O * TauCeti.perimeter volume ⊤ G := by
            rw [ofReal_measureReal hOfin, ENNReal.ofReal_toReal hPfin]
  rw [hcomp_eq, hsplit]
  exact ENNReal.ofReal_add_le.trans (add_le_add hterm1 hterm2)

/-- Lower bound in the product perimeter formula for arbitrary open sets. -/
private lemma perimeter_prod_ge {O : Set E₁} {G : Set E₂}
    (hOo : IsOpen O) (hGo : IsOpen G) :
    TauCeti.perimeter volume ⊤ O * volume G + volume O * TauCeti.perimeter volume ⊤ G ≤
      TauCeti.perimeter volume ⊤ (WithLp.toLp 2 '' (O ×ˢ G)) := by
  have hemb : MeasurableEmbedding (WithLp.toLp 2 : E₁ × E₂ → WithLp 2 (E₁ × E₂)) :=
    (MeasurableEquiv.toLp 2 (E₁ × E₂)).measurableEmbedding
  have hprod_meas : MeasurableSet (WithLp.toLp 2 '' (O ×ˢ G)) :=
    hemb.measurableSet_image.2 (hOo.measurableSet.prod hGo.measurableSet)
  rw [TauCeti.perimeter_eq_iSup hOo.measurableSet.nullMeasurableSet,
    TauCeti.perimeter_eq_iSup hGo.measurableSet.nullMeasurableSet]
  simp only [iSup_subtype', ENNReal.iSup_mul, ENNReal.mul_iSup]
  have : Nonempty {φ : 𝓓((⊤ : Opens E₁), E₁) // ∀ x, ‖φ x‖ ≤ 1} := ⟨⟨0, by simp⟩⟩
  have : Nonempty {φ : 𝓓((⊤ : Opens E₂), E₂) // ∀ y, ‖φ y‖ ≤ 1} := ⟨⟨0, by simp⟩⟩
  refine ENNReal.iSup_add_iSup_le fun ⟨φ₁, hφ₁⟩ ⟨φ₂, hφ₂⟩ ↦ ?_
  have key (ψ₁ : 𝓓((⊤ : Opens E₁), E₁)) (hψ₁ : ∀ x, ‖ψ₁ x‖ ≤ 1)
      (hI₁ : 0 ≤ ∫ x in O, divergenceCLM ψ₁ x)
      (ψ₂ : 𝓓((⊤ : Opens E₂), E₂)) (hψ₂ : ∀ y, ‖ψ₂ y‖ ≤ 1)
      (hI₂ : 0 ≤ ∫ y in G, divergenceCLM ψ₂ y) :
      ENNReal.ofReal (∫ x in O, divergenceCLM ψ₁ x) * volume G +
          volume O * ENNReal.ofReal (∫ y in G, divergenceCLM ψ₂ y) ≤
        TauCeti.perimeter volume ⊤ (WithLp.toLp 2 '' (O ×ˢ G)) := by
    have hO_sup : volume O = ⨆ K : {K : Set E₁ // K ⊆ O ∧ IsCompact K}, volume K.1 := by
      rw [hOo.measure_eq_iSup_isCompact]
      refine le_antisymm
        (iSup₂_le fun K hKO ↦ iSup_le fun hKc ↦
          le_iSup (fun x : {K : Set E₁ // K ⊆ O ∧ IsCompact K} ↦ volume x.1) ⟨K, hKO, hKc⟩)
        (iSup_le fun ⟨K, hKO, hKc⟩ ↦ le_iSup₂_of_le K hKO (le_iSup_of_le hKc le_rfl))
    have hG_sup : volume G = ⨆ K : {K : Set E₂ // K ⊆ G ∧ IsCompact K}, volume K.1 := by
      rw [hGo.measure_eq_iSup_isCompact]
      refine le_antisymm
        (iSup₂_le fun K hKG ↦ iSup_le fun hKc ↦
          le_iSup (fun x : {K : Set E₂ // K ⊆ G ∧ IsCompact K} ↦ volume x.1) ⟨K, hKG, hKc⟩)
        (iSup_le fun ⟨K, hKG, hKc⟩ ↦ le_iSup₂_of_le K hKG (le_iSup_of_le hKc le_rfl))
    rw [hO_sup, hG_sup, ENNReal.mul_iSup, ENNReal.iSup_mul]
    have : Nonempty {K : Set E₁ // K ⊆ O ∧ IsCompact K} :=
      ⟨⟨∅, empty_subset O, isCompact_empty⟩⟩
    have : Nonempty {K : Set E₂ // K ⊆ G ∧ IsCompact K} :=
      ⟨⟨∅, empty_subset G, isCompact_empty⟩⟩
    refine ENNReal.iSup_add_iSup_le fun ⟨K₂, hK₂G, hK₂c⟩ ⟨K₁, hK₁O, hK₁c⟩ ↦ ?_
    obtain ⟨χ₁, hχ₁01, hχ₁1, hχ₁O⟩ :=
      exists_cutoff_tsupport_subset (n := (⊤ : ℕ∞)) (Ω := (⊤ : Opens E₁)) hK₁c hOo hK₁O (by simp)
    obtain ⟨χ₂, hχ₂01, hχ₂1, hχ₂G⟩ :=
      exists_cutoff_tsupport_subset (n := (⊤ : ℕ∞)) (Ω := (⊤ : Opens E₂)) hK₂c hGo hK₂G (by simp)
    let f₁ : E₁ → E₁ := fun x ↦ (1 - χ₁ x) • ψ₁ x
    let f₂ : E₂ → E₂ := fun y ↦ (1 - χ₂ y) • ψ₂ y
    let Ψfun : WithLp 2 (E₁ × E₂) → WithLp 2 (E₁ × E₂) := fun p ↦
      WithLp.toLp 2 (χ₂ p.snd • f₁ p.fst, χ₁ p.fst • f₂ p.snd)
    have hΨ_cont : ContDiff ℝ (⊤ : ℕ∞) Ψfun := by
      have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : WithLp 2 (E₁ × E₂) ↦ χ₂ p.snd • f₁ p.fst) :=
        (χ₂.contDiff.comp (WithLp.sndL 2 ℝ E₁ E₂).contDiff).smul
          (((contDiff_const.sub χ₁.contDiff).smul ψ₁.contDiff).comp
            (WithLp.fstL 2 ℝ E₁ E₂).contDiff)
      have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : WithLp 2 (E₁ × E₂) ↦ χ₁ p.fst • f₂ p.snd) :=
        (χ₁.contDiff.comp (WithLp.fstL 2 ℝ E₁ E₂).contDiff).smul
          (((contDiff_const.sub χ₂.contDiff).smul ψ₂.contDiff).comp
            (WithLp.sndL 2 ℝ E₁ E₂).contDiff)
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.contDiff.comp (h1.prodMk h2)
    have hΨ_supp : HasCompactSupport Ψfun := by
      let K : Set (WithLp 2 (E₁ × E₂)) := WithLp.toLp 2 ''
        (tsupport (ψ₁ : E₁ → E₁) ×ˢ tsupport (χ₂ : E₂ → ℝ) ∪
          tsupport (χ₁ : E₁ → ℝ) ×ˢ tsupport (ψ₂ : E₂ → E₂))
      have hKc : IsCompact K :=
        ((ψ₁.hasCompactSupport.isCompact.prod χ₂.hasCompactSupport.isCompact).union
          (χ₁.hasCompactSupport.isCompact.prod ψ₂.hasCompactSupport.isCompact)).image
          (WithLp.prod_continuous_toLp 2 E₁ E₂)
      refine HasCompactSupport.of_support_subset_isCompact hKc fun p hp ↦ ?_
      refine ⟨WithLp.ofLp p, ?_, WithLp.toLp_ofLp 2 p⟩
      by_contra hnot
      refine hp ?_
      have hnot1 : (p.fst, p.snd) ∉ tsupport (ψ₁ : E₁ → E₁) ×ˢ tsupport (χ₂ : E₂ → ℝ) :=
        fun h ↦ hnot (Or.inl h)
      have hnot2 : (p.fst, p.snd) ∉ tsupport (χ₁ : E₁ → ℝ) ×ˢ tsupport (ψ₂ : E₂ → E₂) :=
        fun h ↦ hnot (Or.inr h)
      have hc1 : χ₂ p.snd • f₁ p.fst = 0 := by
        simp only [mem_prod, not_and_or] at hnot1
        rcases hnot1 with h | h
        · dsimp only [f₁]
          rw [image_eq_zero_of_notMem_tsupport h]
          simp
        · rw [image_eq_zero_of_notMem_tsupport h]
          simp
      have hc2 : χ₁ p.fst • f₂ p.snd = 0 := by
        simp only [mem_prod, not_and_or] at hnot2
        rcases hnot2 with h | h
        · rw [image_eq_zero_of_notMem_tsupport h]
          simp
        · dsimp only [f₂]
          rw [image_eq_zero_of_notMem_tsupport h]
          simp
      apply (WithLp.equiv 2 (E₁ × E₂)).injective
      simp [Ψfun, hc1, hc2]
    let Ψ : 𝓓((⊤ : Opens (WithLp 2 (E₁ × E₂))), WithLp 2 (E₁ × E₂)) :=
      ⟨Ψfun, hΨ_cont, hΨ_supp, by simp⟩
    have hΨ_norm (p : WithLp 2 (E₁ × E₂)) : ‖Ψ p‖ ≤ 1 := by
      set x := p.fst
      set y := p.snd
      set a := χ₂ y * (1 - χ₁ x)
      set b := χ₁ x * (1 - χ₂ y)
      have ha : 0 ≤ a := mul_nonneg (hχ₂01 y).1 (sub_nonneg.2 (hχ₁01 x).2)
      have hb : 0 ≤ b := mul_nonneg (hχ₁01 x).1 (sub_nonneg.2 (hχ₂01 y).2)
      have hab : a + b ≤ 1 := by
        have h10 := (hχ₁01 x).1
        have h11 := (hχ₁01 x).2
        have h20 := (hχ₂01 y).1
        have h21 := (hχ₂01 y).2
        dsimp [a, b]
        nlinarith
      have hsq : ‖Ψ p‖ ^ 2 ≤ 1 := by
        have hn1 : ‖χ₂ y • f₁ x‖ ≤ a := by
          rw [show χ₂ y • f₁ x = a • ψ₁ x by simp [f₁, a, smul_smul], norm_smul,
            Real.norm_of_nonneg ha]
          exact mul_le_of_le_one_right ha (hψ₁ x)
        have hn2 : ‖χ₁ x • f₂ y‖ ≤ b := by
          rw [show χ₁ x • f₂ y = b • ψ₂ y by simp [f₂, b, smul_smul], norm_smul,
            Real.norm_of_nonneg hb]
          exact mul_le_of_le_one_right hb (hψ₂ y)
        calc ‖Ψ p‖ ^ 2
            = ‖χ₂ y • f₁ x‖ ^ 2 + ‖χ₁ x • f₂ y‖ ^ 2 := by
              change ‖WithLp.toLp 2 (χ₂ y • f₁ x, χ₁ x • f₂ y)‖ ^ 2 = _
              rw [WithLp.prod_norm_sq_eq_of_L2]
              simp
          _ ≤ a ^ 2 + b ^ 2 := by gcongr
          _ ≤ (a + b) ^ 2 := by nlinarith
          _ ≤ 1 ^ 2 := by nlinarith
          _ = 1 := by norm_num
      nlinarith [norm_nonneg (Ψ p)]
    let η₁ : 𝓓((⊤ : Opens E₁), E₁) :=
      ⟨fun x ↦ χ₁ x • ψ₁ x, χ₁.contDiff.smul ψ₁.contDiff, ψ₁.hasCompactSupport.smul_left, by simp⟩
    let η₂ : 𝓓((⊤ : Opens E₂), E₂) :=
      ⟨fun y ↦ χ₂ y • ψ₂ y, χ₂.contDiff.smul ψ₂.contDiff, ψ₂.hasCompactSupport.smul_left, by simp⟩
    have hslice1 (y : E₂) : sliceFst Ψ y = χ₂ y • (ψ₁ - η₁) := by
      ext x
      simp [sliceFst, Ψ, Ψfun, f₁, η₁, sub_smul, smul_sub]
    have hslice2 (x : E₁) : sliceSnd Ψ x = χ₁ x • (ψ₂ - η₂) := by
      ext y
      simp [sliceSnd, Ψ, Ψfun, f₂, η₂, sub_smul, smul_sub]
    have hη₁_int : ∫ x in O, divergenceCLM η₁ x = 0 := by
      have hsupp : tsupport (divergenceCLM η₁ : E₁ → ℝ) ⊆ O := by
        have hηsupp : tsupport (η₁ : E₁ → E₁) ⊆ O :=
          (tsupport_smul_subset_left _ _).trans hχ₁O
        have hfderiv : tsupport (fderiv ℝ (η₁ : E₁ → E₁)) ⊆ tsupport (η₁ : E₁ → E₁) :=
          tsupport_fderiv_subset ℝ
        refine subset_trans ?_ hηsupp
        intro x hx
        refine hfderiv ?_
        by_contra hnot
        have hnhds : (tsupport (fderiv ℝ (η₁ : E₁ → E₁)))ᶜ ∈ 𝓝 x :=
          (isClosed_tsupport _).isOpen_compl.mem_nhds hnot
        have h0 : ∀ᶠ z in 𝓝 x, divergenceCLM η₁ z = 0 := by
          filter_upwards [hnhds] with z hz
          rw [divergenceCLM_apply, image_eq_zero_of_notMem_tsupport hz]
          simp
        exact (notMem_tsupport_iff_eventuallyEq.2 h0) hx
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
        image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hsupp hmem)]
      exact TestFunction.integral_divergenceCLM_eq_zero η₁
    have hη₂_int : ∫ y in G, divergenceCLM η₂ y = 0 := by
      have hsupp : tsupport (divergenceCLM η₂ : E₂ → ℝ) ⊆ G := by
        have hηsupp : tsupport (η₂ : E₂ → E₂) ⊆ G :=
          (tsupport_smul_subset_left _ _).trans hχ₂G
        have hfderiv : tsupport (fderiv ℝ (η₂ : E₂ → E₂)) ⊆ tsupport (η₂ : E₂ → E₂) :=
          tsupport_fderiv_subset ℝ
        refine subset_trans ?_ hηsupp
        intro y hy
        refine hfderiv ?_
        by_contra hnot
        have hnhds : (tsupport (fderiv ℝ (η₂ : E₂ → E₂)))ᶜ ∈ 𝓝 y :=
          (isClosed_tsupport _).isOpen_compl.mem_nhds hnot
        have h0 : ∀ᶠ z in 𝓝 y, divergenceCLM η₂ z = 0 := by
          filter_upwards [hnhds] with z hz
          rw [divergenceCLM_apply, image_eq_zero_of_notMem_tsupport hz]
          simp
        exact (notMem_tsupport_iff_eventuallyEq.2 h0) hy
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦
        image_eq_zero_of_notMem_tsupport fun hmem ↦ hy (hsupp hmem)]
      exact TestFunction.integral_divergenceCLM_eq_zero η₂
    have hint_div1 : IntegrableOn (divergenceCLM (ψ₁ - η₁) : E₁ → ℝ) O volume :=
      ((divergenceCLM (ψ₁ - η₁)).continuous.integrable_of_hasCompactSupport
        (divergenceCLM (ψ₁ - η₁)).hasCompactSupport).integrableOn
    have hint_div2 : IntegrableOn (divergenceCLM (ψ₂ - η₂) : E₂ → ℝ) G volume :=
      ((divergenceCLM (ψ₂ - η₂)).continuous.integrable_of_hasCompactSupport
        (divergenceCLM (ψ₂ - η₂)).hasCompactSupport).integrableOn
    have hint_χ₁ : IntegrableOn (χ₁ : E₁ → ℝ) O volume :=
      (χ₁.continuous.integrable_of_hasCompactSupport χ₁.hasCompactSupport).integrableOn
    have hint_χ₂ : IntegrableOn (χ₂ : E₂ → ℝ) G volume :=
      (χ₂.continuous.integrable_of_hasCompactSupport χ₂.hasCompactSupport).integrableOn
    have hI_eval : ∫ z in WithLp.toLp 2 '' (O ×ˢ G), divergenceCLM Ψ z =
        (∫ x in O, divergenceCLM ψ₁ x) * (∫ y in G, χ₂ y) +
          (∫ x in O, χ₁ x) * (∫ y in G, divergenceCLM ψ₂ y) := by
      have hmp : MeasurePreserving (WithLp.toLp 2 : E₁ × E₂ → WithLp 2 (E₁ × E₂))
          (volume.prod volume) volume := WithLp.volume_preserving_toLp E₁ E₂
      have hpre : (WithLp.toLp 2 : E₁ × E₂ → WithLp 2 (E₁ × E₂)) ⁻¹'
          (WithLp.toLp 2 '' (O ×ˢ G)) = O ×ˢ G :=
        preimage_image_eq _ (WithLp.equiv 2 (E₁ × E₂)).symm.injective
      have hcomp := hmp.setIntegral_preimage_emb hemb (divergenceCLM Ψ) (WithLp.toLp 2 '' (O ×ˢ G))
      rw [hpre] at hcomp
      rw [← hcomp]
      have hpt : ∀ p : E₁ × E₂, divergenceCLM Ψ (WithLp.toLp 2 p) =
          divergenceCLM (ψ₁ - η₁) p.1 * χ₂ p.2 + χ₁ p.1 * divergenceCLM (ψ₂ - η₂) p.2 := by
        intro ⟨x, y⟩
        rw [divergenceCLM_toLp_eq_add, hslice1, hslice2, map_smul, map_smul]
        simp [mul_comm]
      simp_rw [hpt]
      have hp1 : IntegrableOn (fun p : E₁ × E₂ ↦ divergenceCLM (ψ₁ - η₁) p.1 * χ₂ p.2)
          (O ×ˢ G) (volume.prod volume) := by
        rw [IntegrableOn, ← Measure.prod_restrict]
        exact hint_div1.mul_prod hint_χ₂
      have hp2 : IntegrableOn (fun p : E₁ × E₂ ↦ χ₁ p.1 * divergenceCLM (ψ₂ - η₂) p.2)
          (O ×ˢ G) (volume.prod volume) := by
        rw [IntegrableOn, ← Measure.prod_restrict]
        exact hint_χ₁.mul_prod hint_div2
      rw [integral_add hp1 hp2, ← Measure.prod_restrict,
        integral_prod_mul, integral_prod_mul]
      have hd1 : ∫ x in O, divergenceCLM (ψ₁ - η₁) x = ∫ x in O, divergenceCLM ψ₁ x := by
        have h1 : IntegrableOn (divergenceCLM ψ₁ : E₁ → ℝ) O volume :=
          ((divergenceCLM ψ₁).continuous.integrable_of_hasCompactSupport
            (divergenceCLM ψ₁).hasCompactSupport).integrableOn
        have h2 : IntegrableOn (divergenceCLM η₁ : E₁ → ℝ) O volume :=
          ((divergenceCLM η₁).continuous.integrable_of_hasCompactSupport
            (divergenceCLM η₁).hasCompactSupport).integrableOn
        have hsub : (divergenceCLM (ψ₁ - η₁) : E₁ → ℝ) =
            fun x ↦ divergenceCLM ψ₁ x - divergenceCLM η₁ x := by
          ext x; simp
        rw [hsub, integral_sub h1 h2, hη₁_int, sub_zero]
      have hd2 : ∫ y in G, divergenceCLM (ψ₂ - η₂) y = ∫ y in G, divergenceCLM ψ₂ y := by
        have h1 : IntegrableOn (divergenceCLM ψ₂ : E₂ → ℝ) G volume :=
          ((divergenceCLM ψ₂).continuous.integrable_of_hasCompactSupport
            (divergenceCLM ψ₂).hasCompactSupport).integrableOn
        have h2 : IntegrableOn (divergenceCLM η₂ : E₂ → ℝ) G volume :=
          ((divergenceCLM η₂).continuous.integrable_of_hasCompactSupport
            (divergenceCLM η₂).hasCompactSupport).integrableOn
        have hsub : (divergenceCLM (ψ₂ - η₂) : E₂ → ℝ) =
            fun y ↦ divergenceCLM ψ₂ y - divergenceCLM η₂ y := by
          ext y; simp
        rw [hsub, integral_sub h1 h2, hη₂_int, sub_zero]
      rw [hd1, hd2]
    have hK₁_le : volume.real K₁ ≤ ∫ x in O, χ₁ x := by
      have h1 : ∫ x in K₁, (1 : ℝ) ≤ ∫ x in K₁, χ₁ x := by
        refine setIntegral_mono_on (integrableOn_const hK₁c.measure_lt_top.ne)
          (hint_χ₁.mono_set hK₁O) hK₁c.measurableSet fun x hx ↦ ?_
        rw [hχ₁1.self_of_nhdsSet x hx]
      have h2 : ∫ x in K₁, χ₁ x ≤ ∫ x in O, χ₁ x :=
        setIntegral_mono_set hint_χ₁ (Eventually.of_forall fun x ↦ (hχ₁01 x).1)
          (Eventually.of_forall hK₁O)
      simpa [setIntegral_const] using h1.trans h2
    have hK₂_le : volume.real K₂ ≤ ∫ y in G, χ₂ y := by
      have h1 : ∫ y in K₂, (1 : ℝ) ≤ ∫ y in K₂, χ₂ y := by
        refine setIntegral_mono_on (integrableOn_const hK₂c.measure_lt_top.ne)
          (hint_χ₂.mono_set hK₂G) hK₂c.measurableSet fun y hy ↦ ?_
        rw [hχ₂1.self_of_nhdsSet y hy]
      have h2 : ∫ y in K₂, χ₂ y ≤ ∫ y in G, χ₂ y :=
        setIntegral_mono_set hint_χ₂ (Eventually.of_forall fun y ↦ (hχ₂01 y).1)
          (Eventually.of_forall hK₂G)
      simpa [setIntegral_const] using h1.trans h2
    have hK₁_fin : volume K₁ ≠ ∞ := hK₁c.measure_lt_top.ne
    have hK₂_fin : volume K₂ ≠ ∞ := hK₂c.measure_lt_top.ne
    calc ENNReal.ofReal (∫ x in O, divergenceCLM ψ₁ x) * volume K₂ +
          volume K₁ * ENNReal.ofReal (∫ y in G, divergenceCLM ψ₂ y)
        = ENNReal.ofReal ((∫ x in O, divergenceCLM ψ₁ x) * volume.real K₂ +
            volume.real K₁ * (∫ y in G, divergenceCLM ψ₂ y)) := by
          rw [← ofReal_measureReal hK₁_fin, ← ofReal_measureReal hK₂_fin,
            ← ENNReal.ofReal_mul hI₁, ← ENNReal.ofReal_mul measureReal_nonneg,
            ← ENNReal.ofReal_add (mul_nonneg hI₁ measureReal_nonneg)
              (mul_nonneg measureReal_nonneg hI₂)]
      _ ≤ ENNReal.ofReal ((∫ x in O, divergenceCLM ψ₁ x) * (∫ y in G, χ₂ y) +
            (∫ x in O, χ₁ x) * (∫ y in G, divergenceCLM ψ₂ y)) := by
          refine ENNReal.ofReal_le_ofReal (add_le_add ?_ ?_)
          · exact mul_le_mul_of_nonneg_left hK₂_le hI₁
          · exact mul_le_mul_of_nonneg_right hK₁_le hI₂
      _ = ENNReal.ofReal (∫ z in WithLp.toLp 2 '' (O ×ˢ G), divergenceCLM Ψ z) := by
          rw [hI_eval]
      _ ≤ TauCeti.perimeter volume ⊤ (WithLp.toLp 2 '' (O ×ˢ G)) := by
          rw [TauCeti.perimeter_eq_iSup hprod_meas.nullMeasurableSet]
          exact le_iSup₂_of_le Ψ hΨ_norm le_rfl
  rcases le_total 0 (∫ x in O, divergenceCLM φ₁ x) with h1 | h1 <;>
    rcases le_total 0 (∫ y in G, divergenceCLM φ₂ y) with h2 | h2
  · exact key φ₁ hφ₁ h1 φ₂ hφ₂ h2
  · rw [ENNReal.ofReal_of_nonpos h2, mul_zero]
    simpa using key φ₁ hφ₁ h1 0 (by simp) (by simp)
  · rw [ENNReal.ofReal_of_nonpos h1, zero_mul]
    simpa using key 0 (by simp) (by simp) φ₂ hφ₂ h2
  · rw [ENNReal.ofReal_of_nonpos h1, ENNReal.ofReal_of_nonpos h2]
    simp

/-- **Product perimeter formula.** For open finite-volume subsets `O ⊆ E₁` and `G ⊆ E₂` of
finite-dimensional real inner product spaces, the De Giorgi perimeter of their Euclidean $L^2$
product `WithLp.toLp 2 '' (O ×ˢ G)` in `WithLp 2 (E₁ × E₂)` satisfies
`P(O × G) = P(O) * vol(G) + vol(O) * P(G)`. -/
theorem perimeter_prod {O : Set E₁} {G : Set E₂} (hOo : IsOpen O) (hGo : IsOpen G)
    (hOfin : volume O ≠ ∞) (hGfin : volume G ≠ ∞) :
    TauCeti.perimeter volume ⊤ (WithLp.toLp 2 '' (O ×ˢ G)) =
      TauCeti.perimeter volume ⊤ O * volume G + volume O * TauCeti.perimeter volume ⊤ G :=
  le_antisymm (perimeter_prod_le hOo.measurableSet hGo.measurableSet hOfin hGfin)
    (perimeter_prod_ge hOo hGo)

end ProductPerimeter

/-! ### 2. Orthogonal Subspace Decomposition of Perimeter -/

section OrthogonalPerimeter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Helper identifying the image of `A ×ˢ B` under the orthogonal decomposition isometry
`WithLp 2 (Vᗮ × V) ≃ₗᵢ[ℝ] E` with the Minkowski sum `(Vᗮ.subtype '' A) + (V.subtype '' B)`. -/
private lemma image_orthogonalEquiv_prod (V : Submodule ℝ E) (A : Set Vᗮ) (B : Set V) :
    ((LinearIsometryEquiv.withLpProdComm 2 ℝ Vᗮ V).trans V.orthogonalDecomposition.symm) ''
      (WithLp.toLp 2 '' (A ×ˢ B)) = (Vᗮ.subtype '' A) + (V.subtype '' B) := by
  let e : WithLp 2 (Vᗮ × V) ≃ₗᵢ[ℝ] E :=
    (LinearIsometryEquiv.withLpProdComm 2 ℝ Vᗮ V).trans V.orthogonalDecomposition.symm
  have he (u : Vᗮ) (v : V) : e (WithLp.toLp 2 (u, v)) = (u : E) + (v : E) := by
    simp [e, Submodule.orthogonalDecomposition_symm_apply, add_comm]
  ext x
  constructor
  · rintro ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
    exact ⟨(u : E), ⟨u, hu, rfl⟩, (v : E), ⟨v, hv, rfl⟩, (he u v).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨WithLp.toLp 2 (u, v), ⟨(u, v), ⟨hu, hv⟩, rfl⟩, he u v⟩

/-- **Orthogonal subspace product perimeter formula.** For a subspace `V : Submodule ℝ E` and
open finite-volume subsets `O ⊆ Vᗮ` and `G ⊆ V`, the orthogonal sum
`(Vᗮ.subtype '' O) + (V.subtype '' G)` in `E` has perimeter
`P(O) * vol(G) + vol(O) * P(G)`. -/
theorem perimeter_add_of_orthogonal (V : Submodule ℝ E) {O : Set Vᗮ} {G : Set V}
    (hOo : IsOpen O) (hGo : IsOpen G) (hOfin : volume O ≠ ∞) (hGfin : volume G ≠ ∞) :
    TauCeti.perimeter volume ⊤ ((Vᗮ.subtype '' O) + (V.subtype '' G)) =
      TauCeti.perimeter volume ⊤ O * volume G + volume O * TauCeti.perimeter volume ⊤ G := by
  let e : WithLp 2 (Vᗮ × V) ≃ₗᵢ[ℝ] E :=
    (LinearIsometryEquiv.withLpProdComm 2 ℝ Vᗮ V).trans V.orthogonalDecomposition.symm
  have htop : MapsTo e (⊤ : Opens (WithLp 2 (Vᗮ × V))) (⊤ : Opens E) := fun _ _ ↦ trivial
  have htop' : MapsTo e.symm (⊤ : Opens E) (⊤ : Opens (WithLp 2 (Vᗮ × V))) := fun _ _ ↦ trivial
  rw [← image_orthogonalEquiv_prod V O G, e.perimeter_image e.measurePreserving htop htop',
    perimeter_prod hOo hGo hOfin hGfin]

/-- Volume of an orthogonal sum of subsets of `Vᗮ` and `V` factors as `vol(A) * vol(B)`. -/
theorem volume_add_of_orthogonal (V : Submodule ℝ E) {A : Set Vᗮ} {B : Set V} :
    volume ((Vᗮ.subtype '' A) + (V.subtype '' B)) = volume A * volume B := by
  let e : WithLp 2 (Vᗮ × V) ≃ₗᵢ[ℝ] E :=
    (LinearIsometryEquiv.withLpProdComm 2 ℝ Vᗮ V).trans V.orthogonalDecomposition.symm
  let f : Vᗮ × V ≃ᵐ E :=
    (MeasurableEquiv.toLp 2 (Vᗮ × V)).trans e.toMeasurableEquiv
  have hmp : MeasurePreserving f (volume.prod volume) volume :=
    e.measurePreserving.comp (WithLp.volume_preserving_toLp Vᗮ V)
  have hf_img : f '' (A ×ˢ B) = (Vᗮ.subtype '' A) + (V.subtype '' B) := by
    have hcomp : f '' (A ×ˢ B) = e '' (WithLp.toLp 2 '' (A ×ˢ B)) := by
      ext x
      simp [f, e]
    rw [hcomp]
    exact image_orthogonalEquiv_prod V A B
  rw [← hf_img, ← hmp.measure_preimage_equiv, preimage_image_eq _ f.injective, Measure.prod_prod]

end OrthogonalPerimeter

/-! ### 3. Linear Equivalence Distortion Bound for Perimeter -/

section LinearEquivPerimeter

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂]

/-- The pushforward of volume along a continuous linear equivalence `T : E₁ ≃L[ℝ] E₂` is a
positive scalar multiple of volume on `E₂`: `volume.map T = c • volume` with `c ≠ 0`. -/
private lemma exists_volume_map_continuousLinearEquiv (T : E₁ ≃L[ℝ] E₂) :
    ∃ c : ℝ≥0, c ≠ 0 ∧ (volume : Measure E₁).map T = (c : ℝ≥0∞) • (volume : Measure E₂) := by
  have : ((volume : Measure E₁).map T).IsAddHaarMeasure :=
    T.isAddHaarMeasure_map (volume : Measure E₁)
  refine ⟨Measure.addHaarScalarFactor ((volume : Measure E₁).map T) (volume : Measure E₂),
    (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne', ?_⟩
  exact Measure.isAddLeftInvariant_eq_smul ((volume : Measure E₁).map T) (volume : Measure E₂)

/-- **Perimeter distortion under a continuous linear equivalence.** For any `T : E₁ ≃L[ℝ] E₂`
and null-measurable set `s : Set E₁`,
`P(T '' s) * vol(s) ≤ P(s) * vol(T '' s) * ‖T.symm‖`. -/
theorem perimeter_image_continuousLinearEquiv_mul_le (T : E₁ ≃L[ℝ] E₂) {s : Set E₁}
    (hs : NullMeasurableSet s volume) :
    TauCeti.perimeter volume ⊤ (T '' s) * volume s ≤
      TauCeti.perimeter volume ⊤ s * volume (T '' s) * ENNReal.ofReal ‖(T.symm : E₂ →L[ℝ] E₁)‖ := by
  obtain ⟨c, hc0, hmap⟩ := exists_volume_map_continuousLinearEquiv T
  have hc_pos : 0 < (c : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc0)
  let eT : E₁ ≃ᵐ E₂ := T.toHomeomorph.toMeasurableEquiv
  have hemb : MeasurableEmbedding T := eT.measurableEmbedding
  have hTs_null_map : NullMeasurableSet (T '' s) (volume.map T) := by
    obtain ⟨t, ht, hst⟩ := hs
    refine ⟨T '' t, hemb.measurableSet_image.2 ht, ?_⟩
    rw [ae_eq_set] at hst ⊢
    constructor
    · have h1 : (T '' s) \ (T '' t) = T '' (s \ t) := (image_sdiff T.injective s t).symm
      rw [h1]
      exact measure_mono_null (image_mono (subset_toMeasurable volume (s \ t))) <| by
        rw [Measure.map_apply hemb.measurable
          (hemb.measurableSet_image.2 (measurableSet_toMeasurable _ _)),
          preimage_image_eq _ T.injective, measure_toMeasurable]
        exact hst.1
    · have h1 : (T '' t) \ (T '' s) = T '' (t \ s) := (image_sdiff T.injective t s).symm
      rw [h1]
      exact measure_mono_null (image_mono (subset_toMeasurable volume (t \ s))) <| by
        rw [Measure.map_apply hemb.measurable
          (hemb.measurableSet_image.2 (measurableSet_toMeasurable _ _)),
          preimage_image_eq _ T.injective, measure_toMeasurable]
        exact hst.2
  have hTs_null : NullMeasurableSet (T '' s) volume := by
    obtain ⟨t, ht, hst⟩ := hTs_null_map
    refine ⟨t, ht, ?_⟩
    rw [hmap, ae_eq_set] at hst
    rw [ae_eq_set]
    have hsmul0 (A : Set E₂) (hA : ((c : ℝ≥0∞) • (volume : Measure E₂)) A = 0) : volume A = 0 := by
      rw [smul_apply, smul_eq_mul, mul_eq_zero] at hA
      exact hA.resolve_left (ENNReal.coe_ne_zero.2 hc0)
    exact ⟨hsmul0 _ hst.1, hsmul0 _ hst.2⟩
  have hvol_img : volume s = (c : ℝ≥0∞) * volume (T '' s) := by
    have h1 : (volume.map T) (T '' s) = volume s := by
      rw [hemb.map_apply, preimage_image_eq _ T.injective]
    rw [← h1, hmap, smul_apply, smul_eq_mul]
  have hP_le : TauCeti.perimeter volume ⊤ (T '' s) ≤
      ENNReal.ofReal ((c : ℝ)⁻¹ * ‖(T.symm : E₂ →L[ℝ] E₁)‖) * TauCeti.perimeter volume ⊤ s := by
    rw [TauCeti.perimeter_eq_iSup hTs_null]
    refine iSup₂_le fun ψ hψ ↦ ?_
    have htop : MapsTo T.symm (⊤ : Opens E₂) (⊤ : Opens E₁) := fun _ _ ↦ trivial
    let φ : 𝓓((⊤ : Opens E₁), E₁) :=
      postcompCLM (T.symm : E₂ →L[ℝ] E₁) (T.symm.transportTestFunction htop ψ)
    have hdiv (x : E₁) : divergenceCLM φ x = divergenceCLM ψ (T x) := by
      simp [φ, ContinuousLinearEquiv.divergenceCLM_postcompCLM_transportTestFunction]
    have hφ_norm (x : E₁) : ‖φ x‖ ≤ ‖(T.symm : E₂ →L[ℝ] E₁)‖ := by
      have htr : (T.symm.transportTestFunction htop ψ) x = ψ (T x) := by
        simp [ContinuousLinearEquiv.transportTestFunction_apply]
      calc ‖φ x‖ = ‖(T.symm : E₂ →L[ℝ] E₁) ((T.symm.transportTestFunction htop ψ) x)‖ := rfl
        _ ≤ ‖(T.symm : E₂ →L[ℝ] E₁)‖ * ‖(T.symm.transportTestFunction htop ψ) x‖ :=
          (T.symm : E₂ →L[ℝ] E₁).le_opNorm _
        _ = ‖(T.symm : E₂ →L[ℝ] E₁)‖ * ‖ψ (T x)‖ := by rw [htr]
        _ ≤ ‖(T.symm : E₂ →L[ℝ] E₁)‖ := mul_le_of_le_one_right (norm_nonneg _) (hψ (T x))
    have hint_eq : ∫ y in T '' s, divergenceCLM ψ y =
        (c : ℝ)⁻¹ * ∫ x in s, divergenceCLM φ x := by
      have h1 : ∫ y, (T '' s).indicator (divergenceCLM ψ) y ∂(volume.map T) =
          ∫ x, (T '' s).indicator (divergenceCLM ψ) (T x) :=
        integral_map hemb.measurable.aemeasurable
          ((divergenceCLM ψ).continuous.aestronglyMeasurable.indicator₀ hTs_null_map)
      have h2 : ∫ y, (T '' s).indicator (divergenceCLM ψ) y ∂(volume.map T) =
          (c : ℝ) * ∫ y in T '' s, divergenceCLM ψ y := by
        rw [hmap, integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul,
          integral_indicator₀ hTs_null]
      have h3 : ∫ x, (T '' s).indicator (divergenceCLM ψ) (T x) =
          ∫ x in s, divergenceCLM φ x := by
        rw [← integral_indicator₀ hs]
        congr 1 with x
        by_cases hx : x ∈ s
        · have hx' : T x ∈ T '' s := ⟨x, hx, rfl⟩
          simp [hx, hx', hdiv x]
        · have hx' : T x ∉ T '' s := by
            rintro ⟨z, hz, hzx⟩
            exact hx (T.injective hzx ▸ hz)
          simp [hx, hx']
      have h4 : (c : ℝ) * ∫ y in T '' s, divergenceCLM ψ y = ∫ x in s, divergenceCLM φ x := by
        rw [← h2, h1, h3]
      field_simp [hc_pos.ne']
      linarith
    have hφ_bound : ENNReal.ofReal (∫ x in s, divergenceCLM φ x) ≤
        ENNReal.ofReal ‖(T.symm : E₂ →L[ℝ] E₁)‖ * TauCeti.perimeter volume ⊤ s := by
      have hpair : ∫ x in s, divergenceCLM φ x = ∫ x, divergenceCLM φ x * s.indicator 1 x := by
        rw [← integral_indicator₀ hs]
        congr 1 with x
        by_cases hx : x ∈ s <;> simp [hx]
      rw [hpair, TauCeti.perimeter_def]
      exact (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans
        (TauCeti.ofReal_abs_integral_le_ofReal_mul_totalVariationOn φ hφ_norm)
    rw [hint_eq, ENNReal.ofReal_mul (inv_nonneg.2 hc_pos.le),
      ENNReal.ofReal_mul (inv_nonneg.2 hc_pos.le), mul_assoc]
    exact mul_le_mul_right hφ_bound _
  have hcancel : ENNReal.ofReal ((c : ℝ)⁻¹ * ‖(T.symm : E₂ →L[ℝ] E₁)‖) * (c : ℝ≥0∞) =
      ENNReal.ofReal ‖(T.symm : E₂ →L[ℝ] E₁)‖ := by
    rw [ENNReal.ofReal_mul (inv_nonneg.2 hc_pos.le), mul_right_comm,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (inv_nonneg.2 hc_pos.le),
      inv_mul_cancel₀ hc_pos.ne', ENNReal.ofReal_one, one_mul]
  calc TauCeti.perimeter volume ⊤ (T '' s) * volume s
      ≤ (ENNReal.ofReal ((c : ℝ)⁻¹ * ‖(T.symm : E₂ →L[ℝ] E₁)‖) *
          TauCeti.perimeter volume ⊤ s) * ((c : ℝ≥0∞) * volume (T '' s)) := by
        rw [← hvol_img]
        exact mul_le_mul_left hP_le _
    _ = TauCeti.perimeter volume ⊤ s * volume (T '' s) *
          (ENNReal.ofReal ((c : ℝ)⁻¹ * ‖(T.symm : E₂ →L[ℝ] E₁)‖) * (c : ℝ≥0∞)) := by ring
    _ = TauCeti.perimeter volume ⊤ s * volume (T '' s) *
          ENNReal.ofReal ‖(T.symm : E₂ →L[ℝ] E₁)‖ := by rw [hcancel]

end LinearEquivPerimeter

end MeasureTheory

/-! ### 4. Convex Body Surface-Area Ratio Identities and Bounds -/

namespace Convex

section ConvexRatios

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- For a subspace `V : Submodule ℝ E` of a finite-dimensional real inner product space `E`, the
interior of the orthogonal Minkowski sum `(Vᗮ.subtype '' K₁) + (V.subtype '' K₂)` equals the
orthogonal sum `(Vᗮ.subtype '' interior K₁) + (V.subtype '' interior K₂)` of subspace interiors. -/
theorem _root_.Submodule.interior_add_of_orthogonal (V : Submodule ℝ E) (K₁ : Set Vᗮ) (K₂ : Set V) :
    interior ((Vᗮ.subtype '' K₁) + (V.subtype '' K₂)) =
      (Vᗮ.subtype '' interior K₁) + (V.subtype '' interior K₂) := by
  let e : WithLp 2 (Vᗮ × V) ≃ₗᵢ[ℝ] E :=
    (LinearIsometryEquiv.withLpProdComm 2 ℝ Vᗮ V).trans V.orthogonalDecomposition.symm
  let h : Vᗮ × V ≃ₜ E :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ Vᗮ V).symm.toHomeomorph.trans e.toHomeomorph
  have himg (A : Set Vᗮ) (B : Set V) :
      h '' (A ×ˢ B) = (Vᗮ.subtype '' A) + (V.subtype '' B) := by
    have he (u : Vᗮ) (v : V) : h (u, v) = (u : E) + (v : E) := by
      simp [h, e, Submodule.orthogonalDecomposition_symm_apply, add_comm]
    ext x
    constructor
    · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      exact ⟨(u : E), ⟨u, hu, rfl⟩, (v : E), ⟨v, hv, rfl⟩, (he u v).symm⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨(u, v), ⟨hu, hv⟩, he u v⟩
  rw [← himg K₁ K₂, ← himg (interior K₁) (interior K₂), ← interior_prod_eq, h.image_interior]

/-- **Orthogonal ratio additivity (perimeter form).** For a subspace `V : Submodule ℝ E` and
compact convex sets `K₁ ⊆ Vᗮ` and `K₂ ⊆ V` with nonempty interiors, the orthogonal sum
`K = (Vᗮ.subtype '' K₁) + (V.subtype '' K₂)` has finite perimeter and positive volume satisfying
`P(K) / vol(K) = P(K₁) / vol(K₁) + P(K₂) / vol(K₂)`. -/
theorem perimeter_toReal_div_volumeReal_add_of_orthogonal (V : Submodule ℝ E)
    {K₁ : Set Vᗮ} {K₂ : Set V}
    (hK₁ : Convex ℝ K₁) (hK₁c : IsCompact K₁) (hK₁i : (interior K₁).Nonempty)
    (hK₂ : Convex ℝ K₂) (hK₂c : IsCompact K₂) (hK₂i : (interior K₂).Nonempty) :
    (TauCeti.perimeter volume ⊤ ((Vᗮ.subtype '' K₁) + (V.subtype '' K₂))).toReal /
        volume.real ((Vᗮ.subtype '' K₁) + (V.subtype '' K₂)) =
      (TauCeti.perimeter volume ⊤ K₁).toReal / volume.real K₁ +
        (TauCeti.perimeter volume ⊤ K₂).toReal / volume.real K₂ := by
  have h1_ae : K₁ =ᵐ[volume] interior K₁ := by
    refine ae_eq_set.2 ⟨?_, by rw [sdiff_eq_empty.2 interior_subset, measure_empty]⟩
    refine measure_mono_null (fun x ⟨hx, hxi⟩ ↦ ?_) (hK₁.addHaar_frontier volume)
    exact ⟨subset_closure hx, hxi⟩
  have h2_ae : K₂ =ᵐ[volume] interior K₂ := by
    refine ae_eq_set.2 ⟨?_, by rw [sdiff_eq_empty.2 interior_subset, measure_empty]⟩
    refine measure_mono_null (fun x ⟨hx, hxi⟩ ↦ ?_) (hK₂.addHaar_frontier volume)
    exact ⟨subset_closure hx, hxi⟩
  let K : Set E := (Vᗮ.subtype '' K₁) + (V.subtype '' K₂)
  let O : Set E := (Vᗮ.subtype '' interior K₁) + (V.subtype '' interior K₂)
  have hK_conv : Convex ℝ K :=
    (hK₁.linear_image Vᗮ.subtype).add (hK₂.linear_image V.subtype)
  have hO_eq : interior K = O := V.interior_add_of_orthogonal K₁ K₂
  have hK_ae : K =ᵐ[volume] O := by
    rw [← hO_eq]
    refine ae_eq_set.2 ⟨?_, by rw [sdiff_eq_empty.2 interior_subset, measure_empty]⟩
    refine measure_mono_null (fun x ⟨hx, hxi⟩ ↦ ?_) (hK_conv.addHaar_frontier volume)
    exact ⟨subset_closure hx, hxi⟩
  have h1_fin : volume (interior K₁) ≠ ∞ :=
    ((measure_mono interior_subset).trans_lt hK₁c.measure_lt_top).ne
  have h2_fin : volume (interior K₂) ≠ ∞ :=
    ((measure_mono interior_subset).trans_lt hK₂c.measure_lt_top).ne
  have hP_eq : TauCeti.perimeter volume ⊤ K =
      TauCeti.perimeter volume ⊤ K₁ * volume K₂ + volume K₁ * TauCeti.perimeter volume ⊤ K₂ := by
    rw [TauCeti.perimeter_congr_ae (ae_restrict_of_ae hK_ae),
      MeasureTheory.perimeter_add_of_orthogonal V isOpen_interior isOpen_interior h1_fin h2_fin,
      ← TauCeti.perimeter_congr_ae (ae_restrict_of_ae h1_ae),
      ← TauCeti.perimeter_congr_ae (ae_restrict_of_ae h2_ae),
      ← measure_congr h1_ae, ← measure_congr h2_ae]
  have hV_eq : volume K = volume K₁ * volume K₂ :=
    MeasureTheory.volume_add_of_orthogonal V
  have hP1_fin : TauCeti.perimeter volume ⊤ K₁ ≠ ∞ := (hK₁.perimeter_lt_top hK₁c.isBounded).ne
  have hP2_fin : TauCeti.perimeter volume ⊤ K₂ ≠ ∞ := (hK₂.perimeter_lt_top hK₂c.isBounded).ne
  have hV1_fin : volume K₁ ≠ ∞ := hK₁c.measure_lt_top.ne
  have hV2_fin : volume K₂ ≠ ∞ := hK₂c.measure_lt_top.ne
  have hV1_pos : 0 < volume.real K₁ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume hK₁i).ne' hV1_fin
  have hV2_pos : 0 < volume.real K₂ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume hK₂i).ne' hV2_fin
  have hP_real : (TauCeti.perimeter volume ⊤ K).toReal =
      (TauCeti.perimeter volume ⊤ K₁).toReal * volume.real K₂ +
        volume.real K₁ * (TauCeti.perimeter volume ⊤ K₂).toReal := by
    rw [hP_eq, ENNReal.toReal_add (ENNReal.mul_ne_top hP1_fin hV2_fin)
      (ENNReal.mul_ne_top hV1_fin hP2_fin),
      ENNReal.toReal_mul, ENNReal.toReal_mul, measureReal_def, measureReal_def]
  have hV_real : volume.real K = volume.real K₁ * volume.real K₂ := by
    simp only [measureReal_def, hV_eq, ENNReal.toReal_mul]
  change (TauCeti.perimeter volume ⊤ K).toReal / volume.real K = _
  rw [hP_real, hV_real]
  field_simp [hV1_pos.ne', hV2_pos.ne']

/-- **Orthogonal ratio additivity (boundary Hausdorff measure form).** For a subspace
`V : Submodule ℝ E` and compact convex sets `K₁ ⊆ Vᗮ` and `K₂ ⊆ V` with nonempty interiors,
the boundary Hausdorff-measure-to-volume ratio of the orthogonal sum
`K = (Vᗮ.subtype '' K₁) + (V.subtype '' K₂)` equals the sum of the ratios of `K₁` and `K₂`. -/
theorem euclideanHausdorffMeasure_frontier_add_of_orthogonal (V : Submodule ℝ E)
    {K₁ : Set Vᗮ} {K₂ : Set V}
    (hK₁ : Convex ℝ K₁) (hK₁c : IsCompact K₁) (hK₁i : (interior K₁).Nonempty)
    (hK₂ : Convex ℝ K₂) (hK₂c : IsCompact K₂) (hK₂i : (interior K₂).Nonempty) :
    (μHE[finrank ℝ E - 1] (frontier ((Vᗮ.subtype '' K₁) + (V.subtype '' K₂)))).toReal /
        volume.real ((Vᗮ.subtype '' K₁) + (V.subtype '' K₂)) =
      (μHE[finrank ℝ Vᗮ - 1] (frontier K₁)).toReal / volume.real K₁ +
        (μHE[finrank ℝ V - 1] (frontier K₂)).toReal / volume.real K₂ := by
  let K : Set E := (Vᗮ.subtype '' K₁) + (V.subtype '' K₂)
  have hK_conv : Convex ℝ K :=
    (hK₁.linear_image Vᗮ.subtype).add (hK₂.linear_image V.subtype)
  have hKi : (interior K).Nonempty := by
    obtain ⟨u₀, hu₀⟩ := hK₁i
    obtain ⟨v₀, hv₀⟩ := hK₂i
    rw [V.interior_add_of_orthogonal K₁ K₂]
    exact ⟨(u₀ : E) + (v₀ : E), (u₀ : E), ⟨u₀, hu₀, rfl⟩, (v₀ : E), ⟨v₀, hv₀, rfl⟩, rfl⟩
  rw [← hK_conv.perimeter_eq_euclideanHausdorffMeasure_frontier_of_nonempty_interior hKi,
    ← hK₁.perimeter_eq_euclideanHausdorffMeasure_frontier_of_nonempty_interior hK₁i,
    ← hK₂.perimeter_eq_euclideanHausdorffMeasure_frontier_of_nonempty_interior hK₂i]
  exact perimeter_toReal_div_volumeReal_add_of_orthogonal V hK₁ hK₁c hK₁i hK₂ hK₂c hK₂i

/-- **Linear equivalence distortion bound for convex bodies (perimeter form).** For any continuous
linear equivalence `T : E₁ ≃L[ℝ] E₂` between finite-dimensional real inner product spaces and any
compact convex set `K ⊆ E₁` with nonempty interior,
`P(T '' K) / vol(T '' K) ≤ (P(K) / vol(K)) * ‖T.symm‖`. -/
theorem perimeter_toReal_div_volumeReal_linearEquiv_le
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    (T : E₁ ≃L[ℝ] E₂) {K : Set E₁} (hK : Convex ℝ K) (hKc : IsCompact K)
    (hKi : (interior K).Nonempty) :
    (TauCeti.perimeter volume ⊤ (T '' K)).toReal / volume.real (T '' K) ≤
      (TauCeti.perimeter volume ⊤ K).toReal / volume.real K * ‖(T.symm : E₂ →L[ℝ] E₁)‖ := by
  have hTK_comp : IsCompact (T '' K) := hKc.image T.continuous
  have hTK_int : (interior (T '' K)).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hKi
    refine ⟨T x₀, ?_⟩
    have hsub : T '' interior K ⊆ T '' K := image_mono interior_subset
    have hopen : IsOpen (T '' interior K) := T.toHomeomorph.isOpenMap _ isOpen_interior
    exact interior_maximal hsub hopen ⟨x₀, hx₀, rfl⟩
  have hVK_pos : 0 < volume.real K := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume hKi).ne'
      hKc.measure_lt_top.ne
  have hVTK_pos : 0 < volume.real (T '' K) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume hTK_int).ne'
      hTK_comp.measure_lt_top.ne
  have hPK_fin : TauCeti.perimeter volume ⊤ K ≠ ∞ := (hK.perimeter_lt_top hKc.isBounded).ne
  have hmul := MeasureTheory.perimeter_image_continuousLinearEquiv_mul_le T
    hKc.measurableSet.nullMeasurableSet
  have hmul_real : (TauCeti.perimeter volume ⊤ (T '' K)).toReal * volume.real K ≤
      (TauCeti.perimeter volume ⊤ K).toReal * volume.real (T '' K) *
        ‖(T.symm : E₂ →L[ℝ] E₁)‖ := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top hPK_fin hTK_comp.measure_lt_top.ne)
        ENNReal.ofReal_ne_top) hmul
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _), measureReal_def] at h1 ⊢
    exact h1
  rw [div_le_iff₀ hVTK_pos]
  calc (TauCeti.perimeter volume ⊤ (T '' K)).toReal
      = ((TauCeti.perimeter volume ⊤ (T '' K)).toReal * volume.real K) / volume.real K := by
        field_simp [hVK_pos.ne']
    _ ≤ ((TauCeti.perimeter volume ⊤ K).toReal * volume.real (T '' K) *
          ‖(T.symm : E₂ →L[ℝ] E₁)‖) / volume.real K :=
        div_le_div_of_nonneg_right hmul_real hVK_pos.le
    _ = (TauCeti.perimeter volume ⊤ K).toReal / volume.real K *
          ‖(T.symm : E₂ →L[ℝ] E₁)‖ * volume.real (T '' K) := by ring

/-- **Linear equivalence distortion bound for convex bodies (boundary Hausdorff measure form).** -/
theorem euclideanHausdorffMeasure_frontier_div_volumeReal_linearEquiv_le
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    (T : E₁ ≃L[ℝ] E₂) {K : Set E₁} (hK : Convex ℝ K) (hKc : IsCompact K)
    (hKi : (interior K).Nonempty) :
    (μHE[finrank ℝ E₂ - 1] (frontier (T '' K))).toReal / volume.real (T '' K) ≤
      (μHE[finrank ℝ E₁ - 1] (frontier K)).toReal / volume.real K * ‖(T.symm : E₂ →L[ℝ] E₁)‖ := by
  have hTK_conv : Convex ℝ (T '' K) := hK.linear_image T.toLinearMap
  have hTK_int : (interior (T '' K)).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hKi
    exact ⟨T x₀, interior_maximal (image_mono interior_subset)
      (T.toHomeomorph.isOpenMap _ isOpen_interior) ⟨x₀, hx₀, rfl⟩⟩
  rw [← hTK_conv.perimeter_eq_euclideanHausdorffMeasure_frontier_of_nonempty_interior hTK_int,
    ← hK.perimeter_eq_euclideanHausdorffMeasure_frontier_of_nonempty_interior hKi]
  exact hK.perimeter_toReal_div_volumeReal_linearEquiv_le T hKc hKi

/-- **Inradius surface-area ratio bound (perimeter form).** If `K ⊆ E` is compact and convex and
contains `R • closedBall 0 1` for `R > 0`, then `P(K) / vol(K) ≤ dim E / R`. -/
theorem perimeter_toReal_div_volumeReal_le_of_closedBall_subset {K : Set E} {R : ℝ}
    (hK : Convex ℝ K) (hKc : IsCompact K) (hR : 0 < R)
    (hball : R • closedBall (0 : E) 1 ⊆ K) :
    (TauCeti.perimeter volume ⊤ K).toReal / volume.real K ≤ (finrank ℝ E : ℝ) / R := by
  have hcb : closedBall (0 : E) R ⊆ K := by
    intro x hx
    refine hball ?_
    refine ⟨R⁻¹ • x, ?_, smul_inv_smul₀ hR.ne' x⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le)]
    exact (inv_mul_le_iff₀ hR).2 (by simpa [mem_closedBall_zero_iff] using hx)
  have hKi : (interior K).Nonempty :=
    ⟨0, interior_mono hcb (interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self hR))⟩
  have hVK_pos : 0 < volume.real K := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume hKi).ne'
      hKc.measure_lt_top.ne
  have hsub {t : ℝ} (ht : 0 ≤ t) : K + t • closedBall (0 : E) 1 ⊆ (1 + t / R) • K := by
    rintro _ ⟨k, hk, _, ⟨b, hb, rfl⟩, rfl⟩
    have hc : 0 < 1 + t / R := by positivity
    refine ⟨(1 + t / R)⁻¹ • (k + t • b), ?_, smul_inv_smul₀ hc.ne' _⟩
    have hRb : R • b ∈ K := hball ⟨b, hb, rfl⟩
    have ha : 0 ≤ (1 + t / R)⁻¹ := inv_nonneg.2 hc.le
    have hb' : 0 ≤ (t / R) / (1 + t / R) := div_nonneg (div_nonneg ht hR.le) hc.le
    have hsum : (1 + t / R)⁻¹ + (t / R) / (1 + t / R) = 1 := by field_simp [hc.ne']
    have hcomb := hK hk hRb ha hb' hsum
    convert hcomb using 1
    have hcoeff : (t / R) / (1 + t / R) * R = (1 + t / R)⁻¹ * t := by
      field_simp [hR.ne', hc.ne']
    rw [smul_add, smul_smul, smul_smul, hcoeff]
  have hvol_le {t : ℝ} (ht : 0 ≤ t) :
      volume.real (K + t • closedBall (0 : E) 1) ≤ (1 + t / R) ^ finrank ℝ E * volume.real K := by
    have hK_smul_fin : volume ((1 + t / R) • K) ≠ ∞ := by
      rw [Measure.addHaar_smul_of_nonneg volume (by positivity : 0 ≤ 1 + t / R)]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKc.measure_lt_top.ne
    calc volume.real (K + t • closedBall (0 : E) 1)
        ≤ volume.real ((1 + t / R) • K) := measureReal_mono (hsub ht) hK_smul_fin
      _ = (1 + t / R) ^ finrank ℝ E * volume.real K := by
        simp only [measureReal_def,
          Measure.addHaar_smul_of_nonneg volume (by positivity : 0 ≤ 1 + t / R),
          ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by positivity : 0 ≤ (1 + t / R) ^ finrank ℝ E)]
  have hd_lhs : HasDerivWithinAt (fun t : ℝ ↦ volume.real (K + t • closedBall (0 : E) 1))
      (TauCeti.perimeter volume ⊤ K).toReal (Ici 0) 0 :=
    hK.hasDerivWithinAt_measureReal_add_smul_closedBall hKc hKi
  have hd_rhs : HasDerivWithinAt (fun t : ℝ ↦ (1 + t / R) ^ finrank ℝ E * volume.real K)
      ((finrank ℝ E : ℝ) / R * volume.real K) (Ici 0) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + t / R) (1 / R) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).div_const R |>.const_add 1
    have hpow := (hlin.pow (finrank ℝ E)).mul_const (volume.real K)
    convert hpow.hasDerivWithinAt using 1
    simp only [zero_div, add_zero, one_pow, mul_one, one_div]
    ring
  have hIoi_sub : Ioi (0 : ℝ) ⊆ Ici 0 \ {0} := fun _ ht ↦ ⟨le_of_lt ht, ht.ne'⟩
  have hP_le : (TauCeti.perimeter volume ⊤ K).toReal ≤ (finrank ℝ E : ℝ) / R * volume.real K := by
    have hslope_lhs : Tendsto (slope (fun t : ℝ ↦ volume.real (K + t • closedBall (0 : E) 1)) 0)
        (𝓝[>] 0) (𝓝 (TauCeti.perimeter volume ⊤ K).toReal) :=
      (hasDerivWithinAt_iff_tendsto_slope.1 hd_lhs).mono_left (nhdsWithin_mono 0 hIoi_sub)
    have hslope_rhs : Tendsto (slope (fun t : ℝ ↦ (1 + t / R) ^ finrank ℝ E * volume.real K) 0)
        (𝓝[>] 0) (𝓝 ((finrank ℝ E : ℝ) / R * volume.real K)) :=
      (hasDerivWithinAt_iff_tendsto_slope.1 hd_rhs).mono_left (nhdsWithin_mono 0 hIoi_sub)
    refine le_of_tendsto_of_tendsto hslope_lhs hslope_rhs ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have h0 : volume.real (K + (0 : ℝ) • closedBall (0 : E) 1) = volume.real K := by
      have hne : (closedBall (0 : E) 1).Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
      simp [zero_smul_set hne]
    simp only [slope_def_field, sub_zero, zero_div, add_zero, one_pow, one_mul, h0]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (hvol_le ht.le) _) ht.le
  exact (div_le_iff₀ hVK_pos).2 hP_le

/-- **Inradius surface-area ratio bound (boundary Hausdorff measure form).** If `K ⊆ E` is compact
and convex and contains `R • closedBall 0 1` for `R > 0`, then
`μHE[dim E - 1] (frontier K) / vol(K) ≤ dim E / R`. -/
theorem euclideanHausdorffMeasure_frontier_div_volumeReal_le_of_closedBall_subset {K : Set E}
    {R : ℝ} (hK : Convex ℝ K) (hKc : IsCompact K) (hR : 0 < R)
    (hball : R • closedBall (0 : E) 1 ⊆ K) :
    (μHE[finrank ℝ E - 1] (frontier K)).toReal / volume.real K ≤ (finrank ℝ E : ℝ) / R := by
  have hcb : closedBall (0 : E) R ⊆ K := by
    intro x hx
    refine hball ⟨R⁻¹ • x, ?_, smul_inv_smul₀ hR.ne' x⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le)]
    exact (inv_mul_le_iff₀ hR).2 (by simpa [mem_closedBall_zero_iff] using hx)
  have hKi : (interior K).Nonempty :=
    ⟨0, interior_mono hcb (interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self hR))⟩
  rw [← hK.perimeter_eq_euclideanHausdorffMeasure_frontier_of_nonempty_interior hKi]
  exact hK.perimeter_toReal_div_volumeReal_le_of_closedBall_subset hKc hR hball

end ConvexRatios

end Convex

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

namespace MeasureTheory

section Witnesses

/-- Positive witness for `MeasureTheory.perimeter_prod`: on the open rectangle
`(-1, 1) × (-2, 2)` in `WithLp 2 (ℝ × ℝ)`, the product perimeter formula gives
`P((-1, 1) × (-2, 2)) = 2 * 4 + 2 * 2 = 12`. -/
theorem perimeter_prod_rectangle_witness :
    let O : Set ℝ := Ioo (-1 : ℝ) 1
    let G : Set ℝ := Ioo (-2 : ℝ) 2
    TauCeti.perimeter volume ⊤ (WithLp.toLp 2 '' (O ×ˢ G)) =
        TauCeti.perimeter volume ⊤ O * volume G + volume O * TauCeti.perimeter volume ⊤ G ∧
      TauCeti.perimeter volume ⊤ (WithLp.toLp 2 '' (O ×ˢ G)) = 12 := by
  intro O G
  have hO_eq : O = ball (0 : ℝ) 1 := by
    ext x; simp [O, Real.ball_eq_Ioo]
  have hG_eq : G = ball (0 : ℝ) 2 := by
    ext x; simp [G, Real.ball_eq_Ioo]
  have hP_O : TauCeti.perimeter volume ⊤ O = 2 := by
    rw [hO_eq, TauCeti.perimeter_ball one_pos, Module.finrank_self, Real.volume_ball]
    norm_num
  have hP_G : TauCeti.perimeter volume ⊤ G = 2 := by
    rw [hG_eq, TauCeti.perimeter_ball zero_lt_two, Module.finrank_self, Real.volume_ball]
    norm_num
  have hV_O : volume O = 2 := by
    rw [Real.volume_Ioo]; norm_num
  have hV_G : volume G = 4 := by
    rw [Real.volume_Ioo]; norm_num
  have hprod : TauCeti.perimeter volume ⊤ (WithLp.toLp 2 '' (O ×ˢ G)) =
      TauCeti.perimeter volume ⊤ O * volume G + volume O * TauCeti.perimeter volume ⊤ G :=
    perimeter_prod isOpen_Ioo isOpen_Ioo (by rw [hV_O]; norm_num) (by rw [hV_G]; norm_num)
  refine ⟨hprod, ?_⟩
  rw [hprod, hP_O, hP_G, hV_O, hV_G]
  norm_num

/-- Sharpness witness for `MeasureTheory.perimeter_prod`: when `O = univ` (infinite volume) and
`G = Ioo (-1) 1`, the first product term `P(O) * vol(G)` vanishes while the strip
`O ×ˢ G` has infinite perimeter `∞` (arising from the unbounded horizontal boundary lines). -/
theorem not_perimeter_prod_of_infinite_volume :
    let O : Set ℝ := univ
    let G : Set ℝ := Ioo (-1 : ℝ) 1
    IsOpen O ∧ IsOpen G ∧ volume O = ∞ ∧ volume G = 2 ∧
      TauCeti.perimeter volume ⊤ O * volume G = 0 ∧
      TauCeti.perimeter volume ⊤ (WithLp.toLp 2 '' (O ×ˢ G)) = ∞ := by
  intro O G
  have hVG : volume G = 2 := by rw [Real.volume_Ioo]; norm_num
  have hPO : TauCeti.perimeter volume ⊤ O = 0 := TauCeti.perimeter_univ
  have hP_inf : TauCeti.perimeter volume ⊤ (WithLp.toLp 2 '' (O ×ˢ G)) = ∞ := by
    have hconv : Convex ℝ (WithLp.toLp 2 '' (O ×ˢ G)) := by
      have hprod : Convex ℝ (O ×ˢ G) := convex_univ.prod (convex_Ioo (-1 : ℝ) 1)
      exact hprod.linear_image (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).symm.toLinearMap
    have hopen : IsOpen (WithLp.toLp 2 '' (O ×ˢ G)) := by
      have hpre : WithLp.toLp 2 '' (O ×ˢ G) = WithLp.ofLp ⁻¹' (O ×ˢ G) := by
        ext p
        exact ⟨by rintro ⟨q, hq, rfl⟩; exact hq, fun hp ↦ ⟨WithLp.ofLp p, hp, WithLp.toLp_ofLp 2 p⟩⟩
      rw [hpre]
      exact (isOpen_univ.prod isOpen_Ioo).preimage (WithLp.prod_continuous_ofLp 2 ℝ ℝ)
    rw [hconv.perimeter_eq_euclideanHausdorffMeasure_frontier hopen]
    have hdim : finrank ℝ (WithLp 2 (ℝ × ℝ)) - 1 = 1 := by
      rw [LinearEquiv.finrank_eq (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)), Module.finrank_prod,
        Module.finrank_self]
    rw [hdim]
    let γ : ℝ → WithLp 2 (ℝ × ℝ) := fun t ↦ WithLp.toLp 2 (t, (1 : ℝ))
    have hiso : Isometry γ := Isometry.of_dist_eq fun s t ↦ by
      rw [dist_eq_norm, Real.dist_eq]
      have hsub : γ s - γ t = WithLp.toLp 2 (s - t, (0 : ℝ)) := by
        apply (WithLp.equiv 2 (ℝ × ℝ)).injective
        simp [γ]
      rw [hsub, WithLp.prod_norm_eq_of_L2]
      simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    have hsub : range γ ⊆ frontier (WithLp.toLp 2 '' (O ×ˢ G)) := by
      rintro _ ⟨t, rfl⟩
      refine ⟨mem_closure_iff.2 fun U hU hmem ↦ ?_, fun hint ↦ ?_⟩
      · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hmem)
        refine ⟨WithLp.toLp 2 (t, 1 - min (ε / 2) 1), hball ?_, ?_⟩
        · rw [mem_ball, dist_eq_norm]
          have hd : WithLp.toLp 2 (t, 1 - min (ε / 2) 1) - γ t =
              WithLp.toLp 2 ((0 : ℝ), -min (ε / 2) 1) := by
            apply (WithLp.equiv 2 (ℝ × ℝ)).injective
            simp [γ]
          rw [hd, WithLp.prod_norm_eq_of_L2]
          have hm : 0 < min (ε / 2) 1 := lt_min (half_pos hε) zero_lt_one
          simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, zero_add, norm_neg, Real.norm_of_nonneg hm.le,
            Real.sqrt_sq hm.le]
          exact (min_le_left _ _).trans_lt (half_lt_self hε)
        · refine ⟨(t, 1 - min (ε / 2) 1), ⟨trivial, ?_, ?_⟩, rfl⟩
          · linarith [min_le_right (ε / 2) (1 : ℝ)]
          · linarith [lt_min (half_pos hε) zero_lt_one]
      · rw [hopen.interior_eq] at hint
        rcases hint with ⟨⟨x, y⟩, ⟨-, -, hy⟩, heq⟩
        have hy1 : y = 1 := by simpa [γ] using congrArg (fun p ↦ (WithLp.ofLp p).2) heq
        linarith
    have hge : ∞ ≤ μHE[1] (frontier (WithLp.toLp 2 '' (O ×ˢ G))) := by
      calc ∞ = volume (univ : Set ℝ) := Real.volume_univ.symm
        _ = μHE[1] (univ : Set ℝ) := by
          rw [Measure.euclideanHausdorffMeasure_one, hausdorffMeasure_real]
        _ = μHE[1] (γ '' univ) := (hiso.euclideanHausdorffMeasure_image univ).symm
        _ = μHE[1] (range γ) := by rw [image_univ]
        _ ≤ μHE[1] (frontier (WithLp.toLp 2 '' (O ×ˢ G))) := measure_mono hsub
    exact top_le_iff.1 hge
  exact ⟨isOpen_univ, isOpen_Ioo, Real.volume_univ, hVG, by rw [hPO, zero_mul], hP_inf⟩

end Witnesses

end MeasureTheory

end

end

