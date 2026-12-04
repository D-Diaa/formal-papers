module

public import PaperLib.Analysis.NonlinearParabolicRegularity.FermiChart
public import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicGluing
public import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicReflection
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothCollar
public import TauCeti.Analysis.PDE.Parabolic.Holder.Bilinear

import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-!
# Smooth Spatial Composition and Cylindrical Coordinate Embeddings

Slab-independent functional-analytic embeddings, cylindrical coordinate maps, smooth
cross-sectional cutoffs, and nonlinear spatial pullbacks on `HolderSpace`, `CkHolderSpace 2`,
and `ParabolicC2HolderSpace`.

## Main declarations

* `TauCeti.PDE.holderSpaceOfBoundedLip`, `TauCeti.PDE.slabHolderOfBoundedLip`:
  slab-independent Hölder embeddings of globally bounded Lipschitz maps.
* `TauCeti.PDE.axialCoordCLM`, `TauCeti.PDE.cylInsertLeftCLM`,
  `TauCeti.PDE.cylInsertRightCLM`, `TauCeti.PDE.liftCrossMap`: cylindrical coordinate CLMs,
  cross-sectional lifts, and compatibility with `reflectNormalLIE` and `absNormal` (with
  `TauCeti.PDE.bhmCrossProjCLM` retained as a compatibility alias for `cylCrossProjCLM`).
* `TauCeti.PDE.ckHolder2OfCrossSupport`, `TauCeti.PDE.parabolicC2OfCrossSupport`:
  slab-independent embeddings of compactly supported smooth cross-sectional cutoffs into
  `CkHolderSpace 2` and `ParabolicC2HolderSpace`.
* `TauCeti.PDE.IsBoundedC2Lip`, `TauCeti.PDE.isBoundedC2Lip_id`,
  `TauCeti.PDE.not_isBoundedC2Lip_sq_real`, `TauCeti.PDE.not_isBoundedC2Lip_id_of_lt_one`:
  global `C²` Lipschitz regularity predicate for spatial changes of variables, with positive
  and negative witnesses.
* `TauCeti.PDE.compSpatialHolderL`, `TauCeti.PDE.compSmoothSpatialParabolicC2`,
  `TauCeti.PDE.exists_isBoundedC2Lip_liftCrossMap`: nonlinear spatial pullback
  `u ↦ (x, t) ↦ u (Φ x, t)` with slab-independent operator norm bounds.
-/

public section
noncomputable section

open Set Metric Filter Topology
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

namespace TauCeti.PDE

open PaperLib.Analysis.NonlinearParabolicRegularity
open TauCeti ParabolicSpaceTime ParabolicC2HolderSpace

/-! ### Bounded Lipschitz fields in Hölder spaces -/

section BoundedLipHolder

private lemma holderWith_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C : ℝ≥0} {α : ℝ≥0} {f : X → Y}
    (h : ∀ x y, dist (f x) (f y) ≤ (C : ℝ) * dist x y ^ (α : ℝ)) : HolderWith C α f :=
  fun x y ↦ by
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
      ← ENNReal.ofReal_mul C.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (h x y)

variable {α : ℝ≥0} {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y]

/-- A globally bounded, globally Lipschitz map is `α`-Hölder for every `α ≤ 1`, with explicit
constant `max L (2 * toNNReal M)`. -/
theorem holderWith_of_bounded_lipschitz (hα : α ≤ 1) {f : X → Y} {M : ℝ} {L : ℝ≥0}
    (hM : 0 ≤ M) (hbdd : ∀ x, ‖f x‖ ≤ M) (hlip : LipschitzWith L f) :
    HolderWith (max L (2 * Real.toNNReal M)) α f := by
  refine holderWith_of_dist_le fun x y ↦ ?_
  set H : ℝ≥0 := max L (2 * Real.toNNReal M)
  by_cases h1 : dist x y ≤ 1
  · have hdl : dist (f x) (f y) ≤ (L : ℝ) * dist x y := hlip.dist_le_mul x y
    have hpow : dist x y ≤ dist x y ^ (α : ℝ) := by
      by_cases h0 : dist x y = 0
      · rw [h0]; positivity
      · have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
        have hα' : (α : ℝ) ≤ 1 := by exact_mod_cast hα
        simpa using Real.rpow_le_rpow_of_exponent_ge hpos h1 hα'
    have hLH : (L : ℝ) ≤ H := by exact_mod_cast le_max_left L _
    exact hdl.trans (mul_le_mul hLH hpow dist_nonneg H.coe_nonneg)
  · push Not at h1
    have hpow : 1 ≤ dist x y ^ (α : ℝ) := Real.one_le_rpow h1.le α.coe_nonneg
    have htri : dist (f x) (f y) ≤ 2 * M := by
      calc dist (f x) (f y) ≤ ‖f x‖ + ‖f y‖ := dist_le_norm_add_norm (f x) (f y)
        _ ≤ M + M := add_le_add (hbdd x) (hbdd y)
        _ = 2 * M := by ring
    have hMH : 2 * M ≤ (H : ℝ) := by
      have hle : (2 * Real.toNNReal M : ℝ≥0) ≤ H := le_max_right L _
      have hcoe : ((2 * Real.toNNReal M : ℝ≥0) : ℝ) = 2 * M := by
        simp [Real.coe_toNNReal M hM]
      exact hcoe ▸ NNReal.coe_le_coe.mpr hle
    calc dist (f x) (f y) ≤ 2 * M := htri
      _ ≤ (H : ℝ) := hMH
      _ = (H : ℝ) * 1 := (mul_one _).symm
      _ ≤ (H : ℝ) * dist x y ^ (α : ℝ) := mul_le_mul_of_nonneg_left hpow H.coe_nonneg

variable [NormedSpace ℝ Y]

/-- Bundle a globally bounded Lipschitz map into `HolderSpace α X Y`. -/
def holderSpaceOfBoundedLip (hα : α ≤ 1) {f : X → Y} {M : ℝ} {L : ℝ≥0}
    (hM : 0 ≤ M) (hbdd : ∀ x, ‖f x‖ ≤ M) (hlip : LipschitzWith L f) :
    HolderSpace α X Y :=
  let bcf : X →ᵇ Y := BoundedContinuousFunction.ofNormedAddCommGroup f hlip.continuous M hbdd
  have hhol : HolderWith (max L (2 * Real.toNNReal M)) α (bcf : X → Y) :=
    holderWith_of_bounded_lipschitz hα hM hbdd hlip
  HolderSpace.ofBoundedContinuousFunction bcf hhol.memHolder

/-- Pointwise evaluation of `holderSpaceOfBoundedLip` recovers the underlying map `f`. -/
@[simp]
theorem holderSpaceOfBoundedLip_apply (hα : α ≤ 1) {f : X → Y} {M : ℝ} {L : ℝ≥0}
    (hM : 0 ≤ M) (hbdd : ∀ x, ‖f x‖ ≤ M) (hlip : LipschitzWith L f) (x : X) :
    holderSpaceOfBoundedLip hα hM hbdd hlip x = f x :=
  HolderSpace.ofBoundedContinuousFunction_apply _ _ x

/-- Norm bound `‖holderSpaceOfBoundedLip ...‖ ≤ M + max L (2 * M)` for a bounded Lipschitz map. -/
theorem norm_holderSpaceOfBoundedLip_le (hα : α ≤ 1) {f : X → Y} {M : ℝ} {L : ℝ≥0}
    (hM : 0 ≤ M) (hbdd : ∀ x, ‖f x‖ ≤ M) (hlip : LipschitzWith L f) :
    ‖holderSpaceOfBoundedLip hα hM hbdd hlip‖ ≤ M + max (L : ℝ) (2 * M) := by
  have hcoe : ((max L (2 * Real.toNNReal M) : ℝ≥0) : ℝ) = max (L : ℝ) (2 * M) := by
    simp [Real.coe_toNNReal M hM]
  rw [← hcoe]
  refine HolderSpace.norm_le_of_norm_le_of_holderWith hM
    (fun x ↦ by rw [holderSpaceOfBoundedLip_apply]; exact hbdd x)
    (fun x y ↦ by
      rw [holderSpaceOfBoundedLip_apply, holderSpaceOfBoundedLip_apply]
      exact holderWith_of_bounded_lipschitz hα hM hbdd hlip x y)

/-- Pull back a time-independent bounded Lipschitz spatial field to a closed parabolic slab
`E × [a, b]` with slab-independent `HolderSpace` norm. -/
def slabHolderOfBoundedLip {E : Type*} [NormedAddCommGroup E]
    (hα : α ≤ 1) {a b : ℝ} {f : E → Y} {M : ℝ} {L : ℝ≥0}
    (hM : 0 ≤ M) (hbdd : ∀ x, ‖f x‖ ≤ M) (hlip : LipschitzWith L f) :
    HolderSpace α (slab (E := E) a b) Y :=
  HolderSpace.compSlabSpaceL (α := α) (E := E) (Y := Y) (a := a) (b := b)
    (holderSpaceOfBoundedLip hα hM hbdd hlip)

/-- Pointwise evaluation of `slabHolderOfBoundedLip` evaluates `f` at the spatial coordinate. -/
@[simp]
theorem slabHolderOfBoundedLip_apply {E : Type*} [NormedAddCommGroup E]
    (hα : α ≤ 1) {a b : ℝ} {f : E → Y} {M : ℝ} {L : ℝ≥0}
    (hM : 0 ≤ M) (hbdd : ∀ x, ‖f x‖ ≤ M) (hlip : LipschitzWith L f)
    (p : slab (E := E) a b) :
    slabHolderOfBoundedLip hα (a := a) (b := b) hM hbdd hlip p =
      f (p : ParabolicSpaceTime E).space := by
  rw [slabHolderOfBoundedLip, HolderSpace.compSlabSpaceL_apply, holderSpaceOfBoundedLip_apply]

/-- Slab-independent `HolderSpace` norm bound for `slabHolderOfBoundedLip`. -/
theorem norm_slabHolderOfBoundedLip_le {E : Type*} [NormedAddCommGroup E]
    (hα : α ≤ 1) {a b : ℝ} {f : E → Y} {M : ℝ} {L : ℝ≥0}
    (hM : 0 ≤ M) (hbdd : ∀ x, ‖f x‖ ≤ M) (hlip : LipschitzWith L f) :
    ‖slabHolderOfBoundedLip hα (a := a) (b := b) hM hbdd hlip‖ ≤
      M + max (L : ℝ) (2 * M) := by
  have hcoe : ((max L (2 * Real.toNNReal M) : ℝ≥0) : ℝ) = max (L : ℝ) (2 * M) := by
    simp [Real.coe_toNNReal M hM]
  rw [← hcoe]
  refine HolderSpace.norm_le_of_norm_le_of_holderWith hM
    (fun p ↦ by rw [slabHolderOfBoundedLip_apply]; exact hbdd _)
    (fun p q ↦ by
      rw [slabHolderOfBoundedLip_apply, slabHolderOfBoundedLip_apply]
      refine (holderWith_of_bounded_lipschitz hα hM hbdd hlip _ _).trans ?_
      gcongr
      exact edist_space_le p.1 q.1)

end BoundedLipHolder

/-! ### Cylindrical coordinate CLMs, reflection bridge, and smooth cross-sectional cutoffs -/

section CylindricalCoordBridge

variable {n : ℕ}

/-- Backward-compatibility wrapper delegating to `cylCrossProjCLM`. -/
def bhmCrossProjCLM (hn : 0 < n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
  cylCrossProjCLM hn

/-- Backward-compatibility evaluation lemma for `bhmCrossProjCLM`. -/
@[simp]
theorem bhmCrossProjCLM_apply (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    bhmCrossProjCLM hn x = cylCrossProj x :=
  cylCrossProjCLM_apply hn x

/-- The cross-sectional projection `cylCrossProjCLM` has operator norm at most `1`. -/
theorem norm_cylCrossProjCLM_le_one (hn : 0 < n) : ‖cylCrossProjCLM hn‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, cylCrossProjCLM_apply]
  have hsq : ‖cylCrossProj x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have h := norm_cylCoordInsert_sq hn (cylCrossProj x) (axialCoord x)
    rw [cylCoordInsert_cylCrossProj_axialCoord hn x] at h
    nlinarith [sq_nonneg (axialCoord x)]
  nlinarith [norm_nonneg (cylCrossProj x), norm_nonneg x]

/-- The cross-sectional projection `cylCrossProj` is `1`-Lipschitz. -/
theorem lipschitzWith_cylCrossProj (hn : 0 < n) :
    LipschitzWith 1 (cylCrossProj (n := n)) := by
  have hfun : (cylCrossProj (n := n)) = ⇑(cylCrossProjCLM hn) :=
    funext fun x ↦ (cylCrossProjCLM_apply hn x).symm
  rw [hfun]
  exact (cylCrossProjCLM hn).lipschitzWith.weaken
    (show ‖cylCrossProjCLM hn‖₊ ≤ 1 from norm_cylCrossProjCLM_le_one hn)

/-- Axial projection `ℝⁿ →L[ℝ] ℝ` extracting coordinate `0`. -/
def axialCoordCLM (hn : 0 < n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).comp
    (cylSplitEquiv hn).toContinuousLinearMap

/-- Pointwise evaluation of `axialCoordCLM` agrees with `axialCoord`. -/
@[simp]
theorem axialCoordCLM_apply (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    axialCoordCLM hn x = axialCoord x := by
  simp [axialCoordCLM]

/-- The axial coordinate projection `axialCoordCLM` has operator norm at most `1`. -/
theorem norm_axialCoordCLM_le_one (hn : 0 < n) : ‖axialCoordCLM hn‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, axialCoordCLM_apply, Real.norm_eq_abs]
  have hsq : (axialCoord x) ^ 2 ≤ ‖x‖ ^ 2 := by
    have h := norm_cylCoordInsert_sq hn (cylCrossProj x) (axialCoord x)
    rw [cylCoordInsert_cylCrossProj_axialCoord hn x] at h
    nlinarith [sq_nonneg ‖cylCrossProj x‖]
  nlinarith [abs_nonneg (axialCoord x), norm_nonneg x, sq_abs (axialCoord x)]

/-- Embedding of the cross-section `y ↦ cylCoordInsert y 0` as a continuous linear map. -/
def cylInsertLeftCLM (hn : 0 < n) :
    EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (cylSplitEquiv hn).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ)

/-- Pointwise evaluation of `cylInsertLeftCLM` inserts a cross-sectional vector at axial `0`. -/
@[simp]
theorem cylInsertLeftCLM_apply (hn : 0 < n) (y : EuclideanSpace ℝ (Fin (n - 1))) :
    cylInsertLeftCLM hn y = cylCoordInsert y 0 := by
  simp [cylInsertLeftCLM]

/-- The cross-sectional embedding `cylInsertLeftCLM` has operator norm at most `1`. -/
theorem norm_cylInsertLeftCLM_le_one (hn : 0 < n) : ‖cylInsertLeftCLM hn‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
  rw [one_mul, cylInsertLeftCLM_apply]
  have h := norm_cylCoordInsert_sq hn y 0
  nlinarith [norm_nonneg (cylCoordInsert y 0), norm_nonneg y]

/-- Embedding of the axial coordinate `s ↦ cylCoordInsert 0 s` as a continuous linear map. -/
def cylInsertRightCLM (hn : 0 < n) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (cylSplitEquiv hn).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ)

/-- Pointwise evaluation of `cylInsertRightCLM` inserts an axial scalar at cross-section `0`. -/
@[simp]
theorem cylInsertRightCLM_apply (hn : 0 < n) (s : ℝ) :
    cylInsertRightCLM hn s = cylCoordInsert 0 s := by
  simp [cylInsertRightCLM]

/-- The axial embedding `cylInsertRightCLM` has operator norm at most `1`. -/
theorem norm_cylInsertRightCLM_le_one (hn : 0 < n) : ‖cylInsertRightCLM hn‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun s ↦ ?_
  rw [one_mul, cylInsertRightCLM_apply, Real.norm_eq_abs]
  have h := norm_cylCoordInsert_sq hn (0 : EuclideanSpace ℝ (Fin (n - 1))) s
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at h
  nlinarith [norm_nonneg (cylCoordInsert (0 : EuclideanSpace ℝ (Fin (n - 1))) s),
    abs_nonneg s, sq_abs s]

/-- The Fréchet derivative of `cylCrossProj` at any point is `bhmCrossProjCLM` (i.e.
`cylCrossProjCLM`). -/
theorem hasFDerivAt_cylCrossProj (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (cylCrossProj (n := n)) (bhmCrossProjCLM hn) x := by
  have heq : (cylCrossProj (n := n)) = ⇑(bhmCrossProjCLM hn) :=
    funext fun y ↦ (bhmCrossProjCLM_apply hn y).symm
  rw [heq]
  exact (bhmCrossProjCLM hn).hasFDerivAt

/-- The Fréchet derivative of `axialCoord` at any point is `axialCoordCLM`. -/
theorem hasFDerivAt_axialCoord (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (axialCoord (n := n)) (axialCoordCLM hn) x := by
  have heq : (axialCoord (n := n)) = ⇑(axialCoordCLM hn) :=
    funext fun y ↦ (axialCoordCLM_apply hn y).symm
  rw [heq]
  exact (axialCoordCLM hn).hasFDerivAt

/-- Lift a cross-sectional map `g : ℝ^{n-1} → ℝ^{n-1}` to `ℝⁿ` preserving the axial
coordinate. -/
def liftCrossMap (g : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  cylCoordInsert (g (cylCrossProj x)) (axialCoord x)

/-- Unfolding formula for `liftCrossMap g x` in terms of `cylCoordInsert`. -/
theorem liftCrossMap_apply
    (g : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)))
    (x : EuclideanSpace ℝ (Fin n)) :
    liftCrossMap g x = cylCoordInsert (g (cylCrossProj x)) (axialCoord x) := by
  rw [liftCrossMap]

/-- Cross-sectional projection intertwines `liftCrossMap g` with `g`. -/
@[simp]
theorem cylCrossProj_liftCrossMap (hn : 0 < n)
    (g : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)))
    (x : EuclideanSpace ℝ (Fin n)) :
    cylCrossProj (liftCrossMap g x) = g (cylCrossProj x) :=
  cylCrossProj_cylCoordInsert hn _ _

/-- Lifting a cross-sectional map via `liftCrossMap` preserves the axial coordinate. -/
theorem axialCoord_liftCrossMap (hn : 0 < n)
    (g : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)))
    (x : EuclideanSpace ℝ (Fin n)) :
    axialCoord (liftCrossMap g x) = axialCoord x :=
  axialCoord_cylCoordInsert hn _ _

/-- Decomposition of `liftCrossMap g` via the cylindrical coordinate CLMs. -/
theorem liftCrossMap_eq_clm (hn : 0 < n)
    (g : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)))
    (x : EuclideanSpace ℝ (Fin n)) :
    liftCrossMap g x = cylInsertLeftCLM hn (g (bhmCrossProjCLM hn x)) +
      cylInsertRightCLM hn (axialCoordCLM hn x) := by
  rw [liftCrossMap_apply, cylInsertLeftCLM_apply, cylInsertRightCLM_apply,
    bhmCrossProjCLM_apply, axialCoordCLM_apply, ← cylCoordInsert_add]
  simp

/-- Coordinate `1` in `ℝⁿ` (`2 ≤ n`) equals the axial coordinate of `cylCrossProj w`. -/
theorem coord_one_eq_axialCoord_cylCrossProj (hn : 2 ≤ n) (w : EuclideanSpace ℝ (Fin n)) :
    w ⟨1, by omega⟩ = axialCoord (cylCrossProj w) := by
  have hn0 : 0 < n := by omega
  have hd : 0 < n - 1 := by omega
  rw [axialCoord_def, cylCrossProj_def]
  simp [hn0, hd]

/-- Cross-sectional projection intertwines `reflectNormalLIE` with `reflectCoord0`. -/
theorem cylCrossProj_reflectNormalLIE (hn : 2 ≤ n) (w : EuclideanSpace ℝ (Fin n)) :
    cylCrossProj (reflectNormalLIE hn w) =
      reflectCoord0 (by omega : 0 < n - 1) (cylCrossProj w) := by
  have hn0 : 0 < n := by omega
  have hd : 0 < n - 1 := by omega
  rw [reflectCoord0_apply]
  ext j
  rcases j with ⟨k, hk⟩
  cases k with
  | zero =>
    rw [cylCrossProj_def, cylCoordInsert_def]
    simp only [hn0, hd, ↓reduceDIte, reflectNormalLIE_apply, ↓reduceIte]
    rw [← coord_one_eq_axialCoord_cylCrossProj hn w]
  | succ m =>
    have hne : (⟨m + 1 + 1, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    rw [cylCrossProj_def, cylCoordInsert_def]
    simp only [hn0, hd, ↓reduceDIte, reflectNormalLIE_apply, hne, ↓reduceIte]
    rw [cylCrossProj_def, cylCrossProj_def]
    simp [hn0, hd]

/-- Normal reflection `reflectNormalLIE` leaves the axial coordinate unchanged. -/
theorem axialCoord_reflectNormalLIE (hn : 2 ≤ n) (w : EuclideanSpace ℝ (Fin n)) :
    axialCoord (reflectNormalLIE hn w) = axialCoord w := by
  have hn0 : 0 < n := by omega
  rw [axialCoord_def, axialCoord_def]
  simp only [hn0, ↓reduceDIte, reflectNormalLIE_apply]
  have hne : (⟨0, hn0⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
  simp [hne]

/-- Cross-sectional projection intertwines `absNormal` with `absCoord0`. -/
theorem cylCrossProj_absNormal (hn : 2 ≤ n) (w : EuclideanSpace ℝ (Fin n)) :
    cylCrossProj (absNormal hn w) = absCoord0 (cylCrossProj w) := by
  have hn0 : 0 < n := by omega
  have hd : 0 < n - 1 := by omega
  rw [absCoord0_apply]
  ext j
  rcases j with ⟨k, hk⟩
  cases k with
  | zero =>
    rw [cylCrossProj_def, cylCoordInsert_def]
    simp only [hn0, hd, ↓reduceDIte, absNormal_apply, ↓reduceIte]
    rw [← coord_one_eq_axialCoord_cylCrossProj hn w]
  | succ m =>
    have hne : (⟨m + 1 + 1, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    rw [cylCrossProj_def, cylCoordInsert_def]
    simp only [hn0, hd, ↓reduceDIte, absNormal_apply, hne, ↓reduceIte]
    rw [cylCrossProj_def, cylCrossProj_def]
    simp [hn0, hd]

/-- Normal folding `absNormal` leaves the axial coordinate unchanged. -/
theorem axialCoord_absNormal (hn : 2 ≤ n) (w : EuclideanSpace ℝ (Fin n)) :
    axialCoord (absNormal hn w) = axialCoord w := by
  have hn0 : 0 < n := by omega
  rw [axialCoord_def, axialCoord_def]
  simp only [hn0, ↓reduceDIte, absNormal_apply]
  have hne : (⟨0, hn0⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
  simp [hne]

/-- Action of `reflectNormalLIE` on cylindrical coordinates `cylCoordInsert z s`. -/
theorem reflectNormalLIE_cylCoordInsert (hn : 2 ≤ n)
    (z : EuclideanSpace ℝ (Fin (n - 1))) (s : ℝ) :
    reflectNormalLIE hn (cylCoordInsert z s) =
      cylCoordInsert (reflectCoord0 (by omega : 0 < n - 1) z) s := by
  have hn0 : 0 < n := by omega
  rw [← cylCoordInsert_cylCrossProj_axialCoord hn0 (reflectNormalLIE hn (cylCoordInsert z s)),
    cylCrossProj_reflectNormalLIE hn, axialCoord_reflectNormalLIE hn,
    cylCrossProj_cylCoordInsert hn0, axialCoord_cylCoordInsert hn0]

/-- The basis vector `e₁` in `ℝⁿ` (`2 ≤ n`) is the normal lift of `e₀` in `ℝⁿ⁻¹`. -/
theorem single_one_eq_cylLiftNormal_single_zero (hn : 2 ≤ n) :
    (EuclideanSpace.single (⟨1, by omega⟩ : Fin n) (1 : ℝ)) =
      cylLiftNormal (EuclideanSpace.single (⟨0, by omega⟩ : Fin (n - 1)) (1 : ℝ)) := by
  have hn0 : 0 < n := by omega
  ext i
  rw [cylLiftNormal_def, cylCoordInsert_def]
  rcases i with ⟨k, hk⟩
  cases k with
  | zero => simp [hn0, EuclideanSpace.single]
  | succ m =>
    by_cases hm : m = 0
    · subst hm; simp [hn0, EuclideanSpace.single]
    · have h1 : (⟨m + 1, hk⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
        intro h; exact hm (Nat.succ.inj (congrArg Fin.val h))
      simp [hn0, EuclideanSpace.single, h1, hm]

/-- Each shifted basis vector `e_{j+1}` in `ℝⁿ` (`0 < n`) is the normal lift of `e_j`. -/
theorem single_succ_eq_cylLiftNormal_single (hn : 0 < n) (j : Fin (n - 1)) :
    (EuclideanSpace.single (⟨j.1 + 1, by omega⟩ : Fin n) (1 : ℝ)) =
      cylLiftNormal (EuclideanSpace.single j (1 : ℝ)) := by
  ext i
  rw [cylLiftNormal_def, cylCoordInsert_def]
  rcases i with ⟨k, hk⟩
  cases k with
  | zero => simp [hn, EuclideanSpace.single]
  | succ m =>
    by_cases hm : m = j.1
    · simp [hn, EuclideanSpace.single, hm]
    · have h1 : (⟨m + 1, hk⟩ : Fin n) ≠ ⟨j.1 + 1, by omega⟩ := by
        intro h; exact hm (Nat.succ.inj (congrArg Fin.val h))
      have h2 : (⟨m, by omega⟩ : Fin (n - 1)) ≠ j := by
        intro h; exact hm (congrArg Fin.val h)
      simp [hn, EuclideanSpace.single, h1, h2]

/-- A smooth compactly supported cross-sectional map `φ : ℝ^{n-1} → ℝ`, lifted to `ℝⁿ` by
`φ ∘ cylCrossProj`, belongs to `CkHolderSpace 2 α (EuclideanSpace ℝ (Fin n)) ℝ`. -/
def ckHolder2OfCrossSupport (hn : 0 < n) {α : ℝ≥0} (hα : α ≤ 1)
    {φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    CkHolderSpace 2 α (EuclideanSpace ℝ (Fin n)) ℝ :=
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ φ (cylCrossProjCLM hn x)
  have hg_c2 : ContDiff ℝ 2 g := (hφ.of_le (by simp)).comp (cylCrossProjCLM hn).contDiff
  have hcomp_deriv : ∀ k : ℕ, ∀ x,
      iteratedFDeriv ℝ k g x =
        (iteratedFDeriv ℝ k φ (cylCrossProjCLM hn x)).compContinuousLinearMap
          (fun _ ↦ cylCrossProjCLM hn) := fun k x ↦
    (cylCrossProjCLM hn).iteratedFDeriv_comp_right (hφ.of_le (by simp)) x (i := k) le_rfl
  have hprod_le : ∀ k : ℕ, (∏ _ : Fin k, ‖cylCrossProjCLM hn‖) ≤ 1 := fun k ↦ by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) (norm_cylCrossProjCLM_le_one hn)
  have hnorm_le : ∀ k : ℕ, ∀ x,
      ‖iteratedFDeriv ℝ k g x‖ ≤ ‖iteratedFDeriv ℝ k φ (cylCrossProj x)‖ :=
    fun k x ↦ by
      rw [hcomp_deriv k x]
      have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
        (iteratedFDeriv ℝ k φ (cylCrossProjCLM hn x)) (fun _ : Fin k ↦ cylCrossProjCLM hn)
      have h2 := h1.trans (mul_le_of_le_one_right (norm_nonneg _) (hprod_le k))
      simpa [cylCrossProjCLM_apply] using h2
  have hsupp_k : ∀ k : ℕ, HasCompactSupport (iteratedFDeriv ℝ k φ) := fun k ↦
    hsupp.of_isClosed_subset (isClosed_tsupport _) (tsupport_iteratedFDeriv_subset k)
  have hbdd : ∀ i ≤ 2, ∃ C, ∀ x, ‖iteratedFDeriv ℝ i g x‖ ≤ C := fun i _ ↦ by
    obtain ⟨C, hC⟩ := (hsupp_k i).exists_bound_of_continuous
      ((hφ.of_le (by simp)).continuous_iteratedFDeriv le_rfl)
    exact ⟨C, fun x ↦ (hnorm_le i x).trans (hC _)⟩
  have hhol2 : MemHolder α (iteratedFDeriv ℝ 2 g) := by
    obtain ⟨M₂, hM₂⟩ := (hsupp_k 2).exists_bound_of_continuous
      ((hφ.of_le (by simp)).continuous_iteratedFDeriv le_rfl)
    have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0)
    have hφ2_c1 : ContDiff ℝ 1 (iteratedFDeriv ℝ 2 φ) :=
      hφ.iteratedFDeriv_right (m := 1) (i := 2) (by simp)
    obtain ⟨L₂, hL₂⟩ :=
      ContDiff.lipschitzWith_of_hasCompactSupport (hsupp_k 2) hφ2_c1 (by simp)
    have hg2_lip : LipschitzWith L₂ (iteratedFDeriv ℝ 2 g) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [dist_eq_norm, hcomp_deriv 2 x, hcomp_deriv 2 y]
      have hsub : (iteratedFDeriv ℝ 2 φ (cylCrossProjCLM hn x)).compContinuousLinearMap
          (fun _ ↦ cylCrossProjCLM hn) -
          (iteratedFDeriv ℝ 2 φ (cylCrossProjCLM hn y)).compContinuousLinearMap
          (fun _ ↦ cylCrossProjCLM hn) =
          (iteratedFDeriv ℝ 2 φ (cylCrossProjCLM hn x) -
            iteratedFDeriv ℝ 2 φ (cylCrossProjCLM hn y)).compContinuousLinearMap
          (fun _ ↦ cylCrossProjCLM hn) := by
        ext v; simp
      rw [hsub]
      have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
        (iteratedFDeriv ℝ 2 φ (cylCrossProjCLM hn x) -
          iteratedFDeriv ℝ 2 φ (cylCrossProjCLM hn y))
        (fun _ : Fin 2 ↦ cylCrossProjCLM hn)
      have h2 : ‖iteratedFDeriv ℝ 2 φ (cylCrossProjCLM hn x) -
          iteratedFDeriv ℝ 2 φ (cylCrossProjCLM hn y)‖ ≤ (L₂ : ℝ) * dist x y := by
        rw [← dist_eq_norm]
        exact (hL₂.dist_le_mul _ _).trans
          (mul_le_mul_of_nonneg_left
            (by simpa using (lipschitzWith_cylCrossProj hn).dist_le_mul x y) L₂.coe_nonneg)
      exact (h1.trans (mul_le_of_le_one_right (norm_nonneg _) (hprod_le 2))).trans h2
    exact (holderWith_of_bounded_lipschitz hα hM₂_nn
      (fun x ↦ (hnorm_le 2 x).trans (hM₂ _)) hg2_lip).memHolder
  CkHolderSpace.ofContDiff g hg_c2 hbdd hhol2

/-- Pointwise evaluation of `ckHolder2OfCrossSupport` applies `φ` to `cylCrossProj x`. -/
@[simp]
theorem ckHolder2OfCrossSupport_apply (hn : 0 < n) {α : ℝ≥0} (hα : α ≤ 1)
    {φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) (x : EuclideanSpace ℝ (Fin n)) :
    ckHolder2OfCrossSupport hn hα hφ hsupp x = φ (cylCrossProj x) := by
  dsimp only [ckHolder2OfCrossSupport]
  rw [CkHolderSpace.coe_ofContDiff, cylCrossProjCLM_apply]

/-- Embed a smooth compactly supported cross-sectional cutoff as a time-independent element of
`ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab`, with slab-independent norm. -/
def parabolicC2OfCrossSupport (hn : 0 < n) {α : ℝ≥0} (hα : α ≤ 1) {a b : ℝ} (hab : a < b)
    {φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab :=
  constTimeParabolicC2 hab (ckHolder2OfCrossSupport hn hα hφ hsupp)

/-- Pointwise evaluation of `parabolicC2OfCrossSupport` evaluates `φ ∘ cylCrossProj` in space. -/
@[simp]
theorem parabolicC2OfCrossSupport_apply (hn : 0 < n) {α : ℝ≥0} (hα : α ≤ 1)
    {a b : ℝ} (hab : a < b) {φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) a b) :
    parabolicC2OfCrossSupport hn hα hab hφ hsupp p =
      φ (cylCrossProj (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space) := by
  rw [parabolicC2OfCrossSupport, constTimeParabolicC2_apply, ckHolder2OfCrossSupport_apply]

/-- A time-independent cross-sectional cutoff `parabolicC2OfCrossSupport` has zero time
derivative. -/
@[simp]
theorem timeDerivL_parabolicC2OfCrossSupport (hn : 0 < n) {α : ℝ≥0} (hα : α ≤ 1)
    {a b : ℝ} (hab : a < b) {φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    timeDerivL (parabolicC2OfCrossSupport hn hα hab hφ hsupp) = 0 :=
  timeDerivL_constTimeParabolicC2 hab _

/-- Slab-independent norm bound for `parabolicC2OfCrossSupport` by its `CkHolderSpace 2` norm. -/
theorem norm_parabolicC2OfCrossSupport_le (hn : 0 < n) {α : ℝ≥0} (hα : α ≤ 1)
    {a b : ℝ} (hab : a < b) {φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    ‖parabolicC2OfCrossSupport hn hα hab hφ hsupp‖ ≤
      ‖ckHolder2OfCrossSupport hn hα hφ hsupp‖ := by
  have h1 : ∀ {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y),
      ‖T‖ ≤ 1 → ∀ x, ‖T x‖ ≤ ‖x‖ := fun T hT x ↦ by
    have h := T.le_of_opNorm_le hT x
    rw [one_mul] at h
    exact h
  rw [parabolicC2OfCrossSupport]
  exact h1 (constTimeParabolicC2 hab) (norm_constTimeParabolicC2_le_one hab)
    (ckHolder2OfCrossSupport hn hα hφ hsupp)

end CylindricalCoordBridge

/-! ### Spatial pullback on parabolic slabs and nonlinear smooth composition -/

section SlabSpatialCompat

variable {E : Type*}

/-- Backward-compatibility wrapper delegating to `ParabolicSpaceTime.slabSpaceMap`. -/
def slabSpatialMap (Φ : E → E) {a b : ℝ} (p : slab (E := E) a b) : slab (E := E) a b :=
  slabSpaceMap Φ p

/-- Spatial coordinate of `slabSpatialMap Φ p` is `Φ` applied to the spatial coordinate of `p`. -/
@[simp]
theorem space_slabSpatialMap (Φ : E → E) {a b : ℝ} (p : slab (E := E) a b) :
    (slabSpatialMap Φ p : ParabolicSpaceTime E).space = Φ (p : ParabolicSpaceTime E).space := by
  conv_lhs => rw [← slabMk_space_slabTime p]
  rw [slabSpatialMap, slabSpaceMap_slabMk, space_slabMk]

/-- The map `slabSpatialMap Φ` preserves the slab time coordinate `slabTime`. -/
@[simp]
theorem slabTime_slabSpatialMap (Φ : E → E) {a b : ℝ} (p : slab (E := E) a b) :
    slabTime (slabSpatialMap Φ p) = slabTime p := by
  conv_lhs => rw [← slabMk_space_slabTime p]
  rw [slabSpatialMap, slabSpaceMap_slabMk, slabTime_slabMk]

/-- The map `slabSpatialMap Φ` preserves the real time coordinate. -/
@[simp]
theorem time_slabSpatialMap (Φ : E → E) {a b : ℝ} (p : slab (E := E) a b) :
    (slabSpatialMap Φ p : ParabolicSpaceTime E).time = (p : ParabolicSpaceTime E).time := by
  conv_lhs => rw [← slabMk_space_slabTime p]
  conv_rhs => rw [← slabMk_space_slabTime p]
  rw [slabSpatialMap, slabSpaceMap_slabMk, time_slabMk, time_slabMk]

end SlabSpatialCompat

section SpatialHolderPullback

variable {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Backward-compatibility specialization of `ParabolicSpaceTime.lipschitzWith_slabSpaceMap`. -/
theorem lipschitzWith_slabSpatialMap {Φ : E → E} {L₀ : ℝ≥0} (hΦ : LipschitzWith L₀ Φ)
    {a b : ℝ} : LipschitzWith (max L₀ 1) (slabSpatialMap Φ (a := a) (b := b)) :=
  lipschitzWith_slabSpaceMap hΦ

/-- Pullback along a Lipschitz spatial map `Φ : E → E` on `HolderSpace α (slab a b) F`, with
slab-independent operator norm. -/
def compSpatialHolderL {Φ : E → E} {L₀ : ℝ≥0} (hΦ : LipschitzWith L₀ Φ) {a b : ℝ} :
    HolderSpace α (slab (E := E) a b) F →L[ℝ] HolderSpace α (slab (E := E) a b) F :=
  HolderSpace.compLipschitzL _ (lipschitzWith_slabSpatialMap hΦ)

/-- Pointwise evaluation of `compSpatialHolderL` evaluates `g` at `slabSpatialMap Φ p`. -/
@[simp]
theorem compSpatialHolderL_apply {Φ : E → E} {L₀ : ℝ≥0} (hΦ : LipschitzWith L₀ Φ)
    {a b : ℝ} (g : HolderSpace α (slab (E := E) a b) F) (p : slab (E := E) a b) :
    compSpatialHolderL (α := α) (F := F) hΦ g p = g (slabSpatialMap Φ p) :=
  HolderSpace.compLipschitzL_apply (lipschitzWith_slabSpatialMap hΦ) g p

/-- Slab-independent operator norm bound for spatial pullback `compSpatialHolderL`. -/
theorem norm_compSpatialHolderL_le {Φ : E → E} {L₀ : ℝ≥0} (hΦ : LipschitzWith L₀ Φ)
    {a b : ℝ} :
    ‖compSpatialHolderL (α := α) (F := F) (a := a) (b := b) hΦ‖ ≤
      max 1 (((max L₀ 1 : ℝ≥0) : ℝ) ^ (α : ℝ)) :=
  HolderSpace.norm_compLipschitzL_le (lipschitzWith_slabSpaceMap hΦ)

end SpatialHolderPullback

section SpatialCompParabolicC2

variable {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Global `C²` Lipschitz regularity predicate for a spatial change of variables `Φ : E → E`. -/
def IsBoundedC2Lip (Φ : E → E)
    (L₀ : ℝ≥0) (M₁ : ℝ) (L₁ : ℝ≥0) (M₂ : ℝ) (L₂ : ℝ≥0) : Prop :=
  ContDiff ℝ 2 Φ ∧ LipschitzWith L₀ Φ ∧
    0 ≤ M₁ ∧ (∀ x, ‖fderiv ℝ Φ x‖ ≤ M₁) ∧
    LipschitzWith L₁ (fderiv ℝ Φ) ∧
    0 ≤ M₂ ∧ (∀ x, ‖fderiv ℝ (fderiv ℝ Φ) x‖ ≤ M₂) ∧
    LipschitzWith L₂ (fderiv ℝ (fderiv ℝ Φ))

/-- Characterization of `IsBoundedC2Lip` by `C²` regularity and global Lipschitz and norm bounds
through order `2`. -/
@[grind =]
theorem isBoundedC2Lip_iff {Φ : E → E}
    {L₀ : ℝ≥0} {M₁ : ℝ} {L₁ : ℝ≥0} {M₂ : ℝ} {L₂ : ℝ≥0} :
    IsBoundedC2Lip Φ L₀ M₁ L₁ M₂ L₂ ↔
      ContDiff ℝ 2 Φ ∧ LipschitzWith L₀ Φ ∧
        0 ≤ M₁ ∧ (∀ x, ‖fderiv ℝ Φ x‖ ≤ M₁) ∧
        LipschitzWith L₁ (fderiv ℝ Φ) ∧
        0 ≤ M₂ ∧ (∀ x, ‖fderiv ℝ (fderiv ℝ Φ) x‖ ≤ M₂) ∧
        LipschitzWith L₂ (fderiv ℝ (fderiv ℝ Φ)) :=
  Iff.rfl

/-- Positive witness: the identity map on any real normed space satisfies `IsBoundedC2Lip` with
constants `(1, 1, 0, 0, 0)`. -/
theorem isBoundedC2Lip_id : IsBoundedC2Lip (id : E → E) 1 1 0 0 0 := by
  have hf1 : fderiv ℝ (id : E → E) = fun _ ↦ ContinuousLinearMap.id ℝ E :=
    funext fun _ ↦ fderiv_id
  have hf2 : fderiv ℝ (fderiv ℝ (id : E → E)) = fun _ ↦ 0 := by
    rw [hf1]
    exact funext fun _ ↦ fderiv_const_apply _
  refine ⟨contDiff_id, LipschitzWith.id, zero_le_one, fun _ ↦ ?_, ?_, le_rfl, fun _ ↦ ?_, ?_⟩
  · rw [hf1]
    exact ContinuousLinearMap.norm_id_le
  · rw [hf1]
    exact LipschitzWith.const _
  · rw [hf2, norm_zero]
  · rw [hf2]
    exact LipschitzWith.const _

/-- Negative witness: the quadratic map `x ↦ x ^ 2` on `ℝ` fails `IsBoundedC2Lip` for every choice
of constants, since it is not globally Lipschitz. -/
theorem not_isBoundedC2Lip_sq_real (L₀ : ℝ≥0) (M₁ : ℝ) (L₁ : ℝ≥0) (M₂ : ℝ) (L₂ : ℝ≥0) :
    ¬ IsBoundedC2Lip (fun x : ℝ ↦ x ^ 2) L₀ M₁ L₁ M₂ L₂ := by
  intro h
  have hlip := h.2.1.dist_le_mul ((L₀ : ℝ) + 1) 0
  rw [Real.dist_eq, Real.dist_eq] at hlip
  have hpos : 0 < (L₀ : ℝ) + 1 := by positivity
  simp only [sub_zero, zero_pow two_ne_zero] at hlip
  rw [abs_of_pos (sq_pos_of_pos hpos), abs_of_pos hpos] at hlip
  nlinarith

/-- Negative witness: on any nontrivial real normed space `E`, the identity map fails
`IsBoundedC2Lip` whenever the first-derivative bound `M₁` is strictly less than `1`. -/
theorem not_isBoundedC2Lip_id_of_lt_one [Nontrivial E]
    {L₀ : ℝ≥0} {M₁ : ℝ} {L₁ : ℝ≥0} {M₂ : ℝ} {L₂ : ℝ≥0} (hM₁ : M₁ < 1) :
    ¬ IsBoundedC2Lip (id : E → E) L₀ M₁ L₁ M₂ L₂ := by
  intro h
  have h1 := h.2.2.2.1 0
  rw [fderiv_id, ContinuousLinearMap.norm_id] at h1
  linarith

/-- Bilinear post-composition `(L, Q) ↦ (h ↦ L.comp (Q h))` for second-order chain rules. -/
private def bilinPostCompL :
    (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E →L[ℝ] F) :=
  (ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) (E →L[ℝ] F)).comp
    (ContinuousLinearMap.compL ℝ E E F)

private lemma norm_bilinPostCompL_le : ‖bilinPostCompL (E := E) (F := F)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun L Q ↦ ?_
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun k ↦ ?_
  simp only [bilinPostCompL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply]
  calc ‖L (Q h k)‖ ≤ ‖L‖ * ‖Q h k‖ := L.le_opNorm _
    _ ≤ ‖L‖ * (‖Q h‖ * ‖k‖) :=
        mul_le_mul_of_nonneg_left ((Q h).le_opNorm k) (norm_nonneg L)
    _ ≤ ‖L‖ * (‖Q‖ * ‖h‖ * ‖k‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Q.le_opNorm h) (norm_nonneg k))
          (norm_nonneg L)
    _ = ‖L‖ * ‖Q‖ * ‖h‖ * ‖k‖ := by ring

/-- Bilinear right pre-composition `(A, H) ↦ (h ↦ (H h).comp A)` for second-order chain
rules. -/
private def bilinPreRightL :
    (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E →L[ℝ] F) →L[ℝ] (E →L[ℝ] E →L[ℝ] F) :=
  (ContinuousLinearMap.compL ℝ E (E →L[ℝ] F) (E →L[ℝ] F)).comp
    (ContinuousLinearMap.compL ℝ E E F).flip

private lemma norm_bilinPreRightL_le : ‖bilinPreRightL (E := E) (F := F)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun A H ↦ ?_
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun k ↦ ?_
  simp only [bilinPreRightL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply]
  calc ‖H h (A k)‖ ≤ ‖H h‖ * ‖A k‖ := (H h).le_opNorm _
    _ ≤ (‖H‖ * ‖h‖) * (‖A‖ * ‖k‖) :=
        mul_le_mul (H.le_opNorm h) (A.le_opNorm k) (norm_nonneg _) (by positivity)
    _ = ‖A‖ * ‖H‖ * ‖h‖ * ‖k‖ := by ring

private def compSmoothD1 (hα : α ≤ 1) {a b : ℝ} {Φ : E → E}
    {L₀ : ℝ≥0} {M₁ : ℝ} {L₁ : ℝ≥0} {M₂ : ℝ} {L₂ : ℝ≥0}
    (hΦ : IsBoundedC2Lip Φ L₀ M₁ L₁ M₂ L₂) :
    HolderSpace α (slab (E := E) a b) (E →L[ℝ] E) :=
  slabHolderOfBoundedLip hα hΦ.2.2.1 hΦ.2.2.2.1 hΦ.2.2.2.2.1

private def compSmoothD2 (hα : α ≤ 1) {a b : ℝ} {Φ : E → E}
    {L₀ : ℝ≥0} {M₁ : ℝ} {L₁ : ℝ≥0} {M₂ : ℝ} {L₂ : ℝ≥0}
    (hΦ : IsBoundedC2Lip Φ L₀ M₁ L₁ M₂ L₂) :
    HolderSpace α (slab (E := E) a b) (E →L[ℝ] E →L[ℝ] E) :=
  slabHolderOfBoundedLip hα hΦ.2.2.2.2.2.1 hΦ.2.2.2.2.2.2.1 hΦ.2.2.2.2.2.2.2

private def compSmoothValue {a b : ℝ} {hab : a < b} {Φ : E → E}
    {L₀ : ℝ≥0} {M₁ : ℝ} {L₁ : ℝ≥0} {M₂ : ℝ} {L₂ : ℝ≥0}
    (hΦ : IsBoundedC2Lip Φ L₀ M₁ L₁ M₂ L₂)
    (u : ParabolicC2HolderSpace α E F hab) : slab (E := E) a b →ᵇ F :=
  (valueL u).compContinuous
    ⟨slabSpaceMap Φ, (lipschitzWith_slabSpaceMap hΦ.2.1).continuous⟩

private def compSmoothFDeriv (hα : α ≤ 1) {a b : ℝ} {hab : a < b} {Φ : E → E}
    {L₀ : ℝ≥0} {M₁ : ℝ} {L₁ : ℝ≥0} {M₂ : ℝ} {L₂ : ℝ≥0}
    (hΦ : IsBoundedC2Lip Φ L₀ M₁ L₁ M₂ L₂)
    (u : ParabolicC2HolderSpace α E F hab) :
    HolderSpace α (slab (E := E) a b) (E →L[ℝ] F) :=
  (ContinuousLinearMap.compL ℝ E E F).compHolder₂
    (compSpatialHolderL hΦ.2.1 (spatialFDerivHolderL hα u)) (compSmoothD1 hα hΦ)

private def compSmoothSecondFDeriv (hα : α ≤ 1) {a b : ℝ} {hab : a < b} {Φ : E → E}
    {L₀ : ℝ≥0} {M₁ : ℝ} {L₁ : ℝ≥0} {M₂ : ℝ} {L₂ : ℝ≥0}
    (hΦ : IsBoundedC2Lip Φ L₀ M₁ L₁ M₂ L₂)
    (u : ParabolicC2HolderSpace α E F hab) :
    HolderSpace α (slab (E := E) a b) (E →L[ℝ] E →L[ℝ] F) :=
  bilinPreRightL.compHolder₂ (compSmoothD1 hα hΦ)
      ((ContinuousLinearMap.compL ℝ E E (E →L[ℝ] F)).compHolder₂
        (compSpatialHolderL hΦ.2.1 (spatialSecondFDerivL u)) (compSmoothD1 hα hΦ)) +
    bilinPostCompL.compHolder₂
      (compSpatialHolderL hΦ.2.1 (spatialFDerivHolderL hα u)) (compSmoothD2 hα hΦ)

private def compSmoothTimeDeriv {a b : ℝ} {hab : a < b} {Φ : E → E}
    {L₀ : ℝ≥0} {M₁ : ℝ} {L₁ : ℝ≥0} {M₂ : ℝ} {L₂ : ℝ≥0}
    (hΦ : IsBoundedC2Lip Φ L₀ M₁ L₁ M₂ L₂)
    (u : ParabolicC2HolderSpace α E F hab) :
    HolderSpace α (slab (E := E) a b) F :=
  compSpatialHolderL hΦ.2.1 (timeDerivL u)

private lemma compSmoothAux_hv_x (hα : α ≤ 1) {a b : ℝ} {hab : a < b}
    {Φ : E → E} {L₀ : ℝ≥0} {M₁ : ℝ} {L₁ : ℝ≥0} {M₂ : ℝ} {L₂ : ℝ≥0}
    (hΦ : IsBoundedC2Lip Φ L₀ M₁ L₁ M₂ L₂)
    (u : ParabolicC2HolderSpace α E F hab) (t : Icc a b) (x : E) :
    HasFDerivAt (fun y ↦ compSmoothValue hΦ u (slabMk y t))
      ((compSmoothFDeriv hα hΦ u).toBoundedContinuousFunction (slabMk x t)) x := by
  have hΦx : HasFDerivAt Φ (fderiv ℝ Φ x) x :=
    (hΦ.1.differentiable (by decide) x).hasFDerivAt
  have hcomp := (u.hasSpatialFDerivAt t (Φ x)).comp x hΦx
  have hfun : (fun y ↦ compSmoothValue hΦ u (slabMk y t)) =
      (fun y ↦ valueL u (slabMk y t)) ∘ Φ := by
    ext y; simp [compSmoothValue, slabSpaceMap_slabMk]
  have hderiv : (compSmoothFDeriv hα hΦ u).toBoundedContinuousFunction (slabMk x t) =
      (spatialFDerivL u (slabMk (Φ x) t)).comp (fderiv ℝ Φ x) := by
    ext v; simp [compSmoothFDeriv, compSmoothD1, slabSpatialMap, slabSpaceMap_slabMk]
  rw [hfun, hderiv]
  exact hcomp

private lemma compSmoothAux_hv_xx (hα : α ≤ 1) {a b : ℝ} {hab : a < b}
    {Φ : E → E} {L₀ : ℝ≥0} {M₁ : ℝ} {L₁ : ℝ≥0} {M₂ : ℝ} {L₂ : ℝ≥0}
    (hΦ : IsBoundedC2Lip Φ L₀ M₁ L₁ M₂ L₂)
    (u : ParabolicC2HolderSpace α E F hab) (t : Icc a b) (x : E) :
    HasFDerivAt (fun y ↦ (compSmoothFDeriv hα hΦ u).toBoundedContinuousFunction (slabMk y t))
      (compSmoothSecondFDeriv hα hΦ u (slabMk x t)) x := by
  have hΦx : HasFDerivAt Φ (fderiv ℝ Φ x) x :=
    (hΦ.1.differentiable (by decide) x).hasFDerivAt
  have hD1x : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) x) x :=
    ((hΦ.1.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero x).hasFDerivAt
  have hux_comp : HasFDerivAt (fun y ↦ spatialFDerivL u (slabMk (Φ y) t))
      ((spatialSecondFDerivL u (slabMk (Φ x) t)).comp (fderiv ℝ Φ x)) x :=
    (u.hasSpatialSecondFDerivAt t (Φ x)).comp x hΦx
  have hbil := (ContinuousLinearMap.compL ℝ E E F).hasFDerivAt_of_bilinear hux_comp hD1x
  have hfun : (fun y ↦ (compSmoothFDeriv hα hΦ u).toBoundedContinuousFunction (slabMk y t)) =
      fun y ↦ (ContinuousLinearMap.compL ℝ E E F)
        (spatialFDerivL u (slabMk (Φ y) t)) (fderiv ℝ Φ y) := by
    ext y h; simp [compSmoothFDeriv, compSmoothD1, slabSpatialMap, slabSpaceMap_slabMk]
  have hderiv : compSmoothSecondFDeriv hα hΦ u (slabMk x t) =
      ((ContinuousLinearMap.compL ℝ E E F) (spatialFDerivL u (slabMk (Φ x) t))).comp
          (fderiv ℝ (fderiv ℝ Φ) x) +
        ((ContinuousLinearMap.compL ℝ E E F).flip (fderiv ℝ Φ x)).comp
          ((spatialSecondFDerivL u (slabMk (Φ x) t)).comp (fderiv ℝ Φ x)) := by
    ext h k
    simp only [compSmoothSecondFDeriv, compSmoothD1, compSmoothD2,
      bilinPreRightL, bilinPostCompL, slabSpatialMap, slabSpaceMap_slabMk,
      HolderSpace.add_apply, ContinuousLinearMap.compHolder₂_apply,
      compSpatialHolderL_apply, spatialFDerivHolderL_apply,
      slabHolderOfBoundedLip_apply, _root_.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
      space_slabMk]
    exact add_comm _ _
  rw [hfun, hderiv]
  exact hbil

private lemma compSmoothAux_hv_t {a b : ℝ} {hab : a < b}
    {Φ : E → E} {L₀ : ℝ≥0} {M₁ : ℝ} {L₁ : ℝ≥0} {M₂ : ℝ} {L₂ : ℝ≥0}
    (hΦ : IsBoundedC2Lip Φ L₀ M₁ L₁ M₂ L₂)
    (u : ParabolicC2HolderSpace α E F hab) (x : E) (t : Icc a b) :
    HasDerivWithinAt (timeExtension hab.le (compSmoothValue hΦ u) x)
      (compSmoothTimeDeriv hΦ u (slabMk x t)) (Icc a b) t := by
  have hfun : timeExtension hab.le (compSmoothValue hΦ u) x =
      timeExtension hab.le u (Φ x) := by
    ext s; simp [timeExtension_def, compSmoothValue, slabSpaceMap_slabMk]
  rw [hfun]
  simpa [compSmoothTimeDeriv, slabSpatialMap, slabSpaceMap_slabMk] using
    u.hasTimeDerivWithinAt (Φ x) t

/-- Underlying construction of nonlinear spatial composition `u ↦ (x, t) ↦ u (Φ x, t)` on
`ParabolicC2HolderSpace`. -/
private def compSmoothAux (hα : α ≤ 1) {a b : ℝ} {hab : a < b}
    {Φ : E → E} {L₀ : ℝ≥0} {M₁ : ℝ} {L₁ : ℝ≥0} {M₂ : ℝ} {L₂ : ℝ≥0}
    (hΦ : IsBoundedC2Lip Φ L₀ M₁ L₁ M₂ L₂)
    (u : ParabolicC2HolderSpace α E F hab) : ParabolicC2HolderSpace α E F hab :=
  mk (compSmoothValue hΦ u) (compSmoothFDeriv hα hΦ u).toBoundedContinuousFunction
    (compSmoothSecondFDeriv hα hΦ u) (compSmoothTimeDeriv hΦ u)
    (compSmoothAux_hv_x hα hΦ u) (compSmoothAux_hv_xx hα hΦ u) (compSmoothAux_hv_t hΦ u)

private lemma valueL_compSmoothAux (hα : α ≤ 1) {a b : ℝ} {hab : a < b}
    {Φ : E → E} {L₀ : ℝ≥0} {M₁ : ℝ} {L₁ : ℝ≥0} {M₂ : ℝ} {L₂ : ℝ≥0}
    (hΦ : IsBoundedC2Lip Φ L₀ M₁ L₁ M₂ L₂) (u : ParabolicC2HolderSpace α E F hab) :
    valueL (compSmoothAux hα hΦ u) = compSmoothValue hΦ u :=
  valueL_mk _ _ _ _ _ _ _

private lemma spatialFDerivL_compSmoothAux (hα : α ≤ 1) {a b : ℝ} {hab : a < b}
    {Φ : E → E} {L₀ : ℝ≥0} {M₁ : ℝ} {L₁ : ℝ≥0} {M₂ : ℝ} {L₂ : ℝ≥0}
    (hΦ : IsBoundedC2Lip Φ L₀ M₁ L₁ M₂ L₂) (u : ParabolicC2HolderSpace α E F hab) :
    spatialFDerivL (compSmoothAux hα hΦ u) =
      (compSmoothFDeriv hα hΦ u).toBoundedContinuousFunction :=
  spatialFDerivL_mk _ _ _ _ _ _ _

private lemma spatialSecondFDerivL_compSmoothAux (hα : α ≤ 1) {a b : ℝ} {hab : a < b}
    {Φ : E → E} {L₀ : ℝ≥0} {M₁ : ℝ} {L₁ : ℝ≥0} {M₂ : ℝ} {L₂ : ℝ≥0}
    (hΦ : IsBoundedC2Lip Φ L₀ M₁ L₁ M₂ L₂) (u : ParabolicC2HolderSpace α E F hab) :
    spatialSecondFDerivL (compSmoothAux hα hΦ u) = compSmoothSecondFDeriv hα hΦ u :=
  spatialSecondFDerivL_mk _ _ _ _ _ _ _

private lemma timeDerivL_compSmoothAux (hα : α ≤ 1) {a b : ℝ} {hab : a < b}
    {Φ : E → E} {L₀ : ℝ≥0} {M₁ : ℝ} {L₁ : ℝ≥0} {M₂ : ℝ} {L₂ : ℝ≥0}
    (hΦ : IsBoundedC2Lip Φ L₀ M₁ L₁ M₂ L₂) (u : ParabolicC2HolderSpace α E F hab) :
    timeDerivL (compSmoothAux hα hΦ u) = compSmoothTimeDeriv hΦ u :=
  timeDerivL_mk _ _ _ _ _ _ _

/-- Explicit slab-independent norm constant for `compSmoothSpatialParabolicC2`. -/
def compSmoothBound (α : ℝ≥0)
    (L₀ : ℝ≥0) (M₁ : ℝ) (L₁ : ℝ≥0) (M₂ : ℝ) (L₂ : ℝ≥0) : ℝ :=
  2 + M₁ + max 1 (((max L₀ 1 : ℝ≥0) : ℝ) ^ (α : ℝ)) *
    (1 + (M₁ + max (L₁ : ℝ) (2 * M₁)) ^ 2 + 24 * (M₂ + max (L₂ : ℝ) (2 * M₂)))

/-- Unfolding formula for `compSmoothBound`. -/
theorem compSmoothBound_def (α : ℝ≥0)
    (L₀ : ℝ≥0) (M₁ : ℝ) (L₁ : ℝ≥0) (M₂ : ℝ) (L₂ : ℝ≥0) :
    compSmoothBound α L₀ M₁ L₁ M₂ L₂ =
      2 + M₁ + max 1 (((max L₀ 1 : ℝ≥0) : ℝ) ^ (α : ℝ)) *
        (1 + (M₁ + max (L₁ : ℝ) (2 * M₁)) ^ 2 + 24 * (M₂ + max (L₂ : ℝ) (2 * M₂))) := by
  rfl

/-- Nonnegativity of `compSmoothBound` when the derivative bounds `M₁` and `M₂` are
nonnegative. -/
theorem compSmoothBound_nonneg (α : ℝ≥0) (L₀ : ℝ≥0) {M₁ : ℝ} (hM₁ : 0 ≤ M₁)
    (L₁ : ℝ≥0) {M₂ : ℝ} (hM₂ : 0 ≤ M₂) (L₂ : ℝ≥0) :
    0 ≤ compSmoothBound α L₀ M₁ L₁ M₂ L₂ := by
  rw [compSmoothBound_def]
  have h1 : 0 ≤ max (L₁ : ℝ) (2 * M₁) := le_trans (by positivity) (le_max_right _ _)
  have h2 : 0 ≤ max (L₂ : ℝ) (2 * M₂) := le_trans (by positivity) (le_max_right _ _)
  have hCL : 0 ≤ max 1 (((max L₀ 1 : ℝ≥0) : ℝ) ^ (α : ℝ)) :=
    le_trans zero_le_one (le_max_left _ _)
  positivity

private lemma norm_compSmoothSecondFDeriv_term1_le (hα : α ≤ 1) {a b : ℝ} {hab : a < b}
    {Φ : E → E} {L₀ : ℝ≥0} {M₁ : ℝ} {L₁ : ℝ≥0} {M₂ : ℝ} {L₂ : ℝ≥0}
    (hΦ : IsBoundedC2Lip Φ L₀ M₁ L₁ M₂ L₂) (u : ParabolicC2HolderSpace α E F hab) :
    ‖bilinPreRightL.compHolder₂ (compSmoothD1 hα hΦ)
        ((ContinuousLinearMap.compL ℝ E E (E →L[ℝ] F)).compHolder₂
          (compSpatialHolderL hΦ.2.1 (spatialSecondFDerivL u)) (compSmoothD1 hα hΦ))‖ ≤
      max 1 (((max L₀ 1 : ℝ≥0) : ℝ) ^ (α : ℝ)) *
        (M₁ + max (L₁ : ℝ) (2 * M₁)) ^ 2 * ‖spatialSecondFDerivL u‖ := by
  set C_L : ℝ := max 1 (((max L₀ 1 : ℝ≥0) : ℝ) ^ (α : ℝ))
  set C₁ : ℝ := M₁ + max (L₁ : ℝ) (2 * M₁)
  have hM₁ : 0 ≤ M₁ := hΦ.2.2.1
  have hCL_nn : 0 ≤ C_L := le_trans zero_le_one (le_max_left _ _)
  have hC₁_nn : 0 ≤ C₁ := by
    have : 0 ≤ max (L₁ : ℝ) (2 * M₁) := le_trans (by positivity) (le_max_right _ _)
    linarith
  have hD1_norm : ‖compSmoothD1 (α := α) (a := a) (b := b) hα hΦ‖ ≤ C₁ :=
    norm_slabHolderOfBoundedLip_le hα hΦ.2.2.1 hΦ.2.2.2.1 hΦ.2.2.2.2.1
  have huxx_norm : ‖compSpatialHolderL (α := α) hΦ.2.1 (spatialSecondFDerivL u)‖ ≤
      C_L * ‖spatialSecondFDerivL u‖ :=
    (compSpatialHolderL (α := α) (F := E →L[ℝ] E →L[ℝ] F) (a := a) (b := b)
      hΦ.2.1).le_of_opNorm_le (norm_compSpatialHolderL_le hΦ.2.1) (spatialSecondFDerivL u)
  have ht1 := ContinuousLinearMap.norm_compHolder₂_apply_le bilinPreRightL
    (compSmoothD1 hα hΦ)
    ((ContinuousLinearMap.compL ℝ E E (E →L[ℝ] F)).compHolder₂
      (compSpatialHolderL hΦ.2.1 (spatialSecondFDerivL u)) (compSmoothD1 hα hΦ))
  have ht1l := ContinuousLinearMap.norm_compHolder₂_apply_le
    (ContinuousLinearMap.compL ℝ E E (E →L[ℝ] F))
    (compSpatialHolderL hΦ.2.1 (spatialSecondFDerivL u)) (compSmoothD1 hα hΦ)
  have htl_bound :
      ‖(ContinuousLinearMap.compL ℝ E E (E →L[ℝ] F)).compHolder₂
        (compSpatialHolderL hΦ.2.1 (spatialSecondFDerivL u)) (compSmoothD1 hα hΦ)‖ ≤
        (C_L * ‖spatialSecondFDerivL u‖) * C₁ := by
    refine ht1l.trans ?_
    have hstep1 : ‖ContinuousLinearMap.compL ℝ E E (E →L[ℝ] F)‖ *
        ‖compSpatialHolderL hΦ.2.1 (spatialSecondFDerivL u)‖ ≤
        1 * (C_L * ‖spatialSecondFDerivL u‖) :=
      mul_le_mul (ContinuousLinearMap.norm_compL_le ℝ E E (E →L[ℝ] F)) huxx_norm
        (norm_nonneg _) zero_le_one
    rw [one_mul] at hstep1
    exact mul_le_mul hstep1 hD1_norm (norm_nonneg _) (mul_nonneg hCL_nn (norm_nonneg _))
  refine ht1.trans ?_
  have hstep2 : ‖bilinPreRightL (E := E) (F := F)‖ *
      ‖compSmoothD1 (α := α) (a := a) (b := b) hα hΦ‖ ≤ 1 * C₁ :=
    mul_le_mul norm_bilinPreRightL_le hD1_norm (norm_nonneg _) zero_le_one
  rw [one_mul] at hstep2
  calc ‖bilinPreRightL (E := E) (F := F)‖ *
        ‖compSmoothD1 (α := α) (a := a) (b := b) hα hΦ‖ *
        ‖(ContinuousLinearMap.compL ℝ E E (E →L[ℝ] F)).compHolder₂
          (compSpatialHolderL hΦ.2.1 (spatialSecondFDerivL u)) (compSmoothD1 hα hΦ)‖
      ≤ C₁ * ((C_L * ‖spatialSecondFDerivL u‖) * C₁) :=
        mul_le_mul hstep2 htl_bound (norm_nonneg _) hC₁_nn
    _ = C_L * C₁ ^ 2 * ‖spatialSecondFDerivL u‖ := by ring

private lemma norm_compSmoothSecondFDeriv_term2_le (hα : α ≤ 1) {a b : ℝ} {hab : a < b}
    {Φ : E → E} {L₀ : ℝ≥0} {M₁ : ℝ} {L₁ : ℝ≥0} {M₂ : ℝ} {L₂ : ℝ≥0}
    (hΦ : IsBoundedC2Lip Φ L₀ M₁ L₁ M₂ L₂) (u : ParabolicC2HolderSpace α E F hab) :
    ‖bilinPostCompL.compHolder₂
        (compSpatialHolderL hΦ.2.1 (spatialFDerivHolderL hα u)) (compSmoothD2 hα hΦ)‖ ≤
      max 1 (((max L₀ 1 : ℝ≥0) : ℝ) ^ (α : ℝ)) *
        (24 * (M₂ + max (L₂ : ℝ) (2 * M₂))) * ‖u‖ := by
  set C_L : ℝ := max 1 (((max L₀ 1 : ℝ≥0) : ℝ) ^ (α : ℝ))
  set C₂ : ℝ := M₂ + max (L₂ : ℝ) (2 * M₂)
  have hCL_nn : 0 ≤ C_L := le_trans zero_le_one (le_max_left _ _)
  have hD2_norm : ‖compSmoothD2 (α := α) (a := a) (b := b) hα hΦ‖ ≤ C₂ :=
    norm_slabHolderOfBoundedLip_le hα hΦ.2.2.2.2.2.1 hΦ.2.2.2.2.2.2.1 hΦ.2.2.2.2.2.2.2
  have hux_norm : ‖compSpatialHolderL (α := α) hΦ.2.1 (spatialFDerivHolderL hα u)‖ ≤
      C_L * (24 * ‖u‖) := by
    have hcomp := (compSpatialHolderL (α := α) (F := E →L[ℝ] F) (a := a) (b := b)
      hΦ.2.1).le_of_opNorm_le (norm_compSpatialHolderL_le hΦ.2.1) (spatialFDerivHolderL hα u)
    have hint := norm_valueHolderL_add_norm_spatialFDerivHolderL_le_mul hα u
    have hsf : ‖spatialFDerivHolderL hα u‖ ≤ 24 * ‖u‖ := by
      linarith [norm_nonneg (valueHolderL hα u)]
    exact hcomp.trans (mul_le_mul_of_nonneg_left hsf hCL_nn)
  have ht2 := ContinuousLinearMap.norm_compHolder₂_apply_le bilinPostCompL
    (compSpatialHolderL hΦ.2.1 (spatialFDerivHolderL hα u)) (compSmoothD2 hα hΦ)
  have hstep : ‖bilinPostCompL (E := E) (F := F)‖ *
      ‖compSpatialHolderL hΦ.2.1 (spatialFDerivHolderL hα u)‖ ≤
      1 * (C_L * (24 * ‖u‖)) :=
    mul_le_mul norm_bilinPostCompL_le hux_norm (norm_nonneg _) zero_le_one
  rw [one_mul] at hstep
  refine ht2.trans ?_
  calc ‖bilinPostCompL (E := E) (F := F)‖ *
        ‖compSpatialHolderL hΦ.2.1 (spatialFDerivHolderL hα u)‖ *
        ‖compSmoothD2 (α := α) (a := a) (b := b) hα hΦ‖
      ≤ (C_L * (24 * ‖u‖)) * C₂ :=
        mul_le_mul hstep hD2_norm (norm_nonneg _) (by positivity)
    _ = C_L * (24 * C₂) * ‖u‖ := by ring

private lemma norm_compSmoothAux_le (hα : α ≤ 1) {a b : ℝ} {hab : a < b}
    {Φ : E → E} {L₀ : ℝ≥0} {M₁ : ℝ} {L₁ : ℝ≥0} {M₂ : ℝ} {L₂ : ℝ≥0}
    (hΦ : IsBoundedC2Lip Φ L₀ M₁ L₁ M₂ L₂) (u : ParabolicC2HolderSpace α E F hab) :
    ‖compSmoothAux hα hΦ u‖ ≤ compSmoothBound α L₀ M₁ L₁ M₂ L₂ * ‖u‖ := by
  set C_L : ℝ := max 1 (((max L₀ 1 : ℝ≥0) : ℝ) ^ (α : ℝ))
  set C₁ : ℝ := M₁ + max (L₁ : ℝ) (2 * M₁)
  set C₂ : ℝ := M₂ + max (L₂ : ℝ) (2 * M₂)
  have hM₁ : 0 ≤ M₁ := hΦ.2.2.1
  have hCL_nn : 0 ≤ C_L := le_trans zero_le_one (le_max_left _ _)
  have h0 : ‖valueL (compSmoothAux hα hΦ u)‖ ≤ ‖valueL u‖ := by
    rw [valueL_compSmoothAux]
    refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun p ↦ ?_
    simpa [compSmoothValue] using (valueL u).norm_coe_le_norm (slabSpaceMap Φ p)
  have h1 : ‖spatialFDerivL (compSmoothAux hα hΦ u)‖ ≤ M₁ * ‖spatialFDerivL u‖ := by
    rw [spatialFDerivL_compSmoothAux]
    refine (BoundedContinuousFunction.norm_le (mul_nonneg hM₁ (norm_nonneg _))).mpr fun p ↦ ?_
    simp only [compSmoothFDeriv, compSmoothD1, HolderSpace.toBoundedContinuousFunction_apply,
      ContinuousLinearMap.compHolder₂_apply, compSpatialHolderL_apply,
      spatialFDerivHolderL_apply, slabHolderOfBoundedLip_apply, ContinuousLinearMap.compL_apply]
    set xp := (p : ParabolicSpaceTime E).space
    calc ‖(spatialFDerivL u (slabSpaceMap Φ p)).comp (fderiv ℝ Φ xp)‖
        ≤ ‖spatialFDerivL u (slabSpaceMap Φ p)‖ * ‖fderiv ℝ Φ xp‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖spatialFDerivL u‖ * M₁ :=
          mul_le_mul ((spatialFDerivL u).norm_coe_le_norm _) (hΦ.2.2.2.1 _) (norm_nonneg _)
            (norm_nonneg _)
      _ = M₁ * ‖spatialFDerivL u‖ := mul_comm _ _
  have h2 : ‖spatialSecondFDerivL (compSmoothAux hα hΦ u)‖ ≤
      C_L * C₁ ^ 2 * ‖spatialSecondFDerivL u‖ + C_L * (24 * C₂) * ‖u‖ := by
    rw [spatialSecondFDerivL_compSmoothAux, compSmoothSecondFDeriv]
    exact (norm_add_le _ _).trans
      (add_le_add (norm_compSmoothSecondFDeriv_term1_le hα hΦ u)
        (norm_compSmoothSecondFDeriv_term2_le hα hΦ u))
  have h3 : ‖timeDerivL (compSmoothAux hα hΦ u)‖ ≤ C_L * ‖timeDerivL u‖ := by
    rw [timeDerivL_compSmoothAux, compSmoothTimeDeriv]
    exact (compSpatialHolderL (α := α) (F := F) (a := a) (b := b) hΦ.2.1).le_of_opNorm_le
      (norm_compSpatialHolderL_le hΦ.2.1) (timeDerivL u)
  rw [ParabolicC2HolderSpace.norm_eq, compSmoothBound]
  have hv_le : ‖valueL u‖ ≤ ‖u‖ := norm_valueL_le u
  have hs1_le : ‖spatialFDerivL u‖ ≤ ‖u‖ := by
    rw [ParabolicC2HolderSpace.norm_eq u]
    linarith [norm_nonneg (valueL u), norm_nonneg (spatialSecondFDerivL u),
      norm_nonneg (timeDerivL u)]
  have hs2_le : ‖spatialSecondFDerivL u‖ ≤ ‖u‖ := norm_spatialSecondFDerivL_le u
  have ht_le : ‖timeDerivL u‖ ≤ ‖u‖ := norm_timeDerivL_le u
  have hm1 : M₁ * ‖spatialFDerivL u‖ ≤ M₁ * ‖u‖ :=
    mul_le_mul_of_nonneg_left hs1_le hM₁
  have hm2 : C_L * C₁ ^ 2 * ‖spatialSecondFDerivL u‖ ≤ C_L * C₁ ^ 2 * ‖u‖ :=
    mul_le_mul_of_nonneg_left hs2_le (by positivity)
  have hm3 : C_L * ‖timeDerivL u‖ ≤ C_L * ‖u‖ := mul_le_mul_of_nonneg_left ht_le hCL_nn
  have hnu : 0 ≤ ‖u‖ := norm_nonneg u
  change ‖valueL (compSmoothAux hα hΦ u)‖ + ‖spatialFDerivL (compSmoothAux hα hΦ u)‖ +
      (‖spatialSecondFDerivL (compSmoothAux hα hΦ u)‖ +
        ‖timeDerivL (compSmoothAux hα hΦ u)‖) ≤
      (2 + M₁ + C_L * (1 + C₁ ^ 2 + 24 * C₂)) * ‖u‖
  nlinarith only [h0, h1, h2, h3, hv_le, hm1, hm2, hm3, hnu]

/-- Nonlinear smooth spatial composition `u ↦ (x, t) ↦ u (Φ x, t)` as a continuous linear map
on `ParabolicC2HolderSpace`, with slab-independent operator norm bound. -/
def compSmoothSpatialParabolicC2 (hα : α ≤ 1) {a b : ℝ} {hab : a < b}
    {Φ : E → E} {L₀ : ℝ≥0} {M₁ : ℝ} {L₁ : ℝ≥0} {M₂ : ℝ} {L₂ : ℝ≥0}
    (hΦ : IsBoundedC2Lip Φ L₀ M₁ L₁ M₂ L₂) :
    ParabolicC2HolderSpace α E F hab →L[ℝ] ParabolicC2HolderSpace α E F hab :=
  LinearMap.mkContinuous
    { toFun := compSmoothAux hα hΦ
      map_add' u v := by
        ext p
        change valueL (compSmoothAux hα hΦ (u + v)) p =
          valueL (compSmoothAux hα hΦ u + compSmoothAux hα hΦ v) p
        simp [valueL_compSmoothAux, compSmoothValue]
      map_smul' c u := by
        ext p
        change valueL (compSmoothAux hα hΦ (c • u)) p =
          valueL (c • compSmoothAux hα hΦ u) p
        simp [valueL_compSmoothAux, compSmoothValue] }
    (compSmoothBound α L₀ M₁ L₁ M₂ L₂) fun u ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      exact norm_compSmoothAux_le hα hΦ u

private theorem compSmoothSpatialParabolicC2_eq (hα : α ≤ 1) {a b : ℝ} {hab : a < b}
    {Φ : E → E} {L₀ : ℝ≥0} {M₁ : ℝ} {L₁ : ℝ≥0} {M₂ : ℝ} {L₂ : ℝ≥0}
    (hΦ : IsBoundedC2Lip Φ L₀ M₁ L₁ M₂ L₂) (u : ParabolicC2HolderSpace α E F hab) :
    compSmoothSpatialParabolicC2 hα hΦ u = compSmoothAux hα hΦ u := (rfl)

/-- Pointwise evaluation of `compSmoothSpatialParabolicC2` evaluates `u` at
`slabSpatialMap Φ p`. -/
@[simp]
theorem compSmoothSpatialParabolicC2_apply (hα : α ≤ 1) {a b : ℝ} {hab : a < b}
    {Φ : E → E} {L₀ : ℝ≥0} {M₁ : ℝ} {L₁ : ℝ≥0} {M₂ : ℝ} {L₂ : ℝ≥0}
    (hΦ : IsBoundedC2Lip Φ L₀ M₁ L₁ M₂ L₂)
    (u : ParabolicC2HolderSpace α E F hab) (p : slab (E := E) a b) :
    compSmoothSpatialParabolicC2 hα hΦ u p = u (slabSpatialMap Φ p) := by
  rw [compSmoothSpatialParabolicC2_eq]
  change valueL (compSmoothAux hα hΦ u) p = _
  rw [valueL_compSmoothAux]
  rfl

/-- The time derivative of `compSmoothSpatialParabolicC2` pulls back `timeDerivL u` along
`slabSpatialMap Φ`. -/
@[simp]
theorem timeDerivL_compSmoothSpatialParabolicC2 (hα : α ≤ 1) {a b : ℝ} {hab : a < b}
    {Φ : E → E} {L₀ : ℝ≥0} {M₁ : ℝ} {L₁ : ℝ≥0} {M₂ : ℝ} {L₂ : ℝ≥0}
    (hΦ : IsBoundedC2Lip Φ L₀ M₁ L₁ M₂ L₂)
    (u : ParabolicC2HolderSpace α E F hab) (p : slab (E := E) a b) :
    timeDerivL (compSmoothSpatialParabolicC2 hα hΦ u) p =
      timeDerivL u (slabSpatialMap Φ p) := by
  rw [compSmoothSpatialParabolicC2_eq, timeDerivL_compSmoothAux]
  simp [compSmoothTimeDeriv]

/-- Slab-independent operator norm bound for `compSmoothSpatialParabolicC2` by
`compSmoothBound`. -/
theorem norm_compSmoothSpatialParabolicC2_le (hα : α ≤ 1) {a b : ℝ} {hab : a < b}
    {Φ : E → E} {L₀ : ℝ≥0} {M₁ : ℝ} {L₁ : ℝ≥0} {M₂ : ℝ} {L₂ : ℝ≥0}
    (hΦ : IsBoundedC2Lip Φ L₀ M₁ L₁ M₂ L₂) :
    ‖compSmoothSpatialParabolicC2 (F := F) (hab := hab) hα hΦ‖ ≤
      compSmoothBound α L₀ M₁ L₁ M₂ L₂ :=
  ContinuousLinearMap.opNorm_le_bound _
    (compSmoothBound_nonneg α L₀ hΦ.2.2.1 L₁ hΦ.2.2.2.2.2.1 L₂) fun u ↦ by
    rw [compSmoothSpatialParabolicC2_eq]
    exact norm_compSmoothAux_le hα hΦ u

/-- Any smooth compactly supported cross-sectional map `g : ℝ^{n-1} → ℝ^{n-1}` lifts to a
global `IsBoundedC2Lip` map `liftCrossMap g : ℝⁿ → ℝⁿ`. -/
theorem exists_isBoundedC2Lip_liftCrossMap {n : ℕ} (hn : 0 < n)
    {g : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1))}
    (hg : ContDiff ℝ ∞ g) (hsupp : HasCompactSupport g) :
    ∃ L₀ M₁ L₁ M₂ L₂, IsBoundedC2Lip (liftCrossMap g) L₀ M₁ L₁ M₂ L₂ := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
  have hDg_c : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have hDg1 : ContDiff ℝ 1 (fderiv ℝ g) := hDg_c.of_le (by simp)
  have hD2g_c : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ g)) := hDg_c.fderiv_right (by simp)
  have hD2g1 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ g)) := hD2g_c.of_le (by simp)
  have hsupp1 : HasCompactSupport (fderiv ℝ g) := hsupp.fderiv ℝ
  have hsupp2 : HasCompactSupport (fderiv ℝ (fderiv ℝ g)) := hsupp1.fderiv ℝ
  obtain ⟨Lg, hLg⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hsupp hg1 (by simp)
  obtain ⟨M1g, hM1g⟩ := hsupp1.exists_bound_of_continuous hDg_c.continuous
  obtain ⟨L1g, hL1g⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hsupp1 hDg1 (by simp)
  obtain ⟨M2g, hM2g⟩ := hsupp2.exists_bound_of_continuous hD2g_c.continuous
  obtain ⟨L2g, hL2g⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hsupp2 hD2g1 (by simp)
  have hM1g_nn : 0 ≤ M1g := (norm_nonneg _).trans (hM1g 0)
  have hM2g_nn : 0 ≤ M2g := (norm_nonneg _).trans (hM2g 0)
  have hlift_eq : liftCrossMap g =
      fun x ↦ cylInsertLeftCLM hn (g (cylCrossProjCLM hn x)) +
        cylInsertRightCLM hn (axialCoordCLM hn x) :=
    funext (liftCrossMap_eq_clm hn g)
  have hlift_c2 : ContDiff ℝ 2 (liftCrossMap g) := by
    rw [hlift_eq]
    exact ((cylInsertLeftCLM hn).contDiff.comp ((hg.of_le (by simp)).comp
      (cylCrossProjCLM hn).contDiff)).add
      ((cylInsertRightCLM hn).contDiff.comp (axialCoordCLM hn).contDiff)
  have hlift_lip : LipschitzWith (Lg + 1) (liftCrossMap g) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, hlift_eq]
    have hsub : (cylInsertLeftCLM hn (g (cylCrossProjCLM hn x)) +
          cylInsertRightCLM hn (axialCoordCLM hn x)) -
        (cylInsertLeftCLM hn (g (cylCrossProjCLM hn y)) +
          cylInsertRightCLM hn (axialCoordCLM hn y)) =
        cylInsertLeftCLM hn (g (cylCrossProjCLM hn x) - g (cylCrossProjCLM hn y)) +
          cylInsertRightCLM hn (axialCoordCLM hn x - axialCoordCLM hn y) := by
      rw [map_sub, map_sub]; abel
    rw [hsub]
    have h1 : ‖cylInsertLeftCLM hn (g (cylCrossProjCLM hn x) - g (cylCrossProjCLM hn y))‖ ≤
        (Lg : ℝ) * dist x y := by
      have ha := (cylInsertLeftCLM hn).le_of_opNorm_le (norm_cylInsertLeftCLM_le_one hn)
        (g (cylCrossProjCLM hn x) - g (cylCrossProjCLM hn y))
      rw [one_mul, ← dist_eq_norm] at ha
      exact ha.trans ((hLg.dist_le_mul _ _).trans
        (mul_le_mul_of_nonneg_left
          (by simpa using (lipschitzWith_cylCrossProj hn).dist_le_mul x y) Lg.coe_nonneg))
    have h2 :
        ‖cylInsertRightCLM hn (axialCoordCLM hn x - axialCoordCLM hn y)‖ ≤ dist x y := by
      rw [← map_sub]
      have ha := (cylInsertRightCLM hn).le_of_opNorm_le (norm_cylInsertRightCLM_le_one hn)
        (axialCoordCLM hn (x - y))
      rw [one_mul] at ha
      have hb := (axialCoordCLM hn).le_of_opNorm_le (norm_axialCoordCLM_le_one hn) (x - y)
      rw [one_mul, ← dist_eq_norm] at hb
      exact ha.trans hb
    calc ‖cylInsertLeftCLM hn (g (cylCrossProjCLM hn x) - g (cylCrossProjCLM hn y)) +
            cylInsertRightCLM hn (axialCoordCLM hn x - axialCoordCLM hn y)‖
        ≤ ‖cylInsertLeftCLM hn (g (cylCrossProjCLM hn x) - g (cylCrossProjCLM hn y))‖ +
            ‖cylInsertRightCLM hn (axialCoordCLM hn x - axialCoordCLM hn y)‖ := norm_add_le _ _
      _ ≤ (Lg : ℝ) * dist x y + dist x y := add_le_add h1 h2
      _ = ((Lg + 1 : ℝ≥0) : ℝ) * dist x y := by push_cast; ring
  let Ed := EuclideanSpace ℝ (Fin (n - 1))
  let En := EuclideanSpace ℝ (Fin n)
  let postL : (Ed →L[ℝ] Ed) →L[ℝ] (En →L[ℝ] En) :=
    (ContinuousLinearMap.compL ℝ _ _ _ (cylInsertLeftCLM hn)).comp
      ((ContinuousLinearMap.compL ℝ _ _ _).flip (cylCrossProjCLM hn))
  have hpostL_norm : ‖postL‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ ?_
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v ↦ ?_
    simp only [postL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.flip_apply]
    have h1 := (cylInsertLeftCLM hn).le_of_opNorm_le (norm_cylInsertLeftCLM_le_one hn)
      (A (cylCrossProjCLM hn v))
    rw [one_mul] at h1
    have h2 := (cylCrossProjCLM hn).le_of_opNorm_le (norm_cylCrossProjCLM_le_one hn) v
    rw [one_mul] at h2
    exact h1.trans ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg A)))
  have hD1_eq : fderiv ℝ (liftCrossMap g) = fun x ↦
      postL (fderiv ℝ g (cylCrossProjCLM hn x)) +
        (cylInsertRightCLM hn).comp (axialCoordCLM hn) := by
    ext x v
    have h1 : HasFDerivAt (fun y ↦ cylInsertLeftCLM hn (g (cylCrossProjCLM hn y)))
        (postL (fderiv ℝ g (cylCrossProjCLM hn x))) x := by
      have ha : HasFDerivAt (fun y ↦ g (cylCrossProjCLM hn y))
          ((fderiv ℝ g (cylCrossProjCLM hn x)).comp (cylCrossProjCLM hn)) x :=
        (hg1.differentiable one_ne_zero _).hasFDerivAt.comp x (cylCrossProjCLM hn).hasFDerivAt
      exact (cylInsertLeftCLM hn).hasFDerivAt.comp x ha
    have h2 : HasFDerivAt (fun y ↦ cylInsertRightCLM hn (axialCoordCLM hn y))
        ((cylInsertRightCLM hn).comp (axialCoordCLM hn)) x :=
      (cylInsertRightCLM hn).hasFDerivAt.comp x (axialCoordCLM hn).hasFDerivAt
    have hsum : HasFDerivAt (liftCrossMap g)
        (postL (fderiv ℝ g (cylCrossProjCLM hn x)) +
          (cylInsertRightCLM hn).comp (axialCoordCLM hn)) x :=
      (h1.add h2).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ (liftCrossMap_eq_clm hn g y))
    rw [hsum.fderiv]
  have hD1_bdd : ∀ x, ‖fderiv ℝ (liftCrossMap g) x‖ ≤ M1g + 1 := fun x ↦ by
    rw [hD1_eq]
    have ha : ‖postL (fderiv ℝ g (cylCrossProjCLM hn x))‖ ≤ M1g := by
      have h := postL.le_of_opNorm_le hpostL_norm (fderiv ℝ g (cylCrossProjCLM hn x))
      rw [one_mul] at h
      exact h.trans (hM1g _)
    have hb : ‖(cylInsertRightCLM hn).comp (axialCoordCLM hn)‖ ≤ 1 := by
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (by nlinarith [norm_cylInsertRightCLM_le_one hn, norm_axialCoordCLM_le_one hn,
          norm_nonneg (cylInsertRightCLM hn), norm_nonneg (axialCoordCLM hn)])
    exact (norm_add_le _ _).trans (add_le_add ha hb)
  have hD1_lip : LipschitzWith L1g (fderiv ℝ (liftCrossMap g)) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, hD1_eq, add_sub_add_right_eq_sub, ← map_sub]
    have h1 := postL.le_of_opNorm_le hpostL_norm
      (fderiv ℝ g (cylCrossProjCLM hn x) - fderiv ℝ g (cylCrossProjCLM hn y))
    rw [one_mul, ← dist_eq_norm] at h1
    exact h1.trans ((hL1g.dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left
        (by simpa using (lipschitzWith_cylCrossProj hn).dist_le_mul x y) L1g.coe_nonneg))
  let postL2 : (Ed →L[ℝ] Ed →L[ℝ] Ed) →L[ℝ] (En →L[ℝ] En →L[ℝ] En) :=
    (ContinuousLinearMap.compL ℝ _ _ _ postL).comp
      ((ContinuousLinearMap.compL ℝ _ _ _).flip (cylCrossProjCLM hn))
  have hpostL2_norm : ‖postL2‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun B ↦ ?_
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun v ↦ ?_
    simp only [postL2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.flip_apply]
    have h1 := postL.le_of_opNorm_le hpostL_norm (B (cylCrossProjCLM hn v))
    rw [one_mul] at h1
    have h2 := (cylCrossProjCLM hn).le_of_opNorm_le (norm_cylCrossProjCLM_le_one hn) v
    rw [one_mul] at h2
    exact h1.trans ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg B)))
  have hD2_eq : fderiv ℝ (fderiv ℝ (liftCrossMap g)) = fun x ↦
      postL2 (fderiv ℝ (fderiv ℝ g) (cylCrossProjCLM hn x)) := by
    ext x v w
    rw [hD1_eq]
    have h1 : HasFDerivAt (fun y ↦ postL (fderiv ℝ g (cylCrossProjCLM hn y)))
        (postL2 (fderiv ℝ (fderiv ℝ g) (cylCrossProjCLM hn x))) x := by
      have ha : HasFDerivAt (fun y ↦ fderiv ℝ g (cylCrossProjCLM hn y))
          ((fderiv ℝ (fderiv ℝ g) (cylCrossProjCLM hn x)).comp (cylCrossProjCLM hn)) x :=
        (hDg1.differentiable one_ne_zero _).hasFDerivAt.comp x
          (cylCrossProjCLM hn).hasFDerivAt
      exact postL.hasFDerivAt.comp x ha
    have hsum := h1.add_const ((cylInsertRightCLM hn).comp (axialCoordCLM hn))
    rw [hsum.fderiv]
  have hD2_bdd : ∀ x, ‖fderiv ℝ (fderiv ℝ (liftCrossMap g)) x‖ ≤ M2g := fun x ↦ by
    rw [hD2_eq]
    have h := postL2.le_of_opNorm_le hpostL2_norm (fderiv ℝ (fderiv ℝ g) (cylCrossProjCLM hn x))
    rw [one_mul] at h
    exact h.trans (hM2g _)
  have hD2_lip : LipschitzWith L2g (fderiv ℝ (fderiv ℝ (liftCrossMap g))) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, hD2_eq, ← map_sub]
    have h1 := postL2.le_of_opNorm_le hpostL2_norm
      (fderiv ℝ (fderiv ℝ g) (cylCrossProjCLM hn x) -
        fderiv ℝ (fderiv ℝ g) (cylCrossProjCLM hn y))
    rw [one_mul, ← dist_eq_norm] at h1
    exact h1.trans ((hL2g.dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left
        (by simpa using (lipschitzWith_cylCrossProj hn).dist_le_mul x y) L2g.coe_nonneg))
  exact ⟨Lg + 1, M1g + 1, L1g, M2g, L2g, hlift_c2, hlift_lip, by linarith, hD1_bdd, hD1_lip,
    hM2g_nn, hD2_bdd, hD2_lip⟩

end SpatialCompParabolicC2

end TauCeti.PDE
