/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
public import PaperLib.Analysis.NonlinearParabolicRegularity.BhmComparison
public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalSchauder
import PaperLib.Analysis.ParabolicCauchyRegularity.TemporalCutoff
import PaperLib.Analysis.PDE.ParabolicHolderCommutator
import TauCeti.Analysis.PDE.Parabolic.Holder.Translation
/-!
# Linear Arbitrary-Diffusivity Parabolic Neumann Solver on Smooth Domains
Global `ParabolicC2HolderSpace (1 / 2)` solvability, canonical extension, and Schauder/cutoff
estimates (`exists_domainNeumann_canonical_schauder`, `exists_domainNeumann_cutoff_schauder`) for
`(∂ₜ - d Δ + Λ) w = F` (`d > 0`) on smooth bounded domains `Ω ⊆ ℝⁿ`.
-/
public section
noncomputable section
namespace PaperLib.Analysis.PDE
open Filter Metric Set Topology InnerProductSpace TauCeti TauCeti.PDE
open PaperLib.Analysis.NonlinearParabolicRegularity
open TauCeti.ParabolicSpaceTime TauCeti.ParabolicC2HolderSpace
open scoped BoundedContinuousFunction ContDiff Laplacian NNReal
section SlabTimeScaling
/-- Rescale the time coordinate on a closed parabolic slab by `c > 0`. -/
def slabTimeScale {E : Type*} {c : ℝ} (hc : 0 < c) {a b a' b' : ℝ} (ha : a' = c * a)
    (hb : b' = c * b) (p : slab (E := E) a b) : slab (E := E) a' b' :=
  slabMk (p : ParabolicSpaceTime E).space ⟨c * (slabTime p : ℝ),
    ha ▸ mul_le_mul_of_nonneg_left (slabTime p).2.1 hc.le,
    hb ▸ mul_le_mul_of_nonneg_left (slabTime p).2.2 hc.le⟩
@[simp] theorem space_slabTimeScale {E : Type*} {c : ℝ} (hc : 0 < c) {a b a' b' : ℝ}
    (ha : a' = c * a) (hb : b' = c * b) (p : slab (E := E) a b) :
    (slabTimeScale hc ha hb p : ParabolicSpaceTime E).space = (p : ParabolicSpaceTime E).space := by
  simp [slabTimeScale]
@[simp] theorem time_slabTimeScale {E : Type*} {c : ℝ} (hc : 0 < c) {a b a' b' : ℝ}
    (ha : a' = c * a) (hb : b' = c * b) (p : slab (E := E) a b) :
    (slabTimeScale hc ha hb p : ParabolicSpaceTime E).time = c * (p : ParabolicSpaceTime E).time :=
  by simp [slabTimeScale, coe_slabTime]
@[simp] theorem slabTimeScale_slabMk {E : Type*} {c : ℝ} (hc : 0 < c) {a b a' b' : ℝ}
    (ha : a' = c * a) (hb : b' = c * b) (x : E) (t : Icc a b) :
    slabTimeScale hc ha hb (slabMk x t) = slabMk x ⟨c * (t : ℝ),
      ha ▸ mul_le_mul_of_nonneg_left t.2.1 hc.le, hb ▸ mul_le_mul_of_nonneg_left t.2.2 hc.le⟩ := by
  ext <;> simp [slabTimeScale]
/-- `slabTimeScale` is Lipschitz for the parabolic distance with constant `max 1 √c`. -/
theorem lipschitzWith_slabTimeScale {E : Type*} [PseudoMetricSpace E] {c : ℝ} (hc : 0 < c)
    {a b a' b' : ℝ} (ha : a' = c * a) (hb : b' = c * b) :
    LipschitzWith (max 1 (Real.toNNReal (Real.sqrt c))) (slabTimeScale (E := E) hc ha hb) := by
  set K : ℝ≥0 := max 1 (Real.toNNReal (Real.sqrt c))
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [Subtype.dist_eq, Subtype.dist_eq, ParabolicSpaceTime.dist_eq, ParabolicSpaceTime.dist_eq,
    space_slabTimeScale, space_slabTimeScale, time_slabTimeScale, time_slabTimeScale,
    show |c * (p : ParabolicSpaceTime E).time - c * (q : ParabolicSpaceTime E).time| =
      c * |(p : ParabolicSpaceTime E).time - (q : ParabolicSpaceTime E).time| by
      rw [← mul_sub, abs_mul, abs_of_pos hc], Real.sqrt_mul hc.le]
  have h1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_left 1 _
  have h2 : Real.sqrt c ≤ (K : ℝ) := by
    have hcoe : ((Real.toNNReal (Real.sqrt c) : ℝ≥0) : ℝ) ≤ (K : ℝ) :=
      NNReal.coe_le_coe.mpr (le_max_right 1 _)
    rwa [Real.coe_toNNReal _ (Real.sqrt_nonneg c)] at hcoe
  nlinarith [dist_nonneg (x := (p : ParabolicSpaceTime E).space)
    (y := (q : ParabolicSpaceTime E).space),
    Real.sqrt_nonneg |(p : ParabolicSpaceTime E).time - (q : ParabolicSpaceTime E).time|]
/-- Pull back a `HolderSpace` field along `slabTimeScale`. -/
def compTimeScaleHolderL {E F : Type*} [MetricSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} {c : ℝ} (hc : 0 < c) {a b a' b' : ℝ} (ha : a' = c * a) (hb : b' = c * b) :
    HolderSpace α (slab (E := E) a' b') F →L[ℝ] HolderSpace α (slab (E := E) a b) F :=
  HolderSpace.compLipschitzL _ (lipschitzWith_slabTimeScale hc ha hb)
@[simp] theorem compTimeScaleHolderL_apply {E F : Type*} [MetricSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {α : ℝ≥0} {c : ℝ} (hc : 0 < c) {a b a' b' : ℝ} (ha : a' = c * a)
    (hb : b' = c * b) (g : HolderSpace α (slab (E := E) a' b') F) (p : slab (E := E) a b) :
    compTimeScaleHolderL hc ha hb g p = g (slabTimeScale hc ha hb p) := by
  simp [compTimeScaleHolderL]
/-- Operator-norm bound for `compTimeScaleHolderL` depending only on `c` and `α`. -/
theorem norm_compTimeScaleHolderL_le {E F : Type*} [MetricSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {α : ℝ≥0} {c : ℝ} (hc : 0 < c) {a b a' b' : ℝ} (ha : a' = c * a)
    (hb : b' = c * b) : ‖compTimeScaleHolderL (E := E) (F := F) (α := α) hc ha hb‖ ≤
      (max 1 (Real.sqrt c)) ^ (α : ℝ) := by
  have h1 := HolderSpace.norm_compLipschitzL_le (Y := F) (α := α)
    (lipschitzWith_slabTimeScale (E := E) hc ha hb)
  have hK : ((max 1 (Real.toNNReal (Real.sqrt c)) : ℝ≥0) : ℝ) = max 1 (Real.sqrt c) := by
    simp [Real.coe_toNNReal _ (Real.sqrt_nonneg c)]
  simpa [compTimeScaleHolderL, hK, max_eq_right (Real.one_le_rpow (le_max_left 1 _) α.coe_nonneg)]
    using h1
/-- Pull back a `ParabolicC2HolderSpace` function along `slabTimeScale` (`t ↦ c * t`), scaling
`timeDerivL` by `c` and preserving spatial derivatives. -/
def compTimeScaleParabolicC2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} {c : ℝ} (hc : 0 < c) {a b a' b' : ℝ} (hab : a < b) (hab' : a' < b')
    (ha : a' = c * a) (hb : b' = c * b)
    (U : ParabolicC2HolderSpace α E ℝ hab') : ParabolicC2HolderSpace α E ℝ hab :=
  let φ : slab (E := E) a b → slab (E := E) a' b' := slabTimeScale hc ha hb
  let hlip := lipschitzWith_slabTimeScale (E := E) hc ha hb
  mk ((valueL U).compContinuous ⟨φ, hlip.continuous⟩)
    ((spatialFDerivL U).compContinuous ⟨φ, hlip.continuous⟩)
    (HolderSpace.compLipschitzL _ hlip (spatialSecondFDerivL U))
    (c • HolderSpace.compLipschitzL _ hlip (timeDerivL U))
    (fun t x ↦ by simpa [φ] using U.hasSpatialFDerivAt ⟨c * (t : ℝ),
      ha ▸ mul_le_mul_of_nonneg_left t.2.1 hc.le, hb ▸ mul_le_mul_of_nonneg_left t.2.2 hc.le⟩ x)
    (fun t x ↦ by simpa [φ] using U.hasSpatialSecondFDerivAt ⟨c * (t : ℝ),
      ha ▸ mul_le_mul_of_nonneg_left t.2.1 hc.le, hb ▸ mul_le_mul_of_nonneg_left t.2.2 hc.le⟩ x)
    (fun x t ↦ by
      let t' : Icc a' b' := ⟨c * (t : ℝ), ha ▸ mul_le_mul_of_nonneg_left t.2.1 hc.le,
        hb ▸ mul_le_mul_of_nonneg_left t.2.2 hc.le⟩
      have hlin : HasDerivWithinAt (fun s : ℝ ↦ c * s) c (Icc a b) (t : ℝ) := by
        simpa [mul_one] using ((hasDerivAt_id (t : ℝ)).const_mul c).hasDerivWithinAt
      have hmaps : MapsTo (fun s : ℝ ↦ c * s) (Icc a b) (Icc a' b') := fun s hs ↦
        ⟨ha ▸ mul_le_mul_of_nonneg_left hs.1 hc.le, hb ▸ mul_le_mul_of_nonneg_left hs.2 hc.le⟩
      refine ((U.hasTimeDerivWithinAt x t').comp (t : ℝ) hlin hmaps).congr_deriv
        (by simp [t', mul_comm]) |>.congr_of_mem (fun s hs ↦ ?_) t.2
      dsimp only [Function.comp_def]; rw [timeExtension_def, timeExtension_def]
      simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, φ,
        valueL_apply, slabTimeScale_slabMk, projIcc_of_mem hab.le hs]
      change _ = (valueL U) (slabMk x (projIcc a' b' hab'.le (c * s)))
      rw [projIcc_of_mem hab'.le (hmaps hs)])
@[simp] theorem compTimeScaleParabolicC2_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} {c : ℝ} (hc : 0 < c) {a b a' b' : ℝ} (hab : a < b) (hab' : a' < b')
    (ha : a' = c * a) (hb : b' = c * b) (U : ParabolicC2HolderSpace α E ℝ hab')
    (p : slab (E := E) a b) :
    compTimeScaleParabolicC2 hc hab hab' ha hb U p = U (slabTimeScale hc ha hb p) := by
  simp [compTimeScaleParabolicC2]
@[simp] theorem timeDerivL_compTimeScaleParabolicC2 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α : ℝ≥0} {c : ℝ} (hc : 0 < c) {a b a' b' : ℝ} (hab : a < b) (hab' : a' < b')
    (ha : a' = c * a) (hb : b' = c * b) (U : ParabolicC2HolderSpace α E ℝ hab')
    (p : slab (E := E) a b) : timeDerivL (compTimeScaleParabolicC2 hc hab hab' ha hb U) p =
      c * timeDerivL U (slabTimeScale hc ha hb p) := by simp [compTimeScaleParabolicC2]
@[simp] theorem spatialFDerivL_compTimeScaleParabolicC2 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α : ℝ≥0} {c : ℝ} (hc : 0 < c) {a b a' b' : ℝ} (hab : a < b) (hab' : a' < b')
    (ha : a' = c * a) (hb : b' = c * b) (U : ParabolicC2HolderSpace α E ℝ hab')
    (p : slab (E := E) a b) : spatialFDerivL (compTimeScaleParabolicC2 hc hab hab' ha hb U) p =
      spatialFDerivL U (slabTimeScale hc ha hb p) := by simp [compTimeScaleParabolicC2]
@[simp] theorem spatialSecondFDerivL_compTimeScaleParabolicC2 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α : ℝ≥0} {c : ℝ} (hc : 0 < c) {a b a' b' : ℝ} (hab : a < b) (hab' : a' < b')
    (ha : a' = c * a) (hb : b' = c * b) (U : ParabolicC2HolderSpace α E ℝ hab')
    (p : slab (E := E) a b) : spatialSecondFDerivL (compTimeScaleParabolicC2 hc hab hab' ha hb U) p
      = spatialSecondFDerivL U (slabTimeScale hc ha hb p) := by simp [compTimeScaleParabolicC2]
/-- Horizon-independent norm bound on `compTimeScaleParabolicC2`. -/
theorem norm_compTimeScaleParabolicC2_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} {c : ℝ} (hc : 0 < c) {a b a' b' : ℝ} (hab : a < b) (hab' : a' < b')
    (ha : a' = c * a) (hb : b' = c * b) (U : ParabolicC2HolderSpace α E ℝ hab') :
    ‖compTimeScaleParabolicC2 hc hab hab' ha hb U‖ ≤
      (max 1 c * (max 1 (Real.sqrt c)) ^ (α : ℝ)) * ‖U‖ := by
  set M : ℝ := max 1 c * (max 1 (Real.sqrt c)) ^ (α : ℝ)
  have hM_ge1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le (le_max_left 1 c)
    (Real.one_le_rpow (le_max_left 1 _) α.coe_nonneg)
  have hpow_le_M : (max 1 (Real.sqrt c)) ^ (α : ℝ) ≤ M :=
    le_mul_of_one_le_left (by positivity) (le_max_left 1 c)
  have hc_pow_le_M : c * (max 1 (Real.sqrt c)) ^ (α : ℝ) ≤ M :=
    mul_le_mul_of_nonneg_right (le_max_right 1 c) (by positivity)
  have h0 : ‖valueL (compTimeScaleParabolicC2 hc hab hab' ha hb U)‖ ≤ ‖valueL U‖ := by
    rw [compTimeScaleParabolicC2, valueL_mk]
    exact BoundedContinuousFunction.norm_compContinuous_le _ _
  have h1 : ‖spatialFDerivL (compTimeScaleParabolicC2 hc hab hab' ha hb U)‖ ≤ ‖spatialFDerivL U‖ :=
    by rw [compTimeScaleParabolicC2, spatialFDerivL_mk]; exact
      BoundedContinuousFunction.norm_compContinuous_le _ _
  have hlip_op := norm_compTimeScaleHolderL_le (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ) (α := α) hc ha hb
  have h2 : ‖spatialSecondFDerivL (compTimeScaleParabolicC2 hc hab hab' ha hb U)‖ ≤
      (max 1 (Real.sqrt c)) ^ (α : ℝ) * ‖spatialSecondFDerivL U‖ := by
    rw [compTimeScaleParabolicC2, spatialSecondFDerivL_mk]
    exact ((compTimeScaleHolderL hc ha hb).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hlip_op (norm_nonneg _))
  have hlip_t := norm_compTimeScaleHolderL_le (E := E) (F := ℝ) (α := α) hc ha hb
  have h3 : ‖timeDerivL (compTimeScaleParabolicC2 hc hab hab' ha hb U)‖ ≤
      (c * (max 1 (Real.sqrt c)) ^ (α : ℝ)) * ‖timeDerivL U‖ := by
    rw [compTimeScaleParabolicC2, timeDerivL_mk]
    change ‖c • compTimeScaleHolderL hc ha hb (timeDerivL U)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg hc.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (((compTimeScaleHolderL hc ha hb).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hlip_t (norm_nonneg _))) hc.le
  rw [norm_eq, norm_eq U]
  linarith [mul_le_mul_of_nonneg_right hM_ge1 (norm_nonneg (valueL U)),
    mul_le_mul_of_nonneg_right hM_ge1 (norm_nonneg (spatialFDerivL U)),
    mul_le_mul_of_nonneg_right hpow_le_M (norm_nonneg (spatialSecondFDerivL U)),
    mul_le_mul_of_nonneg_right hc_pow_le_M (norm_nonneg (timeDerivL U)), h0, h1, h2, h3]
end SlabTimeScaling
section DomainLinearSolver
variable {n : ℕ}
private lemma laplacian_spatialSlice_eq_sum {m : ℕ} {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin m)) ℝ hab)
    (t : Icc a b) (x : EuclideanSpace ℝ (Fin m)) :
    Δ (fun y ↦ u (slabMk y t)) x = ∑ i : Fin m,
      spatialSecondFDerivL u (slabMk x t) (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) :=
  by
  have hΔ := euclideanParabolicOperatorL_one_apply (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) u (slabMk x t)
  rw [euclideanParabolicOperatorL_apply] at hΔ
  simp only [HolderSpace.const_apply, Pi.zero_apply, HolderSpace.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero, Matrix.one_apply, ite_mul, one_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, space_slabMk, slabTime_slabMk] at hΔ; linarith
private lemma zero_hasLocalizedCylDrift {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin (d - 1)))) :
    TauCeti.PDE.HasLocalizedCylDrift (n := d) Ω (0 : EuclideanSpace ℝ (Fin d) → _) 1 :=
  TauCeti.PDE.hasLocalizedCylDrift_iff.mpr ⟨zero_lt_one, contDiff_const, fun _ _ _ ↦ rfl⟩
private lemma liftDomainNeumann {m : ℕ} (hm0 : 0 < m) {Ω : Set (EuclideanSpace ℝ (Fin (m - 1)))}
    {g : EuclideanSpace ℝ (Fin (m - 1)) → ℝ} (hg_diff : Differentiable ℝ g)
    (hg_bc : ∀ y ∈ frontier Ω, ∀ ν, HasInwardUnitNormalAt Ω ν y → inner ℝ (gradient g y) ν = 0) :
    HasHomogLateralNeumann (n := m) Ω (fun x ↦ g (cylCrossProjCLM hm0 x)) := by
  rw [hasHomogLateralNeumann_iff]; intro x hx ν' hν'; let π := cylCrossProjCLM hm0
  have hfd : HasFDerivAt (fun z ↦ g (π z)) ((fderiv ℝ g (π x)).comp π) x :=
    (hg_diff (π x)).hasFDerivAt.comp x π.hasFDerivAt
  rw [inner_gradient_left, hfd.fderiv, ContinuousLinearMap.comp_apply, show π (cylLiftNormal
    (n := m) ν') = ν' by simp [π, cylCrossProjCLM_apply, cylLiftNormal_def,
      cylCrossProj_cylCoordInsert hm0], ← inner_gradient_left, cylCrossProjCLM_apply hm0 x]
  exact hg_bc _ (mem_cylLateralBoundary_iff.mp hx).2 ν' hν'
private lemma sliceDomainNeumann {m : ℕ} (hm0 : 0 < m) {Ω : Set (EuclideanSpace ℝ (Fin (m - 1)))}
    {a b : ℝ} {hab : a < b}
    (U : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin m)) ℝ hab)
    (hU_neu : ∀ t : Icc a b, HasHomogLateralNeumann (n := m) Ω (fun x ↦ U (slabMk x t)))
    (t : Icc a b) : ∀ y ∈ frontier Ω, ∀ ν, HasInwardUnitNormalAt Ω ν y → inner ℝ (gradient
      (fun z ↦ compSpatialL (1 / 2 : ℝ≥0) ℝ hab (cylInsertLeftCLM hm0) U (slabMk z t)) y) ν = 0 :=
  fun y hy ν hν ↦ by
  let ι := cylInsertLeftCLM hm0; let w := compSpatialL (1 / 2 : ℝ≥0) ℝ hab ι U
  rw [inner_gradient_left, w.fderiv_eq t y, spatialFDerivL_compSpatialL,
    ContinuousLinearMap.comp_apply, slabSpaceMap_slabMk]
  have hιy_eq := cylInsertLeftCLM_apply hm0 y; have hιν_eq := cylInsertLeftCLM_apply hm0 ν
  have hιy_lat : ι y ∈ cylLateralBoundary (n := m) Ω := mem_cylLateralBoundary_iff.mpr
    ⟨hm0, by rw [hιy_eq, cylCrossProj_cylCoordInsert hm0]; exact hy⟩
  have hν' : HasInwardUnitNormalAt Ω ν (cylCrossProj (n := m) (ι y)) := by
    rw [hιy_eq, cylCrossProj_cylCoordInsert hm0]; exact hν
  have hlat := hasHomogLateralNeumann_iff.mp (hU_neu t) (ι y) hιy_lat ν hν'
  rwa [inner_gradient_left, U.fderiv_eq t (ι y), cylLiftNormal_def, ← hιν_eq] at hlat
private abbrev ParC2Dom (k : ℕ) {a b : ℝ} (hab : a < b) :=
  ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin k)) ℝ hab
private abbrev SlabHoldDom (k : ℕ) (a b : ℝ) :=
  HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin k)) a b) ℝ
private abbrev Ck2Dom (k : ℕ) := CkHolderSpace 2 (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin k)) ℝ
private abbrev HasSliceNeu {k : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin k))) {a b : ℝ} {hab : a < b}
    (v : ParC2Dom k hab) : Prop := ∀ t : Icc a b, ∀ y ∈ frontier Ω, ∀ ν,
  HasInwardUnitNormalAt Ω ν y → inner ℝ (gradient (fun z ↦ v (slabMk z t)) y) ν = 0
private lemma cylCoordInsert_mem_closure_cylDomain {m : ℕ} (hm0 : 0 < m)
    {Ω : Set (EuclideanSpace ℝ (Fin (m - 1)))} {y : EuclideanSpace ℝ (Fin (m - 1))}
    (hy : y ∈ closure Ω) (s : ℝ) :
    cylCoordInsert (n := m) y s ∈ closure (cylDomain (n := m) Ω) := by
  rw [closure_cylDomain hm0]; change cylCrossProj _ ∈ closure Ω
  rwa [cylCrossProj_cylCoordInsert hm0]
private lemma hasSliceNeu_compTimeScale {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin k))} {c : ℝ}
    (hc : 0 < c) {a b a' b' : ℝ} (hab : a < b) (hab' : a' < b') (ha : a' = c * a) (hb : b' = c * b)
    (U : ParC2Dom k hab') (hU : HasSliceNeu Ω U) :
    HasSliceNeu Ω (compTimeScaleParabolicC2 hc hab hab' ha hb U) := fun t y hy ν hν ↦ by
  let t' : Icc a' b' := ⟨c * (t : ℝ), ha ▸ mul_le_mul_of_nonneg_left t.2.1 hc.le,
    hb ▸ mul_le_mul_of_nonneg_left t.2.2 hc.le⟩
  rw [show (fun z ↦ compTimeScaleParabolicC2 hc hab hab' ha hb U (slabMk z t)) =
    fun z ↦ U (slabMk z t') from funext fun z ↦ by simp [t']]; exact hU t' y hy ν hν
private def domainCanUnit {m : ℕ} (hm2 : 2 ≤ m) {hd : 0 < m - 1}
    {Ω : Set (EuclideanSpace ℝ (Fin (m - 1)))} (A : FermiAtlas hd Ω) {a b : ℝ} (hab : a < b)
    (v : ParC2Dom (m - 1) hab) (hv_bc : HasSliceNeu Ω v) : ParC2Dom (m - 1) hab :=
  have hm0 : 0 < m := by omega
  let V_raw := compSpatialL (1 / 2 : ℝ≥0) ℝ hab (cylCrossProjCLM hm0) v
  have hVraw_neu : ∀ t : Icc a b, HasHomogLateralNeumann (n := m) Ω (fun x ↦ V_raw (slabMk x t)) :=
    fun t ↦ by
      rw [show (fun x ↦ V_raw (slabMk x t)) = fun x ↦ v (slabMk (cylCrossProjCLM hm0 x) t) from
        funext fun x ↦ by simp [V_raw, slabSpaceMap_slabMk]]
      exact liftDomainNeumann hm0
        ((v.contDiff_spatialSlice t).differentiable (by norm_num)) (hv_bc t)
  compSpatialL (1 / 2 : ℝ≥0) ℝ hab (cylInsertLeftCLM hm0) (reconstructAtlas hm2 A V_raw hVraw_neu)
private lemma domainCanUnit_eq_zero_of_slice_zero {m : ℕ} (hm2 : 2 ≤ m) {hd : 0 < m - 1}
    {Ω : Set (EuclideanSpace ℝ (Fin (m - 1)))} (A : FermiAtlas hd Ω) {a b : ℝ} (hab : a < b)
    (v : ParC2Dom (m - 1) hab) (hv_bc : HasSliceNeu Ω v) (t : Icc a b)
    (h0 : ∀ y ∈ closure Ω, v (slabMk y t) = 0) (x : EuclideanSpace ℝ (Fin (m - 1))) :
    domainCanUnit hm2 A hab v hv_bc (slabMk x t) = 0 := by
  have hm0 : 0 < m := by omega
  let π := cylCrossProjCLM hm0; let z : EuclideanSpace ℝ (Fin m) := cylCoordInsert (n := m) x 0
  dsimp only [domainCanUnit]; rw [compSpatialL_apply, slabSpaceMap_slabMk, cylInsertLeftCLM_apply,
    reconstructAtlas_apply]; simp only [space_slabMk, slabTime_slabMk]
  have hV0 : ∀ q ∈ closure (cylDomain (n := m) Ω),
      compSpatialL (1 / 2 : ℝ≥0) ℝ hab π v (slabMk q t) = 0 := fun q hq ↦ by
    rw [closure_cylDomain hm0] at hq; simp [π, slabSpaceMap_slabMk, h0 _ hq]
  have hint : A.chi0 (cylCrossProj z) * (A.psi0 (cylCrossProj z) *
      compSpatialL (1 / 2 : ℝ≥0) ℝ hab π v (slabMk z t)) = 0 := by
    by_cases hψ0 : A.psi0 (cylCrossProj z) = 0
    · simp [hψ0]
    · rw [hV0 z (by rw [closure_cylDomain hm0]; exact
        subset_closure (A.tsupport_psi0_subset (subset_tsupport _ hψ0)))]; simp
  dsimp only [z] at hint; rw [hint, zero_add]; refine Finset.sum_eq_zero fun idx _ ↦ ?_
  by_cases hpc : pullCutoff A idx (A.psi idx)
      (cylCrossProj (absNormal hm2 (cylInvFunExt A idx z))) = 0
  · dsimp only [z] at hpc; rw [hpc, zero_mul, mul_zero]
  · have hw_nn : 0 ≤ (absNormal hm2 (cylInvFunExt A idx z)) ⟨1, by omega⟩ := by
      rw [absNormal_apply]; simp
    have hv0 := hV0 _ (cylToFunExt_mem_closure_of_pullCutoff_ne_zero hm2 A idx hw_nn hpc)
    dsimp only [z] at hv0; rw [hv0, mul_zero, mul_zero]
private lemma domainCanUnit_seam_eq {m : ℕ} (hm2 : 2 ≤ m) {hd : 0 < m - 1}
    {Ω : Set (EuclideanSpace ℝ (Fin (m - 1)))} (A : TauCeti.PDE.FermiAtlas hd Ω)
    {a b c : ℝ} (hab : a < b) (hbc : b < c) (v₁ : ParC2Dom (m - 1) hab) (v₂ : ParC2Dom (m - 1) hbc)
    (hv₁ : HasSliceNeu Ω v₁) (hv₂ : HasSliceNeu Ω v₂)
    (hval : ∀ y ∈ closure Ω,
      v₁ (slabMk y ⟨b, right_mem_Icc.mpr hab.le⟩) = v₂ (slabMk y ⟨b, left_mem_Icc.mpr hbc.le⟩))
    (hdt : ∀ y ∈ closure Ω, timeDerivL v₁ (slabMk y ⟨b, right_mem_Icc.mpr hab.le⟩) =
      timeDerivL v₂ (slabMk y ⟨b, left_mem_Icc.mpr hbc.le⟩)) :
    (∀ x, domainCanUnit hm2 A hab v₁ hv₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
      domainCanUnit hm2 A hbc v₂ hv₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩)) ∧
    (∀ x, timeDerivL (domainCanUnit hm2 A hab v₁ hv₁) (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
      timeDerivL (domainCanUnit hm2 A hbc v₂ hv₂) (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩)) := by
  have hm0 : 0 < m := by omega
  let π := TauCeti.PDE.cylCrossProjCLM hm0; let ι := TauCeti.PDE.cylInsertLeftCLM hm0
  have hV_val : ∀ z ∈ closure (cylDomain (n := m) Ω),
      compSpatialL (1 / 2 : ℝ≥0) ℝ hab π v₁ (slabMk z ⟨b, right_mem_Icc.mpr hab.le⟩) =
        compSpatialL (1 / 2 : ℝ≥0) ℝ hbc π v₂ (slabMk z ⟨b, left_mem_Icc.mpr hbc.le⟩) :=
    fun z hz ↦ by rw [closure_cylDomain hm0] at hz; simp [π, slabSpaceMap_slabMk, hval _ hz]
  have hV_dt : ∀ z ∈ closure (cylDomain (n := m) Ω),
      timeDerivL (compSpatialL (1 / 2 : ℝ≥0) ℝ hab π v₁) (slabMk z ⟨b, right_mem_Icc.mpr hab.le⟩) =
        timeDerivL (compSpatialL (1 / 2 : ℝ≥0) ℝ hbc π v₂) (slabMk z ⟨b, left_mem_Icc.mpr hbc.le⟩)
      := fun z hz ↦ by rw [closure_cylDomain hm0] at hz; simp [π, slabSpaceMap_slabMk, hdt _ hz]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · dsimp only [domainCanUnit]; simp only [compSpatialL_apply, slabSpaceMap_slabMk]
    exact TauCeti.PDE.reconstructAtlas_eq_at_seam hm2 A _ _ _ _ hV_val (ι x)
  · dsimp only [domainCanUnit]; simp only [timeDerivL_compSpatialL, slabSpaceMap_slabMk]
    exact TauCeti.PDE.timeDerivL_reconstructAtlas_eq_at_seam hm2 A _ _ _ _ hV_dt (ι x)
private lemma domainCanUnit_def {m : ℕ} (hm2 : 2 ≤ m) {hd : 0 < m - 1}
    {Ω : Set (EuclideanSpace ℝ (Fin (m - 1)))} (A : FermiAtlas hd Ω)
    {a b : ℝ} (hab : a < b) (v : ParC2Dom (m - 1) hab) (hv_bc : HasSliceNeu Ω v) :
    domainCanUnit hm2 A hab v hv_bc =
      compSpatialL (1 / 2 : ℝ≥0) ℝ hab (cylInsertLeftCLM (by omega))
        (reconstructAtlas hm2 A (compSpatialL (1 / 2 : ℝ≥0) ℝ hab (cylCrossProjCLM (by omega)) v)
          (fun t ↦ by
            rw [show (fun x ↦ compSpatialL (1 / 2 : ℝ≥0) ℝ hab (cylCrossProjCLM (by omega)) v
              (slabMk x t)) = fun x ↦ v (slabMk (cylCrossProjCLM (by omega) x) t) from
              funext fun x ↦ by simp [slabSpaceMap_slabMk]]
            exact liftDomainNeumann (by omega)
              ((v.contDiff_spatialSlice t).differentiable (by norm_num)) (hv_bc t))) := rfl
attribute [irreducible] domainCanUnit
private lemma domainCanUnit_sub {m : ℕ} (hm2 : 2 ≤ m) {hd : 0 < m - 1}
    {Ω : Set (EuclideanSpace ℝ (Fin (m - 1)))} (A : FermiAtlas hd Ω)
    {a b : ℝ} (hab : a < b) (v₁ v₂ : ParC2Dom (m - 1) hab)
    (hv₁ : HasSliceNeu Ω v₁) (hv₂ : HasSliceNeu Ω v₂) (hv₁₂ : HasSliceNeu Ω (v₁ - v₂)) :
    domainCanUnit hm2 A hab (v₁ - v₂) hv₁₂ =
      domainCanUnit hm2 A hab v₁ hv₁ - domainCanUnit hm2 A hab v₂ hv₂ := by
  ext p; rw [ParabolicC2HolderSpace.sub_apply, domainCanUnit_def, domainCanUnit_def,
    domainCanUnit_def, compSpatialL_apply, compSpatialL_apply, compSpatialL_apply,
    reconstructAtlas_apply, reconstructAtlas_apply, reconstructAtlas_apply]
  simp only [compSpatialL_apply, ParabolicC2HolderSpace.sub_apply, mul_sub,
    Finset.sum_sub_distrib]; ring
private lemma axial_secondDeriv_eq_zero_of_const_along_axis {m : ℕ} (hm0 : 0 < m)
    {a b : ℝ} {hab : a < b}
    (U : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin m)) ℝ hab)
    (t : Icc a b) (y : EuclideanSpace ℝ (Fin (m - 1)))
    (hconst : ∀ s : ℝ, U (slabMk (TauCeti.PDE.cylCoordInsert y s) t) =
      U (slabMk (TauCeti.PDE.cylCoordInsert y 0) t)) :
    spatialSecondFDerivL U (slabMk (TauCeti.PDE.cylCoordInsert y 0) t)
      (EuclideanSpace.single ⟨0, hm0⟩ 1) (EuclideanSpace.single ⟨0, hm0⟩ 1) = 0 := by
  set e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, hm0⟩ 1
  set x₀ : EuclideanSpace ℝ (Fin m) := TauCeti.PDE.cylCoordInsert y 0
  let γ : ℝ → EuclideanSpace ℝ (Fin m) := fun s ↦ x₀ + s • e₀
  have hγ_eq : ∀ s : ℝ, γ s = TauCeti.PDE.cylCoordInsert y s := fun s ↦ by
    dsimp [γ, x₀, e₀]; rw [← TauCeti.PDE.cylCoordInsert_zero_left hm0 s,
      ← TauCeti.PDE.cylCoordInsert_add, add_zero, zero_add]
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ e₀ s := fun s ↦ by
    simpa [γ, one_smul] using ((hasDerivAt_id s).smul_const e₀).const_add x₀
  have hfirst_zero : ∀ s : ℝ, spatialFDerivL U (slabMk (γ s) t) e₀ = 0 := fun s ↦ by
    have hd1 : HasDerivAt (fun r : ℝ ↦ U (slabMk (γ r) t))
        (spatialFDerivL U (slabMk (γ s) t) e₀) s :=
      (U.hasSpatialFDerivAt t (γ s)).comp_hasDerivAt s (hγ_deriv s)
    have hfun : (fun r : ℝ ↦ U (slabMk (γ r) t)) = fun _ ↦ U (slabMk x₀ t) :=
      funext fun r ↦ by rw [hγ_eq r]; exact hconst r
    rw [hfun] at hd1; exact hd1.unique (hasDerivAt_const s _)
  have hd2 : HasDerivAt (fun s : ℝ ↦ spatialFDerivL U (slabMk (γ s) t) e₀)
      (spatialSecondFDerivL U (slabMk x₀ t) e₀ e₀) 0 := by
    have hbase : HasDerivAt (fun s : ℝ ↦ spatialFDerivL U (slabMk (γ s) t))
        (spatialSecondFDerivL U (slabMk (γ 0) t) e₀) 0 :=
      (U.hasSpatialSecondFDerivAt t (γ 0)).comp_hasDerivAt 0 (hγ_deriv 0)
    simpa [γ] using hbase.clm_apply (hasDerivAt_const (0 : ℝ) e₀)
  rw [funext hfirst_zero] at hd2; exact hd2.unique (hasDerivAt_const (0 : ℝ) 0)
private lemma laplacian_compSpatialL_cylInsertLeft {m : ℕ} (hm0 : 0 < m) {a b : ℝ} {hab : a < b}
    (U : ParC2Dom m hab) (t : Icc a b) (y : EuclideanSpace ℝ (Fin (m - 1)))
    (hconst : ∀ s : ℝ, U (slabMk (cylCoordInsert (n := m) y s) t) =
      U (slabMk (cylCoordInsert (n := m) y 0) t)) :
    Δ (fun z ↦ compSpatialL (1 / 2 : ℝ≥0) ℝ hab (cylInsertLeftCLM hm0) U (slabMk z t)) y =
      Δ (fun x ↦ U (slabMk x t)) (cylInsertLeftCLM hm0 y) := by
  rw [laplacian_spatialSlice_eq_sum (compSpatialL (1 / 2 : ℝ≥0) ℝ hab (cylInsertLeftCLM hm0) U) t y,
    laplacian_spatialSlice_eq_sum U t (cylInsertLeftCLM hm0 y)]
  rcases m with _ | k; · omega
  rw [Fin.sum_univ_succ, show spatialSecondFDerivL U (slabMk (cylInsertLeftCLM hm0 y) t)
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) = 0 by
    rw [cylInsertLeftCLM_apply]
    exact axial_secondDeriv_eq_zero_of_const_along_axis hm0 U t y hconst, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsucc : (j.succ : Fin (k + 1)) = ⟨j.1 + 1, by omega⟩ := rfl
  rw [spatialSecondFDerivL_compSpatialL, ContinuousLinearMap.bilinearComp_apply,
    slabSpaceMap_slabMk, cylInsertLeftCLM_apply hm0 (EuclideanSpace.single j 1),
    ← cylLiftNormal_def, hsucc, ← single_succ_eq_cylLiftNormal_single (n := k + 1) hm0 j]
private lemma laplacian_compSpatialL_cylCrossProj {m : ℕ} (hm0 : 0 < m) {a b : ℝ} {hab : a < b}
    (v : ParC2Dom (m - 1) hab) (t : Icc a b) (x : EuclideanSpace ℝ (Fin m)) :
    Δ (fun z ↦ compSpatialL (1 / 2 : ℝ≥0) ℝ hab (cylCrossProjCLM hm0) v (slabMk z t)) x =
      Δ (fun y ↦ v (slabMk y t)) (cylCrossProjCLM hm0 x) := by
  rw [laplacian_spatialSlice_eq_sum (compSpatialL (1 / 2 : ℝ≥0) ℝ hab (cylCrossProjCLM hm0) v) t x,
    laplacian_spatialSlice_eq_sum v t (cylCrossProjCLM hm0 x)]
  rcases m with _ | k; · omega
  have hπ0 : cylCrossProjCLM hm0 (EuclideanSpace.single 0 1) = 0 := by
    ext j; simp only [cylCrossProjCLM_apply, cylCrossProj_def, PiLp.zero_apply]; simp [hm0]
  rw [Fin.sum_univ_succ, show spatialSecondFDerivL (compSpatialL (1 / 2 : ℝ≥0) ℝ hab
      (cylCrossProjCLM hm0) v) (slabMk x t) (EuclideanSpace.single 0 1)
      (EuclideanSpace.single 0 1) = 0 by
    rw [spatialSecondFDerivL_compSpatialL, ContinuousLinearMap.bilinearComp_apply]
    simp [hπ0], zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsucc : (j.succ : Fin (k + 1)) = ⟨j.1 + 1, by omega⟩ := rfl
  rw [spatialSecondFDerivL_compSpatialL, ContinuousLinearMap.bilinearComp_apply,
    slabSpaceMap_slabMk, hsucc, single_succ_eq_cylLiftNormal_single (n := k + 1) hm0 j,
    cylCrossProjCLM_apply hm0 (cylLiftNormal _), cylLiftNormal_def, cylCrossProj_cylCoordInsert hm0]
private abbrev HasNeu0 {k : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin k))) (w₀ : Ck2Dom k) : Prop :=
  ∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y → inner ℝ (gradient w₀ y) ν = 0
private abbrev HasDomBound {k : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin k))) {a b : ℝ} {hab : a < b}
    (v : ParC2Dom k hab) (B : ℝ) : Prop :=
  ∀ p : slab (E := EuclideanSpace ℝ (Fin k)) a b, (p : ParabolicSpaceTime _).space ∈ closure Ω →
    |v p| ≤ B
private abbrev HasUnitPDE {k : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin k))) (Λ : ℝ) {a b : ℝ}
    {hab : a < b} (v : ParC2Dom k hab) (F : SlabHoldDom k a b) : Prop :=
  ∀ p : slab (E := EuclideanSpace ℝ (Fin k)) a b, (p : ParabolicSpaceTime _).space ∈ closure Ω →
    timeDerivL v p - Δ (fun z ↦ v (slabMk z (slabTime p)))
      (p : ParabolicSpaceTime _).space + Λ * v p = F p
private def UnitDomainNeumannSpec {k : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin k))) (Λ C_u : ℝ)
    (can1 : ∀ {a b : ℝ} (hab : a < b) (v : ParC2Dom k hab), HasSliceNeu Ω v → ParC2Dom k hab) :
    Prop :=
  0 < C_u ∧
  (∀ {a b : ℝ} (hab : a < b) (F : SlabHoldDom k a b) (w₀ : Ck2Dom k), HasNeu0 Ω w₀ →
    ∃ w : ParC2Dom k hab, HasUnitPDE Ω Λ w F ∧
      (∀ y ∈ closure Ω, w (slabMk y ⟨a, left_mem_Icc.mpr hab.le⟩) = w₀ y) ∧ HasSliceNeu Ω w ∧
      (∀ B : ℝ, 0 ≤ B → HasDomBound Ω w B → ‖w‖ ≤ C_u * (‖F‖ + ‖w₀‖ + B))) ∧
  (∀ {a b : ℝ} (hab : a < b) (v : ParC2Dom k hab) (hv_bc : HasSliceNeu Ω v),
    (∀ p : slab (E := EuclideanSpace ℝ (Fin k)) a b,
      (p : ParabolicSpaceTime _).space ∈ closure Ω → can1 hab v hv_bc p = v p) ∧
    HasSliceNeu Ω (can1 hab v hv_bc) ∧
    (∀ F : SlabHoldDom k a b, HasUnitPDE Ω Λ v F → HasUnitPDE Ω Λ (can1 hab v hv_bc) F) ∧
    (∀ (F : SlabHoldDom k a b) (w₀ : Ck2Dom k), HasUnitPDE Ω Λ v F → HasNeu0 Ω w₀ →
      (∀ y ∈ closure Ω, v (slabMk y ⟨a, left_mem_Icc.mpr hab.le⟩) = w₀ y) →
      ∀ B : ℝ, 0 ≤ B → HasDomBound Ω v B → ‖can1 hab v hv_bc‖ ≤ C_u * (‖F‖ + ‖w₀‖ + B)) ∧
    (∀ B : ℝ, 0 ≤ B → HasDomBound Ω v B → ‖valueL (can1 hab v hv_bc)‖ ≤ C_u * B)) ∧
  (∀ {a b : ℝ} (hab : a < b) (v₁ v₂ : ParC2Dom k hab) (hv₁ : HasSliceNeu Ω v₁)
    (hv₂ : HasSliceNeu Ω v₂) (hv₁₂ : HasSliceNeu Ω (v₁ - v₂)),
    can1 hab (v₁ - v₂) hv₁₂ = can1 hab v₁ hv₁ - can1 hab v₂ hv₂) ∧
  (∀ {a b : ℝ} (hab : a < b) (v : ParC2Dom k hab) (hv_bc : HasSliceNeu Ω v) (t : Icc a b),
    (∀ y ∈ closure Ω, v (slabMk y t) = 0) → ∀ x, can1 hab v hv_bc (slabMk x t) = 0) ∧
  (∀ {a b c : ℝ} (hab : a < b) (hbc : b < c) (v₁ : ParC2Dom k hab) (v₂ : ParC2Dom k hbc)
    (hv₁ : HasSliceNeu Ω v₁) (hv₂ : HasSliceNeu Ω v₂),
    (∀ y ∈ closure Ω,
      v₁ (slabMk y ⟨b, right_mem_Icc.mpr hab.le⟩) = v₂ (slabMk y ⟨b, left_mem_Icc.mpr hbc.le⟩)) →
    (∀ y ∈ closure Ω, timeDerivL v₁ (slabMk y ⟨b, right_mem_Icc.mpr hab.le⟩) =
      timeDerivL v₂ (slabMk y ⟨b, left_mem_Icc.mpr hbc.le⟩)) →
    (∀ x, can1 hab v₁ hv₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
      can1 hbc v₂ hv₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩)) ∧
    (∀ x, timeDerivL (can1 hab v₁ hv₁) (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
      timeDerivL (can1 hbc v₂ hv₂) (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩)))
private lemma norm_cylCrossProj_ck2_le {m : ℕ} (hm0 : 0 < m) (w₀ : Ck2Dom (m - 1)) :
    ‖CkHolderSpace.compLinearL (TauCeti.PDE.cylCrossProjCLM hm0) w₀‖ ≤ ‖w₀‖ := by
  have hπ_norm := TauCeti.PDE.norm_cylCrossProjCLM_le_one hm0
  have hop := CkHolderSpace.norm_compLinearL_le (k := 2) (α := (1 / 2 : ℝ≥0)) (F := ℝ)
    (TauCeti.PDE.cylCrossProjCLM hm0)
  have hpow1 : ‖TauCeti.PDE.cylCrossProjCLM hm0‖ ^ ((1 / 2 : ℝ≥0) : ℝ) ≤ 1 :=
    Real.rpow_le_one (norm_nonneg _) hπ_norm (by norm_num)
  rw [max_eq_left hπ_norm, max_eq_left hpow1, one_pow, mul_one] at hop
  exact _root_.le_trans ((CkHolderSpace.compLinearL (k := 2) (α := (1 / 2 : ℝ≥0)) (F := ℝ)
    (TauCeti.PDE.cylCrossProjCLM hm0)).le_opNorm w₀)
    (by simpa using mul_le_mul_of_nonneg_right hop (norm_nonneg w₀))
private lemma hasHomogLateralNeumann_cylCrossProj {m : ℕ} (hm0 : 0 < m)
    {Ω : Set (EuclideanSpace ℝ (Fin (m - 1)))} (w₀ : Ck2Dom (m - 1)) (hw₀_bc : HasNeu0 Ω w₀) :
    HasHomogLateralNeumann (n := m) Ω
      (CkHolderSpace.compLinearL (TauCeti.PDE.cylCrossProjCLM hm0) w₀) := by
  rw [show (⇑(CkHolderSpace.compLinearL (TauCeti.PDE.cylCrossProjCLM hm0) w₀)) =
    fun x ↦ w₀ (TauCeti.PDE.cylCrossProjCLM hm0 x) from funext fun x ↦ by simp]
  exact liftDomainNeumann hm0 (w₀.contDiff.differentiable (by norm_num)) hw₀_bc
private lemma norm_compSpatialL_cylInsertLeft_le {m : ℕ} (hm0 : 0 < m) {a b : ℝ} (hab : a < b)
    (U : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin m)) ℝ hab) :
    ‖compSpatialL (1 / 2 : ℝ≥0) ℝ hab (TauCeti.PDE.cylInsertLeftCLM hm0) U‖ ≤ ‖U‖ := by
  have h1 := (compSpatialL (1 / 2 : ℝ≥0) ℝ hab (TauCeti.PDE.cylInsertLeftCLM hm0)).le_opNorm U
  have h2 := norm_compSpatialL_le_of_norm_le (1 / 2 : ℝ≥0) ℝ hab le_rfl
    (TauCeti.PDE.norm_cylInsertLeftCLM_le_one hm0)
  rw [one_pow, Real.one_rpow, one_mul] at h2
  have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg U); linarith only [h1, h3]
private lemma cylSol_axial_invariant {m : ℕ} (hm2 : 2 ≤ m) {hd_dim : 0 < m - 1}
    {Ω : Set (EuclideanSpace ℝ (Fin (m - 1)))} (hΩ : IsSmoothBoundedDomain Ω)
    (A : FermiAtlas hd_dim Ω) (hk0 : HasLocalizedCylDrift (n := m) Ω 0 1) (Λ : ℝ) {a b : ℝ}
    (hab : a < b) (F : SlabHoldDom (m - 1) a b)
    (hlip_π : LipschitzWith 1 (slabSpaceMap (a := a) (b := b) (cylCrossProj (n := m))))
    (w₀ : Ck2Dom (m - 1)) (U : ParC2Dom m hab)
    (hU_pde : ∀ p : slab (E := EuclideanSpace ℝ (Fin m)) a b, (p : ParabolicSpaceTime _).space ∈
      closure (cylDomain (n := m) Ω) →
      cylParabolicOpL (by omega) A (hasLocalizedCylDrift_iff.mp hk0).2.1
        (hasLocalizedCylDrift_iff.mp hk0).1.le (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) Λ hab U p =
        HolderSpace.compLipschitzL _ hlip_π F p)
    (hU_init : ∀ z ∈ closure (cylDomain (n := m) Ω), U (slabMk z ⟨a, left_mem_Icc.mpr hab.le⟩) =
      CkHolderSpace.compLinearL (cylCrossProjCLM (by omega)) w₀ z)
    (hU_neu : ∀ t : Icc a b, HasHomogLateralNeumann (n := m) Ω (fun x ↦ U (slabMk x t)))
    (s : ℝ) (t : Icc a b) {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ closure (cylDomain (n := m) Ω)) :
    U (slabMk (x + cylCoordInsert (n := m) 0 s) t) = U (slabMk x t) := by
  have hm0 : 0 < m := by omega
  set v₀_shift := cylCoordInsert (n := m) 0 s
  let U_sh := translateLIE (1 / 2 : ℝ≥0) ℝ hab v₀_shift U
  have hcross_shift : ∀ z, cylCrossProj (n := m) (z + v₀_shift) = cylCrossProj (n := m) z :=
    fun z ↦ by rw [cylCrossProj_add, cylCrossProj_cylCoordInsert hm0, add_zero]
  have hmem_cl : ∀ z, z ∈ closure (cylDomain (n := m) Ω) ↔
      z + v₀_shift ∈ closure (cylDomain (n := m) Ω) := fun z ↦ by
    rw [closure_cylDomain hm0]; simp [hcross_shift z]
  have hmem_lat : ∀ z, z ∈ cylLateralBoundary (n := m) Ω ↔
      z + v₀_shift ∈ cylLateralBoundary (n := m) Ω := fun z ↦ by
    rw [mem_cylLateralBoundary_iff, mem_cylLateralBoundary_iff, hcross_shift z]
  have hUsh_eq : ∀ (r : ℝ) (hr : r ∈ Icc a b) (z : EuclideanSpace ℝ (Fin m)),
      parabolicC2TimeRightExt U_sh r z = parabolicC2TimeRightExt U r (z + v₀_shift) := fun r hr z ↦
    by rw [parabolicC2TimeRightExt_of_mem_Icc U_sh hr z, parabolicC2TimeRightExt_of_mem_Icc U hr
      (z + v₀_shift), translateLIE_apply, slabSpaceMap_slabMk]; rfl
  have huniq := cyl_weak_uniqueness_linear hm2 hΩ (k := 0) (M_k := 0) le_rfl (fun _ _ ↦ by simp)
    hab Λ (u := parabolicC2TimeRightExt U_sh) (v := parabolicC2TimeRightExt U)
    ((continuousOn_parabolicC2TimeRightExt U_sh).mono (prod_mono_right (subset_univ _)))
    ((continuousOn_parabolicC2TimeRightExt U).mono (prod_mono_right (subset_univ _)))
    ⟨‖valueL U_sh‖, fun r hr z _ ↦ abs_parabolicC2TimeRightExt_le U_sh hr z⟩
    ⟨‖valueL U‖, fun r hr z _ ↦ abs_parabolicC2TimeRightExt_le U hr z⟩
    (fun r hr z _ ↦ differentiableAt_parabolicC2TimeRightExt U_sh hr z)
    (fun r hr z _ ↦ differentiableAt_parabolicC2TimeRightExt U hr z)
    (fun r hr z _ ↦ contDiffAt_one_parabolicC2TimeRightExt U_sh (Ioc_subset_Icc_self hr) z)
    (fun r hr z _ ↦ contDiffAt_one_parabolicC2TimeRightExt U (Ioc_subset_Icc_self hr) z)
    (fun r hr z _ ↦ contDiffAt_parabolicC2TimeRightExt U_sh (Ioc_subset_Icc_self hr) z)
    (fun r hr z _ ↦ contDiffAt_parabolicC2TimeRightExt U (Ioc_subset_Icc_self hr) z)
    (fun z hz ↦ by
      have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab.le
      rw [hUsh_eq a ha_mem z, parabolicC2TimeRightExt_of_mem_Icc U ha_mem (z + v₀_shift),
        parabolicC2TimeRightExt_of_mem_Icc U ha_mem z,
        hU_init (z + v₀_shift) ((hmem_cl z).mp hz), hU_init z hz]; simp [hcross_shift z])
    (fun r hr z hz ↦ by
      have hr_cc := Ioc_subset_Icc_self hr; have hz_cl := subset_closure hz
      have hzsh_cl := (hmem_cl z).mp hz_cl
      have hdt_sh : deriv (fun τ ↦ parabolicC2TimeRightExt U_sh τ z) r =
          deriv (fun τ ↦ parabolicC2TimeRightExt U τ (z + v₀_shift)) r := by
        rw [deriv_parabolicC2TimeRightExt U_sh hr z, deriv_parabolicC2TimeRightExt U hr
          (z + v₀_shift), timeDerivL_translateLIE, slabSpaceMap_slabMk]; rfl
      have hlap_sh : stationaryDriftOp 0 (parabolicC2TimeRightExt U_sh r) z =
          stationaryDriftOp 0 (parabolicC2TimeRightExt U r) (z + v₀_shift) := by
        rw [stationaryDriftOp_def, stationaryDriftOp_def]
        simp only [Pi.zero_apply, inner_zero_left, add_zero, neg_inj, funext (hUsh_eq r hr_cc)]
        exact congrFun (laplacian_comp_add_right (parabolicC2TimeRightExt U r) v₀_shift) z
      rw [hdt_sh, hlap_sh, hUsh_eq r hr_cc z,
        pde_parabolicC2TimeRightExt_eq_cylParabolicOpL hm0 A hk0 Λ hab U hr hzsh_cl,
        pde_parabolicC2TimeRightExt_eq_cylParabolicOpL hm0 A hk0 Λ hab U hr hz_cl,
        hU_pde _ (by simpa [space_slabMk] using hzsh_cl),
        hU_pde _ (by simpa [space_slabMk] using hz_cl)]; simp [slabSpaceMap_slabMk, hcross_shift z])
    (fun r hr z hz ν' hν' ↦ by
      have hr_cc := Ioc_subset_Icc_self hr
      have hbc2 := neumann_parabolicC2TimeRightExt U hr_cc (hU_neu ⟨r, hr_cc⟩) hz hν'
      have hbc1 := neumann_parabolicC2TimeRightExt U hr_cc (hU_neu ⟨r, hr_cc⟩)
        ((hmem_lat z).mp hz) (by rwa [hcross_shift z])
      have hfd : HasFDerivAt (fun w ↦ parabolicC2TimeRightExt U r (w + v₀_shift))
          (fderiv ℝ (parabolicC2TimeRightExt U r) (z + v₀_shift)) z := by
        simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
          ((contDiffAt_one_parabolicC2TimeRightExt U hr_cc (z + v₀_shift)).differentiableAt
            one_ne_zero).hasFDerivAt.comp z ((hasFDerivAt_id z).add_const v₀_shift)
      have hgr_sh : gradient (parabolicC2TimeRightExt U_sh r) z =
          gradient (parabolicC2TimeRightExt U r) (z + v₀_shift) := by
        change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ _ z) = _
        rw [funext (hUsh_eq r hr_cc), hfd.fderiv]; rfl
      rw [hgr_sh, hbc1, hbc2]) (t : ℝ) t.2 x hx
  simpa [U_sh, v₀_shift, parabolicC2TimeRightExt_of_mem_Icc _ t.2, slabSpaceMap_slabMk] using huniq
private def AtlasSchauderSpec {m : ℕ} (hm2 : 2 ≤ m) {hd_dim : 0 < m - 1}
    {Ω : Set (EuclideanSpace ℝ (Fin (m - 1)))} (A : TauCeti.PDE.FermiAtlas hd_dim Ω)
    (hk0 : TauCeti.PDE.HasLocalizedCylDrift (n := m) Ω 0 1) (Λ C_s C_tr : ℝ) : Prop :=
  0 < C_s ∧ 0 < C_tr ∧
  (∀ {a b : ℝ} {hab : a < b} (U : ParC2Dom m hab) (hU_neu : ∀ t : Icc a b,
    HasHomogLateralNeumann (n := m) Ω (fun x ↦ U (slabMk x t))) (F : SlabHoldDom m a b),
    reconstructAtlas hm2 A U hU_neu = U →
    (∀ p : slab (E := EuclideanSpace ℝ (Fin m)) a b, (p : ParabolicSpaceTime _).space ∈
      closure (cylDomain (n := m) Ω) →
      cylParabolicOpL (by omega) A (hasLocalizedCylDrift_iff.mp hk0).2.1
        (hasLocalizedCylDrift_iff.mp hk0).1.le (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
        Λ hab U p = F p) →
    ‖U‖ ≤ C_s * (‖F‖ + ‖U.spatialTrace ⟨a, left_mem_Icc.mpr hab.le⟩‖ + ‖valueL U‖)) ∧
  (∀ {a b : ℝ} {hab : a < b} (U : ParC2Dom m hab) (hU_neu : ∀ t : Icc a b,
    HasHomogLateralNeumann (n := m) Ω (fun x ↦ U (slabMk x t))) (t : Icc a b) (w₀ : Ck2Dom m),
    HasHomogLateralNeumann (n := m) Ω w₀ → reconstructAtlas hm2 A U hU_neu = U →
    (∀ z ∈ closure (cylDomain (n := m) Ω), U (slabMk z t) = w₀ z) →
    ‖U.spatialTrace t‖ ≤ C_tr * ‖w₀‖)
private lemma harith_schauder {C_s C_tr : ℝ} (hCs : 0 < C_s) (hCtr : 0 < C_tr) (N : ℕ)
    {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ} (g1 : x₁ ≤ y₁) (g2 : x₂ ≤ C_tr * y₂) (g3 : x₃ ≤ (1 + (N : ℝ)) * y₃)
    (p1 : 0 ≤ y₁) (p2 : 0 ≤ y₂) (p3 : 0 ≤ y₃) :
    C_s * (x₁ + x₂ + x₃) ≤ ((1 + C_s) * (1 + C_tr + (1 + (N : ℝ)))) * (y₁ + y₂ + y₃) := by
  have hs : x₁ + x₂ + x₃ ≤ (1 + C_tr + (1 + (N : ℝ))) * (y₁ + y₂ + y₃) := by
    nlinarith only [g1, g2, g3, p1, p2, p3, hCtr, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  rw [mul_assoc]; exact _root_.le_trans (mul_le_mul_of_nonneg_left hs hCs.le)
    (mul_le_mul_of_nonneg_right (by linarith only) (by positivity))
private lemma unit_domainNeumann_solve {m : ℕ} (hm2 : 2 ≤ m) {hd_dim : 0 < m - 1}
    {Ω : Set (EuclideanSpace ℝ (Fin (m - 1)))} (hΩ : IsSmoothBoundedDomain Ω)
    (A : FermiAtlas hd_dim Ω) (hk0 : HasLocalizedCylDrift (n := m) Ω 0 1) (Λ C_s C_tr : ℝ)
    (hSpec : AtlasSchauderSpec hm2 A hk0 Λ C_s C_tr) {a b : ℝ} (hab : a < b)
    (F : SlabHoldDom (m - 1) a b) (w₀ : Ck2Dom (m - 1)) (hw₀_bc : HasNeu0 Ω w₀) :
    ∃ w : ParC2Dom (m - 1) hab, HasUnitPDE Ω Λ w F ∧
      (∀ y ∈ closure Ω, w (slabMk y ⟨a, left_mem_Icc.mpr hab.le⟩) = w₀ y) ∧ HasSliceNeu Ω w ∧
      (∀ B : ℝ, 0 ≤ B → HasDomBound Ω w B →
        ‖w‖ ≤ ((1 + C_s) * (1 + C_tr + (1 + (A.numCharts : ℝ)))) * (‖F‖ + ‖w₀‖ + B)) := by
  obtain ⟨hCs_pos, hCtr_pos, hSchauder, hTrace⟩ := hSpec; have hm0 : 0 < m := by omega
  have hlip_π : LipschitzWith 1 (slabSpaceMap (a := a) (b := b) (cylCrossProj (n := m))) := by
    simpa using lipschitzWith_slabSpaceMap (a := a) (b := b) (lipschitzWith_cylCrossProj hm0)
  obtain ⟨F_cyl, hFcyl_def⟩ : ∃ x, x = HolderSpace.compLipschitzL _ hlip_π F := ⟨_, rfl⟩
  have hFcyl_norm : ‖F_cyl‖ ≤ ‖F‖ := by
    rw [hFcyl_def]; exact ((HolderSpace.compLipschitzL _ hlip_π).le_of_opNorm_le
      (HolderSpace.norm_compLipschitzL_le_one (Y := ℝ) (α := (1 / 2 : ℝ≥0)) hlip_π) F).trans_eq
      (one_mul _)
  obtain ⟨w₀_cyl, hw₀cyl_def⟩ : ∃ x, x = CkHolderSpace.compLinearL (cylCrossProjCLM hm0) w₀ :=
    ⟨_, rfl⟩
  have hw₀cyl_neu : HasHomogLateralNeumann (n := m) Ω w₀_cyl := by
    rw [hw₀cyl_def]; exact hasHomogLateralNeumann_cylCrossProj hm0 w₀ hw₀_bc
  obtain ⟨U, hU_pde, hU_init, hU_neu, hU_can⟩ :=
    exists_cylNeumann_sol hm2 hΩ A hk0 Λ hab F_cyl w₀_cyl hw₀cyl_neu
  obtain ⟨w_sol, hw_def⟩ : ∃ w, w = compSpatialL (1 / 2 : ℝ≥0) ℝ hab (cylInsertLeftCLM hm0) U :=
    ⟨_, rfl⟩
  have hcd := (hasLocalizedCylDrift_iff.mp hk0).2.1
  have hR := (hasLocalizedCylDrift_iff.mp hk0).1.le; have hα : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  have hU_pde' : ∀ p : slab (E := EuclideanSpace ℝ (Fin m)) a b, (p : ParabolicSpaceTime _).space ∈
      closure (cylDomain (n := m) Ω) →
      cylParabolicOpL hm0 A hcd hR hα Λ hab U p = HolderSpace.compLipschitzL _ hlip_π F p := by
    rw [← hFcyl_def]; exact hU_pde
  have hU_init' : ∀ z ∈ closure (cylDomain (n := m) Ω), U (slabMk z ⟨a, left_mem_Icc.mpr hab.le⟩) =
      CkHolderSpace.compLinearL (cylCrossProjCLM hm0) w₀ z := by rw [← hw₀cyl_def]; exact hU_init
  refine ⟨w_sol, ?_, ?_, by rw [hw_def]; exact sliceDomainNeumann hm0 U hU_neu, ?_⟩
  · intro p hp
    obtain ⟨y, t, rfl⟩ : ∃ y t, slabMk y t = p := ⟨_, _, slabMk_space_slabTime p⟩
    rw [space_slabMk] at hp
    rw [space_slabMk, show (fun z ↦ w_sol (slabMk z (slabTime (slabMk y t)))) =
      fun z ↦ compSpatialL (1 / 2 : ℝ≥0) ℝ hab (cylInsertLeftCLM hm0) U (slabMk z t)
      from funext fun z ↦ by rw [slabTime_slabMk, hw_def]]
    have hιy_cl := cylCoordInsert_mem_closure_cylDomain hm0 hp 0
    have hconst : ∀ s : ℝ, U (slabMk (cylCoordInsert (n := m) y s) t) =
        U (slabMk (cylCoordInsert (n := m) y 0) t) := fun s ↦ by
      have h := cylSol_axial_invariant hm2 hΩ A hk0 Λ hab F hlip_π w₀ U
        hU_pde' hU_init' hU_neu s t hιy_cl
      rwa [← cylCoordInsert_add, add_zero, zero_add] at h
    have hpde_U := hU_pde (slabMk (cylInsertLeftCLM hm0 y) t)
      (by rw [space_slabMk, cylInsertLeftCLM_apply]; exact hιy_cl)
    rw [show F_cyl (slabMk (cylInsertLeftCLM hm0 y) t) = F (slabMk y t) by
        rw [hFcyl_def, HolderSpace.compLipschitzL_apply, slabSpaceMap_slabMk,
          cylInsertLeftCLM_apply, cylCrossProj_cylCoordInsert hm0],
      cylParabolicOpL_apply_on_closure hm0 A hcd hR (fun _ _ _ ↦ rfl) hα Λ hab U
        (by rw [space_slabMk, cylInsertLeftCLM_apply]; exact hιy_cl),
      stationaryDriftOp_def] at hpde_U
    simp only [space_slabMk, slabTime_slabMk, Pi.zero_apply, inner_zero_left, add_zero] at hpde_U
    rw [hw_def, timeDerivL_compSpatialL, slabSpaceMap_slabMk,
      laplacian_compSpatialL_cylInsertLeft hm0 U t y hconst, compSpatialL_apply,
      slabSpaceMap_slabMk, sub_eq_add_neg]; exact hpde_U
  · intro y hy
    have hιy_cl' : cylInsertLeftCLM hm0 y ∈ closure (cylDomain Ω) := by
      rw [cylInsertLeftCLM_apply]; exact cylCoordInsert_mem_closure_cylDomain hm0 hy 0
    have hz_eq : cylCrossProjCLM hm0 (cylInsertLeftCLM hm0 y) = y := by
      rw [cylCrossProjCLM_apply, cylInsertLeftCLM_apply, cylCrossProj_cylCoordInsert hm0]
    rw [hw_def, compSpatialL_apply, slabSpaceMap_slabMk, hU_init _ hιy_cl', hw₀cyl_def,
      CkHolderSpace.compLinearL_apply, hz_eq]
  · intro B hB hB_w
    have hU_bdd : HasDomBound (cylDomain (n := m) Ω) U B := fun q hq ↦ by
      obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = q := ⟨_, _, slabMk_space_slabTime q⟩
      have hy_cl : cylCrossProj (n := m) x ∈ closure Ω := by
        rwa [space_slabMk, closure_cylDomain hm0] at hq
      have hax := cylSol_axial_invariant hm2 hΩ A hk0 Λ hab F hlip_π w₀ U hU_pde' hU_init' hU_neu
        (axialCoord x) t (cylCoordInsert_mem_closure_cylDomain hm0 hy_cl 0)
      rw [← cylCoordInsert_add, add_zero, zero_add,
        cylCoordInsert_cylCrossProj_axialCoord hm0] at hax; rw [hax]
      have hbw := hB_w (slabMk (cylCrossProj (n := m) x) t) (by rwa [space_slabMk])
      rwa [hw_def, compSpatialL_apply, slabSpaceMap_slabMk, cylInsertLeftCLM_apply] at hbw
    have hval_U : ‖valueL U‖ ≤ (1 + (A.numCharts : ℝ)) * B := by
      rw [← hU_can]; exact norm_valueL_reconstructAtlas_le hm2 A U hU_neu hB hU_bdd
    have htr_U : ‖U.spatialTrace ⟨a, left_mem_Icc.mpr hab.le⟩‖ ≤ C_tr * ‖w₀‖ := _root_.le_trans
      (hTrace U hU_neu ⟨a, left_mem_Icc.mpr hab.le⟩ w₀_cyl hw₀cyl_neu hU_can hU_init)
      (mul_le_mul_of_nonneg_left (by rw [hw₀cyl_def]; exact norm_cylCrossProj_ck2_le hm0 w₀)
        hCtr_pos.le)
    have hmid := harith_schauder hCs_pos hCtr_pos A.numCharts hFcyl_norm htr_U hval_U
      (norm_nonneg F) (norm_nonneg w₀) hB
    have h1 : ‖w_sol‖ ≤ ‖U‖ := by rw [hw_def]; exact norm_compSpatialL_cylInsertLeft_le hm0 hab U
    exact _root_.le_trans h1 (_root_.le_trans (hSchauder U hU_neu F_cyl hU_can hU_pde) hmid)
private lemma pde_unit_combine {dt₁ dt₂ lap₁ lap₂ Λ val₁ val₂ f : ℝ}
    (hdt : dt₁ = dt₂) (hlap : lap₁ = lap₂) (hval : val₁ = val₂)
    (hp : dt₂ + -lap₂ + Λ * val₂ = f) : dt₁ - lap₁ + Λ * val₁ = f := by
  rw [hdt, hlap, hval, ← hp]; ring
private lemma pde_vraw_combine {dt₁ dt₂ lap₁ lap₂ Λ val₁ val₂ f₁ f₂ : ℝ}
    (hdt : dt₁ = dt₂) (hlap : lap₁ = lap₂) (hval : val₁ = val₂) (hf : f₁ = f₂)
    (hp : dt₂ - lap₂ + Λ * val₂ = f₂) : dt₁ + -lap₁ + Λ * val₁ = f₁ := by
  rw [hdt, hlap, hval, hf, ← hp]; ring
private lemma unit_vraw_pde {m : ℕ} (hm2 : 2 ≤ m) (hm0 : 0 < m) {hd_dim : 0 < m - 1}
    {Ω : Set (EuclideanSpace ℝ (Fin (m - 1)))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    (A : TauCeti.PDE.FermiAtlas hd_dim Ω) (hk0 : TauCeti.PDE.HasLocalizedCylDrift (n := m) Ω 0 1)
    (Λ : ℝ) {a b : ℝ} (hab : a < b) (v : ParC2Dom (m - 1) hab)
    (V_raw U : ParC2Dom m hab)
    (hVraw_def : V_raw = compSpatialL (1 / 2 : ℝ≥0) ℝ hab (cylCrossProjCLM hm0) v)
    (hVraw_neu : ∀ t : Icc a b,
      HasHomogLateralNeumann (n := m) Ω (fun x ↦ V_raw (slabMk x t)))
    (hU_def : U = reconstructAtlas hm2 A V_raw hVraw_neu)
    (hlip_π : LipschitzWith 1 (slabSpaceMap (a := a) (b := b) (cylCrossProj (n := m))))
    (F : SlabHoldDom (m - 1) a b) (hv_pde : HasUnitPDE Ω Λ v F)
    (q : slab (E := EuclideanSpace ℝ (Fin m)) a b)
    (hq : (q : ParabolicSpaceTime _).space ∈ closure (cylDomain (n := m) Ω)) :
    cylParabolicOpL hm0 A (hasLocalizedCylDrift_iff.mp hk0).2.1
      (hasLocalizedCylDrift_iff.mp hk0).1.le (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) Λ hab U q =
      HolderSpace.compLipschitzL _ hlip_π F q := by
  have hcd := (hasLocalizedCylDrift_iff.mp hk0).2.1
  have hR := (hasLocalizedCylDrift_iff.mp hk0).1.le; have hα : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  have h_op_eq : ∀ (h₁ h₂ : 0 < m) (W : ParC2Dom m hab),
      cylParabolicOpL h₁ A hcd hR hα Λ hab W q = cylParabolicOpL h₂ A hcd hR hα Λ hab W q :=
    fun _ _ _ ↦ rfl
  have hrec := cylParabolicOpL_reconstructAtlas_eq_on_closure hm2 hΩ A hk0 Λ hab V_raw hVraw_neu hq
  have h1 : cylParabolicOpL hm0 A hcd hR hα Λ hab U q =
      cylParabolicOpL hm0 A hcd hR hα Λ hab V_raw q :=
    (h_op_eq hm0 _ U).trans ((congrArg (fun w ↦ cylParabolicOpL _ A hcd hR hα Λ hab w q)
      hU_def).trans (hrec.trans (h_op_eq _ hm0 V_raw)))
  obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = q := ⟨_, _, slabMk_space_slabTime q⟩
  have hy_cl : cylCrossProjCLM hm0 x ∈ closure Ω := by
    rw [space_slabMk, closure_cylDomain hm0] at hq; rwa [cylCrossProjCLM_apply]
  have h2 : cylParabolicOpL hm0 A hcd hR hα Λ hab V_raw (slabMk x t) =
      timeDerivL V_raw (slabMk x t) + -(Δ (fun z ↦ V_raw (slabMk z t)) x) +
        Λ * V_raw (slabMk x t) := by
    have hc := cylParabolicOpL_apply_on_closure hm0 A hcd hR (fun _ _ _ ↦ rfl) hα Λ hab V_raw hq
    rw [stationaryDriftOp_def] at hc
    simpa only [space_slabMk, slabTime_slabMk, Pi.zero_apply, inner_zero_left, add_zero] using hc
  have hp_v : timeDerivL v (slabMk (cylCrossProjCLM hm0 x) t) -
      Δ (fun z ↦ v (slabMk z t)) (cylCrossProjCLM hm0 x) +
      Λ * v (slabMk (cylCrossProjCLM hm0 x) t) = F (slabMk (cylCrossProjCLM hm0 x) t) := by
    have hp0 := hv_pde (slabMk (cylCrossProjCLM hm0 x) t) (by rwa [space_slabMk])
    rwa [space_slabMk, show (fun z ↦ v (slabMk z (slabTime (slabMk (cylCrossProjCLM hm0 x) t)))) =
      fun z ↦ v (slabMk z t) from funext fun z ↦ by rw [slabTime_slabMk]] at hp0
  have hlap_vr : Δ (fun z ↦ V_raw (slabMk z t)) x =
      Δ (fun y ↦ v (slabMk y t)) (cylCrossProjCLM hm0 x) := by
    have hf_vr : (fun z ↦ V_raw (slabMk z t)) =
        fun z ↦ compSpatialL (1 / 2 : ℝ≥0) ℝ hab (cylCrossProjCLM hm0) v (slabMk z t) :=
      funext fun z ↦ congrArg (fun w ↦ w (slabMk z t)) hVraw_def
    rw [hf_vr]; exact laplacian_compSpatialL_cylCrossProj hm0 v t x
  have hdt_vr : timeDerivL V_raw (slabMk x t) =
      timeDerivL v (slabMk (cylCrossProjCLM hm0 x) t) :=
    (congrArg (fun w ↦ timeDerivL w (slabMk x t)) hVraw_def).trans
      (by rw [timeDerivL_compSpatialL, slabSpaceMap_slabMk])
  have hval_vr : V_raw (slabMk x t) = v (slabMk (cylCrossProjCLM hm0 x) t) :=
    (congrArg (fun w ↦ w (slabMk x t)) hVraw_def).trans
      (by rw [compSpatialL_apply, slabSpaceMap_slabMk])
  have hpt_F : HolderSpace.compLipschitzL _ hlip_π F (slabMk x t) =
      F (slabMk (cylCrossProjCLM hm0 x) t) := by
    rw [HolderSpace.compLipschitzL_apply, slabSpaceMap_slabMk, cylCrossProjCLM_apply]
  exact h1.trans (h2.trans (pde_vraw_combine hdt_vr hlap_vr hval_vr hpt_F hp_v))
private lemma unit_domainNeumann_can {m : ℕ} (hm2 : 2 ≤ m) {hd_dim : 0 < m - 1}
    {Ω : Set (EuclideanSpace ℝ (Fin (m - 1)))} (hΩ : IsSmoothBoundedDomain Ω)
    (A : FermiAtlas hd_dim Ω) (hk0 : HasLocalizedCylDrift (n := m) Ω 0 1)
    (Λ C_s C_tr : ℝ) (hSpec : AtlasSchauderSpec hm2 A hk0 Λ C_s C_tr)
    {a b : ℝ} (hab : a < b) (v : ParC2Dom (m - 1) hab) (hv_bc : HasSliceNeu Ω v) :
    let C_u := (1 + C_s) * (1 + C_tr + (1 + (A.numCharts : ℝ)))
    (∀ p : slab (E := EuclideanSpace ℝ (Fin (m - 1))) a b,
      (p : ParabolicSpaceTime _).space ∈ closure Ω → domainCanUnit hm2 A hab v hv_bc p = v p) ∧
    HasSliceNeu Ω (domainCanUnit hm2 A hab v hv_bc) ∧
    (∀ F : SlabHoldDom (m - 1) a b, HasUnitPDE Ω Λ v F →
      HasUnitPDE Ω Λ (domainCanUnit hm2 A hab v hv_bc) F) ∧
    (∀ (F : SlabHoldDom (m - 1) a b) (w₀ : Ck2Dom (m - 1)), HasUnitPDE Ω Λ v F → HasNeu0 Ω w₀ →
      (∀ y ∈ closure Ω, v (slabMk y ⟨a, left_mem_Icc.mpr hab.le⟩) = w₀ y) →
      ∀ B : ℝ, 0 ≤ B → HasDomBound Ω v B →
        ‖domainCanUnit hm2 A hab v hv_bc‖ ≤ C_u * (‖F‖ + ‖w₀‖ + B)) ∧
    (∀ B : ℝ, 0 ≤ B → HasDomBound Ω v B →
      ‖valueL (domainCanUnit hm2 A hab v hv_bc)‖ ≤ C_u * B) := by
  obtain ⟨hCs_pos, hCtr_pos, hSchauder, hTrace⟩ := hSpec; have hm0 : 0 < m := by omega
  have hcd := (hasLocalizedCylDrift_iff.mp hk0).2.1
  have hR := (hasLocalizedCylDrift_iff.mp hk0).1.le; have hα : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  obtain ⟨V_raw, hVraw_def⟩ : ∃ x, x = compSpatialL (1 / 2 : ℝ≥0) ℝ hab (cylCrossProjCLM hm0) v :=
    ⟨_, rfl⟩
  have hVraw_neu : ∀ t : Icc a b,
      HasHomogLateralNeumann (n := m) Ω (fun x ↦ V_raw (slabMk x t)) := fun t ↦ by
    rw [show (fun x ↦ V_raw (slabMk x t)) = fun x ↦ v (slabMk (cylCrossProjCLM hm0 x) t)
      from funext fun x ↦ (congrArg (fun w ↦ w (slabMk x t)) hVraw_def).trans
        (by rw [compSpatialL_apply, slabSpaceMap_slabMk])]
    exact liftDomainNeumann hm0 ((v.contDiff_spatialSlice t).differentiable (by norm_num)) (hv_bc t)
  obtain ⟨U, hU_def⟩ : ∃ U, U = reconstructAtlas hm2 A V_raw hVraw_neu := ⟨_, rfl⟩
  have hU_neu : ∀ t : Icc a b, HasHomogLateralNeumann (n := m) Ω (fun x ↦ U (slabMk x t)) :=
    hU_def ▸ hasHomogLateralNeumann_reconstructAtlas hm2 hΩ A V_raw hVraw_neu
  have hcongr_rec : ∀ {W₁ W₂ : ParC2Dom m hab} (_ : W₁ = W₂)
      (h₁ : ∀ t, HasHomogLateralNeumann (n := m) Ω (fun x ↦ W₁ (slabMk x t)))
      (h₂ : ∀ t, HasHomogLateralNeumann (n := m) Ω (fun x ↦ W₂ (slabMk x t))),
      reconstructAtlas hm2 A W₁ h₁ = reconstructAtlas hm2 A W₂ h₂ := by rintro _ _ rfl _ _; rfl
  have hU_can : reconstructAtlas hm2 A U hU_neu = U :=
    (hcongr_rec hU_def hU_neu (hasHomogLateralNeumann_reconstructAtlas hm2 hΩ A V_raw
      hVraw_neu)).trans ((reconstructAtlas_idempotent hm2 hΩ A V_raw hVraw_neu).trans hU_def.symm)
  have hcan_eq_def : domainCanUnit hm2 A hab v hv_bc =
      compSpatialL (1 / 2 : ℝ≥0) ℝ hab (cylInsertLeftCLM hm0) U :=
    (domainCanUnit_def hm2 A hab v hv_bc).trans ((congrArg (compSpatialL (1 / 2 : ℝ≥0) ℝ hab
      (cylInsertLeftCLM hm0)) (hcongr_rec hVraw_def.symm _ hVraw_neu)).trans
        (congrArg (compSpatialL (1 / 2 : ℝ≥0) ℝ hab (cylInsertLeftCLM hm0)) hU_def.symm))
  have hU_on_cl : ∀ q : slab (E := EuclideanSpace ℝ (Fin m)) a b,
      (q : ParabolicSpaceTime _).space ∈ closure (cylDomain (n := m) Ω) → U q = V_raw q :=
    fun q hq ↦ (congrArg (fun w ↦ w q) hU_def).trans (reconstructAtlas_eq_on_closure hm2 A V_raw
      hVraw_neu hq)
  have hlip_π : LipschitzWith 1 (slabSpaceMap (a := a) (b := b) (cylCrossProj (n := m))) := by
    simpa using lipschitzWith_slabSpaceMap (a := a) (b := b) (lipschitzWith_cylCrossProj hm0)
  have hVraw_pde_of :=
    unit_vraw_pde hm2 hm0 hΩ A hk0 Λ hab v V_raw U hVraw_def hVraw_neu hU_def hlip_π
  have hVraw_eval : ∀ (z : EuclideanSpace ℝ (Fin m)) (t : Icc a b),
      V_raw (slabMk z t) = v (slabMk (cylCrossProjCLM hm0 z) t) := fun z t ↦
    (congrArg (fun w ↦ w (slabMk z t)) hVraw_def).trans (by
      rw [compSpatialL_apply, slabSpaceMap_slabMk])
  have hVraw_bdd_of : ∀ {B : ℝ}, HasDomBound Ω v B → HasDomBound (cylDomain (n := m) Ω) V_raw B :=
    fun hB_v q hq ↦ by
      obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = q := ⟨_, _, slabMk_space_slabTime q⟩
      have hy_cl : cylCrossProjCLM hm0 x ∈ closure Ω := by
        rw [space_slabMk, closure_cylDomain hm0] at hq; rwa [cylCrossProjCLM_apply]
      exact (congrArg abs (hVraw_eval x t)).trans_le (hB_v _ (by rwa [space_slabMk]))
  have hcan_eval : ∀ (y : EuclideanSpace ℝ (Fin (m - 1))) (t : Icc a b),
      domainCanUnit hm2 A hab v hv_bc (slabMk y t) = U (slabMk (cylInsertLeftCLM hm0 y) t) :=
    fun y t ↦ (congrArg (fun w ↦ w (slabMk y t)) hcan_eq_def).trans (by
      rw [compSpatialL_apply, slabSpaceMap_slabMk])
  refine ⟨?_, fun t y hy ν hν ↦ ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨y, t, rfl⟩ : ∃ y t, slabMk y t = p := ⟨_, _, slabMk_space_slabTime p⟩
    have hιy_cl' : cylInsertLeftCLM hm0 y ∈ closure (cylDomain Ω) := by
      rw [cylInsertLeftCLM_apply]
      exact cylCoordInsert_mem_closure_cylDomain hm0 (by rwa [space_slabMk] at hp) 0
    have hz_eq : cylCrossProjCLM hm0 (cylInsertLeftCLM hm0 y) = y := by
      rw [cylCrossProjCLM_apply, cylInsertLeftCLM_apply, cylCrossProj_cylCoordInsert hm0]
    exact (hcan_eval y t).trans ((hU_on_cl _ (by rwa [space_slabMk])).trans
      ((hVraw_eval _ t).trans (congrArg (fun z ↦ v (slabMk z t)) hz_eq)))
  · rw [show (fun z ↦ domainCanUnit hm2 A hab v hv_bc (slabMk z t)) =
      fun z ↦ compSpatialL (1 / 2 : ℝ≥0) ℝ hab (cylInsertLeftCLM hm0) U (slabMk z t)
      from funext fun z ↦ congrArg (fun w ↦ w (slabMk z t)) hcan_eq_def]
    exact sliceDomainNeumann hm0 U hU_neu t y hy ν hν
  · intro F hv_pde p hp
    obtain ⟨y, t, rfl⟩ : ∃ y t, slabMk y t = p := ⟨_, _, slabMk_space_slabTime p⟩
    rw [space_slabMk] at hp; have hιy_cl := cylCoordInsert_mem_closure_cylDomain hm0 hp 0
    have hconst : ∀ s : ℝ, U (slabMk (cylCoordInsert (n := m) y s) t) =
        U (slabMk (cylCoordInsert (n := m) y 0) t) := fun s ↦ by
      have hz : cylCrossProjCLM hm0 (cylCoordInsert (n := m) y s) =
          cylCrossProjCLM hm0 (cylCoordInsert (n := m) y 0) := by
        rw [cylCrossProjCLM_apply, cylCrossProjCLM_apply,
          cylCrossProj_cylCoordInsert hm0, cylCrossProj_cylCoordInsert hm0]
      have h1 := (hU_on_cl _ (by simpa only [space_slabMk] using
        cylCoordInsert_mem_closure_cylDomain hm0 hp s)).trans (hVraw_eval _ t)
      have h2 := (hU_on_cl _ (by simpa only [space_slabMk] using hιy_cl)).trans (hVraw_eval _ t)
      exact h1.trans ((congrArg (fun z ↦ v (slabMk z t)) hz).trans h2.symm)
    have hιy_cl' : cylInsertLeftCLM hm0 y ∈ closure (cylDomain Ω) := by
      rw [cylInsertLeftCLM_apply]; exact hιy_cl
    have hpde_U := hVraw_pde_of F hv_pde (slabMk (cylInsertLeftCLM hm0 y) t) (by rwa [space_slabMk])
    rw [cylParabolicOpL_apply_on_closure hm0 A hcd hR (fun _ _ _ ↦ rfl) hα Λ hab U
      (by rwa [space_slabMk]), stationaryDriftOp_def] at hpde_U
    simp only [space_slabMk, slabTime_slabMk, Pi.zero_apply, inner_zero_left, add_zero] at hpde_U
    have hz_eq : cylCrossProj (cylInsertLeftCLM hm0 y) = y := by
      rw [cylInsertLeftCLM_apply, cylCrossProj_cylCoordInsert hm0]
    have hFw : HolderSpace.compLipschitzL _ hlip_π F (slabMk (cylInsertLeftCLM hm0 y) t) =
        F (slabMk y t) := by rw [HolderSpace.compLipschitzL_apply, slabSpaceMap_slabMk, hz_eq]
    rw [hFw] at hpde_U
    have hlap_can : Δ (fun z ↦ domainCanUnit hm2 A hab v hv_bc
        (slabMk z (slabTime (slabMk y t)))) (slabMk y t : ParabolicSpaceTime _).space =
        Δ (fun x ↦ U (slabMk x t)) (cylInsertLeftCLM hm0 y) :=
      (congrArg₂ (fun (f : EuclideanSpace ℝ (Fin (m - 1)) → ℝ)
          (pt : EuclideanSpace ℝ (Fin (m - 1))) ↦ Δ f pt) (funext fun z ↦
        (congrArg (fun τ ↦ domainCanUnit hm2 A hab v hv_bc (slabMk z τ))
          (slabTime_slabMk y t)).trans (congrArg (fun w ↦ w (slabMk z t)) hcan_eq_def))
        (space_slabMk y t)).trans (laplacian_compSpatialL_cylInsertLeft hm0 U t y hconst)
    have hdt_can : timeDerivL (domainCanUnit hm2 A hab v hv_bc) (slabMk y t) =
        timeDerivL U (slabMk (cylInsertLeftCLM hm0 y) t) :=
      (congrArg (fun w ↦ timeDerivL w (slabMk y t)) hcan_eq_def).trans (by
        rw [timeDerivL_compSpatialL, slabSpaceMap_slabMk])
    exact pde_unit_combine hdt_can hlap_can (hcan_eval y t) hpde_U
  · intro F w₀ hv_pde hw₀_bc hv_init B hB hB_v
    obtain ⟨F_cyl, hFcyl_def⟩ : ∃ x : SlabHoldDom m a b,
        x = HolderSpace.compLipschitzL _ hlip_π F := ⟨_, rfl⟩
    have hFcyl_norm : ‖F_cyl‖ ≤ ‖F‖ := (congrArg Norm.norm hFcyl_def).trans_le
      (((HolderSpace.compLipschitzL _ hlip_π).le_of_opNorm_le
        (HolderSpace.norm_compLipschitzL_le_one (Y := ℝ) (α := (1 / 2 : ℝ≥0)) hlip_π) F).trans_eq
        (one_mul _))
    obtain ⟨w₀_cyl, hw₀cyl_def⟩ : ∃ x : Ck2Dom m,
        x = CkHolderSpace.compLinearL (cylCrossProjCLM hm0) w₀ := ⟨_, rfl⟩
    have hU_init : ∀ x ∈ closure (cylDomain (n := m) Ω),
        U (slabMk x ⟨a, left_mem_Icc.mpr hab.le⟩) = w₀_cyl x := fun x hx ↦ by
      have hy_cl : cylCrossProjCLM hm0 x ∈ closure Ω := by
        rw [cylCrossProjCLM_apply]; rwa [closure_cylDomain hm0] at hx
      exact ((hU_on_cl _ (by simpa [space_slabMk] using hx)).trans (hVraw_eval _ _)).trans
        ((hv_init _ hy_cl).trans ((congrArg (fun w ↦ w x) hw₀cyl_def).trans
          (CkHolderSpace.compLinearL_apply (cylCrossProjCLM hm0) w₀ x)).symm)
    have hvcan_le_U := (congrArg Norm.norm hcan_eq_def).trans_le
      (norm_compSpatialL_cylInsertLeft_le hm0 hab U)
    have hval_U := (congrArg (fun w ↦ ‖valueL w‖) hU_def).trans_le
      (norm_valueL_reconstructAtlas_le hm2 A V_raw hVraw_neu hB (hVraw_bdd_of hB_v))
    have hw₀cyl_neu := hw₀cyl_def ▸ hasHomogLateralNeumann_cylCrossProj hm0 w₀ hw₀_bc
    have hw₀cyl_le := (congrArg Norm.norm hw₀cyl_def).trans_le (norm_cylCrossProj_ck2_le hm0 w₀)
    have htr_U : ‖U.spatialTrace ⟨a, left_mem_Icc.mpr hab.le⟩‖ ≤ C_tr * ‖w₀‖ := _root_.le_trans
      (hTrace U hU_neu ⟨a, left_mem_Icc.mpr hab.le⟩ w₀_cyl hw₀cyl_neu hU_can hU_init)
      (mul_le_mul_of_nonneg_left hw₀cyl_le hCtr_pos.le)
    have hmid := harith_schauder hCs_pos hCtr_pos A.numCharts hFcyl_norm htr_U hval_U
      (norm_nonneg F) (norm_nonneg w₀) hB
    have hpde_Fcyl : ∀ q : slab (E := EuclideanSpace ℝ (Fin m)) a b,
        (q : ParabolicSpaceTime _).space ∈ closure (cylDomain (n := m) Ω) →
        cylParabolicOpL hm0 A hcd hR hα Λ hab U q = F_cyl q := fun q hq ↦
      (hVraw_pde_of F hv_pde q hq).trans (congrArg (fun w ↦ w q) hFcyl_def).symm
    exact _root_.le_trans hvcan_le_U (_root_.le_trans (hSchauder U hU_neu F_cyl hU_can hpde_Fcyl)
      hmid)
  · intro B hB hB_v
    have hval_U : ‖valueL U‖ ≤ (1 + (A.numCharts : ℝ)) * B :=
      (congrArg (fun w ↦ ‖valueL w‖) hU_def).trans_le
        (norm_valueL_reconstructAtlas_le hm2 A V_raw hVraw_neu hB (hVraw_bdd_of hB_v))
    have hval_can : ‖valueL (domainCanUnit hm2 A hab v hv_bc)‖ ≤ ‖valueL U‖ :=
      (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun p ↦ by
        obtain ⟨y, t, rfl⟩ : ∃ y t, slabMk y t = p := ⟨_, _, slabMk_space_slabTime p⟩
        have hev : valueL (domainCanUnit hm2 A hab v hv_bc) (slabMk y t) =
            valueL U (slabMk (cylInsertLeftCLM hm0 y) t) :=
          (valueL_apply _ _).trans ((hcan_eval y t).trans (valueL_apply U _).symm)
        exact (congrArg abs hev).trans_le ((valueL U).norm_coe_le_norm _)
    have hCu_ge : 1 + (A.numCharts : ℝ) ≤ (1 + C_s) * (1 + C_tr + (1 + (A.numCharts : ℝ))) := by
      nlinarith only [hCs_pos, hCtr_pos, (Nat.cast_nonneg A.numCharts : (0 : ℝ) ≤ A.numCharts)]
    exact _root_.le_trans hval_can (_root_.le_trans hval_U (mul_le_mul_of_nonneg_right hCu_ge hB))
private lemma unit_domainNeumann_core {m : ℕ} (hm2 : 2 ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin (m - 1)))} (hΩ : IsSmoothBoundedDomain Ω) (Λ : ℝ) :
    ∃ C_u can1, UnitDomainNeumannSpec Ω Λ C_u can1 := by
  obtain ⟨A⟩ := exists_fermiAtlas (Nat.sub_pos_of_lt hm2) hΩ
  have hk0 : HasLocalizedCylDrift (n := m) Ω 0 1 := zero_hasLocalizedCylDrift (d := m) Ω
  obtain ⟨C_s, hCs_pos, hSchauder⟩ := exists_global_atlas_schauder hm2 A hk0 Λ
  obtain ⟨C_tr, hCtr_pos, hTrace⟩ := norm_spatialTrace_le_of_reconstructAtlas_eq_on_closure hm2 A
  have hSpec : AtlasSchauderSpec hm2 A hk0 Λ C_s C_tr :=
    ⟨hCs_pos, hCtr_pos, fun U hU F' hc hp ↦ hSchauder U hU F' hc hp,
      fun U hU t w₀' hw hc hi ↦ hTrace U hU t w₀' hw hc hi⟩
  refine ⟨(1 + C_s) * (1 + C_tr + (1 + (A.numCharts : ℝ))),
    @domainCanUnit m hm2 (Nat.sub_pos_of_lt hm2) Ω A, by positivity,
    fun hab F w₀ hw₀_bc ↦ unit_domainNeumann_solve hm2 hΩ A hk0 Λ C_s C_tr hSpec hab F w₀ hw₀_bc,
    fun hab v hv_bc ↦ unit_domainNeumann_can hm2 hΩ A hk0 Λ C_s C_tr hSpec hab v hv_bc,
    fun hab v₁ v₂ hv₁ hv₂ hv₁₂ ↦ domainCanUnit_sub hm2 A hab v₁ v₂ hv₁ hv₂ hv₁₂,
    fun hab v hv_bc t h0 x ↦ domainCanUnit_eq_zero_of_slice_zero hm2 A hab v hv_bc t h0 x,
    fun hab hbc v₁ v₂ hv₁ hv₂ hval hdt ↦ domainCanUnit_seam_eq hm2 A hab hbc v₁ v₂ hv₁ hv₂ hval hdt⟩
private lemma unit_domainNeumann_dim_n (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω) (Λ : ℝ) :
    ∃ C_u can1, UnitDomainNeumannSpec Ω Λ C_u can1 :=
  unit_domainNeumann_core (m := n + 1) (by omega) hΩ Λ
private def domainCanScaled {Ω : Set (EuclideanSpace ℝ (Fin n))} {d : ℝ} (hd : 0 < d)
    (can1 : ∀ {a b : ℝ} (hab : a < b) (v : ParC2Dom n hab), HasSliceNeu Ω v → ParC2Dom n hab)
    {a b : ℝ} (hab : a < b) (v : ParC2Dom n hab) (hv_bc : HasSliceNeu Ω v) : ParC2Dom n hab :=
  compTimeScaleParabolicC2 hd hab (mul_lt_mul_of_pos_left hab hd) rfl rfl
    (can1 (mul_lt_mul_of_pos_left hab hd)
      (compTimeScaleParabolicC2 (inv_pos.mpr hd) (mul_lt_mul_of_pos_left hab hd) hab
        (inv_mul_cancel_left₀ hd.ne' a).symm (inv_mul_cancel_left₀ hd.ne' b).symm v)
      (hasSliceNeu_compTimeScale (inv_pos.mpr hd) (mul_lt_mul_of_pos_left hab hd) hab
        (inv_mul_cancel_left₀ hd.ne' a).symm (inv_mul_cancel_left₀ hd.ne' b).symm v hv_bc))
private lemma domainCanScaled_def {Ω : Set (EuclideanSpace ℝ (Fin n))} {d : ℝ} (hd : 0 < d)
    (can1 : ∀ {a b : ℝ} (hab : a < b) (v : ParC2Dom n hab), HasSliceNeu Ω v → ParC2Dom n hab)
    {a b : ℝ} (hab : a < b) (v : ParC2Dom n hab) (hv_bc : HasSliceNeu Ω v) :
    domainCanScaled hd can1 hab v hv_bc =
      compTimeScaleParabolicC2 hd hab (mul_lt_mul_of_pos_left hab hd) rfl rfl
        (can1 (mul_lt_mul_of_pos_left hab hd)
          (compTimeScaleParabolicC2 (inv_pos.mpr hd) (mul_lt_mul_of_pos_left hab hd) hab
            (inv_mul_cancel_left₀ hd.ne' a).symm (inv_mul_cancel_left₀ hd.ne' b).symm v)
          (hasSliceNeu_compTimeScale (inv_pos.mpr hd) (mul_lt_mul_of_pos_left hab hd) hab
            (inv_mul_cancel_left₀ hd.ne' a).symm (inv_mul_cancel_left₀ hd.ne' b).symm v hv_bc)) :=
  rfl
attribute [irreducible] domainCanScaled
/-- **Arbitrary-diffusivity linear parabolic Neumann solver and canonical Schauder bound**. -/
theorem exists_domainNeumann_canonical_schauder (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω) {d : ℝ} (hd : 0 < d)
    (Λ : ℝ) :
    ∃ (C_sch : ℝ) (can : ∀ {a b : ℝ} (hab : a < b)
        (v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab),
        (∀ t : Icc a b, ∀ y ∈ frontier Ω, ∀ ν, HasInwardUnitNormalAt Ω ν y →
          inner ℝ (gradient (fun z ↦ v (slabMk z t)) y) ν = 0) →
        ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab), 0 < C_sch ∧
      (∀ {a b : ℝ} (hab : a < b) (F : HolderSpace (1 / 2 : ℝ≥0)
        (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ)
        (w₀ : CkHolderSpace 2 (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ),
        (∀ y ∈ frontier Ω, ∀ ν, HasInwardUnitNormalAt Ω ν y →
          inner ℝ (gradient w₀ y) ν = 0) →
        ∃ w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab,
          (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b, (p : ParabolicSpaceTime _).space ∈
            closure Ω → timeDerivL w p - d * Δ (fun z ↦ w (slabMk z (slabTime p)))
              (p : ParabolicSpaceTime _).space + Λ * w p = F p) ∧
          (∀ y ∈ closure Ω, w (slabMk y ⟨a, left_mem_Icc.mpr hab.le⟩) = w₀ y) ∧
          (∀ t : Icc a b, ∀ y ∈ frontier Ω, ∀ ν, HasInwardUnitNormalAt Ω ν y →
            inner ℝ (gradient (fun z ↦ w (slabMk z t)) y) ν = 0) ∧
          (∀ B : ℝ, 0 ≤ B → (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
            (p : ParabolicSpaceTime _).space ∈ closure Ω → |w p| ≤ B) →
            ‖w‖ ≤ C_sch * (‖F‖ + ‖w₀‖ + B))) ∧
      (∀ {a b : ℝ} (hab : a < b)
        (v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
        (hv_bc : ∀ t : Icc a b, ∀ y ∈ frontier Ω, ∀ ν, HasInwardUnitNormalAt Ω ν y →
          inner ℝ (gradient (fun z ↦ v (slabMk z t)) y) ν = 0),
        (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b, (p : ParabolicSpaceTime _).space ∈
          closure Ω → can hab v hv_bc p = v p) ∧
        (∀ t : Icc a b, ∀ y ∈ frontier Ω, ∀ ν, HasInwardUnitNormalAt Ω ν y →
          inner ℝ (gradient (fun z ↦ can hab v hv_bc (slabMk z t)) y) ν = 0) ∧
        (∀ F : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ,
          (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b, (p : ParabolicSpaceTime _).space ∈
            closure Ω → timeDerivL v p - d * Δ (fun z ↦ v (slabMk z (slabTime p)))
              (p : ParabolicSpaceTime _).space + Λ * v p = F p) →
          ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b, (p : ParabolicSpaceTime _).space ∈
            closure Ω → timeDerivL (can hab v hv_bc) p - d * Δ (fun z ↦ can hab v hv_bc
              (slabMk z (slabTime p))) (p : ParabolicSpaceTime _).space +
              Λ * can hab v hv_bc p = F p) ∧
        (∀ (F : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ)
          (w₀ : CkHolderSpace 2 (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ),
          (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b, (p : ParabolicSpaceTime _).space ∈
            closure Ω → timeDerivL v p - d * Δ (fun z ↦ v (slabMk z (slabTime p)))
              (p : ParabolicSpaceTime _).space + Λ * v p = F p) →
          (∀ y ∈ frontier Ω, ∀ ν, HasInwardUnitNormalAt Ω ν y →
            inner ℝ (gradient w₀ y) ν = 0) →
          (∀ y ∈ closure Ω, v (slabMk y ⟨a, left_mem_Icc.mpr hab.le⟩) = w₀ y) →
          ∀ B : ℝ, 0 ≤ B → (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
            (p : ParabolicSpaceTime _).space ∈ closure Ω → |v p| ≤ B) →
            ‖can hab v hv_bc‖ ≤ C_sch * (‖F‖ + ‖w₀‖ + B)) ∧
        (∀ B : ℝ, 0 ≤ B → (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
          (p : ParabolicSpaceTime _).space ∈ closure Ω → |v p| ≤ B) →
          ‖valueL (can hab v hv_bc)‖ ≤ C_sch * B)) ∧
      (∀ {a b : ℝ} (hab : a < b) (v₁ v₂ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0)
        (EuclideanSpace ℝ (Fin n)) ℝ hab) (hv₁ : ∀ t : Icc a b, ∀ y ∈ frontier Ω, ∀ ν,
          HasInwardUnitNormalAt Ω ν y → inner ℝ (gradient (fun z ↦ v₁ (slabMk z t)) y) ν = 0)
        (hv₂ : ∀ t : Icc a b, ∀ y ∈ frontier Ω, ∀ ν, HasInwardUnitNormalAt Ω ν y →
          inner ℝ (gradient (fun z ↦ v₂ (slabMk z t)) y) ν = 0)
        (hv₁₂ : ∀ t : Icc a b, ∀ y ∈ frontier Ω, ∀ ν, HasInwardUnitNormalAt Ω ν y →
          inner ℝ (gradient (fun z ↦ (v₁ - v₂) (slabMk z t)) y) ν = 0),
        can hab (v₁ - v₂) hv₁₂ = can hab v₁ hv₁ - can hab v₂ hv₂) ∧
      (∀ {a b : ℝ} (hab : a < b) (v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0)
        (EuclideanSpace ℝ (Fin n)) ℝ hab) (hv_bc : ∀ t : Icc a b, ∀ y ∈ frontier Ω, ∀ ν,
          HasInwardUnitNormalAt Ω ν y → inner ℝ (gradient (fun z ↦ v (slabMk z t)) y) ν = 0)
        (t : Icc a b),
        (∀ y ∈ closure Ω, v (slabMk y t) = 0) → ∀ x, can hab v hv_bc (slabMk x t) = 0) ∧
      (∀ {a b c : ℝ} (hab : a < b) (hbc : b < c)
        (v₁ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
        (v₂ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hbc)
        (hv₁ : ∀ t : Icc a b, ∀ y ∈ frontier Ω, ∀ ν, HasInwardUnitNormalAt Ω ν y →
          inner ℝ (gradient (fun z ↦ v₁ (slabMk z t)) y) ν = 0)
        (hv₂ : ∀ t : Icc b c, ∀ y ∈ frontier Ω, ∀ ν, HasInwardUnitNormalAt Ω ν y →
          inner ℝ (gradient (fun z ↦ v₂ (slabMk z t)) y) ν = 0),
        (∀ y ∈ closure Ω, v₁ (slabMk y ⟨b, right_mem_Icc.mpr hab.le⟩) =
          v₂ (slabMk y ⟨b, left_mem_Icc.mpr hbc.le⟩)) →
        (∀ y ∈ closure Ω, timeDerivL v₁ (slabMk y ⟨b, right_mem_Icc.mpr hab.le⟩) =
          timeDerivL v₂ (slabMk y ⟨b, left_mem_Icc.mpr hbc.le⟩)) →
        (∀ x, can hab v₁ hv₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
          can hbc v₂ hv₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩)) ∧
        (∀ x, timeDerivL (can hab v₁ hv₁) (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
          timeDerivL (can hbc v₂ hv₂) (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩))) := by
  obtain ⟨C_u, can1, hCu_pos, hSolve1, hCan1, hCan1_sub, hCan1_zero, hCan1_seam⟩ :=
    unit_domainNeumann_dim_n hn hΩ (d⁻¹ * Λ)
  have hd_inv : 0 < d⁻¹ := inv_pos.mpr hd
  let K_fwd : ℝ := max 1 d * (max 1 (Real.sqrt d)) ^ ((1 / 2 : ℝ≥0) : ℝ)
  let K_inv : ℝ := d⁻¹ * (max 1 (Real.sqrt d⁻¹)) ^ ((1 / 2 : ℝ≥0) : ℝ)
  have hKfwd_pos : 0 < K_fwd := (by positivity); have hKinv_pos : 0 < K_inv := by positivity
  set KC : ℝ := K_fwd * C_u; have hKC_pos : 0 < KC := mul_pos hKfwd_pos hCu_pos
  let C_sch : ℝ := KC * (K_inv + 1); have hCsch_pos : 0 < C_sch := by positivity
  have hcan_eq : ∀ {a' b' : ℝ} {h' : a' < b'} {W₁ W₂ : ParC2Dom n h'} (_ : W₁ = W₂)
      (h₁ : HasSliceNeu Ω W₁) (h₂ : HasSliceNeu Ω W₂), can1 h' W₁ h₁ = can1 h' W₂ h₂ :=
    by rintro _ _ _ _ _ rfl _ _; rfl
  have hpt_inv_t : ∀ {a b : ℝ} (ha_inv : a = d⁻¹ * (d * a)) (hb_inv : b = d⁻¹ * (d * b))
      (x : EuclideanSpace ℝ (Fin n)) (t : Icc a b), slabTimeScale hd_inv ha_inv hb_inv
        (slabMk x ⟨d * (t : ℝ), mul_le_mul_of_nonneg_left t.2.1 hd.le,
          mul_le_mul_of_nonneg_left t.2.2 hd.le⟩) = slabMk x t := fun _ _ _ _ ↦ by
    ext <;> simp [inv_mul_cancel_left₀ hd.ne']
  have hpt_fwd_τ : ∀ {a b : ℝ} (x : EuclideanSpace ℝ (Fin n)) (τ : Icc (d * a) (d * b)),
      slabTimeScale hd (rfl : d * a = d * a) (rfl : d * b = d * b)
        (slabMk x ⟨d⁻¹ * (τ : ℝ), (le_inv_mul_iff₀ hd).mpr τ.2.1,
          (inv_mul_le_iff₀ hd).mpr τ.2.2⟩) = slabMk x τ := fun _ _ ↦ by
    ext <;> simp [mul_inv_cancel_left₀ hd.ne']
  have hFsc_le : ∀ {a b : ℝ} (ha_inv : a = d⁻¹ * (d * a)) (hb_inv : b = d⁻¹ * (d * b))
      (F : SlabHoldDom n a b), ‖d⁻¹ • compTimeScaleHolderL hd_inv ha_inv hb_inv F‖ ≤ K_inv * ‖F‖ :=
    fun ha_inv hb_inv F ↦ by
      dsimp [K_inv]; rw [norm_smul, Real.norm_of_nonneg hd_inv.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left (_root_.le_trans
        ((compTimeScaleHolderL hd_inv ha_inv hb_inv).le_opNorm F)
        (mul_le_mul_of_nonneg_right (norm_compTimeScaleHolderL_le hd_inv ha_inv hb_inv)
          (norm_nonneg F))) hd_inv.le
  have hKC_bound : ∀ {X Y F_n W_n B : ℝ}, 0 ≤ F_n → 0 ≤ W_n → 0 ≤ B →
      X ≤ C_u * (Y + W_n + B) → Y ≤ K_inv * F_n → K_fwd * X ≤ C_sch * (F_n + W_n + B) :=
    fun {X Y F_n W_n B} hFn hWn hB h1 hY ↦ by
      have hstep : K_inv * F_n + W_n + B ≤ (K_inv + 1) * (F_n + W_n + B) := by
        nlinarith only [hKinv_pos, hFn, hWn, hB]
      calc K_fwd * X ≤ K_fwd * (C_u * (Y + W_n + B)) := mul_le_mul_of_nonneg_left h1 hKfwd_pos.le
        _ = KC * (Y + W_n + B) := (mul_assoc _ _ _).symm
        _ ≤ KC * ((K_inv + 1) * (F_n + W_n + B)) :=
            mul_le_mul_of_nonneg_left (by linarith only [hY, hstep]) hKC_pos.le
        _ = C_sch * (F_n + W_n + B) := (mul_assoc _ _ _).symm
  have hpde_unscale : ∀ {a b : ℝ} (hab : a < b) (hdab : d * a < d * b)
      (ha_inv : a = d⁻¹ * (d * a)) (hb_inv : b = d⁻¹ * (d * b))
      (W : ParC2Dom n hdab) (F : SlabHoldDom n a b),
      HasUnitPDE Ω (d⁻¹ * Λ) W (d⁻¹ • compTimeScaleHolderL hd_inv ha_inv hb_inv F) →
      ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b, (p : ParabolicSpaceTime _).space ∈ closure Ω →
        timeDerivL (compTimeScaleParabolicC2 hd hab hdab rfl rfl W) p -
          d * Δ (fun z ↦ compTimeScaleParabolicC2 hd hab hdab rfl rfl W (slabMk z (slabTime p)))
            (p : ParabolicSpaceTime _).space +
          Λ * compTimeScaleParabolicC2 hd hab hdab rfl rfl W p = F p := by
    intro a b hab hdab ha_inv hb_inv W F hpW p hp
    obtain ⟨y, t, rfl⟩ : ∃ y t, slabMk y t = p := ⟨_, _, slabMk_space_slabTime p⟩
    simp only [space_slabMk, slabTime_slabMk] at hp ⊢
    let τ : Icc (d * a) (d * b) :=
      ⟨d * (t : ℝ), mul_le_mul_of_nonneg_left t.2.1 hd.le, mul_le_mul_of_nonneg_left t.2.2 hd.le⟩
    have hpU := hpW (slabMk y τ) (by simpa [space_slabMk] using hp)
    simp only [space_slabMk, slabTime_slabMk] at hpU
    have hF_eval : (d⁻¹ • compTimeScaleHolderL hd_inv ha_inv hb_inv F) (slabMk y τ) =
        d⁻¹ * F (slabMk y t) := by
      rw [HolderSpace.smul_apply, compTimeScaleHolderL_apply, hpt_inv_t ha_inv hb_inv y t,
        smul_eq_mul]
    rw [show timeDerivL (compTimeScaleParabolicC2 hd hab hdab rfl rfl W) (slabMk y t) = d *
        timeDerivL W (slabMk y τ) by rw [timeDerivL_compTimeScaleParabolicC2, slabTimeScale_slabMk],
      show (fun z ↦ compTimeScaleParabolicC2 hd hab hdab rfl rfl W (slabMk z t)) =
        fun z ↦ W (slabMk z τ) from funext fun z ↦ by simp [τ],
      show compTimeScaleParabolicC2 hd hab hdab rfl rfl W (slabMk y t) = W (slabMk y τ) by simp [τ]]
    have h1 : d * timeDerivL W (slabMk y τ) - d * Δ (fun z ↦ W (slabMk z τ)) y +
        Λ * W (slabMk y τ) = d * (timeDerivL W (slabMk y τ) -
          Δ (fun z ↦ W (slabMk z τ)) y + d⁻¹ * Λ * W (slabMk y τ)) := by
      rw [mul_add, mul_sub, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
    rw [h1, hpU, hF_eval, ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
  have hdom_inv : ∀ {a b : ℝ} (hab : a < b) (hdab : d * a < d * b)
      (ha_inv : a = d⁻¹ * (d * a)) (hb_inv : b = d⁻¹ * (d * b)) {v : ParC2Dom n hab} {B : ℝ},
      HasDomBound Ω v B → HasDomBound Ω (compTimeScaleParabolicC2 hd_inv hdab hab ha_inv hb_inv v) B
      := fun {a b} hab _ _ _ {v B} hB_v q hq ↦ by
    obtain ⟨y, τ, rfl⟩ : ∃ y τ, slabMk y τ = q := ⟨_, _, slabMk_space_slabTime q⟩
    let t : Icc _ _ := ⟨d⁻¹ * (τ : ℝ), (le_inv_mul_iff₀ hd).mpr τ.2.1,
      (inv_mul_le_iff₀ hd).mpr τ.2.2⟩
    rw [show compTimeScaleParabolicC2 hd_inv _ hab _ _ v (slabMk y τ) = v (slabMk y t) by
      rw [compTimeScaleParabolicC2_apply, slabTimeScale_slabMk]]
    rw [space_slabMk] at hq; exact hB_v (slabMk y t) (by rwa [space_slabMk])
  refine ⟨C_sch, @domainCanScaled n Ω d hd can1, hCsch_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab F w₀ hw₀_bc
    have hdab := mul_lt_mul_of_pos_left hab hd; have ha_inv := (inv_mul_cancel_left₀ hd.ne' a).symm
    have hb_inv := (inv_mul_cancel_left₀ hd.ne' b).symm
    obtain ⟨F_sc, hFsc_def⟩ : ∃ x, x = d⁻¹ • compTimeScaleHolderL hd_inv ha_inv hb_inv F := ⟨_, rfl⟩
    obtain ⟨U, hU_pde, hU_init, hU_bc, hU_bd⟩ := hSolve1 hdab F_sc w₀ hw₀_bc
    refine ⟨compTimeScaleParabolicC2 hd hab hdab rfl rfl U,
      hpde_unscale hab hdab ha_inv hb_inv U F (by rwa [← hFsc_def]),
      fun y hy ↦ by rw [compTimeScaleParabolicC2_apply, slabTimeScale_slabMk]; exact hU_init y hy,
      hasSliceNeu_compTimeScale hd hab hdab rfl rfl U hU_bc, fun B hB hB_w ↦ ?_⟩
    have hB_U : HasDomBound Ω U B := fun q hq ↦ by
      obtain ⟨y, τ, rfl⟩ : ∃ y τ, slabMk y τ = q := ⟨_, _, slabMk_space_slabTime q⟩
      let t : Icc a b := ⟨d⁻¹ * (τ : ℝ), (le_inv_mul_iff₀ hd).mpr τ.2.1,
        (inv_mul_le_iff₀ hd).mpr τ.2.2⟩
      rw [show U (slabMk y τ) = compTimeScaleParabolicC2 hd hab hdab rfl rfl U (slabMk y t) by
        rw [compTimeScaleParabolicC2_apply, hpt_fwd_τ y τ]]; rw [space_slabMk] at hq
      exact hB_w (slabMk y t) (by rwa [space_slabMk])
    have hw_n := norm_compTimeScaleParabolicC2_le hd hab hdab rfl rfl U
    have hkc := hKC_bound (norm_nonneg F) (norm_nonneg w₀) hB (hU_bd B hB hB_U)
      (by rw [hFsc_def]; exact hFsc_le ha_inv hb_inv F)
    linarith only [hw_n, hkc]
  · intro a b hab v hv_bc
    have hdab := mul_lt_mul_of_pos_left hab hd; have ha_inv := (inv_mul_cancel_left₀ hd.ne' a).symm
    have hb_inv := (inv_mul_cancel_left₀ hd.ne' b).symm
    obtain ⟨V, hV_def⟩ : ∃ x, x = compTimeScaleParabolicC2 hd_inv hdab hab ha_inv hb_inv v :=
      ⟨_, rfl⟩
    have hV_bc : HasSliceNeu Ω V :=
      hV_def ▸ hasSliceNeu_compTimeScale hd_inv hdab hab ha_inv hb_inv v hv_bc
    obtain ⟨hU_eq, hU_bc, hU_pde_pres, hU_bd, hU_val_bd⟩ := hCan1 hdab V hV_bc
    have hcan_def : domainCanScaled hd can1 hab v hv_bc =
        compTimeScaleParabolicC2 hd hab hdab rfl rfl (can1 hdab V hV_bc) :=
      (domainCanScaled_def hd can1 hab v hv_bc).trans
        (congrArg (compTimeScaleParabolicC2 hd hab hdab rfl rfl) (hcan_eq hV_def.symm _ hV_bc))
    have hvcan_norm : ‖domainCanScaled hd can1 hab v hv_bc‖ ≤ K_fwd * ‖can1 hdab V hV_bc‖ := by
      rw [congrArg Norm.norm hcan_def]; exact norm_compTimeScaleParabolicC2_le hd hab hdab rfl rfl _
    have hV_pde_of : ∀ F : SlabHoldDom n a b,
        (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b, (p : ParabolicSpaceTime _).space ∈
          closure Ω → timeDerivL v p - d * Δ (fun z ↦ v (slabMk z (slabTime p)))
            (p : ParabolicSpaceTime _).space + Λ * v p = F p) →
        HasUnitPDE Ω (d⁻¹ * Λ) V (d⁻¹ • compTimeScaleHolderL hd_inv ha_inv hb_inv F) := by
      intro F hv_pde q hq
      obtain ⟨y, τ, rfl⟩ : ∃ y τ, slabMk y τ = q := ⟨_, _, slabMk_space_slabTime q⟩
      simp only [space_slabMk, slabTime_slabMk] at hq ⊢
      let t : Icc a b := ⟨d⁻¹ * (τ : ℝ), (le_inv_mul_iff₀ hd).mpr τ.2.1,
        (inv_mul_le_iff₀ hd).mpr τ.2.2⟩
      have hp_v := hv_pde (slabMk y t) (by rwa [space_slabMk])
      simp only [space_slabMk, slabTime_slabMk] at hp_v
      rw [show timeDerivL V (slabMk y τ) = d⁻¹ * timeDerivL v (slabMk y t) by simp [hV_def, t],
        show (fun z ↦ V (slabMk z τ)) = fun z ↦ v (slabMk z t) from funext fun z ↦ by
          simp [hV_def, t],
        show V (slabMk y τ) = v (slabMk y t) by simp [hV_def, t],
        show (d⁻¹ • compTimeScaleHolderL hd_inv ha_inv hb_inv F) (slabMk y τ) =
          d⁻¹ * F (slabMk y t) by simp [t]]
      rw [show d⁻¹ * timeDerivL v (slabMk y t) - Δ (fun z ↦ v (slabMk z t)) y +
          d⁻¹ * Λ * v (slabMk y t) = d⁻¹ * (timeDerivL v (slabMk y t) -
            d * Δ (fun z ↦ v (slabMk z t)) y + Λ * v (slabMk y t)) by
        rw [mul_add, mul_sub, ← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul, mul_assoc], hp_v]
    refine ⟨?_, by rw [hcan_def]; exact hasSliceNeu_compTimeScale hd hab hdab rfl rfl _ hU_bc,
      fun F hv_pde p hp ↦ by
        rw [hcan_def]
        exact hpde_unscale hab hdab ha_inv hb_inv _ F (hU_pde_pres _ (hV_pde_of F hv_pde)) p hp,
      ?_, ?_⟩
    · intro p hp
      obtain ⟨y, t, rfl⟩ : ∃ y t, slabMk y t = p := ⟨_, _, slabMk_space_slabTime p⟩
      let τ : Icc (d * a) (d * b) := ⟨d * (t : ℝ), mul_le_mul_of_nonneg_left t.2.1 hd.le,
        mul_le_mul_of_nonneg_left t.2.2 hd.le⟩
      rw [space_slabMk] at hp
      rw [hcan_def, compTimeScaleParabolicC2_apply, slabTimeScale_slabMk,
        hU_eq (slabMk y τ) (by rwa [space_slabMk]), hV_def,
        compTimeScaleParabolicC2_apply, hpt_inv_t ha_inv hb_inv y t]
    · intro F w₀ hv_pde hw₀_bc hv_init B hB hB_v
      obtain ⟨F_sc, hFsc_def⟩ : ∃ x, x = d⁻¹ • compTimeScaleHolderL hd_inv ha_inv hb_inv F :=
        ⟨_, rfl⟩
      have hV_init : ∀ y ∈ closure Ω, V (slabMk y ⟨d * a, left_mem_Icc.mpr hdab.le⟩) = w₀ y :=
        fun y hy ↦ by
          rw [hV_def, compTimeScaleParabolicC2_apply,
            hpt_inv_t ha_inv hb_inv y ⟨a, left_mem_Icc.mpr hab.le⟩, hv_init y hy]
      have hV_dom : HasDomBound Ω V B := by rw [hV_def]; exact hdom_inv hab hdab ha_inv hb_inv hB_v
      have hV_pde_sc : HasUnitPDE Ω (d⁻¹ * Λ) V F_sc := by rw [hFsc_def]; exact hV_pde_of F hv_pde
      have hkc := hKC_bound (norm_nonneg F) (norm_nonneg w₀) hB
        (hU_bd F_sc w₀ hV_pde_sc hw₀_bc hV_init B hB hV_dom)
        (by rw [hFsc_def]; exact hFsc_le ha_inv hb_inv F)
      linarith only [hvcan_norm, hkc]
    · intro B hB hB_v
      have hval1 : ‖valueL (domainCanScaled hd can1 hab v hv_bc)‖ ≤ ‖valueL (can1 hdab V hV_bc)‖ :=
        (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun p ↦ by
          rw [hcan_def, valueL_apply, compTimeScaleParabolicC2_apply]
          exact (valueL (can1 hdab V hV_bc)).norm_coe_le_norm _
      have hprod1 : 1 ≤ K_fwd * (K_inv + 1) := one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (le_max_left 1 d)
          (Real.one_le_rpow (le_max_left 1 _) (by norm_num))) (by linarith only [hKinv_pos])
      have hCu_le_Csch : C_u ≤ C_sch := calc C_u = 1 * C_u := (one_mul C_u).symm
        _ ≤ (K_fwd * (K_inv + 1)) * C_u := mul_le_mul_of_nonneg_right hprod1 hCu_pos.le
        _ = C_sch := by dsimp only [C_sch, KC]; ring
      have hV_dom : HasDomBound Ω V B := by rw [hV_def]; exact hdom_inv hab hdab ha_inv hb_inv hB_v
      exact _root_.le_trans hval1 (_root_.le_trans (hU_val_bd B hB hV_dom)
        (mul_le_mul_of_nonneg_right hCu_le_Csch hB))
  · intro a b hab v₁ v₂ hv₁ hv₂ hv₁₂
    have hdab := mul_lt_mul_of_pos_left hab hd; have ha_inv := (inv_mul_cancel_left₀ hd.ne' a).symm
    have hb_inv := (inv_mul_cancel_left₀ hd.ne' b).symm
    obtain ⟨V₁, hV₁⟩ : ∃ x, x = compTimeScaleParabolicC2 hd_inv hdab hab ha_inv hb_inv v₁ :=
      ⟨_, rfl⟩
    obtain ⟨V₂, hV₂⟩ : ∃ x, x = compTimeScaleParabolicC2 hd_inv hdab hab ha_inv hb_inv v₂ :=
      ⟨_, rfl⟩
    obtain ⟨V₁₂, hV₁₂⟩ : ∃ x, x = compTimeScaleParabolicC2 hd_inv hdab hab ha_inv hb_inv (v₁ - v₂)
      := ⟨_, rfl⟩
    have hV_sub : V₁₂ = V₁ - V₂ := by ext q; simp [hV₁₂, hV₁, hV₂]
    have hbc₁ : HasSliceNeu Ω V₁ :=
      hV₁ ▸ hasSliceNeu_compTimeScale hd_inv hdab hab ha_inv hb_inv v₁ hv₁
    have hbc₂ : HasSliceNeu Ω V₂ :=
      hV₂ ▸ hasSliceNeu_compTimeScale hd_inv hdab hab ha_inv hb_inv v₂ hv₂
    have hbc₁₂' : HasSliceNeu Ω V₁₂ :=
      hV₁₂ ▸ hasSliceNeu_compTimeScale hd_inv hdab hab ha_inv hb_inv _ hv₁₂
    have hbc₁₂ : HasSliceNeu Ω (V₁ - V₂) := hV_sub ▸ hbc₁₂'
    have hc1 := (domainCanScaled_def hd can1 hab v₁ hv₁).trans
      (congrArg (compTimeScaleParabolicC2 hd hab hdab rfl rfl) (hcan_eq hV₁.symm _ hbc₁))
    have hc2 := (domainCanScaled_def hd can1 hab v₂ hv₂).trans
      (congrArg (compTimeScaleParabolicC2 hd hab hdab rfl rfl) (hcan_eq hV₂.symm _ hbc₂))
    have hc12 := (domainCanScaled_def hd can1 hab (v₁ - v₂) hv₁₂).trans
      (congrArg (compTimeScaleParabolicC2 hd hab hdab rfl rfl) (hcan_eq hV₁₂.symm _ hbc₁₂'))
    have hcan12 : can1 hdab V₁₂ hbc₁₂' = can1 hdab V₁ hbc₁ - can1 hdab V₂ hbc₂ :=
      (hcan_eq hV_sub hbc₁₂' hbc₁₂).trans (hCan1_sub hdab V₁ V₂ hbc₁ hbc₂ hbc₁₂)
    ext p; let q := slabTimeScale hd (rfl : d * a = d * a) (rfl : d * b = d * b) p
    have he1 := (congrArg (fun w ↦ w p) hc1).trans
      (compTimeScaleParabolicC2_apply hd hab hdab rfl rfl _ p)
    have he2 := (congrArg (fun w ↦ w p) hc2).trans
      (compTimeScaleParabolicC2_apply hd hab hdab rfl rfl _ p)
    have he12 := (congrArg (fun w ↦ w p) hc12).trans
      (compTimeScaleParabolicC2_apply hd hab hdab rfl rfl _ p)
    exact he12.trans ((congrArg (fun w ↦ w q) hcan12).trans ((ParabolicC2HolderSpace.sub_apply
      _ _ q).trans ((congrArg₂ (· - ·) he1.symm he2.symm).trans
        (ParabolicC2HolderSpace.sub_apply _ _ p).symm)))
  · intro a b hab v hv_bc t h0 x
    have hdab := mul_lt_mul_of_pos_left hab hd; have ha_inv := (inv_mul_cancel_left₀ hd.ne' a).symm
    have hb_inv := (inv_mul_cancel_left₀ hd.ne' b).symm
    obtain ⟨V, hV⟩ : ∃ x, x = compTimeScaleParabolicC2 hd_inv hdab hab ha_inv hb_inv v := ⟨_, rfl⟩
    have hV_bc : HasSliceNeu Ω V :=
      hV ▸ hasSliceNeu_compTimeScale hd_inv hdab hab ha_inv hb_inv v hv_bc
    let τ : Icc (d * a) (d * b) := ⟨d * (t : ℝ), mul_le_mul_of_nonneg_left t.2.1 hd.le,
      mul_le_mul_of_nonneg_left t.2.2 hd.le⟩
    have hc := (domainCanScaled_def hd can1 hab v hv_bc).trans
      (congrArg (compTimeScaleParabolicC2 hd hab hdab rfl rfl) (hcan_eq hV.symm _ hV_bc))
    refine ((congrArg (fun w ↦ w (slabMk x t)) hc).trans
      ((compTimeScaleParabolicC2_apply hd hab hdab rfl rfl _ (slabMk x t)).trans
        (congrArg (can1 hdab V hV_bc) (slabTimeScale_slabMk hd rfl rfl x t)))).trans
      (hCan1_zero hdab V hV_bc τ (fun y hy ↦ ?_) x)
    exact (congrArg (fun w ↦ w (slabMk y τ)) hV).trans
      ((compTimeScaleParabolicC2_apply hd_inv hdab hab ha_inv hb_inv v (slabMk y τ)).trans
        ((congrArg v (hpt_inv_t ha_inv hb_inv y t)).trans (h0 y hy)))
  · intro a b c hab hbc v₁ v₂ hv₁ hv₂ hval hdt
    have hdab := mul_lt_mul_of_pos_left hab hd; have hdbc := mul_lt_mul_of_pos_left hbc hd
    have ha_inv := (inv_mul_cancel_left₀ hd.ne' a).symm
    have hb_inv := (inv_mul_cancel_left₀ hd.ne' b).symm
    have hc_inv := (inv_mul_cancel_left₀ hd.ne' c).symm
    obtain ⟨V₁, hV₁⟩ : ∃ x, x = compTimeScaleParabolicC2 hd_inv hdab hab ha_inv hb_inv v₁ :=
      ⟨_, rfl⟩
    obtain ⟨V₂, hV₂⟩ : ∃ x, x = compTimeScaleParabolicC2 hd_inv hdbc hbc hb_inv hc_inv v₂ :=
      ⟨_, rfl⟩
    have hbc₁ : HasSliceNeu Ω V₁ :=
      hV₁ ▸ hasSliceNeu_compTimeScale hd_inv hdab hab ha_inv hb_inv v₁ hv₁
    have hbc₂ : HasSliceNeu Ω V₂ :=
      hV₂ ▸ hasSliceNeu_compTimeScale hd_inv hdbc hbc hb_inv hc_inv v₂ hv₂
    let bR : Icc a b := ⟨b, right_mem_Icc.mpr hab.le⟩
    let bL : Icc b c := ⟨b, left_mem_Icc.mpr hbc.le⟩
    let dbR : Icc (d * a) (d * b) := ⟨d * b, right_mem_Icc.mpr hdab.le⟩
    let dbL : Icc (d * b) (d * c) := ⟨d * b, left_mem_Icc.mpr hdbc.le⟩
    have hseam := hCan1_seam hdab hdbc V₁ V₂ hbc₁ hbc₂
      (fun y hy ↦ ((congrArg (fun w ↦ w (slabMk y dbR)) hV₁).trans
        ((compTimeScaleParabolicC2_apply hd_inv hdab hab ha_inv hb_inv v₁ _).trans
          (congrArg v₁ (hpt_inv_t ha_inv hb_inv y bR)))).trans
        ((hval y hy).trans (((congrArg (fun w ↦ w (slabMk y dbL)) hV₂).trans
          ((compTimeScaleParabolicC2_apply hd_inv hdbc hbc hb_inv hc_inv v₂ _).trans
            (congrArg v₂ (hpt_inv_t hb_inv hc_inv y bL)))).symm)))
      (fun y hy ↦ ((congrArg (fun w ↦ timeDerivL w (slabMk y dbR)) hV₁).trans
        ((timeDerivL_compTimeScaleParabolicC2 hd_inv hdab hab ha_inv hb_inv v₁ _).trans
          (congrArg (d⁻¹ * timeDerivL v₁ ·) (hpt_inv_t ha_inv hb_inv y bR)))).trans
        ((congrArg (d⁻¹ * ·) (hdt y hy)).trans
          (((congrArg (fun w ↦ timeDerivL w (slabMk y dbL)) hV₂).trans
            ((timeDerivL_compTimeScaleParabolicC2 hd_inv hdbc hbc hb_inv hc_inv v₂ _).trans
              (congrArg (d⁻¹ * timeDerivL v₂ ·) (hpt_inv_t hb_inv hc_inv y bL)))).symm)))
    have hc1 := (domainCanScaled_def hd can1 hab v₁ hv₁).trans
      (congrArg (compTimeScaleParabolicC2 hd hab hdab rfl rfl) (hcan_eq hV₁.symm _ hbc₁))
    have hc2 := (domainCanScaled_def hd can1 hbc v₂ hv₂).trans
      (congrArg (compTimeScaleParabolicC2 hd hbc hdbc rfl rfl) (hcan_eq hV₂.symm _ hbc₂))
    refine ⟨fun x ↦ ((congrArg (fun w ↦ w (slabMk x bR)) hc1).trans
        ((compTimeScaleParabolicC2_apply hd hab hdab rfl rfl _ _).trans
          (congrArg (can1 hdab V₁ hbc₁) (slabTimeScale_slabMk hd rfl rfl x bR)))).trans
      ((hseam.1 x).trans (((congrArg (fun w ↦ w (slabMk x bL)) hc2).trans
        ((compTimeScaleParabolicC2_apply hd hbc hdbc rfl rfl _ _).trans
          (congrArg (can1 hdbc V₂ hbc₂) (slabTimeScale_slabMk hd rfl rfl x bL)))).symm)),
      fun x ↦ ((congrArg (fun w ↦ timeDerivL w (slabMk x bR)) hc1).trans
        ((timeDerivL_compTimeScaleParabolicC2 hd hab hdab rfl rfl _ _).trans
          (congrArg (d * timeDerivL (can1 hdab V₁ hbc₁) ·)
            (slabTimeScale_slabMk hd rfl rfl x bR)))).trans
      ((congrArg (d * ·) (hseam.2 x)).trans
        (((congrArg (fun w ↦ timeDerivL w (slabMk x bL)) hc2).trans
          ((timeDerivL_compTimeScaleParabolicC2 hd hbc hdbc rfl rfl _ _).trans
            (congrArg (d * timeDerivL (can1 hdbc V₂ hbc₂) ·)
              (slabTimeScale_slabMk hd rfl rfl x bL)))).symm))⟩
private lemma lsmul_leibniz_zero {c v₂ d₁ w₁ d₂ v₀ : ℝ} (hd₁ : d₁ = 0) (hd₂ : d₂ = 0) :
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) c v₂ +
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) d₁ w₁ +
      ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) d₁ w₁ +
        (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) d₂ v₀) = c * v₂ := by
  subst hd₁; subst hd₂; simp
private lemma pde_cutoff_combine {dt_χv c dt_v dt_χ val_v d lap_χv lap_v Λ val_χv f_χ f : ℝ}
    (hdt : dt_χv = (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) c dt_v +
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) dt_χ val_v)
    (hlap : lap_χv = c * lap_v) (hval : val_χv = c * val_v)
    (hf : f_χ = c * f + dt_χ * val_v) (hp : dt_v - d * lap_v + Λ * val_v = f) :
    dt_χv - d * lap_χv + Λ * val_χv = f_χ := by
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] at hdt
  rw [hdt, hlap, hval, hf, ← hp]; ring
private lemma temporalCutoff_mul_pde {d Λ s b : ℝ} {hsb : s < b} (hα : (1 / 2 : ℝ≥0) ≤ 1)
    (χ v χv : ParC2Dom n hsb) (F F_χ : SlabHoldDom n s b)
    (hχv_def : χv = (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).compParabolicC2Holder₂
      hα χ v)
    (hFχ_def : F_χ = mulHolderL (valueHolderL hα χ) F +
      mulHolderL (timeDerivL χ) (valueHolderL hα v))
    (hfd1_p : ∀ q h, spatialFDerivL χ q h = 0)
    (hfd2_p : ∀ q h k, spatialSecondFDerivL χ q h k = 0)
    (hχv_eval : ∀ q : slab (E := EuclideanSpace ℝ (Fin n)) s b, χv q = χ q * v q)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) s b)
    (hp_v_raw : timeDerivL v p - d * Δ (fun z ↦ v (slabMk z (slabTime p)))
      (p : ParabolicSpaceTime _).space + Λ * v p = F p) :
    timeDerivL χv p - d * Δ (fun z ↦ χv (slabMk z (slabTime p)))
      (p : ParabolicSpaceTime _).space + Λ * χv p = F_χ p := by
  obtain ⟨y, t, rfl⟩ : ∃ y t, slabMk y t = p := ⟨_, _, slabMk_space_slabTime p⟩
  let p₀ := slabMk y t
  have hlap_v_pt : Δ (fun z ↦ v (slabMk z (slabTime p₀))) (p₀ : ParabolicSpaceTime _).space =
      Δ (fun z ↦ v (slabMk z t)) y :=
    congrArg₂ (fun (f : EuclideanSpace ℝ (Fin n) → ℝ) (pt : EuclideanSpace ℝ (Fin n)) ↦ Δ f pt)
      (funext fun z ↦ congrArg (fun τ ↦ v (slabMk z τ)) (slabTime_slabMk y t)) (space_slabMk y t)
  have hp_v : timeDerivL v p₀ - d * Δ (fun z ↦ v (slabMk z t)) y + Λ * v p₀ = F p₀ := by
    rw [← hlap_v_pt]; exact hp_v_raw
  have hlap_χv : Δ (fun z ↦ χv (slabMk z (slabTime p₀))) (p₀ : ParabolicSpaceTime _).space =
      χ p₀ * Δ (fun z ↦ v (slabMk z t)) y := by
    refine (congrArg₂ (fun (f : EuclideanSpace ℝ (Fin n) → ℝ)
        (pt : EuclideanSpace ℝ (Fin n)) ↦ Δ f pt)
      (funext fun z ↦ congrArg (fun τ ↦ χv (slabMk z τ)) (slabTime_slabMk y t))
      (space_slabMk y t)).trans ?_
    rw [laplacian_spatialSlice_eq_sum χv t y, laplacian_spatialSlice_eq_sum v t y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let e_i : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
    exact (congrArg (fun w ↦ spatialSecondFDerivL w p₀ e_i e_i) hχv_def).trans
      ((ContinuousLinearMap.spatialSecondFDerivL_compParabolicC2Holder₂
        (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) hα χ v p₀ e_i e_i).trans
        (lsmul_leibniz_zero (hfd1_p p₀ e_i) (hfd2_p p₀ e_i e_i)))
  have hdt_eq := (congrArg (fun w ↦ timeDerivL w p₀) hχv_def).trans
    (ContinuousLinearMap.timeDerivL_compParabolicC2Holder₂
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) hα χ v p₀)
  have hF1 : mulHolderL (valueHolderL hα χ) F p₀ = χ p₀ * F p₀ :=
    (mulHolderL_apply (valueHolderL hα χ) F p₀).trans
      (congrArg (· * F p₀) (valueHolderL_apply hα χ p₀))
  have hF2 : mulHolderL (timeDerivL χ) (valueHolderL hα v) p₀ = timeDerivL χ p₀ * v p₀ :=
    (mulHolderL_apply (timeDerivL χ) (valueHolderL hα v) p₀).trans
      (congrArg (timeDerivL χ p₀ * ·) (valueHolderL_apply hα v p₀))
  have hF_eq : F_χ p₀ = χ p₀ * F p₀ + timeDerivL χ p₀ * v p₀ :=
    (congrArg (fun g ↦ g p₀) hFχ_def).trans ((HolderSpace.add_apply (mulHolderL (valueHolderL hα χ)
      F) (mulHolderL (timeDerivL χ) (valueHolderL hα v)) p₀).trans (congrArg₂ (· + ·) hF1 hF2))
  exact pde_cutoff_combine hdt_eq hlap_χv (hχv_eval p₀) hF_eq hp_v
private lemma temporalCutoff_mul_props {Ω : Set (EuclideanSpace ℝ (Fin n))} {d Λ : ℝ}
    {s b σ : ℝ} (hsb : s < b) (hσ : 0 < σ) (hα : (1 / 2 : ℝ≥0) ≤ 1)
    (v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hsb)
    (F : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) s b) ℝ)
    {B : ℝ} (hv_bc : HasSliceNeu Ω v)
    (hv_pde : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) s b,
      (p : ParabolicSpaceTime _).space ∈ closure Ω → |v p| ≤ B ∧
        timeDerivL v p - d * Δ (fun z ↦ v (slabMk z (slabTime p)))
          (p : ParabolicSpaceTime _).space + Λ * v p = F p) :
    ∃ (χv : ParC2Dom n hsb) (F_χ : SlabHoldDom n s b),
      (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) s b,
        s + σ ≤ (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).time → χv p = v p) ∧
      ‖F_χ‖ ≤ 8 * (1 + σ⁻¹ + σ ^ (-(5 / 4 : ℝ))) * (‖F‖ + ‖valueHolderL hα v‖) ∧
      HasSliceNeu Ω χv ∧
      (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) s b,
        (p : ParabolicSpaceTime _).space ∈ closure Ω →
          timeDerivL χv p - d * Δ (fun z ↦ χv (slabMk z (slabTime p)))
            (p : ParabolicSpaceTime _).space + Λ * χv p = F_χ p) ∧
      (∀ y ∈ closure Ω, χv (slabMk y ⟨s, left_mem_Icc.mpr hsb.le⟩) = (0 : Ck2Dom n) y) ∧
      HasDomBound Ω χv B := by
  obtain ⟨χ, hχ_def⟩ : ∃ χ, χ = temporalHermiteCutoff (E := EuclideanSpace ℝ (Fin n)) hα hsb hσ :=
    ⟨_, rfl⟩
  obtain ⟨χv, hχv_def⟩ : ∃ w, w = (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ
      ).compParabolicC2Holder₂ hα χ v := ⟨_, rfl⟩
  obtain ⟨F_χ, hFχ_def⟩ : ∃ f : SlabHoldDom n s b,
      f = mulHolderL (valueHolderL hα χ) F +
        mulHolderL (timeDerivL χ) (valueHolderL hα v) := ⟨_, rfl⟩
  have hχ_val_norm : ‖valueHolderL hα χ‖ ≤ 1 + 3 / 2 * σ ^ (-(1 / 4 : ℝ)) := by
    rw [hχ_def, HolderSpace.norm_def, HolderSpace.coe_toBoundedContinuousFunction]
    have h1 : ‖(valueHolderL hα (temporalHermiteCutoff
        (E := EuclideanSpace ℝ (Fin n)) hα hsb hσ)).toBoundedContinuousFunction‖ ≤ 1 := by
      simpa using norm_valueL_temporalHermiteCutoff_le (E := EuclideanSpace ℝ (Fin n)) hα hsb hσ
    have h2 := nnHolderNorm_valueHolderL_temporalHermiteCutoff_le
      (E := EuclideanSpace ℝ (Fin n)) hα hsb hσ
    rw [show -((1 / 2 : ℝ≥0) : ℝ) / 2 = -(1 / 4 : ℝ) by norm_num] at h2; linarith only [h1, h2]
  have hχ_dt_norm : ‖timeDerivL χ‖ ≤ 3 / 2 * σ⁻¹ + 6 * σ ^ (-(5 / 4 : ℝ)) := by
    rw [hχ_def, HolderSpace.norm_def, HolderSpace.coe_toBoundedContinuousFunction]
    have h1 := norm_timeDerivL_temporalHermiteCutoff_le (E := EuclideanSpace ℝ (Fin n)) hα hsb hσ
    have h2 := nnHolderNorm_timeDerivL_temporalHermiteCutoff_le
      (E := EuclideanSpace ℝ (Fin n)) hα hsb hσ
    rw [show -(1 + ((1 / 2 : ℝ≥0) : ℝ) / 2) = -(5 / 4 : ℝ) by norm_num] at h2
    linarith only [h1, h2]
  have hσ_q : σ ^ (-(1 / 4 : ℝ)) ≤ 1 + σ ^ (-(5 / 4 : ℝ)) := by
    by_cases h1 : 1 ≤ σ
    · have hle1 : σ ^ (-(1 / 4 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg hσ.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow h1 (by norm_num))
      linarith only [hle1, Real.rpow_nonneg hσ.le (-(5 / 4 : ℝ))]
    · linarith only [Real.rpow_le_rpow_of_exponent_ge hσ (le_of_not_ge h1)
        (by norm_num : -(5 / 4 : ℝ) ≤ -(1 / 4 : ℝ))]
  have hfd1_p : ∀ q h, spatialFDerivL χ q h = 0 := fun q h ↦ by
    rw [hχ_def, spatialFDerivL_temporalHermiteCutoff]; rfl
  have hfd2_p : ∀ q h k, spatialSecondFDerivL χ q h k = 0 := fun q h k ↦ by
    rw [hχ_def, spatialSecondFDerivL_temporalHermiteCutoff]; rfl
  have hχv_eval : ∀ q : slab (E := EuclideanSpace ℝ (Fin n)) s b, χv q = χ q * v q := fun q ↦ by
    rw [hχv_def]; exact ContinuousLinearMap.compParabolicC2Holder₂_apply
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) hα χ v q
  refine ⟨χv, F_χ, fun p hp ↦ ?_, ?_, ?_, fun p hp ↦ temporalCutoff_mul_pde hα χ v χv F F_χ
      hχv_def hFχ_def hfd1_p hfd2_p hχv_eval p (hv_pde p hp).2,
    fun y _ ↦ by
      rw [hχv_eval, hχ_def, temporalHermiteCutoff_apply, time_slabMk, sub_self, zero_div,
        hermiteRamp_of_nonpos le_rfl, zero_mul, CkHolderSpace.coe_zero, Pi.zero_apply],
    fun p hp ↦ ?_⟩
  · rw [hχv_eval p, hχ_def, temporalHermiteCutoff_eq_one_of_add_le hα hsb hσ hp, one_mul]
  · have hc1 : 1 + 3 / 2 * σ ^ (-(1 / 4 : ℝ)) ≤ 8 * (1 + σ⁻¹ + σ ^ (-(5 / 4 : ℝ))) := by
      linarith only [hσ_q, inv_nonneg.mpr hσ.le, Real.rpow_nonneg hσ.le (-(5 / 4 : ℝ))]
    have hc2 : 3 / 2 * σ⁻¹ + 6 * σ ^ (-(5 / 4 : ℝ)) ≤ 8 * (1 + σ⁻¹ + σ ^ (-(5 / 4 : ℝ))) := by
      linarith only [inv_nonneg.mpr hσ.le, Real.rpow_nonneg hσ.le (-(5 / 4 : ℝ))]
    have h1 := _root_.le_trans (norm_mulHolderL_apply_le (valueHolderL hα χ) F)
      (mul_le_mul_of_nonneg_right (_root_.le_trans hχ_val_norm hc1) (norm_nonneg F))
    have h2 := _root_.le_trans (norm_mulHolderL_apply_le (timeDerivL χ) (valueHolderL hα v))
      (mul_le_mul_of_nonneg_right (_root_.le_trans hχ_dt_norm hc2)
        (norm_nonneg (valueHolderL hα v)))
    rw [congrArg Norm.norm hFχ_def, mul_add]
    exact _root_.le_trans (norm_add_le _ _) (add_le_add h1 h2)
  · intro t y hy ν hν
    rw [show (fun z ↦ χv (slabMk z t)) =
      fun z ↦ hermiteRamp (((t : ℝ) - s) / σ) * v (slabMk z t) from funext fun z ↦ by
        rw [hχv_eval, hχ_def, temporalHermiteCutoff_apply, time_slabMk]]
    have hd_c := (((v.contDiff_spatialSlice t).differentiable (by norm_num) y).hasFDerivAt
      ).const_mul (hermiteRamp (((t : ℝ) - s) / σ))
    have hgr : gradient (fun z ↦ hermiteRamp (((t : ℝ) - s) / σ) * v (slabMk z t)) y =
        hermiteRamp (((t : ℝ) - s) / σ) • gradient (fun z ↦ v (slabMk z t)) y := by
      change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ _ y) = _; rw [hd_c.fderiv, map_smul]; rfl
    rw [hgr, real_inner_smul_left, hv_bc t y hy ν hν, mul_zero]
  · have hm := temporalHermiteCutoff_mem_Icc (E := EuclideanSpace ℝ (Fin n)) hα hsb hσ p
    rw [hχv_eval p, hχ_def, abs_mul, abs_of_nonneg hm.1]
    exact _root_.le_trans (mul_le_mul hm.2 (hv_pde p hp).1 (abs_nonneg _) zero_le_one)
      (by rw [one_mul])
/-- **Positive-time temporal-cutoff Schauder bound on smooth bounded domains**. -/
theorem exists_domainNeumann_cutoff_schauder (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω) {d : ℝ} (hd : 0 < d)
    (Λ : ℝ) :
    ∃ C_cut : ℝ, 0 < C_cut ∧ ∀ {s r b : ℝ} (hsr : s < r) (hrb : r < b)
        (v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ (hsr.trans hrb))
        (F : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) s b) ℝ) {B : ℝ},
        0 ≤ B → (∀ t : Icc s b, ∀ y ∈ frontier Ω, ∀ ν, HasInwardUnitNormalAt Ω ν y →
          inner ℝ (gradient (fun z ↦ v (slabMk z t)) y) ν = 0) →
        (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) s b,
          (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space ∈ closure Ω → |v p| ≤ B ∧
            timeDerivL v p - d * Δ (fun z ↦ v (slabMk z (slabTime p)))
              (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space + Λ * v p = F p) →
        ∃ v_r : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hrb,
          (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) r b,
            (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space ∈ closure Ω →
              v_r p = restrictL hsr.le le_rfl hrb v p) ∧
          (∀ t : Icc r b, ∀ y ∈ frontier Ω, ∀ ν, HasInwardUnitNormalAt Ω ν y →
            inner ℝ (gradient (fun z ↦ v_r (slabMk z t)) y) ν = 0) ∧
          ‖v_r‖ ≤ C_cut * (1 + (r - s)⁻¹ + (r - s) ^ (-(5 / 4 : ℝ))) *
            (‖F‖ + ‖valueHolderL (by norm_num) v‖ + B) := by
  obtain ⟨C_sch, can, hCsch_pos, -, hCan, -, -, -⟩ :=
    exists_domainNeumann_canonical_schauder hn hΩ hd Λ
  refine ⟨8 * C_sch, by positivity, fun {s r b} hsr hrb v F {B} hB hv_bc hv_pde ↦ ?_⟩
  have hsb : s < b := hsr.trans hrb; have hα : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  have hσ : 0 < r - s := sub_pos.mpr hsr
  obtain ⟨χv, F_χ, hχv_one, hFχ_norm, hχv_bc, hχv_pde, hχv_init, hχv_bdd⟩ :=
    temporalCutoff_mul_props hsb hσ hα v F hv_bc hv_pde
  have h0_bc : ∀ y ∈ frontier Ω, ∀ ν, HasInwardUnitNormalAt Ω ν y →
      inner ℝ (gradient (⇑(0 : Ck2Dom n)) y) ν = 0 := fun y _ ν _ ↦ by
    rw [CkHolderSpace.coe_zero]; simp [gradient]
  obtain ⟨hw_eq, hw_bc, -, hw_bd, -⟩ := hCan hsb χv hχv_bc
  have hvr_norm_le := norm_restrictL_apply_le (ha := hsr.le) (hb := le_rfl) (hab' := hrb)
    (can hsb χv hχv_bc)
  refine ⟨restrictL hsr.le le_rfl hrb (can hsb χv hχv_bc), fun p hp ↦ ?_, fun t y hy ν hν ↦ ?_, ?_⟩
  · rw [restrictL_apply, hw_eq _ (by simpa using hp), restrictL_apply]
    exact hχv_one _ (by
      change s + (r - s) ≤ (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).time
      linarith only [(mem_slab.mp p.2).1])
  · let t' : Icc s b := ⟨(t : ℝ), hsr.le.trans t.2.1, t.2.2⟩
    rw [show (fun z ↦ restrictL hsr.le le_rfl hrb (can hsb χv hχv_bc) (slabMk z t)) =
      fun z ↦ can hsb χv hχv_bc (slabMk z t') from funext fun z ↦
        (restrictL_apply (ha := hsr.le) (hb := le_rfl) (hab' := hrb) _ _).trans
          (congrArg (can hsb χv hχv_bc) (Subtype.ext (ParabolicSpaceTime.ext
            (by simp [space_slabMk]) (by simp [t']))))]
    exact hw_bc t' y hy ν hν
  · set K_σ : ℝ := 1 + (r - s)⁻¹ + (r - s) ^ (-(5 / 4 : ℝ))
    have h8 : (1 : ℝ) ≤ 8 * K_σ := by
      linarith only [inv_nonneg.mpr hσ.le, Real.rpow_nonneg hσ.le (-(5 / 4 : ℝ))]
    have h1 := hw_bd F_χ 0 hχv_pde h0_bc hχv_init B hB hχv_bdd; rw [norm_zero, add_zero] at h1
    have hB_le : B ≤ 8 * K_σ * B := by simpa only [one_mul] using mul_le_mul_of_nonneg_right h8 hB
    have h2 : C_sch * (‖F_χ‖ + B) ≤ 8 * C_sch * K_σ * (‖F‖ + ‖valueHolderL hα v‖ + B) := by
      rw [show 8 * C_sch * K_σ * (‖F‖ + ‖valueHolderL hα v‖ + B) =
        C_sch * (8 * K_σ * (‖F‖ + ‖valueHolderL hα v‖) + 8 * K_σ * B) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith only [hFχ_norm, hB_le]) hCsch_pos.le
    exact _root_.le_trans hvr_norm_le (_root_.le_trans h1 h2)
end DomainLinearSolver
end PaperLib.Analysis.PDE
end
