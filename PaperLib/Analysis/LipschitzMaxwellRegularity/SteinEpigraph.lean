module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.SteinKernel
public import PaperLib.Analysis.Sobolev.SteinDistance
public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.WeakDerivative
public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.SobolevGraph

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Stein's Universal Epigraph Extension Operator: Geometry, $L^2$ Stability, and Smooth $H^k$ Bounds

This module constructs Stein's universal epigraph extension operator `steinEpigraphExt φ M N` on
the three-dimensional Lipschitz epigraph `epigraph3 φ = {x ∈ ℝ³ | φ(x') < x₂}` and establishes:

1. **Graph nullity and reflection Jacobian**: `volume_graph3_eq_zero`, mapping of `hypograph3 φ`
   into `epigraph3 φ`, injectivity, Jacobian lower bound `|det D T_t(x)| ≥ 1` for `t ≥ 1`, and
   the pullback integral bound `∫⁻_{hypograph3 φ} g (T_t x) ≤ ∫⁻_{epigraph3 φ} g y`.
2. **Global $L^2$ stability and a.e. linearity**: `steinEpigraphExt_l2_bound`,
   `steinEpigraphExt_congr_ae`, `steinEpigraphExt_add_ae`, and `steinEpigraphExt_smul` for all
   `f ∈ L²(epigraph3 φ)`.
3. **Helper lemmas for downstream smooth and fractional regularity**: Fréchet derivative of
   `steinReflectMap`, $L^2$-pullback measurability and integrability on `hypograph3 φ × [1, 2]`,
   and the split epigraph/hypograph $L^2$ norm bound.
-/

public section

noncomputable section

open Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal

namespace MeasureTheory

section SteinEpigraphOperator

private abbrev Euclid2 := EuclideanSpace ℝ (Fin 2)

private theorem lipschitzWith_of_profile {φ : Euclid2 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) : LipschitzWith M.toNNReal φ :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal M hM]
    exact hφ a b

private theorem tangentialCoord_eq (y : Euclid3) :
    PaperLib.Analysis.Sobolev.tangentialCoord y = tangentialCoord y := by
  ext i
  rw [tangentialCoord_apply]
  rfl

private theorem hypograph_eq (φ : Euclid2 → ℝ) :
    PaperLib.Analysis.Sobolev.hypograph φ = hypograph3 φ := by
  ext y
  rw [mem_hypograph3, ← tangentialCoord_eq y]
  rfl

private theorem partialDerivReal_eq (j : Fin 3) (f : Euclid3 → ℝ) (x : Euclid3) :
    partialDerivReal j f x = PaperLib.Analysis.Sobolev.coordPartialDeriv j f x := by
  rw [partialDerivReal_apply]
  rfl

private abbrev steinRegDist' (φ : Euclid2 → ℝ) (M : ℝ) (y : Euclid3) : ℝ :=
  PaperLib.Analysis.Sobolev.steinRegDist φ M.toNNReal y

private theorem steinRegDist'_pos {φ : Euclid2 → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) {y : Euclid3} (hy : y ∈ hypograph3 φ) :
    0 < steinRegDist' φ M y :=
  PaperLib.Analysis.Sobolev.steinRegDist_pos (lipschitzWith_of_profile hM.le hφ)
    ((hypograph_eq φ).symm ▸ hy)

private theorem two_mul_sub_le_steinRegDist' {φ : Euclid2 → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) {y : Euclid3} (hy : y ∈ hypograph3 φ) :
    2 * (φ (tangentialCoord y) - y 2) ≤ steinRegDist' φ M y := by
  have h := PaperLib.Analysis.Sobolev.two_mul_sub_le_steinRegDist
    (lipschitzWith_of_profile hM.le hφ) ((hypograph_eq φ).symm ▸ hy)
  simpa [steinRegDist', tangentialCoord_eq] using h

private theorem contDiffOn_steinRegDist' {φ : Euclid2 → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) :
    ContDiffOn ℝ ∞ (steinRegDist' φ M) (hypograph3 φ) := by
  rw [← hypograph_eq φ]
  exact PaperLib.Analysis.Sobolev.contDiffOn_steinRegDist (lipschitzWith_of_profile hM.le hφ)

private theorem partialDerivReal_two_steinRegDist'_le {φ : Euclid2 → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) {y : Euclid3} (hy : y ∈ hypograph3 φ) :
    partialDerivReal 2 (steinRegDist' φ M) y ≤ -2 := by
  rw [partialDerivReal_eq]
  exact PaperLib.Analysis.Sobolev.coordPartialDeriv_last_steinRegDist_le
    (lipschitzWith_of_profile hM.le hφ) ((hypograph_eq φ).symm ▸ hy)

/-- Stein's vertical reflection map `T_t(x) = x + (t * δ*(x)) • e₂` sending `hypograph3 φ` into
`epigraph3 φ` for every `t ≥ 1`. -/
def steinReflectMap (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (M t : ℝ) (x : Euclid3) : Euclid3 :=
  x + (t * PaperLib.Analysis.Sobolev.steinRegDist φ M.toNNReal x) • EuclideanSpace.single 2 1

/-- Unfolding of `steinReflectMap`. -/
theorem steinReflectMap_def (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (M t : ℝ) (x : Euclid3) :
    steinReflectMap φ M t x =
      x + (t * PaperLib.Analysis.Sobolev.steinRegDist φ M.toNNReal x) •
        EuclideanSpace.single 2 1 := by rfl

/-- At `t = 0`, `steinReflectMap` is the identity. -/
@[simp] theorem steinReflectMap_zero (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (M : ℝ) (x : Euclid3) :
    steinReflectMap φ M 0 x = x := by
  simp [steinReflectMap]

/-- `steinReflectMap` preserves tangential coordinates. -/
@[simp] theorem tangentialCoord_steinReflectMap (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (M t : ℝ)
    (x : Euclid3) :
    tangentialCoord (steinReflectMap φ M t x) = tangentialCoord x := by
  ext i
  fin_cases i <;> simp [steinReflectMap]

/-- Vertical coordinate of `steinReflectMap`. -/
@[simp] theorem steinReflectMap_apply_two (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (M t : ℝ)
    (x : Euclid3) :
    steinReflectMap φ M t x 2 =
      x 2 + t * PaperLib.Analysis.Sobolev.steinRegDist φ M.toNNReal x := by
  simp [steinReflectMap]

/-- Stein's universal epigraph extension operator for an `M`-Lipschitz profile `φ : ℝ² → ℝ`
and moment-vanishing order `N : ℕ`. -/
def steinEpigraphExt (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (M : ℝ) (N : ℕ)
    (u : Euclid3 → ℝ) (x : Euclid3) : ℝ :=
  if φ (tangentialCoord x) ≤ x 2 then u x
  else ∫ t : ℝ, u (steinReflectMap φ M t x) * steinMomentKernel N t

/-- Unfolding of `steinEpigraphExt`. -/
theorem steinEpigraphExt_def (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (M : ℝ) (N : ℕ)
    (u : Euclid3 → ℝ) (x : Euclid3) :
    steinEpigraphExt φ M N u x =
      if φ (tangentialCoord x) ≤ x 2 then u x
      else ∫ t : ℝ, u (steinReflectMap φ M t x) * steinMomentKernel N t := by rfl

/-- Evaluation of `steinEpigraphExt` on `{x | φ(x') ≤ x₂}`. -/
theorem steinEpigraphExt_of_le (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (M : ℝ) (N : ℕ)
    (u : Euclid3 → ℝ) {x : Euclid3} (hx : φ (tangentialCoord x) ≤ x 2) :
    steinEpigraphExt φ M N u x = u x := by
  simp only [steinEpigraphExt, hx, ↓reduceIte]

/-- Evaluation of `steinEpigraphExt` on `epigraph3 φ`. -/
theorem steinEpigraphExt_of_mem_epigraph3 (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (M : ℝ) (N : ℕ)
    (u : Euclid3 → ℝ) {x : Euclid3} (hx : x ∈ epigraph3 φ) :
    steinEpigraphExt φ M N u x = u x :=
  steinEpigraphExt_of_le φ M N u (mem_epigraph3.mp hx).le

/-- Evaluation of `steinEpigraphExt` on `hypograph3 φ`. -/
theorem steinEpigraphExt_of_mem_hypograph3 (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (M : ℝ) (N : ℕ)
    (u : Euclid3 → ℝ) {x : Euclid3} (hx : x ∈ hypograph3 φ) :
    steinEpigraphExt φ M N u x =
      ∫ t : ℝ, u (steinReflectMap φ M t x) * steinMomentKernel N t := by
  simp only [steinEpigraphExt, not_le.mpr (mem_hypograph3.mp hx), ↓reduceIte]

/-- Pointwise scalar homogeneity of `steinEpigraphExt`. -/
theorem steinEpigraphExt_smul (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (M : ℝ) (N : ℕ)
    (c : ℝ) (u : Euclid3 → ℝ) :
    steinEpigraphExt φ M N (c • u) = c • steinEpigraphExt φ M N u := by
  ext x
  by_cases hx : φ (tangentialCoord x) ≤ x 2
  · simp [steinEpigraphExt_of_le φ M N _ hx]
  · simp only [steinEpigraphExt, hx, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
    rw [← integral_const_mul]
    congr 1; ext t; ring

/-! ### Graph nullity and reflection Jacobian -/

/-- The graph `{x ∈ ℝ³ | x₂ = φ(x')}` of any continuous profile `φ : ℝ² → ℝ` has Lebesgue
measure zero. -/
theorem volume_graph3_eq_zero {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : Continuous φ) :
    volume {x : Euclid3 | x 2 = φ (tangentialCoord x)} = 0 := by
  let G : Set Euclid3 := {x : Euclid3 | x 2 = φ (tangentialCoord x)}
  have hGclosed : IsClosed G :=
    isClosed_eq ((EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ).continuous)
      (hφ.comp cont_steinTangCoord3)
  let e₁ := PiLp.volume_preserving_toLp (Fin 3)
  let e₂ := volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2
  let G' : Set (ℝ × (Fin 2 → ℝ)) := {p | p.1 = φ (WithLp.toLp 2 p.2)}
  have hG'closed : IsClosed G' :=
    isClosed_eq continuous_fst
      (hφ.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp continuous_snd))
  have hpre : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2) ⁻¹' G' =
      (@WithLp.toLp 2 (Fin 3 → ℝ)) ⁻¹' G := by
    ext v
    simp only [mem_preimage, G, G', mem_ofPred_eq, MeasurableEquiv.piFinSuccAbove_apply]
    have htan : tangentialCoord (WithLp.toLp 2 v) =
        WithLp.toLp 2 (Fin.removeNth (2 : Fin 3) v) := by
      ext i; fin_cases i <;> simp [Fin.removeNth, Fin.succAbove]
    rw [htan]
    rfl
  calc volume G
      = volume ((@WithLp.toLp 2 (Fin 3 → ℝ)) ⁻¹' G) :=
          (e₁.measure_preimage hGclosed.measurableSet.nullMeasurableSet).symm
    _ = volume ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2) ⁻¹' G') := by rw [hpre]
    _ = (volume.prod volume) G' :=
          e₂.measure_preimage hG'closed.measurableSet.nullMeasurableSet
    _ = ∫⁻ y' : Fin 2 → ℝ, volume ((fun t : ℝ ↦ (t, y')) ⁻¹' G') ∂volume :=
          Measure.prod_apply_symm hG'closed.measurableSet
    _ = ∫⁻ _ : Fin 2 → ℝ, (0 : ℝ≥0∞) ∂volume := by
          refine lintegral_congr fun y' ↦ ?_
          have hsec : ((fun t : ℝ ↦ (t, y')) ⁻¹' G') = {φ (WithLp.toLp 2 y')} := by
            ext t; simp [G']
          rw [hsec, measure_singleton]
    _ = 0 := by simp

/-- For `t ≥ 1`, `steinReflectMap φ M t` maps `hypograph3 φ` into `epigraph3 φ`. -/
theorem steinReflectMap_mem_epigraph3 {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {M t : ℝ}
    (hM : 0 < M) (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) (ht : 1 ≤ t)
    {x : Euclid3} (hx : x ∈ hypograph3 φ) :
    steinReflectMap φ M t x ∈ epigraph3 φ := by
  rw [mem_epigraph3, tangentialCoord_steinReflectMap, steinReflectMap_apply_two]
  have hlt : x 2 < φ (tangentialCoord x) := mem_hypograph3.mp hx
  have hδpos : 0 < steinRegDist' φ M x := steinRegDist'_pos hM hφ hx
  have h2 : 2 * (φ (tangentialCoord x) - x 2) ≤ steinRegDist' φ M x :=
    two_mul_sub_le_steinRegDist' hM hφ hx
  change x 2 + t * steinRegDist' φ M x > φ (tangentialCoord x)
  nlinarith

/-- Fréchet derivative of `steinReflectMap φ M t` on `hypograph3 φ`. -/
theorem hasFDerivAt_steinReflectMap {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {M t : ℝ} (hM : 0 < M)
    (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) {x : Euclid3} (hx : x ∈ hypograph3 φ) :
    HasFDerivAt (steinReflectMap φ M t)
      (ContinuousLinearMap.id ℝ Euclid3 +
        (t • fderiv ℝ (fun z ↦ PaperLib.Analysis.Sobolev.steinRegDist φ M.toNNReal z) x).smulRight
          (EuclideanSpace.single 2 1)) x := by
  have hφc := continuous_of_lipschitz_profile hM.le hφ
  have hcd := (contDiffOn_steinRegDist' hM hφ).contDiffAt
    ((isOpen_hypograph3 hφc).mem_nhds hx)
  have hδ : HasFDerivAt (steinRegDist' φ M) (fderiv ℝ (steinRegDist' φ M) x) x :=
    (hcd.differentiableAt (by simp)).hasFDerivAt
  have hsc : HasFDerivAt (fun y : Euclid3 ↦ t * steinRegDist' φ M y)
      (t • fderiv ℝ (steinRegDist' φ M) x) x := hδ.const_mul t
  have hsmul : HasFDerivAt
      (fun y : Euclid3 ↦ (t * steinRegDist' φ M y) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      ((t • fderiv ℝ (steinRegDist' φ M) x).smulRight (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
      x :=
    hsc.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  have heq : steinReflectMap φ M t =
      fun y : Euclid3 ↦
        y + (t * steinRegDist' φ M y) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) :=
    rfl
  rw [heq]
  exact (hasFDerivAt_id x).fun_add hsmul

private theorem det_fderiv_steinReflectMap {φ : Euclid2 → ℝ} {M t : ℝ} (x : Euclid3) :
    ((ContinuousLinearMap.id ℝ Euclid3 +
      (t • fderiv ℝ (steinRegDist' φ M) x).smulRight (EuclideanSpace.single 2 1) :
        Euclid3 →L[ℝ] Euclid3) : Euclid3 →ₗ[ℝ] Euclid3).det =
      1 + t * partialDerivReal 2 (steinRegDist' φ M) x := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let A : Euclid3 →ₗ[ℝ] Euclid3 :=
    (ContinuousLinearMap.id ℝ Euclid3 +
      (t • fderiv ℝ (steinRegDist' φ M) x).smulRight (EuclideanSpace.single 2 1) :
        Euclid3 →L[ℝ] Euclid3)
  rw [← LinearMap.det_toMatrix b A, Matrix.det_fin_three]
  have hmentry : ∀ i j : Fin 3,
      LinearMap.toMatrix b b A i j =
        (if i = j then (1 : ℝ) else 0) +
          (if i = 2 then t * partialDerivReal j (steinRegDist' φ M) x else 0) := by
    intro i j
    have hbj : b j = EuclideanSpace.single j 1 := by
      ext k; simp [b, EuclideanSpace.basisFun_apply]
    rw [LinearMap.toMatrix_apply]
    have hrepr : ∀ v : Euclid3, (b.repr v) i = v i := fun v ↦ by
      simp [b]
    rw [hrepr, hbj]
    simp only [A, ContinuousLinearMap.coe_coe, _root_.add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, _root_.smul_apply, smul_eq_mul, PiLp.add_apply,
      PiLp.smul_apply, EuclideanSpace.single, partialDerivReal_apply]
    by_cases hij : i = j <;> by_cases hi2 : i = 2 <;> simp [hij, hi2]
  simp only [hmentry]
  norm_num

private theorem injOn_steinReflectMap {φ : Euclid2 → ℝ} {M t : ℝ} (hM : 0 < M)
    (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) (ht : 1 ≤ t) :
    InjOn (steinReflectMap φ M t) (hypograph3 φ) := by
  intro x hx y hy hxy
  have htan : tangentialCoord x = tangentialCoord y := by
    simpa [tangentialCoord_steinReflectMap] using congrArg tangentialCoord hxy
  let p : Euclid2 := tangentialCoord x
  let g : ℝ → ℝ := fun z ↦ z + t * steinRegDist' φ M (euclideanSplitJoin p z)
  have hg_deriv : ∀ z ∈ Iio (φ p),
      HasDerivAt g (1 + t * partialDerivReal 2 (steinRegDist' φ M) (euclideanSplitJoin p z)) z := by
    intro z hz
    have hw : euclideanSplitJoin p z ∈ hypograph3 φ := by
      rw [mem_hypograph3, tangentialCoord_euclideanSplitJoin]
      simpa [euclideanSplitJoin_apply] using hz
    have hline : HasDerivAt (fun s : ℝ ↦ euclideanSplitJoin p s)
        (EuclideanSpace.single (2 : Fin 3) 1) z := by
      have heq : (fun s : ℝ ↦ euclideanSplitJoin p s) =
          fun s ↦ euclideanSplitJoin p 0 + s • EuclideanSpace.single (2 : Fin 3) 1 := by
        ext s i; fin_cases i <;> simp [euclideanSplitJoin_apply]
      rw [heq]
      simpa using ((hasDerivAt_id z).smul_const (EuclideanSpace.single (2 : Fin 3) 1)).const_add
        (euclideanSplitJoin p 0)
    have hφc := continuous_of_lipschitz_profile hM.le hφ
    have hδ := ((contDiffOn_steinRegDist' hM hφ).contDiffAt
      ((isOpen_hypograph3 hφc).mem_nhds hw)).differentiableAt (by simp) |>.hasFDerivAt
    have hcomp := hδ.comp_hasDerivAt z hline
    simpa [g, partialDerivReal_apply] using (hasDerivAt_id z).fun_add (hcomp.const_mul t)
  have hg_anti : StrictAntiOn g (Iio (φ p)) := by
    refine strictAntiOn_of_deriv_neg (convex_Iio (φ p))
      (fun z hz ↦ (hg_deriv z hz).continuousAt.continuousWithinAt) fun z hz ↦ ?_
    rw [interior_Iio] at hz
    rw [(hg_deriv z hz).deriv]
    have hw : euclideanSplitJoin p z ∈ hypograph3 φ := by
      rw [mem_hypograph3, tangentialCoord_euclideanSplitJoin]
      simpa [euclideanSplitJoin_apply] using hz
    have hle := partialDerivReal_two_steinRegDist'_le hM hφ hw
    nlinarith
  have hx_eq : euclideanSplitJoin p (x 2) = x := by
    ext i; fin_cases i <;> simp [p, euclideanSplitJoin_apply]
  have hy_eq : euclideanSplitJoin p (y 2) = y := by
    ext i; fin_cases i <;> simp [p, htan, euclideanSplitJoin_apply]
  have hg_eq : g (x 2) = g (y 2) := by
    have h2 := congrArg (fun v : Euclid3 ↦ v 2) hxy
    simpa [g, steinRegDist', hx_eq, hy_eq] using h2
  have hx2 : x 2 ∈ Iio (φ p) := mem_hypograph3.mp hx
  have hy2 : y 2 ∈ Iio (φ p) := by simpa [p, htan] using mem_hypograph3.mp hy
  have hz_eq : x 2 = y 2 := hg_anti.injOn hx2 hy2 hg_eq
  rw [← hx_eq, ← hy_eq, hz_eq]

/-- Pullback `lintegral` bound `∫⁻_{hypograph3 φ} g(T_t x) ≤ ∫⁻_{epigraph3 φ} g y` for `t ≥ 1`. -/
theorem setLIntegral_comp_steinReflectMap_le {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {M t : ℝ}
    (hM : 0 < M) (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) (ht : 1 ≤ t)
    (g : Euclid3 → ℝ≥0∞) :
    ∫⁻ x in hypograph3 φ, g (steinReflectMap φ M t x) ∂volume ≤
      ∫⁻ y in epigraph3 φ, g y ∂volume := by
  have hφc := continuous_of_lipschitz_profile hM.le hφ
  have hhypMeas : MeasurableSet (hypograph3 φ) := (isOpen_hypograph3 hφc).measurableSet
  let f' : Euclid3 → Euclid3 →L[ℝ] Euclid3 := fun x ↦
    ContinuousLinearMap.id ℝ Euclid3 +
      (t • fderiv ℝ (steinRegDist' φ M) x).smulRight (EuclideanSpace.single 2 1)
  have hf' : ∀ x ∈ hypograph3 φ, HasFDerivWithinAt (steinReflectMap φ M t) (f' x)
      (hypograph3 φ) x :=
    fun x hx ↦ (hasFDerivAt_steinReflectMap hM hφ hx).hasFDerivWithinAt
  have hchg := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hhypMeas hf'
    (injOn_steinReflectMap hM hφ ht) g
  have hsub : steinReflectMap φ M t '' hypograph3 φ ⊆ epigraph3 φ := by
    rintro _ ⟨x, hx, rfl⟩; exact steinReflectMap_mem_epigraph3 hM hφ ht hx
  calc ∫⁻ x in hypograph3 φ, g (steinReflectMap φ M t x) ∂volume
      ≤ ∫⁻ x in hypograph3 φ,
          ENNReal.ofReal |(f' x : Euclid3 →ₗ[ℝ] Euclid3).det| *
            g (steinReflectMap φ M t x) ∂volume := by
        refine setLIntegral_mono' hhypMeas fun x hx ↦ ?_
        have hdet : 1 ≤ |(f' x : Euclid3 →ₗ[ℝ] Euclid3).det| := by
          rw [det_fderiv_steinReflectMap]
          have hle := partialDerivReal_two_steinRegDist'_le hM hφ hx
          rw [abs_of_neg (by nlinarith)]; nlinarith
        have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal |(f' x : Euclid3 →ₗ[ℝ] Euclid3).det| := by
          simpa using ENNReal.ofReal_le_ofReal hdet
        simpa [one_mul] using mul_le_mul_left h1 (g (steinReflectMap φ M t x))
    _ = ∫⁻ y in steinReflectMap φ M t '' hypograph3 φ, g y ∂volume := hchg.symm
    _ ≤ ∫⁻ y in epigraph3 φ, g y ∂volume := lintegral_mono_set hsub

/-! ### Global $L^2$ stability and a.e. linearity of `steinEpigraphExt` -/

/-- Cauchy--Schwarz variance inequality on `[1, 2]`. -/
theorem sq_integral_abs_le_integral_sq_Icc {g : ℝ → ℝ}
    (hg : IntegrableOn (fun t ↦ (g t) ^ 2) (Icc (1 : ℝ) 2) volume)
    (hga : IntegrableOn (fun t ↦ |g t|) (Icc (1 : ℝ) 2) volume) :
    (∫ t in Icc (1 : ℝ) 2, |g t|) ^ 2 ≤ ∫ t in Icc (1 : ℝ) 2, (g t) ^ 2 := by
  let c : ℝ := ∫ t in Icc (1 : ℝ) 2, |g t|
  have hvol : (volume (Icc (1 : ℝ) 2)).toReal = 1 := by
    rw [Real.volume_Icc]; norm_num
  have hconst : IntegrableOn (fun _ : ℝ ↦ c ^ 2) (Icc (1 : ℝ) 2) volume :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hmid : IntegrableOn (fun t : ℝ ↦ 2 * c * |g t|) (Icc (1 : ℝ) 2) volume :=
    hga.const_mul (2 * c)
  have hnn : 0 ≤ ∫ t in Icc (1 : ℝ) 2, (|g t| - c) ^ 2 :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
  have hexp : (fun t : ℝ ↦ (|g t| - c) ^ 2) =
      fun t ↦ (g t) ^ 2 - 2 * c * |g t| + c ^ 2 := by
    ext t; rw [sub_sq, sq_abs]; ring
  rw [hexp, integral_add (hg.fun_sub hmid) hconst, integral_sub hg hmid,
    integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real_def, hvol, one_mul] at hnn
  linarith

/-- Uniform supremum bound for `steinMomentKernel N`. -/
theorem exists_bound_steinMomentKernel (N : ℕ) :
    ∃ Mψ ≥ 0, ∀ t : ℝ, |steinMomentKernel N t| ≤ Mψ := by
  obtain ⟨Mψ, hMψ⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (contDiff_steinMomentKernel N).continuous.continuousOn
  refine ⟨max Mψ 0, le_max_right _ _, fun t ↦ ?_⟩
  by_cases ht : t ∈ Icc (1 : ℝ) 2
  · have hbt : |steinMomentKernel N t| ≤ Mψ := by simpa [Real.norm_eq_abs] using hMψ t ht
    exact hbt.trans (le_max_left _ _)
  · have h0 : steinMomentKernel N t = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦
        ht (Ioo_subset_Icc_self (tsupport_steinMomentKernel_subset N hm))
    simp [h0]

/-- Product a.e. strong measurability of `(x, t) ↦ f (T_t x)` on `hypograph3 φ × [1, 2]`. -/
theorem aestronglyMeasurable_comp_steinReflectMap_prod {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    (hM : 0 < M) (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) {f : Euclid3 → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (epigraph3 φ))) :
    AEStronglyMeasurable (fun p : Euclid3 × ℝ ↦ f (steinReflectMap φ M p.2 p.1))
      ((volume.restrict (hypograph3 φ)).prod (volume.restrict (Icc (1 : ℝ) 2))) := by
  have hφc := continuous_of_lipschitz_profile hM.le hφ
  have hhypOpen := isOpen_hypograph3 hφc
  let f₀ : Euclid3 → ℝ := hf.mk f
  have hf₀_meas : Measurable f₀ := hf.stronglyMeasurable_mk.measurable
  have hnull : volume ({y ∈ epigraph3 φ | f y ≠ f₀ y}) = 0 := by
    have hae := hf.ae_eq_mk
    rw [EventuallyEq, ae_restrict_iff' (isOpen_epigraph3 hφc).measurableSet] at hae
    convert ae_iff.mp hae using 2
    ext y; simp [f₀, not_imp]
  obtain ⟨Nset, hNsub, hNmeas, hNzero⟩ := exists_measurable_superset_of_null hnull
  let Φ : Euclid3 × ℝ → Euclid3 := fun p ↦ steinReflectMap φ M p.2 p.1
  have hΦcont : ContinuousOn Φ (hypograph3 φ ×ˢ Icc (1 : ℝ) 2) := by
    have hδc : ContinuousOn (fun p : Euclid3 × ℝ ↦ steinRegDist' φ M p.1)
        (hypograph3 φ ×ˢ Icc (1 : ℝ) 2) :=
      (contDiffOn_steinRegDist' hM hφ).continuousOn.comp continuousOn_fst (fun _ hp ↦ hp.1)
    exact continuousOn_fst.add ((continuousOn_snd.mul hδc).smul continuousOn_const)
  have hΦmeas : AEMeasurable Φ
      ((volume.restrict (hypograph3 φ)).prod (volume.restrict (Icc (1 : ℝ) 2))) := by
    rw [Measure.prod_restrict]
    exact hΦcont.aemeasurable (hhypOpen.measurableSet.prod measurableSet_Icc)
  have hf₀_comp : AEStronglyMeasurable (fun p : Euclid3 × ℝ ↦ f₀ (Φ p))
      ((volume.restrict (hypograph3 φ)).prod (volume.restrict (Icc (1 : ℝ) 2))) :=
    (hf₀_meas.comp_aemeasurable hΦmeas).aestronglyMeasurable
  refine hf₀_comp.congr ?_
  have hlint : ∫⁻ p : Euclid3 × ℝ, Nset.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Φ p)
      ∂((volume.restrict (hypograph3 φ)).prod (volume.restrict (Icc (1 : ℝ) 2))) = 0 := by
    have hind_meas : AEMeasurable (fun p : Euclid3 × ℝ ↦
        Nset.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Φ p))
        ((volume.restrict (hypograph3 φ)).prod (volume.restrict (Icc (1 : ℝ) 2))) :=
      (measurable_const.indicator hNmeas).comp_aemeasurable hΦmeas
    rw [lintegral_prod_symm _ hind_meas]
    refine lintegral_eq_zero_iff' (AEMeasurable.lintegral_prod_left' hind_meas) |>.mpr ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun t ht ↦ ?_
    refine le_antisymm ?_ zero_le
    calc ∫⁻ x in hypograph3 φ, Nset.indicator (fun _ ↦ (1 : ℝ≥0∞)) (steinReflectMap φ M t x)
        ≤ ∫⁻ y in epigraph3 φ, Nset.indicator (fun _ ↦ (1 : ℝ≥0∞)) y :=
            setLIntegral_comp_steinReflectMap_le hM hφ ht.1 _
      _ ≤ ∫⁻ y, Nset.indicator (fun _ ↦ (1 : ℝ≥0∞)) y := setLIntegral_le_lintegral _ _
      _ = volume Nset := by rw [lintegral_indicator hNmeas, setLIntegral_const, one_mul]
      _ = 0 := hNzero
  have hae0 := (lintegral_eq_zero_iff' ((measurable_const.indicator hNmeas).comp_aemeasurable
    hΦmeas)).mp hlint
  rw [Measure.prod_restrict] at hae0 ⊢
  rw [EventuallyEq, ae_restrict_iff' (hhypOpen.measurableSet.prod measurableSet_Icc)]
  rw [EventuallyEq, ae_restrict_iff' (hhypOpen.measurableSet.prod measurableSet_Icc)] at hae0
  filter_upwards [hae0] with p hp hp_mem
  by_contra hne
  have hmemN : Φ p ∈ Nset := hNsub ⟨steinReflectMap_mem_epigraph3 hM hφ hp_mem.2.1 hp_mem.1,
    Ne.symm hne⟩
  have h1 := hp hp_mem
  simp [Set.indicator_of_mem hmemN] at h1

/-- Almost-everywhere integrability and $L^2$ Tonelli bound for `f ∘ T_t` on `[1, 2]`. -/
theorem ae_integrable_steinReflectMap_Icc {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) {f : Euclid3 → ℝ}
    (hf : MemLp f 2 (volume.restrict (epigraph3 φ))) :
    (∀ᵐ x ∂volume.restrict (hypograph3 φ),
      IntegrableOn (fun t : ℝ ↦ (f (steinReflectMap φ M t x)) ^ 2) (Icc (1 : ℝ) 2) volume ∧
      IntegrableOn (fun t : ℝ ↦ |f (steinReflectMap φ M t x)|) (Icc (1 : ℝ) 2) volume) ∧
    ∫⁻ x in hypograph3 φ,
        ENNReal.ofReal (∫ t in Icc (1 : ℝ) 2, (f (steinReflectMap φ M t x)) ^ 2) ≤
      ∫⁻ y in epigraph3 φ, ‖f y‖ₑ ^ (2 : ℝ) := by
  have hφc := continuous_of_lipschitz_profile hM.le hφ
  let μ₁ := volume.restrict (hypograph3 φ)
  let μ₂ := volume.restrict (Icc (1 : ℝ) 2)
  have hprod_asm := aestronglyMeasurable_comp_steinReflectMap_prod hM hφ hf.aestronglyMeasurable
  have hsq_aem : AEMeasurable
      (fun p : Euclid3 × ℝ ↦ ‖f (steinReflectMap φ M p.2 p.1)‖ₑ ^ (2 : ℝ)) (μ₁.prod μ₂) :=
    hprod_asm.eNorm.pow_const (2 : ℝ)
  have hton : ∫⁻ x, (∫⁻ t, ‖f (steinReflectMap φ M t x)‖ₑ ^ (2 : ℝ) ∂μ₂) ∂μ₁ ≤
      ∫⁻ y in epigraph3 φ, ‖f y‖ₑ ^ (2 : ℝ) := by
    rw [← lintegral_prod _ hsq_aem, lintegral_prod_symm _ hsq_aem]
    calc ∫⁻ t, (∫⁻ x, ‖f (steinReflectMap φ M t x)‖ₑ ^ (2 : ℝ) ∂μ₁) ∂μ₂
        ≤ ∫⁻ _t, (∫⁻ y in epigraph3 φ, ‖f y‖ₑ ^ (2 : ℝ)) ∂μ₂ := by
          refine setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall fun t ht ↦ ?_)
          exact setLIntegral_comp_steinReflectMap_le hM hφ ht.1 (fun y ↦ ‖f y‖ₑ ^ (2 : ℝ))
      _ = (∫⁻ y in epigraph3 φ, ‖f y‖ₑ ^ (2 : ℝ)) * volume (Icc (1 : ℝ) 2) := by
          rw [lintegral_const, Measure.restrict_apply_univ]
      _ = ∫⁻ y in epigraph3 φ, ‖f y‖ₑ ^ (2 : ℝ) := by
          rw [Real.volume_Icc]; norm_num
  have hfin_epi : ∫⁻ y in epigraph3 φ, ‖f y‖ₑ ^ (2 : ℝ) < ⊤ := by
    have hlt := hf.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      hf.aestronglyMeasurable] at hlt
    have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    rw [h2] at hlt
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp hlt
  have hae_fin : ∀ᵐ x ∂μ₁, ∫⁻ t, ‖f (steinReflectMap φ M t x)‖ₑ ^ (2 : ℝ) ∂μ₂ < ⊤ :=
    ae_lt_top' (AEMeasurable.lintegral_prod_right' hsq_aem) (hton.trans_lt hfin_epi).ne
  have hae_asm : ∀ᵐ x ∂μ₁, AEStronglyMeasurable (fun t : ℝ ↦ f (steinReflectMap φ M t x)) μ₂ := by
    obtain ⟨g₀, hg₀, heq₀⟩ := hprod_asm
    exact (Measure.ae_ae_eq_curry_of_prod heq₀).mono fun x hx ↦
      ⟨fun t ↦ g₀ (x, t), hg₀.comp_measurable (measurable_const.prodMk measurable_id), hx⟩
  have hae_int : ∀ᵐ x ∂μ₁,
      IntegrableOn (fun t : ℝ ↦ (f (steinReflectMap φ M t x)) ^ 2) (Icc (1 : ℝ) 2) volume ∧
      IntegrableOn (fun t : ℝ ↦ |f (steinReflectMap φ M t x)|) (Icc (1 : ℝ) 2) volume := by
    filter_upwards [hae_fin, hae_asm] with x hfx hax
    have hsq_int : Integrable (fun t : ℝ ↦ (f (steinReflectMap φ M t x)) ^ 2) μ₂ := by
      refine ⟨(continuous_pow 2).comp_aestronglyMeasurable hax, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have heq : (fun t : ℝ ↦ ‖(f (steinReflectMap φ M t x)) ^ 2‖ₑ) =
          fun t ↦ ‖f (steinReflectMap φ M t x)‖ₑ ^ (2 : ℝ) := by
        ext t
        rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_pow,
          ENNReal.rpow_two, ENNReal.ofReal_pow (abs_nonneg _)]
      rw [heq]; exact hfx
    have habs_int : Integrable (fun t : ℝ ↦ |f (steinReflectMap φ M t x)|) μ₂ := by
      refine (hsq_int.add (integrable_const (1 : ℝ))).mono' hax.norm ?_
      filter_upwards with t
      simp only [Pi.add_apply, Real.norm_eq_abs, abs_abs]
      nlinarith [sq_nonneg (|f (steinReflectMap φ M t x)| - 1),
        sq_abs (f (steinReflectMap φ M t x))]
    exact ⟨hsq_int, habs_int⟩
  refine ⟨hae_int, ?_⟩
  calc ∫⁻ x in hypograph3 φ,
          ENNReal.ofReal (∫ t in Icc (1 : ℝ) 2, (f (steinReflectMap φ M t x)) ^ 2)
      ≤ ∫⁻ x, (∫⁻ t, ‖f (steinReflectMap φ M t x)‖ₑ ^ (2 : ℝ) ∂μ₂) ∂μ₁ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae_int] with x ⟨hsq, _⟩
        rw [ofReal_integral_eq_lintegral_ofReal hsq (Eventually.of_forall fun _ ↦ sq_nonneg _)]
        refine le_of_eq (lintegral_congr fun t ↦ ?_)
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _),
          sq_abs]
    _ ≤ ∫⁻ y in epigraph3 φ, ‖f y‖ₑ ^ (2 : ℝ) := hton

/-- Combine epigraph and hypograph $L^2$ bounds into a global `MemLp` and `lpNorm` bound. -/
theorem lpNorm_le_of_setLIntegral_hypograph {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφc : Continuous φ)
    {g : Euclid3 → ℝ} (hga : AEStronglyMeasurable g volume)
    {B : ℝ} (hB : 0 ≤ B)
    (hepi : ∫⁻ x in epigraph3 φ, ‖g x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (B ^ 2))
    (hhyp : ∫⁻ x in hypograph3 φ, ‖g x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (B ^ 2)) :
    MemLp g 2 volume ∧ lpNorm g 2 volume ≤ Real.sqrt 2 * B := by
  have huniv : ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ≤
      (∫⁻ x in epigraph3 φ, ‖g x‖ₑ ^ (2 : ℝ)) + ∫⁻ x in hypograph3 φ, ‖g x‖ₑ ^ (2 : ℝ) := by
    have hsplit : (univ : Set Euclid3) =
        epigraph3 φ ∪ (hypograph3 φ ∪ {x : Euclid3 | x 2 = φ (tangentialCoord x)}) := by
      ext x; simp only [mem_univ, mem_union, mem_epigraph3, mem_hypograph3, mem_ofPred_eq,
        true_iff]
      rcases lt_trichotomy (φ (tangentialCoord x)) (x 2) with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h.symm)
      · exact Or.inr (Or.inl h)
    calc ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ)
        = ∫⁻ x in (univ : Set Euclid3), ‖g x‖ₑ ^ (2 : ℝ) := (setLIntegral_univ _).symm
      _ ≤ (∫⁻ x in epigraph3 φ, ‖g x‖ₑ ^ (2 : ℝ)) +
            ∫⁻ x in hypograph3 φ ∪ {x : Euclid3 | x 2 = φ (tangentialCoord x)},
              ‖g x‖ₑ ^ (2 : ℝ) := by
          rw [hsplit]; exact lintegral_union_le _ _ _
      _ ≤ (∫⁻ x in epigraph3 φ, ‖g x‖ₑ ^ (2 : ℝ)) +
            ((∫⁻ x in hypograph3 φ, ‖g x‖ₑ ^ (2 : ℝ)) +
              ∫⁻ x in {x : Euclid3 | x 2 = φ (tangentialCoord x)}, ‖g x‖ₑ ^ (2 : ℝ)) := by
          gcongr; exact lintegral_union_le _ _ _
      _ = (∫⁻ x in epigraph3 φ, ‖g x‖ₑ ^ (2 : ℝ)) + ∫⁻ x in hypograph3 φ, ‖g x‖ₑ ^ (2 : ℝ) := by
          rw [setLIntegral_measure_zero _ _ (volume_graph3_eq_zero hφc), add_zero]
  have hsum : ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (2 * B ^ 2) := by
    calc ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ)
        ≤ ENNReal.ofReal (B ^ 2) + ENNReal.ofReal (B ^ 2) := huniv.trans (add_le_add hepi hhyp)
      _ = ENNReal.ofReal (2 * B ^ 2) := by
          rw [← ENNReal.ofReal_add (sq_nonneg B) (sq_nonneg B)]; ring_nf
  have heLp_le : eLpNorm g 2 volume ≤ ENNReal.ofReal (Real.sqrt 2 * B) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hga]
    have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    rw [h2]
    calc (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
        ≤ (ENNReal.ofReal (2 * B ^ 2)) ^ (1 / (2 : ℝ)) :=
          ENNReal.rpow_le_rpow hsum (by norm_num)
      _ = ENNReal.ofReal ((2 * B ^ 2) ^ (1 / (2 : ℝ))) :=
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)
      _ = ENNReal.ofReal (Real.sqrt 2 * B) := by
          congr 1
          rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num), Real.sqrt_sq hB]
  refine ⟨heLp_le.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  rw [← toReal_eLpNorm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp_le).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private lemma restrict_epigraph3_union_hypograph3 {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφc : Continuous φ) :
    (volume : Measure Euclid3).restrict (epigraph3 φ ∪ hypograph3 φ) = volume := by
  have hcompl : volume (epigraph3 φ ∪ hypograph3 φ)ᶜ = 0 := by
    have hsub : (epigraph3 φ ∪ hypograph3 φ)ᶜ ⊆ {x : Euclid3 | x 2 = φ (tangentialCoord x)} := by
      intro x hx
      simp only [mem_compl_iff, mem_union, mem_epigraph3, mem_hypograph3, not_or, not_lt] at hx
      exact le_antisymm hx.1 hx.2
    exact measure_mono_null hsub (volume_graph3_eq_zero hφc)
  exact Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hcompl)

/-- Global $L^2$ stability of `steinEpigraphExt φ M N` on `epigraph3 φ` with a constant
independent of `f`. -/
theorem steinEpigraphExt_l2_bound {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    (hM : 0 < M) (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) (N : ℕ) :
    ∃ C₀ ≥ 0, ∀ f : Euclid3 → ℝ, MemLp f 2 (volume.restrict (epigraph3 φ)) →
      MemLp (steinEpigraphExt φ M N f) 2 volume ∧
      lpNorm (steinEpigraphExt φ M N f) 2 volume ≤
        C₀ * lpNorm f 2 (volume.restrict (epigraph3 φ)) := by
  have hφc := continuous_of_lipschitz_profile hM.le hφ
  obtain ⟨Mψ, hMψ_nn, hMψ⟩ := exists_bound_steinMomentKernel N
  refine ⟨Real.sqrt 2 * max 1 Mψ, by positivity, fun f hf ↦ ?_⟩
  have hprod := aestronglyMeasurable_comp_steinReflectMap_prod hM hφ hf.aestronglyMeasurable
  obtain ⟨hae_int, hhyp_sq⟩ := ae_integrable_steinReflectMap_Icc hM hφ hf
  have hpsi_asm : AEStronglyMeasurable (fun p : Euclid3 × ℝ ↦
      f (steinReflectMap φ M p.2 p.1) * steinMomentKernel N p.2)
      ((volume.restrict (hypograph3 φ)).prod (volume.restrict (Icc (1 : ℝ) 2))) :=
    hprod.mul ((contDiff_steinMomentKernel N).continuous.comp continuous_snd).aestronglyMeasurable
  have hhyp_asm : AEStronglyMeasurable (steinEpigraphExt φ M N f)
      (volume.restrict (hypograph3 φ)) := by
    refine (hpsi_asm.integral_prod_right').congr ?_
    rw [EventuallyEq, ae_restrict_iff' (isOpen_hypograph3 hφc).measurableSet]
    refine Eventually.of_forall fun x hx ↦ ?_
    rw [steinEpigraphExt_of_mem_hypograph3 φ M N f hx]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
      have h0 : steinMomentKernel N t = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦
          ht (Ioo_subset_Icc_self (tsupport_steinMomentKernel_subset N hm))
      simp [h0]
  have hepi_asm : AEStronglyMeasurable (steinEpigraphExt φ M N f)
      (volume.restrict (epigraph3 φ)) := by
    refine hf.aestronglyMeasurable.congr ?_
    rw [EventuallyEq, ae_restrict_iff' (isOpen_epigraph3 hφc).measurableSet]
    exact Eventually.of_forall fun x hx ↦ (steinEpigraphExt_of_mem_epigraph3 φ M N f hx).symm
  have huniv_asm : AEStronglyMeasurable (steinEpigraphExt φ M N f) volume := by
    have h1 : AEStronglyMeasurable (steinEpigraphExt φ M N f)
        (volume.restrict (epigraph3 φ ∪ hypograph3 φ)) :=
      aestronglyMeasurable_union_iff.mpr ⟨hepi_asm, hhyp_asm⟩
    rwa [restrict_epigraph3_union_hypograph3 hφc] at h1
  let B : ℝ := max 1 Mψ * lpNorm f 2 (volume.restrict (epigraph3 φ))
  have hB_nn : 0 ≤ B := mul_nonneg (le_trans zero_le_one (le_max_left _ _)) lpNorm_nonneg
  have hf_l2 : ∫⁻ y in epigraph3 φ, ‖f y‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (lpNorm f 2 (volume.restrict (epigraph3 φ)) ^ 2) := by
    have hfin := hf.eLpNorm_lt_top
    rw [← toReal_eLpNorm, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin.ne,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
        hf.aestronglyMeasurable]
    have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    rw [h2, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  have hepi_bd : ∫⁻ x in epigraph3 φ, ‖steinEpigraphExt φ M N f x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (B ^ 2) := by
    have heq : ∫⁻ x in epigraph3 φ, ‖steinEpigraphExt φ M N f x‖ₑ ^ (2 : ℝ) =
        ∫⁻ x in epigraph3 φ, ‖f x‖ₑ ^ (2 : ℝ) := by
      refine setLIntegral_congr_fun (isOpen_epigraph3 hφc).measurableSet fun x hx ↦ ?_
      rw [steinEpigraphExt_of_mem_epigraph3 φ M N f hx]
    rw [heq, hf_l2]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (1 : ℝ) ≤ max 1 Mψ := le_max_left _ _
    have hsq : (1 : ℝ) ≤ (max 1 Mψ) ^ 2 := by nlinarith
    have hnn := sq_nonneg (lpNorm f 2 (volume.restrict (epigraph3 φ)))
    calc lpNorm f 2 (volume.restrict (epigraph3 φ)) ^ 2
        = 1 * lpNorm f 2 (volume.restrict (epigraph3 φ)) ^ 2 := (one_mul _).symm
      _ ≤ (max 1 Mψ) ^ 2 * lpNorm f 2 (volume.restrict (epigraph3 φ)) ^ 2 :=
          mul_le_mul_of_nonneg_right hsq hnn
      _ = B ^ 2 := by simp [B, mul_pow]
  have hhyp_bd : ∫⁻ x in hypograph3 φ, ‖steinEpigraphExt φ M N f x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (B ^ 2) := by
    calc ∫⁻ x in hypograph3 φ, ‖steinEpigraphExt φ M N f x‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ x in hypograph3 φ,
            ENNReal.ofReal (Mψ ^ 2) *
              ENNReal.ofReal (∫ t in Icc (1 : ℝ) 2, (f (steinReflectMap φ M t x)) ^ 2) := by
          refine lintegral_mono_ae ?_
          rw [ae_restrict_iff' (isOpen_hypograph3 hφc).measurableSet] at hae_int ⊢
          filter_upwards [hae_int] with x hx_int hx
          obtain ⟨hsq, habs⟩ := hx_int hx
          rw [steinEpigraphExt_of_mem_hypograph3 φ M N f hx,
            ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (1 : ℝ) 2) fun t ht ↦ by
              have h0 : steinMomentKernel N t = 0 :=
                image_eq_zero_of_notMem_tsupport fun hm ↦
                  ht (Ioo_subset_Icc_self (tsupport_steinMomentKernel_subset N hm))
              simp [h0]]
          have habs_le : |∫ t in Icc (1 : ℝ) 2,
              f (steinReflectMap φ M t x) * steinMomentKernel N t| ≤
              Mψ * ∫ t in Icc (1 : ℝ) 2, |f (steinReflectMap φ M t x)| := by
            calc |∫ t in Icc (1 : ℝ) 2, f (steinReflectMap φ M t x) * steinMomentKernel N t|
                ≤ ∫ t in Icc (1 : ℝ) 2,
                    |f (steinReflectMap φ M t x) * steinMomentKernel N t| :=
                  abs_integral_le_integral_abs
              _ ≤ ∫ t in Icc (1 : ℝ) 2, Mψ * |f (steinReflectMap φ M t x)| := by
                  refine setIntegral_mono_on ?_ (habs.const_mul Mψ) measurableSet_Icc
                    fun t _ ↦ ?_
                  · exact (habs.const_mul Mψ).mono'
                      (((habs.aestronglyMeasurable.mul
                        (contDiff_steinMomentKernel N).continuous.abs.aestronglyMeasurable)).congr
                        (Eventually.of_forall fun t ↦ (abs_mul _ _).symm))
                      (Eventually.of_forall fun t ↦ by
                        rw [Real.norm_eq_abs, abs_abs, abs_mul, mul_comm]
                        exact mul_le_mul_of_nonneg_right (hMψ t) (abs_nonneg _))
                  · rw [abs_mul, mul_comm]
                    exact mul_le_mul_of_nonneg_right (hMψ t) (abs_nonneg _)
              _ = Mψ * ∫ t in Icc (1 : ℝ) 2, |f (steinReflectMap φ M t x)| :=
                  integral_const_mul _ _
          have hsq_le : |∫ t in Icc (1 : ℝ) 2,
              f (steinReflectMap φ M t x) * steinMomentKernel N t| ^ 2 ≤
              Mψ ^ 2 * ∫ t in Icc (1 : ℝ) 2, (f (steinReflectMap φ M t x)) ^ 2 := by
            calc |∫ t in Icc (1 : ℝ) 2,
                    f (steinReflectMap φ M t x) * steinMomentKernel N t| ^ 2
                ≤ (Mψ * ∫ t in Icc (1 : ℝ) 2, |f (steinReflectMap φ M t x)|) ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) habs_le 2
              _ = Mψ ^ 2 * (∫ t in Icc (1 : ℝ) 2, |f (steinReflectMap φ M t x)|) ^ 2 :=
                  mul_pow _ _ 2
              _ ≤ Mψ ^ 2 * ∫ t in Icc (1 : ℝ) 2, (f (steinReflectMap φ M t x)) ^ 2 :=
                  mul_le_mul_of_nonneg_left (sq_integral_abs_le_integral_sq_Icc hsq habs)
                    (sq_nonneg _)
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _),
            ← ENNReal.ofReal_mul (sq_nonneg Mψ)]
          exact ENNReal.ofReal_le_ofReal hsq_le
      _ = ENNReal.ofReal (Mψ ^ 2) *
            ∫⁻ x in hypograph3 φ,
              ENNReal.ofReal (∫ t in Icc (1 : ℝ) 2, (f (steinReflectMap φ M t x)) ^ 2) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Mψ ^ 2) * ∫⁻ y in epigraph3 φ, ‖f y‖ₑ ^ (2 : ℝ) :=
          mul_le_mul_right hhyp_sq _
      _ = ENNReal.ofReal (Mψ ^ 2 * lpNorm f 2 (volume.restrict (epigraph3 φ)) ^ 2) := by
          rw [hf_l2, ← ENNReal.ofReal_mul (sq_nonneg Mψ)]
      _ ≤ ENNReal.ofReal (B ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hle : Mψ ^ 2 ≤ (max 1 Mψ) ^ 2 := pow_le_pow_left₀ hMψ_nn (le_max_right _ _) 2
          calc Mψ ^ 2 * lpNorm f 2 (volume.restrict (epigraph3 φ)) ^ 2
              ≤ (max 1 Mψ) ^ 2 * lpNorm f 2 (volume.restrict (epigraph3 φ)) ^ 2 :=
                mul_le_mul_of_nonneg_right hle (sq_nonneg _)
            _ = B ^ 2 := by simp [B, mul_pow]
  obtain ⟨hmem, hle⟩ := lpNorm_le_of_setLIntegral_hypograph hφc huniv_asm hB_nn hepi_bd hhyp_bd
  refine ⟨hmem, ?_⟩
  simpa [B, mul_assoc] using hle

/-- Almost-everywhere congruence of `steinEpigraphExt` under `epigraph3 φ`-a.e. equality. -/
theorem steinEpigraphExt_congr_ae {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) (N : ℕ) {f g : Euclid3 → ℝ}
    (hfg : f =ᵐ[volume.restrict (epigraph3 φ)] g) :
    steinEpigraphExt φ M N f =ᵐ[volume] steinEpigraphExt φ M N g := by
  have hφc := continuous_of_lipschitz_profile hM.le hφ
  have hnull : volume {y ∈ epigraph3 φ | f y ≠ g y} = 0 := by
    rw [EventuallyEq, ae_restrict_iff' (isOpen_epigraph3 hφc).measurableSet] at hfg
    convert ae_iff.mp hfg using 2
    ext y; simp [not_imp]
  obtain ⟨Nset, hNsub, hNmeas, hNzero⟩ := exists_measurable_superset_of_null hnull
  let Φ : Euclid3 × ℝ → Euclid3 := fun p ↦ steinReflectMap φ M p.2 p.1
  have hΦcont : ContinuousOn Φ (hypograph3 φ ×ˢ Icc (1 : ℝ) 2) := by
    have hδc : ContinuousOn (fun p : Euclid3 × ℝ ↦ steinRegDist' φ M p.1)
        (hypograph3 φ ×ˢ Icc (1 : ℝ) 2) :=
      (contDiffOn_steinRegDist' hM hφ).continuousOn.comp continuousOn_fst (fun _ hp ↦ hp.1)
    exact continuousOn_fst.add ((continuousOn_snd.mul hδc).smul continuousOn_const)
  have hΦmeas : AEMeasurable Φ
      ((volume.restrict (hypograph3 φ)).prod (volume.restrict (Icc (1 : ℝ) 2))) := by
    rw [Measure.prod_restrict]
    exact hΦcont.aemeasurable ((isOpen_hypograph3 hφc).measurableSet.prod measurableSet_Icc)
  have hind_meas : AEMeasurable (fun p : Euclid3 × ℝ ↦
      Nset.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Φ p))
      ((volume.restrict (hypograph3 φ)).prod (volume.restrict (Icc (1 : ℝ) 2))) :=
    (measurable_const.indicator hNmeas).comp_aemeasurable hΦmeas
  have hlint : ∫⁻ x in hypograph3 φ,
      (∫⁻ t in Icc (1 : ℝ) 2,
        Nset.indicator (fun _ ↦ (1 : ℝ≥0∞)) (steinReflectMap φ M t x)) = 0 := by
    rw [← lintegral_prod _ hind_meas, lintegral_prod_symm _ hind_meas]
    refine lintegral_eq_zero_iff' (AEMeasurable.lintegral_prod_left' hind_meas) |>.mpr ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun t ht ↦ le_antisymm ?_ zero_le
    calc ∫⁻ x in hypograph3 φ, Nset.indicator (fun _ ↦ (1 : ℝ≥0∞)) (steinReflectMap φ M t x)
        ≤ ∫⁻ y in epigraph3 φ, Nset.indicator (fun _ ↦ (1 : ℝ≥0∞)) y :=
          setLIntegral_comp_steinReflectMap_le hM hφ ht.1 _
      _ ≤ ∫⁻ y, Nset.indicator (fun _ ↦ (1 : ℝ≥0∞)) y := setLIntegral_le_lintegral _ _
      _ = 0 := by rw [lintegral_indicator hNmeas, setLIntegral_const, one_mul, hNzero]
  have hae_hyp : ∀ᵐ x ∂volume.restrict (hypograph3 φ),
      steinEpigraphExt φ M N f x = steinEpigraphExt φ M N g x := by
    have hae_x := (lintegral_eq_zero_iff' (AEMeasurable.lintegral_prod_right' hind_meas)).mp hlint
    rw [EventuallyEq, ae_restrict_iff' (isOpen_hypograph3 hφc).measurableSet] at hae_x
    rw [ae_restrict_iff' (isOpen_hypograph3 hφc).measurableSet]
    filter_upwards [hae_x] with x hxz hx
    rw [steinEpigraphExt_of_mem_hypograph3 φ M N f hx,
      steinEpigraphExt_of_mem_hypograph3 φ M N g hx]
    have hΦx : Measurable (fun t : ℝ ↦ steinReflectMap φ M t x) :=
      (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)).measurable
    have hae_t := (lintegral_eq_zero_iff
      ((measurable_const.indicator hNmeas).comp hΦx)).mp (hxz hx)
    refine integral_congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc] at hae_t
    filter_upwards [hae_t] with t ht
    by_cases htI : t ∈ Icc (1 : ℝ) 2
    · by_cases hfg_t : f (steinReflectMap φ M t x) = g (steinReflectMap φ M t x)
      · rw [hfg_t]
      · exfalso
        have hmemN : steinReflectMap φ M t x ∈ Nset :=
          hNsub ⟨steinReflectMap_mem_epigraph3 hM hφ htI.1 hx, hfg_t⟩
        have h1 := ht htI
        simp [Set.indicator_of_mem hmemN] at h1
    · have h0 : steinMomentKernel N t = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦
          htI (Ioo_subset_Icc_self (tsupport_steinMomentKernel_subset N hm))
      simp [h0]
  have hae_epi : ∀ᵐ x ∂volume.restrict (epigraph3 φ),
      steinEpigraphExt φ M N f x = steinEpigraphExt φ M N g x := by
    rw [ae_restrict_iff' (isOpen_epigraph3 hφc).measurableSet]
    rw [EventuallyEq, ae_restrict_iff' (isOpen_epigraph3 hφc).measurableSet] at hfg
    filter_upwards [hfg] with x hfgx hx
    rw [steinEpigraphExt_of_mem_epigraph3 φ M N f hx,
      steinEpigraphExt_of_mem_epigraph3 φ M N g hx, hfgx hx]
  rw [← restrict_epigraph3_union_hypograph3 hφc, EventuallyEq, ae_restrict_union_iff]
  exact ⟨hae_epi, hae_hyp⟩

/-- Almost-everywhere additivity of `steinEpigraphExt` on `L²(epigraph3 φ)`. -/
theorem steinEpigraphExt_add_ae {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) (N : ℕ) {f g : Euclid3 → ℝ}
    (hf : MemLp f 2 (volume.restrict (epigraph3 φ)))
    (hg : MemLp g 2 (volume.restrict (epigraph3 φ))) :
    steinEpigraphExt φ M N (f + g) =ᵐ[volume]
      steinEpigraphExt φ M N f + steinEpigraphExt φ M N g := by
  have hφc := continuous_of_lipschitz_profile hM.le hφ
  obtain ⟨Mψ, hMψ_nn, hMψ⟩ := exists_bound_steinMomentKernel N
  have hf_int := (ae_integrable_steinReflectMap_Icc hM hφ hf).1
  have hg_int := (ae_integrable_steinReflectMap_Icc hM hφ hg).1
  have hf_asm : ∀ᵐ x ∂volume.restrict (hypograph3 φ),
      AEStronglyMeasurable (fun t : ℝ ↦ f (steinReflectMap φ M t x))
        (volume.restrict (Icc (1 : ℝ) 2)) := by
    obtain ⟨g₀, hg₀, heq₀⟩ := aestronglyMeasurable_comp_steinReflectMap_prod hM hφ
      hf.aestronglyMeasurable
    exact (Measure.ae_ae_eq_curry_of_prod heq₀).mono fun x hx ↦
      ⟨fun t ↦ g₀ (x, t), hg₀.comp_measurable (measurable_const.prodMk measurable_id), hx⟩
  have hg_asm : ∀ᵐ x ∂volume.restrict (hypograph3 φ),
      AEStronglyMeasurable (fun t : ℝ ↦ g (steinReflectMap φ M t x))
        (volume.restrict (Icc (1 : ℝ) 2)) := by
    obtain ⟨g₀, hg₀, heq₀⟩ := aestronglyMeasurable_comp_steinReflectMap_prod hM hφ
      hg.aestronglyMeasurable
    exact (Measure.ae_ae_eq_curry_of_prod heq₀).mono fun x hx ↦
      ⟨fun t ↦ g₀ (x, t), hg₀.comp_measurable (measurable_const.prodMk measurable_id), hx⟩
  have hae_hyp : ∀ᵐ x ∂volume.restrict (hypograph3 φ),
      steinEpigraphExt φ M N (f + g) x =
        steinEpigraphExt φ M N f x + steinEpigraphExt φ M N g x := by
    rw [ae_restrict_iff' (isOpen_hypograph3 hφc).measurableSet] at hf_int hg_int hf_asm hg_asm ⊢
    filter_upwards [hf_int, hg_int, hf_asm, hg_asm] with x hfi hgi hfa hga hx
    have hpsi_int : ∀ {w : Euclid3 → ℝ},
        IntegrableOn (fun t : ℝ ↦ |w (steinReflectMap φ M t x)|) (Icc (1 : ℝ) 2) volume →
        AEStronglyMeasurable (fun t : ℝ ↦ w (steinReflectMap φ M t x))
          (volume.restrict (Icc (1 : ℝ) 2)) →
        Integrable (fun t : ℝ ↦ w (steinReflectMap φ M t x) * steinMomentKernel N t) volume := by
      intro w hwi hwa
      have hIcc : IntegrableOn (fun t : ℝ ↦ w (steinReflectMap φ M t x) * steinMomentKernel N t)
          (Icc (1 : ℝ) 2) volume :=
        (hwi.const_mul Mψ).mono'
          (hwa.mul (contDiff_steinMomentKernel N).continuous.aestronglyMeasurable)
          (Eventually.of_forall fun t ↦ by
            rw [Real.norm_eq_abs, abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hMψ t) (abs_nonneg _))
      refine (integrableOn_univ).mp ?_
      rw [← union_compl_self (Icc (1 : ℝ) 2), integrableOn_union]
      refine ⟨hIcc, (integrableOn_zero).congr_fun (fun t ht ↦ ?_) measurableSet_Icc.compl⟩
      have h0 : steinMomentKernel N t = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦
          ht (Ioo_subset_Icc_self (tsupport_steinMomentKernel_subset N hm))
      simp [h0]
    rw [steinEpigraphExt_of_mem_hypograph3 φ M N (f + g) hx,
      steinEpigraphExt_of_mem_hypograph3 φ M N f hx,
      steinEpigraphExt_of_mem_hypograph3 φ M N g hx]
    simp only [Pi.add_apply, add_mul]
    exact integral_add (hpsi_int (hfi hx).2 (hfa hx)) (hpsi_int (hgi hx).2 (hga hx))
  have hae_epi : ∀ᵐ x ∂volume.restrict (epigraph3 φ),
      steinEpigraphExt φ M N (f + g) x =
        steinEpigraphExt φ M N f x + steinEpigraphExt φ M N g x := by
    rw [ae_restrict_iff' (isOpen_epigraph3 hφc).measurableSet]
    refine Eventually.of_forall fun x hx ↦ ?_
    simp [steinEpigraphExt_of_mem_epigraph3 φ M N _ hx]
  rw [← restrict_epigraph3_union_hypograph3 hφc, EventuallyEq, ae_restrict_union_iff]
  exact ⟨hae_epi, hae_hyp⟩


end SteinEpigraphOperator

end MeasureTheory
