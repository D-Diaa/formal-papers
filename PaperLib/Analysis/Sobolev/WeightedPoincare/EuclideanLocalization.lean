module

public import PaperLib.Analysis.Sobolev.WeightedPoincare.Basic
public import PaperLib.Analysis.Sobolev.WeightedPoincare.LogConcaveLocalization
public import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Data.Rat.Encodable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Convolution Stability and Euclidean Needle Localization on Closed Balls

This module proves the closure of log-concavity under real convolution via the Prékopa–Leindler
theorem, constructs orthogonal slice disintegrations of compact convex sets with log-concave slice
volumes via Brunn–Minkowski, and establishes the `d`-dimensional four-function inequality on closed
balls `Metric.closedBall 0 R` for continuous nonnegative log-concave weights via iterated affine
hyperplane bisection under standard Lean axioms.

## Main declarations

* `PaperLib.MeasureTheory.logConcave_convolution_mul`: closure of log-concavity under real
  convolution on `EuclideanSpace ℝ (Fin d)`.
* `PaperLib.MeasureTheory.logConcave_four_function_closedBall`: `d`-dimensional four-function
  inequality on `Metric.closedBall 0 R` (`0 ≤ R`) for `C¹` nonnegative functions and continuous
  cutoffs against continuous nonnegative log-concave weights.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal RealInnerProductSpace

namespace PaperLib.MeasureTheory

/-! ### Section 1: Convolution preserves log-concavity -/

/-- The real convolution `x ↦ ∫ y, f y * g (x - y)` of two measurable nonnegative log-concave
functions on `EuclideanSpace ℝ (Fin d)` is log-concave whenever the convolution integral exists
pointwise. -/
theorem logConcave_convolution_mul {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_m : Measurable f) (hg_m : Measurable g) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x)))
    (hg_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (g x)))
    (hconv_int : ∀ x, Integrable (fun y ↦ f y * g (x - y)) volume) :
    TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (∫ y, f y * g (x - y))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let F : E × E → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (f p.2) * ENNReal.ofReal (g (p.1 - p.2))
  have hF_meas : Measurable F :=
    (hf_m.comp measurable_snd).ennreal_ofReal.mul
      (hg_m.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
  have hF_lc : TauCeti.LogConcave F :=
    (hf_lc.comp_linearMap (LinearMap.snd ℝ E E)).mul
      (hg_lc.comp_linearMap (LinearMap.fst ℝ E E - LinearMap.snd ℝ E E))
  have hlint : TauCeti.LogConcave (fun x : E ↦ ∫⁻ y : E, F (x, y) ∂volume) :=
    hF_lc.lintegral_prod_right
      (fun _ hθ₀ hθ₁ ↦ TauCeti.hasPrekopaLeindler_volume E hθ₀ hθ₁) hF_meas
  convert hlint using 1
  funext x
  rw [ofReal_integral_eq_lintegral_ofReal (hconv_int x)
    (Eventually.of_forall fun y ↦ mul_nonneg (hf_nn y) (hg_nn (x - y)))]
  refine lintegral_congr fun y ↦ ?_
  exact ENNReal.ofReal_mul (hf_nn y)

/-! ### Section 2: Orthogonal frame, slice log-concavity, and hyperplane bisection -/

/-- Linear isometry equivalence `ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)` sending `t` to the single-entry
vector `EuclideanSpace.single 0 t`. -/
private def realEquivEuclideanFinOne : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun t := EuclideanSpace.single (0 : Fin 1) t
  invFun x := x 0
  map_add' a b := by ext i; fin_cases i; simp
  map_smul' r a := by ext i; fin_cases i; simp
  left_inv t := by simp
  right_inv x := by ext i; fin_cases i; simp
  norm_map' t := by simp

/-- Householder linear isometry equivalence on `EuclideanSpace ℝ (Fin (k + 1))` mapping a unit
vector `e` to `EuclideanSpace.single 0 1`. -/
private def householderToSingleZero {k : ℕ} (e : EuclideanSpace ℝ (Fin (k + 1))) (_he : ‖e‖ = 1) :
    EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
  if h : e = EuclideanSpace.single 0 1 then
    LinearIsometryEquiv.refl ℝ _
  else
    let e₀ : EuclideanSpace ℝ (Fin (k + 1)) := EuclideanSpace.single 0 1
    let u := e - e₀
    have hu : u ≠ 0 := sub_ne_zero.2 h
    have hu2 : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hu)
    let f : EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
      { toFun := fun x ↦ x - (2 * ⟪x, u⟫ / ‖u‖ ^ 2) • u
        map_add' := fun x y ↦ by
          rw [inner_add_left, mul_add, add_div, add_smul]; abel
        map_smul' := fun r x ↦ by
          dsimp only [RingHom.id_apply]
          rw [inner_smul_left, RCLike.conj_to_real]
          have hsc : 2 * (r * ⟪x, u⟫) / ‖u‖ ^ 2 = r * (2 * ⟪x, u⟫ / ‖u‖ ^ 2) := by ring
          rw [hsc, mul_smul, ← smul_sub] }
    have hinv : ∀ x, f (f x) = x := fun x ↦ by
      dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
      have hinner : ⟪x - (2 * ⟪x, u⟫ / ‖u‖ ^ 2) • u, u⟫ = -⟪x, u⟫ := by
        rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
          div_mul_cancel₀ _ hu2.ne']
        ring
      rw [hinner, mul_neg, neg_div, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hnorm : ∀ x, ‖f x‖ = ‖x‖ := fun x ↦ by
      dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
      have hsq : ‖x - (2 * ⟪x, u⟫ / ‖u‖ ^ 2) • u‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]
        field_simp [hu2.ne']
        ring
      nlinarith [norm_nonneg (x - (2 * ⟪x, u⟫ / ‖u‖ ^ 2) • u), norm_nonneg x]
    { toLinearEquiv :=
        { toFun := f
          invFun := f
          map_add' := f.map_add
          map_smul' := f.map_smul
          left_inv := hinv
          right_inv := hinv }
      norm_map' := hnorm }

private lemma householderToSingleZero_apply_self {k : ℕ}
    (e : EuclideanSpace ℝ (Fin (k + 1))) (he : ‖e‖ = 1) :
    householderToSingleZero e he e = EuclideanSpace.single 0 1 := by
  unfold householderToSingleZero
  split_ifs with h
  · simp [h]
  · set e₀ : EuclideanSpace ℝ (Fin (k + 1)) := EuclideanSpace.single 0 1
    change e - (2 * ⟪e, e - e₀⟫ / ‖e - e₀‖ ^ 2) • (e - e₀) = e₀
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hu : e - e₀ ≠ 0 := sub_ne_zero.2 h
    have hu2 : ‖e - e₀‖ ^ 2 = 2 * ⟪e, e - e₀⟫ := by
      rw [norm_sub_sq_real, he, he₀, inner_sub_right, real_inner_self_eq_norm_sq, he]
      ring
    rw [← hu2, div_self (sq_pos_of_pos (norm_pos_iff.2 hu)).ne', one_smul, sub_sub_cancel]

private lemma householderToSingleZero_apply_zero {k : ℕ}
    (e : EuclideanSpace ℝ (Fin (k + 1))) (he : ‖e‖ = 1)
    (x : EuclideanSpace ℝ (Fin (k + 1))) :
    (householderToSingleZero e he x) 0 = ⟪x, e⟫ := by
  have h1 : (householderToSingleZero e he x) 0 =
      ⟪householderToSingleZero e he x, EuclideanSpace.single 0 (1 : ℝ)⟫ := by
    rw [EuclideanSpace.inner_single_right]; simp
  rw [h1, ← householderToSingleZero_apply_self e he,
    (householderToSingleZero e he).inner_map_map]

/-- Measure-preserving continuous linear equivalence `EuclideanSpace ℝ (Fin (k + 1)) ≃L[ℝ] ℝ × E_k`
whose first coordinate is the inner product `⟪·, e⟫` along a unit vector `e`. -/
private def orthFrameEquiv {k : ℕ} (e : EuclideanSpace ℝ (Fin (k + 1))) (he : ‖e‖ = 1) :
    EuclideanSpace ℝ (Fin (k + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin k) :=
  let U := (householderToSingleZero e he).toContinuousLinearEquiv
  let C := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finCongr (Nat.add_comm 1 k))).symm.toContinuousLinearEquiv
  let S := (euclideanSplitEquiv 1 k).symm
  let P := realEquivEuclideanFinOne.symm.toContinuousLinearEquiv.prodCongr
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin k)))
  U.trans (C.trans (S.trans P))

private lemma orthFrameEquiv_fst {k : ℕ} (e : EuclideanSpace ℝ (Fin (k + 1))) (he : ‖e‖ = 1)
    (x : EuclideanSpace ℝ (Fin (k + 1))) :
    (orthFrameEquiv e he x).1 = ⟪x, e⟫ := by
  change ((euclideanSplitEquiv 1 k).symm
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (Nat.add_comm 1 k))).symm
      (householderToSingleZero e he x))).1 0 = ⟪x, e⟫
  rw [euclideanSplitEquiv_symm_fst_apply]
  have h0 : (finCongr (Nat.add_comm 1 k)) (Fin.castAdd k (0 : Fin 1)) = (0 : Fin (k + 1)) := by
    ext; simp
  rw [LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply]
  change (householderToSingleZero e he x)
    ((finCongr (Nat.add_comm 1 k)) (Fin.castAdd k (0 : Fin 1))) = ⟪x, e⟫
  rw [h0, householderToSingleZero_apply_zero]

private lemma measurePreserving_orthFrameEquiv {k : ℕ}
    (e : EuclideanSpace ℝ (Fin (k + 1))) (he : ‖e‖ = 1) :
    MeasurePreserving (orthFrameEquiv e he) volume (volume.prod volume) := by
  have hU : MeasurePreserving (householderToSingleZero e he) volume volume :=
    (householderToSingleZero e he).measurePreserving
  have hC : MeasurePreserving
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (Nat.add_comm 1 k))).symm
      volume volume :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (Nat.add_comm 1 k))).symm.measurePreserving
  have hS : MeasurePreserving (euclideanSplitEquiv 1 k).symm volume (volume.prod volume) := by
    have hmp := measurePreserving_euclideanSplitEquiv 1 k
    exact hmp.symm (euclideanSplitEquiv 1 k).toHomeomorph.toMeasurableEquiv
  have hP : MeasurePreserving
      (realEquivEuclideanFinOne.symm.toContinuousLinearEquiv.prodCongr
        (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin k))))
      (volume.prod volume) (volume.prod volume) :=
    realEquivEuclideanFinOne.symm.measurePreserving.prod (MeasurePreserving.id volume)
  exact hP.comp (hS.comp (hC.comp hU))

/-- Disintegration of integrals along a unit direction `e` over a compact convex set `K` yields a
bounded measurable nonnegative log-concave slice-volume density `ψ`. -/
private lemma convex_slice_integral_eq {k : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin (k + 1)))} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (a e : EuclideanSpace ℝ (Fin (k + 1))) (he : ‖e‖ = 1)
    {α β : ℝ} (hproj : ∀ x ∈ K, ⟪x - a, e⟫ ∈ Icc α β) :
    ∃ ψ : ℝ → ℝ, Measurable ψ ∧ (∀ s, 0 ≤ ψ s) ∧ (∃ M, ∀ s, ψ s ≤ M) ∧
      TauCeti.LogConcave (fun s ↦ ENNReal.ofReal (ψ s)) ∧
      ∀ h : ℝ → ℝ, Continuous h →
        (∫ x in K, h ⟪x - a, e⟫) = ∫ s in Icc α β, h s * ψ s := by
  let Φ := orthFrameEquiv e he
  let K' : Set (EuclideanSpace ℝ (Fin (k + 1))) := (fun x ↦ x - a) '' K
  let E : Set (ℝ × EuclideanSpace ℝ (Fin k)) := Φ '' K'
  have hK'_comp : IsCompact K' := hK_comp.image (continuous_id.sub continuous_const)
  have hK'_conv : Convex ℝ K' := by
    simpa [K', sub_eq_add_neg, add_comm] using hK_conv.translate (-a)
  have hE_comp : IsCompact E := hK'_comp.image Φ.continuous
  have hE_meas : MeasurableSet E := hE_comp.isClosed.measurableSet
  have hE_conv : Convex ℝ E := hK'_conv.linear_image Φ.toLinearMap
  let ψe : ℝ → ℝ≥0∞ := fun s ↦ volume (Prod.mk s ⁻¹' E)
  let ψ : ℝ → ℝ := fun s ↦ (ψe s).toReal
  have hE_snd_comp : IsCompact (Prod.snd '' E) := hE_comp.image continuous_snd
  obtain ⟨R, hR⟩ := hE_snd_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin k))
  have hslice_sub (s : ℝ) : Prod.mk s ⁻¹' E ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) R :=
    fun y hy ↦ hR ⟨(s, y), hy, rfl⟩
  have hψe_le (s : ℝ) : ψe s ≤ volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) R) :=
    measure_mono (hslice_sub s)
  have hψe_fin (s : ℝ) : ψe s ≠ ∞ :=
    ne_of_lt ((hψe_le s).trans_lt measure_closedBall_lt_top)
  have hψe_meas : Measurable ψe := by
    have h1 : ψe = fun s ↦ ∫⁻ y, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (s, y) ∂volume := by
      funext s
      have heq : (fun y ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (s, y)) =
          (Prod.mk s ⁻¹' E).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        funext y; by_cases hy : (s, y) ∈ E <;> simp [hy]
      rw [heq, lintegral_indicator (measurable_prodMk_left hE_meas)]
      simp [ψe]
    rw [h1]
    exact (measurable_const.indicator hE_meas).lintegral_prod_right'
  have hψe_lc : TauCeti.LogConcave ψe :=
    hE_conv.logConcave_measure_preimage_prodMk
      (fun _ hθ₀ hθ₁ ↦ TauCeti.hasPrekopaLeindler_volume (EuclideanSpace ℝ (Fin k)) hθ₀ hθ₁)
      hE_meas
  have hψ_ofReal : (fun s ↦ ENNReal.ofReal (ψ s)) = ψe := by
    funext s; exact ENNReal.ofReal_toReal (hψe_fin s)
  have hψ_zero_outside (s : ℝ) (hs : s ∉ Icc α β) : ψ s = 0 := by
    have hempty : Prod.mk s ⁻¹' E = ∅ := by
      ext y; simp only [mem_preimage, mem_empty_iff_false, iff_false]
      rintro ⟨_, ⟨x, hx, rfl⟩, hxy⟩
      have hfst : ⟪x - a, e⟫ = s := by
        rw [← orthFrameEquiv_fst e he (x - a)]
        exact congr_arg Prod.fst hxy
      exact hs (hfst ▸ hproj x hx)
    simp [ψ, ψe, hempty]
  refine ⟨ψ, hψe_meas.ennreal_toReal, fun _ ↦ ENNReal.toReal_nonneg,
    ⟨(volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) R)).toReal, fun s ↦
      ENNReal.toReal_mono measure_closedBall_lt_top.ne (hψe_le s)⟩,
    hψ_ofReal.symm ▸ hψe_lc, fun h hh ↦ ?_⟩
  have hmp : MeasurePreserving Φ volume (volume.prod volume) :=
    measurePreserving_orthFrameEquiv e he
  have hint_shift : (∫ x in K, h ⟪x - a, e⟫) = ∫ y in K', h ⟪y, e⟫ := by
    rw [← integral_indicator hK_comp.isClosed.measurableSet,
      ← integral_indicator hK'_comp.isClosed.measurableSet,
      ← integral_sub_right_eq_self (μ := volume) (K'.indicator fun y ↦ h ⟪y, e⟫) a]
    congr 1 with x
    have hx_iff : x - a ∈ K' ↔ x ∈ K := by
      constructor
      · rintro ⟨z, hz, hzx⟩; rwa [sub_left_inj.1 hzx] at hz
      · exact fun hx ↦ ⟨x, hx, rfl⟩
    by_cases hx : x ∈ K <;> simp [hx, hx_iff]
  have hint_phi : (∫ y in K', h ⟪y, e⟫) = ∫ p in E, h p.1 ∂(volume.prod volume) := by
    rw [← integral_indicator hK'_comp.isClosed.measurableSet,
      ← integral_indicator hE_meas]
    have hcomp := hmp.integral_comp Φ.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (E.indicator fun p : ℝ × EuclideanSpace ℝ (Fin k) ↦ h p.1)
    rw [← hcomp]
    congr 1 with y
    have hy_iff : Φ y ∈ E ↔ y ∈ K' :=
      ⟨fun ⟨z, hz, hzy⟩ ↦ Φ.injective hzy ▸ hz, fun hy ↦ ⟨y, hy, rfl⟩⟩
    by_cases hy : y ∈ K' <;> simp [hy, hy_iff, Φ, orthFrameEquiv_fst]
  have hint_E : Integrable (E.indicator fun p : ℝ × EuclideanSpace ℝ (Fin k) ↦ h p.1)
      (volume.prod volume) := by
    rw [integrable_indicator_iff hE_meas]
    exact (hh.comp continuous_fst).continuousOn.integrableOn_compact hE_comp
  rw [hint_shift, hint_phi, ← integral_indicator hE_meas, integral_prod _ hint_E]
  have hinner (s : ℝ) :
      (∫ y, E.indicator (fun p : ℝ × EuclideanSpace ℝ (Fin k) ↦ h p.1) (s, y)) = h s * ψ s := by
    have heq : (fun y ↦ E.indicator (fun p : ℝ × EuclideanSpace ℝ (Fin k) ↦ h p.1) (s, y)) =
        (Prod.mk s ⁻¹' E).indicator (fun _ ↦ h s) := by
      funext y; by_cases hy : (s, y) ∈ E <;> simp [hy]
    rw [heq, integral_indicator (measurable_prodMk_left hE_meas), setIntegral_const,
      smul_eq_mul, mul_comm, Measure.real_def]
  simp_rw [hinner]
  rw [← integral_indicator measurableSet_Icc]
  congr 1 with s
  by_cases hs : s ∈ Icc α β
  · simp [hs]
  · simp [hs, hψ_zero_outside s hs]

/-- Proper affine hyperplane `{x | cos θ * (x i - q₁) + sin θ * (x j - q₂) = 0}` (`i ≠ j`) has
Lebesgue measure zero. -/
private lemma volume_rot_hyperplane_eq_zero {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    (q₁ q₂ θ : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin d) |
      Real.cos θ * (x i - q₁) + Real.sin θ * (x j - q₂) = 0} = 0 := by
  let f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ Real.cos θ * x i + Real.sin θ * x j
      map_add' := fun x y ↦ by simp; ring
      map_smul' := fun r x ↦ by simp; ring }
  let q₀ : EuclideanSpace ℝ (Fin d) :=
    q₁ • EuclideanSpace.single i 1 + q₂ • EuclideanSpace.single j 1
  have hq₀i : q₀ i = q₁ := by simp [q₀, hij.symm]
  have hq₀j : q₀ j = q₂ := by simp [q₀, hij]
  let P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) := AffineSubspace.mk' q₀ (LinearMap.ker f)
  have hne : P ≠ ⊤ := by
    intro htop
    let v : EuclideanSpace ℝ (Fin d) :=
      Real.cos θ • EuclideanSpace.single i 1 + Real.sin θ • EuclideanSpace.single j 1
    have hmem : q₀ + v ∈ P := by rw [htop]; trivial
    have hker : v ∈ LinearMap.ker f := by
      have := AffineSubspace.vsub_mem_direction hmem (AffineSubspace.self_mem_mk' q₀ _)
      simpa [P] using this
    have hfv : f v = 1 := by
      have hvi : v i = Real.cos θ := by simp [v, hij.symm]
      have hvj : v j = Real.sin θ := by simp [v, hij]
      change Real.cos θ * v i + Real.sin θ * v j = 1
      rw [hvi, hvj]
      nlinarith [Real.cos_sq_add_sin_sq θ]
    rw [LinearMap.mem_ker, hfv] at hker
    norm_num at hker
  have hset : {x : EuclideanSpace ℝ (Fin d) |
      Real.cos θ * (x i - q₁) + Real.sin θ * (x j - q₂) = 0} = (P : Set _) := by
    ext x
    simp only [mem_ofPred_eq, SetLike.mem_coe, P, AffineSubspace.mem_mk', vsub_eq_sub,
      LinearMap.mem_ker, f, LinearMap.coe_mk, AddHom.coe_mk, PiLp.sub_apply, hq₀i, hq₀j]
  rw [hset]
  exact Measure.addHaar_affineSubspace volume P hne

/-- Single 2D-projection hyperplane bisection step: given compact convex `K` with strictly positive
integrals of continuous `g₁, g₂`, and coordinates `i ≠ j` with rational target `(q₁, q₂)`, find a
halfspace cut `K' ⊆ K` preserving strict positivity of both integrals while excluding `(q₁, q₂)`
from the interior of the `(i, j)`-projection of `K'`. -/
private lemma halfspace_bisection_step {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg₁_cont : ContinuousOn g₁ K) (hg₂_cont : ContinuousOn g₂ K)
    (hg₁_pos : 0 < ∫ x in K, g₁ x) (hg₂_pos : 0 < ∫ x in K, g₂ x)
    {i j : Fin d} (hij : i ≠ j) (q₁ q₂ : ℚ) :
    ∃ K' ⊆ K, IsCompact K' ∧ Convex ℝ K' ∧
      0 < (∫ x in K', g₁ x) ∧ 0 < (∫ x in K', g₂ x) ∧
      ((q₁ : ℝ), (q₂ : ℝ)) ∉ interior ((fun x : EuclideanSpace ℝ (Fin d) ↦ (x i, x j)) '' K') := by
  let L : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun θ x ↦
    Real.cos θ * (x i - (q₁ : ℝ)) + Real.sin θ * (x j - (q₂ : ℝ))
  let Hpos : ℝ → Set (EuclideanSpace ℝ (Fin d)) := fun θ ↦ {x | 0 ≤ L θ x}
  let Hneg : ℝ → Set (EuclideanSpace ℝ (Fin d)) := fun θ ↦ {x | L θ x ≤ 0}
  have hL_cont (θ : ℝ) : Continuous (L θ) := by
    unfold L
    exact (continuous_const.mul ((PiLp.continuous_apply 2 _ i).sub continuous_const)).add
      (continuous_const.mul ((PiLp.continuous_apply 2 _ j).sub continuous_const))
  have hHpos_closed (θ : ℝ) : IsClosed (Hpos θ) := isClosed_le continuous_const (hL_cont θ)
  have hHneg_closed (θ : ℝ) : IsClosed (Hneg θ) := isClosed_le (hL_cont θ) continuous_const
  have hL_aff (θ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) (a b : ℝ) (hab : a + b = 1) :
      L θ (a • x + b • y) = a * L θ x + b * L θ y := by
    dsimp only [L]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc Real.cos θ * (a * x i + b * y i - (q₁ : ℝ)) +
            Real.sin θ * (a * x j + b * y j - (q₂ : ℝ))
        = Real.cos θ * (a * x i + b * y i - (a + b) * (q₁ : ℝ)) +
            Real.sin θ * (a * x j + b * y j - (a + b) * (q₂ : ℝ)) := by
          rw [hab, one_mul, one_mul]
      _ = a * (Real.cos θ * (x i - (q₁ : ℝ)) + Real.sin θ * (x j - (q₂ : ℝ))) +
            b * (Real.cos θ * (y i - (q₁ : ℝ)) + Real.sin θ * (y j - (q₂ : ℝ))) := by ring
  have hHpos_conv (θ : ℝ) : Convex ℝ (Hpos θ) := by
    intro x hx y hy a b ha hb hab
    change 0 ≤ L θ (a • x + b • y)
    rw [hL_aff θ x y a b hab]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hHneg_conv (θ : ℝ) : Convex ℝ (Hneg θ) := by
    intro x hx y hy a b ha hb hab
    change L θ (a • x + b • y) ≤ 0
    rw [hL_aff θ x y a b hab]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx) (mul_nonpos_of_nonneg_of_nonpos hb hy)
  have hsplit (θ : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) (hg : ContinuousOn g K) :
      (∫ x in K ∩ Hpos θ, g x) + (∫ x in K ∩ Hneg θ, g x) = ∫ x in K, g x := by
    have hg_int : IntegrableOn g K volume := hg.integrableOn_compact hK_comp
    let Hlt : Set (EuclideanSpace ℝ (Fin d)) := {x | L θ x < 0}
    have hHlt_meas : MeasurableSet Hlt :=
      (isOpen_lt (hL_cont θ) continuous_const).measurableSet
    have hae : (K ∩ Hlt : Set _) =ᵐ[volume] (K ∩ Hneg θ : Set _) := by
      filter_upwards [compl_mem_ae_iff.2 (volume_rot_hyperplane_eq_zero hij q₁ q₂ θ)] with x hx
      have hne : L θ x ≠ 0 := hx
      change (x ∈ K ∧ L θ x < 0) ↔ (x ∈ K ∧ L θ x ≤ 0)
      exact ⟨fun ⟨hK, hlt⟩ ↦ ⟨hK, hlt.le⟩, fun ⟨hK, hle⟩ ↦ ⟨hK, lt_of_le_of_ne hle hne⟩⟩
    rw [← setIntegral_congr_set hae]
    have hdisj : Disjoint (K ∩ Hpos θ) (K ∩ Hlt) :=
      disjoint_left.2 fun x hx1 hx2 ↦ by
        have hge : 0 ≤ L θ x := hx1.2
        have hlt : L θ x < 0 := hx2.2
        exact not_lt.2 hge hlt
    rw [← setIntegral_union hdisj (hK_comp.isClosed.measurableSet.inter hHlt_meas)
      (hg_int.mono_set inter_subset_left) (hg_int.mono_set inter_subset_left)]
    have hunion_eq : (K ∩ Hpos θ) ∪ (K ∩ Hlt) = K := by
      ext x
      change (x ∈ K ∧ 0 ≤ L θ x) ∨ (x ∈ K ∧ L θ x < 0) ↔ x ∈ K
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx; rcases lt_or_ge (L θ x) 0 with h | h
        · exact Or.inr ⟨hx, h⟩
        · exact Or.inl ⟨hx, h⟩
    rw [hunion_eq]
  let h : ℝ → ℝ := fun θ ↦ (∫ x in K ∩ Hpos θ, g₁ x) - (∫ x in K ∩ Hneg θ, g₁ x)
  have hh_eq (θ : ℝ) : h θ = 2 * (∫ x in K ∩ Hpos θ, g₁ x) - ∫ x in K, g₁ x := by
    dsimp only [h]; linarith [hsplit θ g₁ hg₁_cont]
  have hh_cont : Continuous h := by
    have hpos_cont : Continuous (fun θ ↦ ∫ x in K ∩ Hpos θ, g₁ x) := by
      rw [continuous_iff_continuousAt]
      intro θ₀
      have heq (θ : ℝ) :
          (∫ x in K ∩ Hpos θ, g₁ x) = ∫ x, (Hpos θ).indicator (K.indicator g₁) x := by
        rw [← integral_indicator
          (hK_comp.isClosed.measurableSet.inter (hHpos_closed θ).measurableSet)]
        congr 1 with x
        by_cases hx1 : x ∈ K <;> by_cases hx2 : x ∈ Hpos θ <;> simp [hx1, hx2]
      simp_rw [heq]
      have hKg₁_int : Integrable (K.indicator g₁) volume :=
        (integrable_indicator_iff hK_comp.isClosed.measurableSet).2
          (hg₁_cont.integrableOn_compact hK_comp)
      refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖K.indicator g₁ x‖)
        (Eventually.of_forall fun θ ↦
          (hKg₁_int.indicator (hHpos_closed θ).measurableSet).aestronglyMeasurable)
        (Eventually.of_forall fun θ ↦ Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ Hpos θ <;> simp [hx])
        hKg₁_int.norm ?_
      filter_upwards [compl_mem_ae_iff.2 (volume_rot_hyperplane_eq_zero hij q₁ q₂ θ₀)] with x hx
      have hL_x_cont : Continuous (fun θ ↦ L θ x) := by
        unfold L; fun_prop
      have hne : L θ₀ x ≠ 0 := hx
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine tendsto_const_nhds.congr' ?_
        have hev : ∀ᶠ θ in 𝓝 θ₀, L θ x < 0 := hL_x_cont.continuousAt.eventually (gt_mem_nhds hlt)
        exact hev.mono fun θ hθ ↦ by simp [Hpos, not_le.2 hθ, not_le.2 hlt]
      · refine tendsto_const_nhds.congr' ?_
        have hev : ∀ᶠ θ in 𝓝 θ₀, 0 < L θ x := hL_x_cont.continuousAt.eventually (lt_mem_nhds hgt)
        exact hev.mono fun θ hθ ↦ by simp [Hpos, hθ.le, hgt.le]
    have hfun : h = fun θ ↦ 2 * (∫ x in K ∩ Hpos θ, g₁ x) - ∫ x in K, g₁ x := funext hh_eq
    rw [hfun]
    exact (continuous_const.mul hpos_cont).sub continuous_const
  have hh_pi : h Real.pi = -h 0 := by
    have hLp (x : EuclideanSpace ℝ (Fin d)) : L Real.pi x = -L 0 x := by
      simp [L, Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero]
    have h1 : Hpos Real.pi = Hneg 0 := by
      ext x; simp [Hpos, Hneg, hLp]
    have h2 : Hneg Real.pi = Hpos 0 := by
      ext x; simp [Hpos, Hneg, hLp]
    dsimp only [h]; rw [h1, h2]; ring
  have hex_root : ∃ θ ∈ Icc (0 : ℝ) Real.pi, h θ = 0 := by
    rcases le_total (h 0) 0 with h0 | h0
    · exact intermediate_value_Icc Real.pi_pos.le hh_cont.continuousOn
        ⟨h0, by linarith [hh_pi]⟩
    · exact intermediate_value_Icc' Real.pi_pos.le hh_cont.continuousOn
        ⟨by linarith [hh_pi], h0⟩
  obtain ⟨θ, _, hθ⟩ := hex_root
  have hg₁_pos_half : 0 < ∫ x in K ∩ Hpos θ, g₁ x := by
    have h1 := hsplit θ g₁ hg₁_cont
    dsimp only [h] at hθ
    linarith
  have hg₁_neg_half : 0 < ∫ x in K ∩ Hneg θ, g₁ x := by
    have h1 := hsplit θ g₁ hg₁_cont
    dsimp only [h] at hθ
    linarith
  have hno_int_pos :
      ((q₁ : ℝ), (q₂ : ℝ)) ∉ interior ((fun x : EuclideanSpace ℝ (Fin d) ↦ (x i, x j)) ''
        (K ∩ Hpos θ)) := by
    intro hmem
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior _ hmem
    let p : ℝ × ℝ := ((q₁ : ℝ) - (ε / 2) * Real.cos θ, (q₂ : ℝ) - (ε / 2) * Real.sin θ)
    have hp_ball : p ∈ Metric.ball ((q₁ : ℝ), (q₂ : ℝ)) ε := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      simp only [p, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_mul,
        abs_of_pos (half_pos hε)]
      constructor
      · exact (mul_le_of_le_one_right (half_pos hε).le (Real.abs_cos_le_one θ)).trans_lt
          (half_lt_self hε)
      · exact (mul_le_of_le_one_right (half_pos hε).le (Real.abs_sin_le_one θ)).trans_lt
          (half_lt_self hε)
    obtain ⟨x, ⟨_, hxH⟩, hxp⟩ := interior_subset (hball hp_ball)
    have hxi : x i = (q₁ : ℝ) - (ε / 2) * Real.cos θ := congr_arg Prod.fst hxp
    have hxj : x j = (q₂ : ℝ) - (ε / 2) * Real.sin θ := congr_arg Prod.snd hxp
    have hLx : L θ x = -(ε / 2) := by
      dsimp only [L]; rw [hxi, hxj]
      nlinarith [Real.cos_sq_add_sin_sq θ]
    have : 0 ≤ L θ x := hxH
    linarith
  have hno_int_neg :
      ((q₁ : ℝ), (q₂ : ℝ)) ∉ interior ((fun x : EuclideanSpace ℝ (Fin d) ↦ (x i, x j)) ''
        (K ∩ Hneg θ)) := by
    intro hmem
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior _ hmem
    let p : ℝ × ℝ := ((q₁ : ℝ) + (ε / 2) * Real.cos θ, (q₂ : ℝ) + (ε / 2) * Real.sin θ)
    have hp_ball : p ∈ Metric.ball ((q₁ : ℝ), (q₂ : ℝ)) ε := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      simp only [p, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos (half_pos hε)]
      constructor
      · exact (mul_le_of_le_one_right (half_pos hε).le (Real.abs_cos_le_one θ)).trans_lt
          (half_lt_self hε)
      · exact (mul_le_of_le_one_right (half_pos hε).le (Real.abs_sin_le_one θ)).trans_lt
          (half_lt_self hε)
    obtain ⟨x, ⟨_, hxH⟩, hxp⟩ := interior_subset (hball hp_ball)
    have hxi : x i = (q₁ : ℝ) + (ε / 2) * Real.cos θ := congr_arg Prod.fst hxp
    have hxj : x j = (q₂ : ℝ) + (ε / 2) * Real.sin θ := congr_arg Prod.snd hxp
    have hLx : L θ x = ε / 2 := by
      dsimp only [L]; rw [hxi, hxj]
      nlinarith [Real.cos_sq_add_sin_sq θ]
    have : L θ x ≤ 0 := hxH
    linarith
  have hsplit2 := hsplit θ g₂ hg₂_cont
  by_cases hpos2 : 0 < ∫ x in K ∩ Hpos θ, g₂ x
  · exact ⟨K ∩ Hpos θ, inter_subset_left, hK_comp.inter_right (hHpos_closed θ),
      hK_conv.inter (hHpos_conv θ), hg₁_pos_half, hpos2, hno_int_pos⟩
  · exact ⟨K ∩ Hneg θ, inter_subset_left, hK_comp.inter_right (hHneg_closed θ),
      hK_conv.inter (hHneg_conv θ), hg₁_neg_half, by linarith, hno_int_neg⟩

/-- If a nonempty compact convex set `K ⊆ EuclideanSpace ℝ (Fin d)` has no rational point in the
interior of any coordinate 2D projection `(x i, x j)` (`i ≠ j`), then `K` is a line segment
`segment ℝ a b` for some `a, b ∈ K`. -/
private lemma compact_convex_segment_of_no_2d_interior {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    (hK_conv : Convex ℝ K)
    (hno : ∀ i j : Fin d, i ≠ j → ∀ q₁ q₂ : ℚ,
      ((q₁ : ℝ), (q₂ : ℝ)) ∉ interior ((fun x : EuclideanSpace ℝ (Fin d) ↦ (x i, x j)) '' K)) :
    ∃ a ∈ K, ∃ b ∈ K, K = segment ℝ a b := by
  have hdep : ∀ p ∈ K, ∀ q ∈ K, ∀ r ∈ K, q ≠ p → ∃ t : ℝ, r - p = t • (q - p) := by
    intro p hp q hq r hr hqp
    let u := q - p
    let v := r - p
    have hu_ne : u ≠ 0 := sub_ne_zero.2 hqp
    have hdet0 : ∀ i j : Fin d, u i * v j - u j * v i = 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij; ring
      · by_contra hdet
        let π : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ × ℝ :=
          { toFun := fun x ↦ (x i, x j)
            map_add' := fun x y ↦ by simp
            map_smul' := fun c x ↦ by simp }
        have hπK_conv : Convex ℝ (π '' K) := hK_conv.linear_image π
        have hspan : affineSpan ℝ (π '' K) = ⊤ := by
          rw [eq_top_iff]
          intro z _
          have hmem_p : π p ∈ affineSpan ℝ (π '' K) :=
            subset_affineSpan ℝ _ ⟨p, hp, rfl⟩
          have hmem_q : π q ∈ affineSpan ℝ (π '' K) :=
            subset_affineSpan ℝ _ ⟨q, hq, rfl⟩
          have hmem_r : π r ∈ affineSpan ℝ (π '' K) :=
            subset_affineSpan ℝ _ ⟨r, hr, rfl⟩
          have hdir_u : (u i, u j) ∈ (affineSpan ℝ (π '' K)).direction := by
            have h := AffineSubspace.vsub_mem_direction hmem_q hmem_p
            have heq : π q -ᵥ π p = (u i, u j) := by
              change (q i - p i, q j - p j) = ((q - p) i, (q - p) j)
              simp
            rwa [heq] at h
          have hdir_v : (v i, v j) ∈ (affineSpan ℝ (π '' K)).direction := by
            have h := AffineSubspace.vsub_mem_direction hmem_r hmem_p
            have heq : π r -ᵥ π p = (v i, v j) := by
              change (r i - p i, r j - p j) = ((r - p) i, (r - p) j)
              simp
            rwa [heq] at h
          let c₁ : ℝ := ((z.1 - p i) * v j - (z.2 - p j) * v i) / (u i * v j - u j * v i)
          let c₂ : ℝ := (u i * (z.2 - p j) - u j * (z.1 - p i)) / (u i * v j - u j * v i)
          have hcomb : c₁ • (u i, u j) + c₂ • (v i, v j) = z -ᵥ π p := by
            ext
            · change c₁ * u i + c₂ * v i = z.1 - p i
              dsimp only [c₁, c₂]
              rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]
              ring
            · change c₁ * u j + c₂ * v j = z.2 - p j
              dsimp only [c₁, c₂]
              rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]
              ring
          have hdir_z : z -ᵥ π p ∈ (affineSpan ℝ (π '' K)).direction := by
            rw [← hcomb]
            exact Submodule.add_mem _ (Submodule.smul_mem _ _ hdir_u)
              (Submodule.smul_mem _ _ hdir_v)
          simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hdir_z hmem_p
        obtain ⟨z, hz⟩ := hπK_conv.interior_nonempty_iff_affineSpan_eq_top.2 hspan
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
        obtain ⟨q₁, hq₁_lt, hq₁_gt⟩ := exists_rat_btwn (sub_lt_self z.1 hε)
        obtain ⟨q₂, hq₂_lt, hq₂_gt⟩ := exists_rat_btwn (sub_lt_self z.2 hε)
        have hq_mem : ((q₁ : ℝ), (q₂ : ℝ)) ∈ Metric.ball z ε := by
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
          constructor <;> rw [Real.dist_eq, abs_lt] <;> constructor <;> linarith
        exact hno i j hij q₁ q₂ (hball hq_mem)
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, u i₀ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hu_ne (by ext i; exact hall i)
    refine ⟨v i₀ / u i₀, ?_⟩
    ext j
    simp only [PiLp.smul_apply, smul_eq_mul]
    have h0 := hdet0 i₀ j
    change v j = v i₀ / u i₀ * u j
    field_simp [hi₀]; linarith
  obtain ⟨p, hp⟩ := hK_ne
  by_cases hsing : ∀ q ∈ K, q = p
  · refine ⟨p, hp, p, hp, ?_⟩
    ext x; simp only [segment_same, mem_singleton_iff]
    exact ⟨fun hx ↦ hsing x hx, fun hx ↦ hx ▸ hp⟩
  · push Not at hsing
    obtain ⟨q, hq, hqp⟩ := hsing
    let e := ‖q - p‖⁻¹ • (q - p)
    have hqp_pos : 0 < ‖q - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hqp)
    have he : ‖e‖ = 1 := by
      dsimp only [e]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hqp_pos.le),
        inv_mul_cancel₀ hqp_pos.ne']
    have hcoord (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ K) : x = p + ⟪x - p, e⟫ • e := by
      obtain ⟨t, ht⟩ := hdep p hp q hq x hx hqp
      have hxp : x - p = (t * ‖q - p‖) • e := by
        dsimp only [e]; rw [ht, smul_smul, mul_assoc, mul_inv_cancel₀ hqp_pos.ne', mul_one]
      have hinner : ⟪x - p, e⟫ = t * ‖q - p‖ := by
        rw [hxp, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, he]; ring
      rw [hinner, ← hxp, add_sub_cancel]
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ⟪x - p, e⟫
    let T : Set ℝ := f '' K
    have hf_cont : Continuous f := by
      unfold f; exact (continuous_id.sub continuous_const).inner continuous_const
    have hT_comp : IsCompact T := hK_comp.image hf_cont
    have hT_ne : T.Nonempty := ⟨0, p, hp, by simp [f]⟩
    have hT_conv : Convex ℝ T := by
      intro s₁ hs₁ s₂ hs₂ a b ha hb hab
      obtain ⟨x₁, hx₁, rfl⟩ := hs₁
      obtain ⟨x₂, hx₂, rfl⟩ := hs₂
      refine ⟨a • x₁ + b • x₂, hK_conv hx₁ hx₂ ha hb hab, ?_⟩
      dsimp only [f]
      have hsub : a • x₁ + b • x₂ - p = a • (x₁ - p) + b • (x₂ - p) := by
        rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
      rw [hsub, inner_add_left, inner_smul_left, inner_smul_left,
        RCLike.conj_to_real, RCLike.conj_to_real]
      rfl
    let tmin := sInf T
    let tmax := sSup T
    have htmin_mem : tmin ∈ T := hT_comp.isClosed.csInf_mem hT_ne hT_comp.isBounded.bddBelow
    have htmax_mem : tmax ∈ T := hT_comp.isClosed.csSup_mem hT_ne hT_comp.isBounded.bddAbove
    have hT_eq : T = Icc tmin tmax := by
      ext t; constructor
      · intro ht
        exact ⟨csInf_le hT_comp.isBounded.bddBelow ht, le_csSup hT_comp.isBounded.bddAbove ht⟩
      · intro ht
        exact hT_conv.ordConnected.out htmin_mem htmax_mem ht
    obtain ⟨a, ha, hfa⟩ := htmin_mem
    obtain ⟨b, hb, hfb⟩ := htmax_mem
    refine ⟨a, ha, b, hb, ?_⟩
    have ha_eq : a = p + tmin • e := by rw [← hfa]; exact hcoord a ha
    have hb_eq : b = p + tmax • e := by rw [← hfb]; exact hcoord b hb
    ext x; constructor
    · intro hx
      have hfx : f x ∈ Icc tmin tmax := hT_eq ▸ ⟨x, hx, rfl⟩
      rcases eq_or_lt_of_le (hfx.1.trans hfx.2) with hEq | hlt
      · have hfx_eq : ⟪x - p, e⟫ = tmin := le_antisymm (hEq ▸ hfx.2) hfx.1
        have hx_eq : x = a := by rw [hcoord x hx, hfx_eq, ha_eq]
        rw [hx_eq]; exact left_mem_segment ℝ a b
      · let θ := (f x - tmin) / (tmax - tmin)
        have hd : 0 < tmax - tmin := sub_pos.2 hlt
        refine ⟨1 - θ, θ, sub_nonneg.2 ((div_le_one hd).2 (by linarith [hfx.2])),
          div_nonneg (sub_nonneg.2 hfx.1) hd.le, by ring, ?_⟩
        rw [ha_eq, hb_eq, hcoord x hx]
        have hcomb : (1 - θ) * tmin + θ * tmax = f x := by
          dsimp only [θ]; field_simp [hd.ne']; ring
        calc (1 - θ) • (p + tmin • e) + θ • (p + tmax • e)
            = ((1 - θ) + θ) • p + ((1 - θ) * tmin + θ * tmax) • e := by module
          _ = p + f x • e := by rw [sub_add_cancel, one_smul, hcomb]
    · intro hx
      exact hK_conv.segment_subset ha hb hx

/-! ### Section 3: Euclidean four-function inequality on closed balls -/

private lemma setIntegral_Icc_affine {α β : ℝ} (hαβ : α < β) (g : ℝ → ℝ) :
    (∫ s in Icc α β, g s) =
      (β - α) * ∫ u in Icc (0 : ℝ) 1, g ((β - α) * u + α) := by
  let L := β - α
  have hL_pos : 0 < L := sub_pos.2 hαβ
  have hL : L ≠ 0 := hL_pos.ne'
  let F : ℝ → ℝ := fun y ↦ (Icc α β).indicator g (y + α)
  have h1 : (∫ s in Icc α β, g s) = ∫ y, F y := by
    rw [← integral_indicator measurableSet_Icc, ← integral_add_right_eq_self _ α]
  have h2 : (∫ y, F y) = L * ∫ u, F (L * u) := by
    have hmap : Measure.map (fun x : ℝ ↦ L * x) volume =
        Measure.map (Homeomorph.mulLeft₀ L hL).toMeasurableEquiv volume := rfl
    conv_lhs => rw [← Real.smul_map_volume_mul_left hL]
    rw [integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg L), abs_of_pos hL_pos,
      smul_eq_mul, hmap,
      (Homeomorph.mulLeft₀ L hL).toMeasurableEquiv.measurableEmbedding.integral_map]
    rfl
  rw [h1, h2, ← integral_indicator measurableSet_Icc]
  congr 2 with u
  have hiff : L * u + α ∈ Icc α β ↔ u ∈ Icc (0 : ℝ) 1 := by
    simp only [mem_Icc, L]
    constructor
    · rintro ⟨hlo, hhi⟩
      refine ⟨by nlinarith, ?_⟩
      by_contra hgt
      push Not at hgt
      have hmul : (β - α) * 1 < (β - α) * u := mul_lt_mul_of_pos_left hgt hL_pos
      linarith
    · rintro ⟨hlo, hhi⟩
      exact ⟨by nlinarith, by nlinarith⟩
  by_cases hu : u ∈ Icc (0 : ℝ) 1
  · simp [F, L, hu, hiff.2 hu]
  · have hnu : L * u + α ∉ Icc α β := fun h ↦ hu (hiff.1 h)
    simp [F, L, hu, hnu]

private lemma logConcave_four_function_Icc_general {α β : ℝ} (hαβ : α < β)
    {v φ ρ : ℝ → ℝ} (hv : ContDiff ℝ 1 v) (hv_nn : ∀ s, 0 ≤ v s)
    (hφ_cont : Continuous φ) (hφ_le : ∀ s, φ s ≤ 1)
    (hsupp : ∀ s, φ s ≠ 0 → v s = 0)
    (hρ_meas : Measurable ρ) (hρ_nn : ∀ s, 0 ≤ ρ s) (hρ_bdd : ∃ M, ∀ s, ρ s ≤ M)
    (hρ_lc : TauCeti.LogConcave (fun s ↦ ENNReal.ofReal (ρ s))) (s₀ : ℝ) :
    (∫ s in Icc α β, v s * ρ s) * (∫ s in Icc α β, φ s * ρ s) ≤
      16 * (∫ s in Icc α β, |deriv v s| * ρ s) *
        (∫ s in Icc α β, |s - s₀| * ρ s) := by
  let L := β - α
  have hL_pos : 0 < L := sub_pos.2 hαβ
  let V : ℝ → ℝ := fun u ↦ v (L * u + α)
  let Φ : ℝ → ℝ := fun u ↦ φ (L * u + α)
  let Ρ : ℝ → ℝ := fun u ↦ ρ (L * u + α)
  let u₀ : ℝ := (s₀ - α) / L
  have hV : ContDiff ℝ 1 V := hv.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  have hV_deriv (u : ℝ) : deriv V u = L * deriv v (L * u + α) := by
    have hd1 : HasDerivAt (fun u : ℝ ↦ L * u + α) L u := by
      simpa using ((hasDerivAt_id u).const_mul L).add_const α
    have hd2 : HasDerivAt v (deriv v (L * u + α)) (L * u + α) :=
      (hv.differentiable one_ne_zero (L * u + α)).hasDerivAt
    change deriv (v ∘ fun u : ℝ ↦ L * u + α) u = L * deriv v (L * u + α)
    rw [(hd2.comp u hd1).deriv, mul_comm]
  obtain ⟨M, hM⟩ := hρ_bdd
  have hΡ_lc : TauCeti.LogConcave (fun u ↦ ENNReal.ofReal (Ρ u)) := by
    let lin : ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun u ↦ L * u
        map_add' := fun x y ↦ by ring
        map_smul' := fun c x ↦ by simp; ring }
    have heq : (fun u ↦ ENNReal.ofReal (Ρ u)) = fun u ↦ ENNReal.ofReal (ρ (α + lin u)) := by
      funext u; simp [Ρ, lin, add_comm]
    rw [heq]
    exact logConcave_comp_affine hρ_lc α lin
  have hΦ_cont : Continuous Φ :=
    hφ_cont.comp ((continuous_const.mul continuous_id).add continuous_const)
  have hΡ_meas : Measurable Ρ :=
    hρ_meas.comp ((measurable_const.mul measurable_id).add measurable_const)
  have hbase := logConcave_four_function_Icc hV (fun u ↦ hv_nn _)
    hΦ_cont (fun u ↦ hφ_le _) (fun u hu ↦ hsupp _ hu)
    hΡ_meas (fun u ↦ hρ_nn _) ⟨M, fun u ↦ hM _⟩ hΡ_lc u₀
  rw [setIntegral_Icc_affine hαβ (fun s ↦ v s * ρ s),
    setIntegral_Icc_affine hαβ (fun s ↦ φ s * ρ s),
    setIntegral_Icc_affine hαβ (fun s ↦ |deriv v s| * ρ s),
    setIntegral_Icc_affine hαβ (fun s ↦ |s - s₀| * ρ s)]
  have h3 : (∫ u in Icc (0 : ℝ) 1, |deriv v (L * u + α)| * Ρ u) =
      L⁻¹ * ∫ u in Icc (0 : ℝ) 1, |deriv V u| * Ρ u := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun u _ ↦ ?_
    rw [hV_deriv u, abs_mul, abs_of_pos hL_pos]
    field_simp [hL_pos.ne']
  have h4 : (∫ u in Icc (0 : ℝ) 1, |(L * u + α) - s₀| * Ρ u) =
      L * ∫ u in Icc (0 : ℝ) 1, |u - u₀| * Ρ u := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun u _ ↦ ?_
    have hsub : (L * u + α) - s₀ = L * (u - u₀) := by
      dsimp only [u₀]; field_simp [hL_pos.ne']; ring
    rw [hsub, abs_mul, abs_of_pos hL_pos, mul_assoc]
  change (L * ∫ u in Icc (0 : ℝ) 1, V u * Ρ u) * (L * ∫ u in Icc (0 : ℝ) 1, Φ u * Ρ u) ≤
    16 * (L * ∫ u in Icc (0 : ℝ) 1, |deriv v (L * u + α)| * Ρ u) *
      (L * ∫ u in Icc (0 : ℝ) 1, |(L * u + α) - s₀| * Ρ u)
  rw [h3, h4]
  have hL_cancel : L * (L⁻¹ * ∫ u in Icc (0 : ℝ) 1, |deriv V u| * Ρ u) =
      ∫ u in Icc (0 : ℝ) 1, |deriv V u| * Ρ u := by field_simp [hL_pos.ne']
  rw [hL_cancel]
  calc (L * ∫ u in Icc (0 : ℝ) 1, V u * Ρ u) * (L * ∫ u in Icc (0 : ℝ) 1, Φ u * Ρ u)
      = L ^ 2 * ((∫ u in Icc (0 : ℝ) 1, V u * Ρ u) * (∫ u in Icc (0 : ℝ) 1, Φ u * Ρ u)) := by
        ring
    _ ≤ L ^ 2 * (16 * (∫ u in Icc (0 : ℝ) 1, |deriv V u| * Ρ u) *
          (∫ u in Icc (0 : ℝ) 1, |u - u₀| * Ρ u)) :=
        mul_le_mul_of_nonneg_left hbase (sq_nonneg L)
    _ = 16 * (∫ u in Icc (0 : ℝ) 1, |deriv V u| * Ρ u) *
          (L * (L * ∫ u in Icc (0 : ℝ) 1, |u - u₀| * Ρ u)) := by ring

private lemma exists_needle_bisection {k : ℕ}
    {K₀ : Set (EuclideanSpace ℝ (Fin (k + 1)))}
    (hK₀_comp : IsCompact K₀) (hK₀_conv : Convex ℝ K₀)
    {g₁ g₂ : EuclideanSpace ℝ (Fin (k + 1)) → ℝ}
    (hg₁_cont : Continuous g₁) (hg₂_cont : Continuous g₂)
    (hg₁_pos : 0 < ∫ x in K₀, g₁ x) (hg₂_pos : 0 < ∫ x in K₀, g₂ x)
    {η : ℝ} (hη_pos : 0 < η) :
    ∃ (S : Set (EuclideanSpace ℝ (Fin (k + 1))))
      (a e : EuclideanSpace ℝ (Fin (k + 1))),
      S ⊆ K₀ ∧ IsCompact S ∧ Convex ℝ S ∧
      (0 < ∫ x in S, g₁ x) ∧ (0 < ∫ x in S, g₂ x) ∧
      a ∈ K₀ ∧ ‖e‖ = 1 ∧ ∀ x ∈ S, ‖x - (a + ⟪x - a, e⟫ • e)‖ < η := by
  let E := EuclideanSpace ℝ (Fin (k + 1))
  let Valid (S : Set E) : Prop :=
    S ⊆ K₀ ∧ IsCompact S ∧ Convex ℝ S ∧ 0 < (∫ x in S, g₁ x) ∧ 0 < (∫ x in S, g₂ x)
  let Q := Fin (k + 1) × Fin (k + 1) × ℚ × ℚ
  let nextStep (n : ℕ) (S : {S : Set E // Valid S}) :
      {S' : Set E // Valid S' ∧ S' ⊆ S.1} :=
    match Encodable.decode (α := Q) n with
    | none => ⟨S.1, S.2, Subset.rfl⟩
    | some (i, j, q₁, q₂) =>
      if hij : i ≠ j then
        let hex := halfspace_bisection_step S.2.2.1 S.2.2.2.1
          hg₁_cont.continuousOn hg₂_cont.continuousOn S.2.2.2.2.1 S.2.2.2.2.2 hij q₁ q₂
        let S' := Classical.choose hex
        let hS' := Classical.choose_spec hex
        ⟨S', ⟨hS'.1.trans S.2.1, hS'.2.1, hS'.2.2.1, hS'.2.2.2.1, hS'.2.2.2.2.1⟩, hS'.1⟩
      else ⟨S.1, S.2, Subset.rfl⟩
  let seq : ℕ → {S : Set E // Valid S} :=
    Nat.rec ⟨K₀, Subset.rfl, hK₀_comp, hK₀_conv, hg₁_pos, hg₂_pos⟩
      fun n S ↦ ⟨(nextStep n S).1, (nextStep n S).2.1⟩
  let K : ℕ → Set E := fun n ↦ (seq n).1
  have hK_valid (n : ℕ) : Valid (K n) := (seq n).2
  have hK_antitone (n : ℕ) : K (n + 1) ⊆ K n := (nextStep n (seq n)).2.2
  have hK_ne (n : ℕ) : (K n).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    have hpos := (hK_valid n).2.2.2.1
    rw [hempty, setIntegral_empty] at hpos
    exact lt_irrefl 0 hpos
  let Kinf : Set E := ⋂ n, K n
  have hKinf_sub : Kinf ⊆ K₀ := (iInter_subset K 0).trans (hK_valid 0).1
  have hKinf_closed : IsClosed Kinf := isClosed_iInter fun n ↦ (hK_valid n).2.1.isClosed
  have hKinf_comp : IsCompact Kinf := hK₀_comp.of_isClosed_subset hKinf_closed hKinf_sub
  have hKinf_conv : Convex ℝ Kinf := convex_iInter fun n ↦ (hK_valid n).2.2.1
  have hKinf_ne : Kinf.Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K hK_antitone hK_ne
      (hK_valid 0).2.1 fun n ↦ (hK_valid n).2.1.isClosed
  have hKinf_no2d : ∀ i j : Fin (k + 1), i ≠ j → ∀ q₁ q₂ : ℚ,
      ((q₁ : ℝ), (q₂ : ℝ)) ∉ interior ((fun x : E ↦ (x i, x j)) '' Kinf) := by
    intro i j hij q₁ q₂
    let n := Encodable.encode ((i, j, q₁, q₂) : Q)
    have hsub_n : Kinf ⊆ K (n + 1) := iInter_subset K (n + 1)
    have hmono : interior ((fun x : E ↦ (x i, x j)) '' Kinf) ⊆
        interior ((fun x : E ↦ (x i, x j)) '' K (n + 1)) :=
      interior_mono (image_mono hsub_n)
    intro hmem
    have hmem' := hmono hmem
    have hdec : Encodable.decode (α := Q) n = some (i, j, q₁, q₂) := Encodable.encodek _
    have hKn1 : K (n + 1) = Classical.choose (halfspace_bisection_step (seq n).2.2.1
        (seq n).2.2.2.1 hg₁_cont.continuousOn hg₂_cont.continuousOn
        (seq n).2.2.2.2.1 (seq n).2.2.2.2.2 hij q₁ q₂) := by
      change (nextStep n (seq n)).1 = _
      dsimp only [nextStep]
      rw [hdec]
      dsimp only
      split_ifs
      rfl
    rw [hKn1] at hmem'
    exact (Classical.choose_spec (halfspace_bisection_step (seq n).2.2.1 (seq n).2.2.2.1
      hg₁_cont.continuousOn hg₂_cont.continuousOn (seq n).2.2.2.2.1 (seq n).2.2.2.2.2
      hij q₁ q₂)).2.2.2.2.2 hmem'
  obtain ⟨a, ha_inf, b, _, hKinf_seg⟩ :=
    compact_convex_segment_of_no_2d_interior hKinf_ne hKinf_comp hKinf_conv hKinf_no2d
  let e : E := if a = b then EuclideanSpace.single 0 1 else ‖b - a‖⁻¹ • (b - a)
  have he : ‖e‖ = 1 := by
    dsimp only [e]
    split_ifs with hab
    · dsimp only [E]; simp
    · have hpos : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hab))
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne']
  let π : E → E := fun x ↦ a + ⟪x - a, e⟫ • e
  have hπ_cont : Continuous π := by
    have hsc : Continuous (fun x : E ↦ ⟪x - a, e⟫) :=
      (continuous_id.sub continuous_const).inner continuous_const
    exact continuous_const.add (Continuous.smul (f := fun x : E ↦ ⟪x - a, e⟫)
      (g := fun _ : E ↦ e) hsc continuous_const)
  have hπ_fix : ∀ y ∈ Kinf, π y = y := by
    intro y hy
    rw [hKinf_seg] at hy
    obtain ⟨u, v', _, _, huv, rfl⟩ := hy
    dsimp only [π, e]
    split_ifs with hab
    · subst hab
      have hya : u • a + v' • a = a := by rw [← add_smul, huv, one_smul]
      simp [hya]
    · have hpos : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hab))
      have hsub : (u • a + v' • b) - a = v' • (b - a) := by
        calc (u • a + v' • b) - a = u • a + v' • b - (u + v') • a := by rw [huv, one_smul]
          _ = v' • (b - a) := by module
      rw [hsub, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, smul_smul]
      have hsc : v' * (‖b - a‖⁻¹ * ‖b - a‖ ^ 2) * ‖b - a‖⁻¹ = v' := by
        field_simp [hpos.ne']
      rw [hsc, ← hsub, add_sub_cancel]
  let U : Set E := {x | ‖x - π x‖ < η}
  have hU_open : IsOpen U := isOpen_lt (continuous_id.sub hπ_cont).norm continuous_const
  have hKinf_U : Kinf ⊆ U := fun y hy ↦ by
    change ‖y - π y‖ < η
    rw [hπ_fix y hy, sub_self, norm_zero]
    exact hη_pos
  have hex_N : ∃ N : ℕ, K N ⊆ U := by
    by_contra hno; push Not at hno
    let Lset : ℕ → Set E := fun n ↦ K n ∩ Uᶜ
    have hL_ne (n : ℕ) : (Lset n).Nonempty := by
      obtain ⟨x, hxK, hxU⟩ := Set.not_subset.mp (hno n)
      exact ⟨x, hxK, hxU⟩
    have hL_anti (n : ℕ) : Lset (n + 1) ⊆ Lset n :=
      inter_subset_inter_left _ (hK_antitone n)
    have hL0_comp : IsCompact (Lset 0) :=
      (hK_valid 0).2.1.inter_right hU_open.isClosed_compl
    have hL_closed (n : ℕ) : IsClosed (Lset n) :=
      (hK_valid n).2.1.isClosed.inter hU_open.isClosed_compl
    obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      Lset hL_anti hL_ne hL0_comp hL_closed
    have hyK : y ∈ Kinf := mem_iInter.2 fun n ↦ (mem_iInter.1 hy n).1
    have hyU : y ∈ Uᶜ := (mem_iInter.1 hy 0).2
    exact hyU (hKinf_U hyK)
  obtain ⟨N, hKN_U⟩ := hex_N
  have hvN := hK_valid N
  exact ⟨K N, a, e, hvN.1, hvN.2.1, hvN.2.2.1, hvN.2.2.2.1, hvN.2.2.2.2,
    hKinf_sub ha_inf, he, fun x hx ↦ hKN_U hx⟩

/-- Euclidean four-function inequality on `Metric.closedBall 0 R` (`0 ≤ R`) for continuous
nonnegative log-concave weights `w` on `EuclideanSpace ℝ (Fin d)`. -/
theorem logConcave_four_function_closedBall {d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {v φ w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : ContDiff ℝ 1 v) (hv_nn : ∀ x, 0 ≤ v x)
    (hφ_cont : Continuous φ) (hφ_le : ∀ x, φ x ≤ 1)
    (hsupp : ∀ x, φ x ≠ 0 → v x = 0)
    (hw_cont : Continuous w) (hw_nn : ∀ x, 0 ≤ w x)
    (hw_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (w x)))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    (∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, v x * w x) *
        (∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, φ x * w x) ≤
      16 * (∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖fderiv ℝ v x‖ * w x) *
        (∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖x - x₀‖ * w x) := by
  set K₀ := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
  have hK₀_comp : IsCompact K₀ := isCompact_closedBall 0 R
  have hK₀_conv : Convex ℝ K₀ := convex_closedBall 0 R
  have hv_cont : Continuous v := hv.continuous
  have hdv_cont : Continuous (fun x ↦ ‖fderiv ℝ v x‖) :=
    (hv.continuous_fderiv one_ne_zero).norm
  have hRHS_nn : 0 ≤ 16 * (∫ x in K₀, ‖fderiv ℝ v x‖ * w x) * (∫ x in K₀, ‖x - x₀‖ * w x) := by
    have h1 : 0 ≤ ∫ x in K₀, ‖fderiv ℝ v x‖ * w x :=
      setIntegral_nonneg measurableSet_closedBall fun x _ ↦ mul_nonneg (norm_nonneg _) (hw_nn x)
    have h2 : 0 ≤ ∫ x in K₀, ‖x - x₀‖ * w x :=
      setIntegral_nonneg measurableSet_closedBall fun x _ ↦ mul_nonneg (norm_nonneg _) (hw_nn x)
    positivity
  rcases d with _ | k
  · by_cases hφ0 : φ 0 ≤ 0
    · have h1 : 0 ≤ ∫ x in K₀, v x * w x :=
        setIntegral_nonneg measurableSet_closedBall fun x _ ↦ mul_nonneg (hv_nn x) (hw_nn x)
      have h2 : ∫ x in K₀, φ x * w x ≤ 0 :=
        setIntegral_nonpos measurableSet_closedBall fun x _ ↦ by
          rw [Subsingleton.elim x 0]
          exact mul_nonpos_of_nonpos_of_nonneg hφ0 (hw_nn 0)
      exact (mul_nonpos_of_nonneg_of_nonpos h1 h2).trans hRHS_nn
    · push Not at hφ0
      have hv0 : v 0 = 0 := hsupp 0 hφ0.ne'
      have h0 : (∫ x in K₀, v x * w x) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
        rw [Subsingleton.elim x 0, hv0, zero_mul]
      rw [h0, zero_mul]
      exact hRHS_nn
  let E := EuclideanSpace ℝ (Fin (k + 1))
  let φp : E → ℝ := fun x ↦ max (φ x) 0
  have hφp_cont : Continuous φp := hφ_cont.max continuous_const
  have hφp_nn (x : E) : 0 ≤ φp x := le_max_right _ _
  have hφp_le (x : E) : φp x ≤ 1 := max_le (hφ_le x) zero_le_one
  have hφp_supp (x : E) (hx : φp x ≠ 0) : v x = 0 :=
    hsupp x fun h0 ↦ hx (by simp [φp, h0])
  have hφ_le_φp : (∫ x in K₀, φ x * w x) ≤ ∫ x in K₀, φp x * w x :=
    setIntegral_mono_on ((hφ_cont.mul hw_cont).continuousOn.integrableOn_compact hK₀_comp)
      ((hφp_cont.mul hw_cont).continuousOn.integrableOn_compact hK₀_comp) measurableSet_closedBall
      fun x _ ↦ mul_le_mul_of_nonneg_right (le_max_left _ _) (hw_nn x)
  have hI₁_nn : 0 ≤ ∫ x in K₀, v x * w x :=
    setIntegral_nonneg measurableSet_closedBall fun x _ ↦ mul_nonneg (hv_nn x) (hw_nn x)
  suffices hmain :
      (∫ x in K₀, v x * w x) * (∫ x in K₀, φp x * w x) ≤
        16 * (∫ x in K₀, ‖fderiv ℝ v x‖ * w x) * (∫ x in K₀, ‖x - x₀‖ * w x) from
    (mul_le_mul_of_nonneg_left hφ_le_φp hI₁_nn).trans hmain
  set I₁ := ∫ x in K₀, v x * w x
  set I₂ := ∫ x in K₀, φp x * w x
  set J₁ := ∫ x in K₀, ‖fderiv ℝ v x‖ * w x
  set J₂ := ∫ x in K₀, ‖x - x₀‖ * w x
  have hI₂_nn : 0 ≤ I₂ :=
    setIntegral_nonneg measurableSet_closedBall fun x _ ↦ mul_nonneg (hφp_nn x) (hw_nn x)
  have hJ₁_nn : 0 ≤ J₁ :=
    setIntegral_nonneg measurableSet_closedBall fun x _ ↦ mul_nonneg (norm_nonneg _) (hw_nn x)
  have hJ₂_nn : 0 ≤ J₂ :=
    setIntegral_nonneg measurableSet_closedBall fun x _ ↦ mul_nonneg (norm_nonneg _) (hw_nn x)
  by_contra hlt
  push Not at hlt
  have hI_prod_pos : 0 < I₁ * I₂ := lt_of_le_of_lt (by positivity) hlt
  have hI₁_pos : 0 < I₁ := by nlinarith
  have hI₂_pos : 0 < I₂ := by nlinarith
  let Δ := I₁ * I₂ - 16 * J₁ * J₂
  have hΔ_pos : 0 < Δ := sub_pos.2 hlt
  let t := min 1 (Δ / (32 * (J₁ + J₂ + 1)))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hΔ_pos (by positivity))
  have ht_le1 : t ≤ 1 := min_le_left _ _
  have ht_prod : 16 * (J₁ + t) * (J₂ + t) < I₁ * I₂ := by
    have h1 : t * (32 * (J₁ + J₂ + 1)) ≤ Δ :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith
  let lam₁ := I₁ / (J₁ + t)
  let lam₂ := 16 * (J₁ + t) / I₁
  have hlam₁_pos : 0 < lam₁ := div_pos hI₁_pos (by positivity)
  have hlam₂_pos : 0 < lam₂ := div_pos (by positivity) hI₁_pos
  have hlam_prod : lam₁ * lam₂ = 16 := by
    dsimp only [lam₁, lam₂]; field_simp [hI₁_pos.ne', (by positivity : J₁ + t ≠ 0)]
  have hdiff₁ : 0 < I₁ - lam₁ * J₁ := by
    have h1 : lam₁ * (J₁ + t) = I₁ := div_mul_cancel₀ I₁ (by positivity)
    nlinarith
  have hdiff₂ : 0 < I₂ - lam₂ * J₂ := by
    have h1 : lam₂ * (J₂ + t) < I₂ := by
      dsimp only [lam₂]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hI₁_pos]
      linarith
    nlinarith
  let V₀ := volume.real K₀
  have hV₀_nn : 0 ≤ V₀ := ENNReal.toReal_nonneg
  let δ := min (I₁ - lam₁ * J₁) (I₂ - lam₂ * J₂) / (2 * (V₀ + 1))
  have hδ_pos : 0 < δ := div_pos (lt_min hdiff₁ hdiff₂) (by positivity)
  let F₁ : E → ℝ := fun x ↦ (v x - lam₁ * ‖fderiv ℝ v x‖) * w x
  let F₂ : E → ℝ := fun x ↦ (φp x - lam₂ * ‖x - x₀‖) * w x
  let g₁ : E → ℝ := fun x ↦ F₁ x - δ
  let g₂ : E → ℝ := fun x ↦ F₂ x - δ
  have hF₁_cont : Continuous F₁ := (hv_cont.sub (continuous_const.mul hdv_cont)).mul hw_cont
  have hF₂_cont : Continuous F₂ :=
    (hφp_cont.sub (continuous_const.mul (continuous_id.sub continuous_const).norm)).mul hw_cont
  have hg₁_cont : Continuous g₁ := hF₁_cont.sub continuous_const
  have hg₂_cont : Continuous g₂ := hF₂_cont.sub continuous_const
  have hg₁_pos : 0 < ∫ x in K₀, g₁ x := by
    have hint1 : IntegrableOn (fun x ↦ v x * w x) K₀ volume :=
      (hv_cont.mul hw_cont).continuousOn.integrableOn_compact hK₀_comp
    have hint2 : IntegrableOn (fun x ↦ lam₁ * (‖fderiv ℝ v x‖ * w x)) K₀ volume :=
      ((hdv_cont.mul hw_cont).continuousOn.integrableOn_compact hK₀_comp).const_mul lam₁
    have heq : (∫ x in K₀, F₁ x) = I₁ - lam₁ * J₁ := by
      have hsub : (fun x ↦ F₁ x) = fun x ↦ v x * w x - lam₁ * (‖fderiv ℝ v x‖ * w x) := by
        funext x; dsimp only [F₁]; ring
      rw [hsub, integral_sub hint1 hint2, integral_const_mul]
    have hconst : IntegrableOn (fun _ : E ↦ δ) K₀ volume :=
      integrableOn_const measure_closedBall_lt_top.ne
    have hg1_eq : (∫ x in K₀, g₁ x) = (I₁ - lam₁ * J₁) - δ * V₀ := by
      dsimp only [g₁]
      rw [integral_sub (hF₁_cont.continuousOn.integrableOn_compact hK₀_comp) hconst, heq,
        setIntegral_const, smul_eq_mul]
      dsimp only [V₀]; ring
    have hδV : δ * (2 * (V₀ + 1)) ≤ I₁ - lam₁ * J₁ := by
      dsimp only [δ]
      rw [div_mul_cancel₀ _ (by positivity)]
      exact min_le_left _ _
    nlinarith
  have hg₂_pos : 0 < ∫ x in K₀, g₂ x := by
    have hint1 : IntegrableOn (fun x ↦ φp x * w x) K₀ volume :=
      (hφp_cont.mul hw_cont).continuousOn.integrableOn_compact hK₀_comp
    have hint2 : IntegrableOn (fun x ↦ lam₂ * (‖x - x₀‖ * w x)) K₀ volume :=
      ((((continuous_id.sub continuous_const).norm).mul
        hw_cont).continuousOn.integrableOn_compact hK₀_comp).const_mul lam₂
    have heq : (∫ x in K₀, F₂ x) = I₂ - lam₂ * J₂ := by
      have hsub : (fun x ↦ F₂ x) = fun x ↦ φp x * w x - lam₂ * (‖x - x₀‖ * w x) := by
        funext x; dsimp only [F₂]; ring
      rw [hsub, integral_sub hint1 hint2, integral_const_mul]
    have hconst : IntegrableOn (fun _ : E ↦ δ) K₀ volume :=
      integrableOn_const measure_closedBall_lt_top.ne
    have hg2_eq : (∫ x in K₀, g₂ x) = (I₂ - lam₂ * J₂) - δ * V₀ := by
      dsimp only [g₂]
      rw [integral_sub (hF₂_cont.continuousOn.integrableOn_compact hK₀_comp) hconst, heq,
        setIntegral_const, smul_eq_mul]
      dsimp only [V₀]; ring
    have hδV : δ * (2 * (V₀ + 1)) ≤ I₂ - lam₂ * J₂ := by
      dsimp only [δ]
      rw [div_mul_cancel₀ _ (by positivity)]
      exact min_le_right _ _
    nlinarith
  let K₁ : Set E := Metric.closedBall 0 (3 * R + 1)
  have hK₁_comp : IsCompact K₁ := isCompact_closedBall 0 (3 * R + 1)
  have hK₀_sub_K₁ : K₀ ⊆ K₁ := Metric.closedBall_subset_closedBall (by linarith)
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.uniformContinuousOn_iff.1
    (hK₁_comp.uniformContinuousOn_of_continuous hF₁_cont.continuousOn) δ hδ_pos
  obtain ⟨η₂, hη₂_pos, hη₂⟩ := Metric.uniformContinuousOn_iff.1
    (hK₁_comp.uniformContinuousOn_of_continuous hF₂_cont.continuousOn) δ hδ_pos
  let η := min η₁ η₂
  have hη_pos : 0 < η := lt_min hη₁_pos hη₂_pos
  obtain ⟨KN, a, e, hKN_sub, hKN_comp, hKN_conv, hKN_g1, hKN_g2, ha_K0, he, hKN_U⟩ :=
    exists_needle_bisection hK₀_comp hK₀_conv hg₁_cont hg₂_cont hg₁_pos hg₂_pos hη_pos
  let π : E → E := fun x ↦ a + ⟪x - a, e⟫ • e
  have ha_norm : ‖a‖ ≤ R := by
    simpa [K₀, Metric.mem_closedBall, dist_zero_right] using ha_K0
  have hπ_mem_K₁ : ∀ x ∈ K₀, π x ∈ K₁ := by
    intro x hx
    have hx_norm : ‖x‖ ≤ R := by simpa [K₀, Metric.mem_closedBall, dist_zero_right] using hx
    have hinner : |⟪x - a, e⟫| ≤ 2 * R := by
      calc |⟪x - a, e⟫| ≤ ‖x - a‖ * ‖e‖ := abs_real_inner_le_norm (x - a) e
        _ = ‖x - a‖ := by rw [he, mul_one]
        _ ≤ ‖x‖ + ‖a‖ := norm_sub_le x a
        _ ≤ 2 * R := by linarith
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖a + ⟪x - a, e⟫ • e‖ ≤ ‖a‖ + ‖⟪x - a, e⟫ • e‖ := norm_add_le _ _
      _ = ‖a‖ + |⟪x - a, e⟫| := by rw [norm_smul, Real.norm_eq_abs, he, mul_one]
      _ ≤ 3 * R + 1 := by linarith
  let ve : ℝ → ℝ := fun s ↦ v (a + s • e)
  let φe : ℝ → ℝ := fun s ↦ φp (a + s • e)
  let we : ℝ → ℝ := fun s ↦ w (a + s • e)
  let s₀ : ℝ := ⟪x₀ - a, e⟫
  let α : ℝ := -(2 * R + 1)
  let β : ℝ := 2 * R + 1
  have hαβ : α < β := by dsimp only [α, β]; linarith
  have hve_cd : ContDiff ℝ 1 ve :=
    hv.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hve_deriv_le (s : ℝ) : |deriv ve s| ≤ ‖fderiv ℝ v (a + s • e)‖ := by
    have hd1 : HasDerivAt (fun s : ℝ ↦ a + s • e) e s := by
      simpa using (hasDerivAt_id s |>.smul_const e).const_add a
    have hd2 : HasFDerivAt v (fderiv ℝ v (a + s • e)) (a + s • e) :=
      (hv.differentiable one_ne_zero (a + s • e)).hasFDerivAt
    have hd : deriv ve s = fderiv ℝ v (a + s • e) e := by
      change deriv (v ∘ fun s : ℝ ↦ a + s • e) s = fderiv ℝ v (a + s • e) e
      exact (hd2.comp_hasDerivAt s hd1).deriv
    rw [hd, ← Real.norm_eq_abs]
    calc ‖fderiv ℝ v (a + s • e) e‖ ≤ ‖fderiv ℝ v (a + s • e)‖ * ‖e‖ :=
          (fderiv ℝ v (a + s • e)).le_opNorm e
      _ = ‖fderiv ℝ v (a + s • e)‖ := by rw [he, mul_one]
  have hs_dist_le (s : ℝ) : |s - s₀| ≤ ‖a + s • e - x₀‖ := by
    have hinner : s - s₀ = ⟪a + s • e - x₀, e⟫ := by
      dsimp only [s₀]
      have hsub : a + s • e - x₀ = s • e - (x₀ - a) := by abel
      simp only [hsub, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, he]
      ring
    rw [hinner]
    calc |⟪a + s • e - x₀, e⟫| ≤ ‖a + s • e - x₀‖ * ‖e‖ := abs_real_inner_le_norm _ _
      _ = ‖a + s • e - x₀‖ := by rw [he, mul_one]
  have hproj_KN : ∀ x ∈ KN, ⟪x - a, e⟫ ∈ Icc α β := by
    intro x hx
    have hx0 : x ∈ K₀ := hKN_sub hx
    have hx_norm : ‖x‖ ≤ R := by simpa [K₀, Metric.mem_closedBall, dist_zero_right] using hx0
    have habs : |⟪x - a, e⟫| ≤ 2 * R := by
      calc |⟪x - a, e⟫| ≤ ‖x - a‖ * ‖e‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖x‖ + ‖a‖ := by rw [he, mul_one]; exact norm_sub_le x a
        _ ≤ 2 * R := by linarith
    rw [abs_le] at habs
    exact ⟨by dsimp only [α]; linarith, by dsimp only [β]; linarith⟩
  obtain ⟨ψ, hψ_meas, hψ_nn, ⟨Mψ, hψ_bdd⟩, hψ_lc, hslice⟩ :=
    convex_slice_integral_eq hKN_comp hKN_conv a e he hproj_KN
  let ρ : ℝ → ℝ := fun s ↦ we s * ψ s
  have hwe_cont : Continuous we :=
    hw_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hwe_nn (s : ℝ) : 0 ≤ we s := hw_nn _
  have hwe_lc : TauCeti.LogConcave (fun s ↦ ENNReal.ofReal (we s)) := by
    let lin : ℝ →ₗ[ℝ] E :=
      { toFun := fun s ↦ s • e
        map_add' := fun x y ↦ add_smul x y e
        map_smul' := fun c x ↦ by simp [mul_smul] }
    exact logConcave_comp_affine hw_lc a lin
  have hρ_meas : Measurable ρ := hwe_cont.measurable.mul hψ_meas
  have hρ_nn (s : ℝ) : 0 ≤ ρ s := mul_nonneg (hwe_nn s) (hψ_nn s)
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc α β) hwe_cont.continuousOn
  let ρI : ℝ → ℝ := (Icc α β).indicator ρ
  have hρI_meas : Measurable ρI := hρ_meas.indicator measurableSet_Icc
  have hρI_nn (s : ℝ) : 0 ≤ ρI s := indicator_nonneg (fun s _ ↦ hρ_nn s) s
  have hρI_bdd : ∃ M, ∀ s, ρI s ≤ M := by
    refine ⟨max Mw 0 * max Mψ 0, fun s ↦ ?_⟩
    by_cases hs : s ∈ Icc α β
    · simp only [ρI, indicator_of_mem hs, ρ]
      have hw1 : we s ≤ max Mw 0 := by
        have := hMw s hs
        rw [Real.norm_of_nonneg (hwe_nn s)] at this
        exact this.trans (le_max_left _ _)
      exact mul_le_mul hw1 ((hψ_bdd s).trans (le_max_left _ _)) (hψ_nn s) (le_max_right _ _)
    · simp only [ρI, indicator_of_notMem hs]
      positivity
  have hρI_lc : TauCeti.LogConcave (fun s ↦ ENNReal.ofReal (ρI s)) := by
    have hρ_lc : TauCeti.LogConcave (fun s ↦ ENNReal.ofReal (ρ s)) := by
      have heq : (fun s ↦ ENNReal.ofReal (ρ s)) =
          fun s ↦ ENNReal.ofReal (we s) * ENNReal.ofReal (ψ s) := by
        funext s; exact ENNReal.ofReal_mul (hwe_nn s)
      rw [heq]
      exact hwe_lc.mul hψ_lc
    exact logConcave_indicator_convex hρ_lc (convex_Icc α β)
  let h₁ : ℝ → ℝ := fun s ↦ (ve s - lam₁ * |deriv ve s|) * we s
  let h₂ : ℝ → ℝ := fun s ↦ (φe s - lam₂ * |s - s₀|) * we s
  have hh₁_cont : Continuous h₁ :=
    (hve_cd.continuous.sub (continuous_const.mul (hve_cd.continuous_deriv le_rfl).abs)).mul hwe_cont
  have hh₂_cont : Continuous h₂ :=
    ((hφp_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).sub
      (continuous_const.mul (continuous_id.sub continuous_const).abs)).mul hwe_cont
  have hg₁_le_slice : ∀ x ∈ KN, g₁ x ≤ h₁ ⟪x - a, e⟫ := by
    intro x hx
    have hx0 : x ∈ K₀ := hKN_sub hx
    have hxU : ‖x - π x‖ < η := hKN_U x hx
    have hdiff1 : |F₁ x - F₁ (π x)| < δ :=
      hη₁ x (hK₀_sub_K₁ hx0) (π x) (hπ_mem_K₁ x hx0)
        (by rw [dist_eq_norm]; exact hxU.trans_le (min_le_left _ _))
    have hle1 : g₁ x ≤ F₁ (π x) := by
      dsimp only [g₁]; rw [abs_lt] at hdiff1; linarith
    refine hle1.trans ?_
    dsimp only [F₁, π, h₁, ve, we]
    refine mul_le_mul_of_nonneg_right ?_ (hw_nn _)
    have hmul := mul_le_mul_of_nonneg_left (hve_deriv_le ⟪x - a, e⟫) hlam₁_pos.le
    linarith
  have hg₂_le_slice : ∀ x ∈ KN, g₂ x ≤ h₂ ⟪x - a, e⟫ := by
    intro x hx
    have hx0 : x ∈ K₀ := hKN_sub hx
    have hxU : ‖x - π x‖ < η := hKN_U x hx
    have hdiff2 : |F₂ x - F₂ (π x)| < δ :=
      hη₂ x (hK₀_sub_K₁ hx0) (π x) (hπ_mem_K₁ x hx0)
        (by rw [dist_eq_norm]; exact hxU.trans_le (min_le_right _ _))
    have hle2 : g₂ x ≤ F₂ (π x) := by
      dsimp only [g₂]; rw [abs_lt] at hdiff2; linarith
    refine hle2.trans ?_
    dsimp only [F₂, π, h₂, φe, we]
    refine mul_le_mul_of_nonneg_right ?_ (hw_nn _)
    have hmul := mul_le_mul_of_nonneg_left (hs_dist_le ⟪x - a, e⟫) hlam₂_pos.le
    linarith
  have hpos_slice1 : 0 < ∫ s in Icc α β, (ve s - lam₁ * |deriv ve s|) * ρI s := by
    have hint_g1 : IntegrableOn g₁ KN volume := hg₁_cont.continuousOn.integrableOn_compact hKN_comp
    have hint_h1 : IntegrableOn (fun x ↦ h₁ ⟪x - a, e⟫) KN volume :=
      (hh₁_cont.comp ((continuous_id.sub continuous_const).inner
        continuous_const)).continuousOn.integrableOn_compact hKN_comp
    calc 0 < ∫ x in KN, g₁ x := hKN_g1
      _ ≤ ∫ x in KN, h₁ ⟪x - a, e⟫ :=
          setIntegral_mono_on hint_g1 hint_h1 hKN_comp.isClosed.measurableSet hg₁_le_slice
      _ = ∫ s in Icc α β, h₁ s * ψ s := hslice h₁ hh₁_cont
      _ = ∫ s in Icc α β, (ve s - lam₁ * |deriv ve s|) * ρI s :=
          setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
            simp only [h₁, ρI, indicator_of_mem hs, ρ]; ring
  have hpos_slice2 : 0 < ∫ s in Icc α β, (φe s - lam₂ * |s - s₀|) * ρI s := by
    have hint_g2 : IntegrableOn g₂ KN volume := hg₂_cont.continuousOn.integrableOn_compact hKN_comp
    have hint_h2 : IntegrableOn (fun x ↦ h₂ ⟪x - a, e⟫) KN volume :=
      (hh₂_cont.comp ((continuous_id.sub continuous_const).inner
        continuous_const)).continuousOn.integrableOn_compact hKN_comp
    calc 0 < ∫ x in KN, g₂ x := hKN_g2
      _ ≤ ∫ x in KN, h₂ ⟪x - a, e⟫ :=
          setIntegral_mono_on hint_g2 hint_h2 hKN_comp.isClosed.measurableSet hg₂_le_slice
      _ = ∫ s in Icc α β, h₂ s * ψ s := hslice h₂ hh₂_cont
      _ = ∫ s in Icc α β, (φe s - lam₂ * |s - s₀|) * ρI s :=
          setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
            simp only [h₂, ρI, indicator_of_mem hs, ρ]; ring
  obtain ⟨Mρ, hMρ⟩ := hρI_bdd
  have hint_ρI : IntegrableOn ρI (Icc α β) volume :=
    IntegrableOn.of_bound measure_Icc_lt_top hρI_meas.aestronglyMeasurable Mρ
      (Eventually.of_forall fun s ↦ by rw [Real.norm_of_nonneg (hρI_nn s)]; exact hMρ s)
  have hint_mul (f : ℝ → ℝ) (hf : Continuous f) :
      IntegrableOn (fun s ↦ f s * ρI s) (Icc α β) volume := by
    obtain ⟨Cf, hCf⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc α β) hf.continuousOn
    refine (hint_ρI.const_mul Cf).mono' (hf.aestronglyMeasurable.mul hρI_meas.aestronglyMeasurable)
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_mul, Real.norm_of_nonneg (hρI_nn s)]
    exact mul_le_mul_of_nonneg_right (hCf s hs) (hρI_nn s)
  have hstrict1 :
      lam₁ * (∫ s in Icc α β, |deriv ve s| * ρI s) < ∫ s in Icc α β, ve s * ρI s := by
    have heq : (∫ s in Icc α β, (ve s - lam₁ * |deriv ve s|) * ρI s) =
        (∫ s in Icc α β, ve s * ρI s) - lam₁ * ∫ s in Icc α β, |deriv ve s| * ρI s := by
      have hfun : (fun s ↦ (ve s - lam₁ * |deriv ve s|) * ρI s) =
          fun s ↦ ve s * ρI s - lam₁ * (|deriv ve s| * ρI s) := by funext s; ring
      rw [hfun, integral_sub (hint_mul ve hve_cd.continuous)
        ((hint_mul _ (hve_cd.continuous_deriv le_rfl).abs).const_mul lam₁), integral_const_mul]
    linarith
  have hφe_cont : Continuous φe :=
    hφp_cont.comp (continuous_const.add (Continuous.smul continuous_id continuous_const))
  have hstrict2 :
      lam₂ * (∫ s in Icc α β, |s - s₀| * ρI s) < ∫ s in Icc α β, φe s * ρI s := by
    have heq : (∫ s in Icc α β, (φe s - lam₂ * |s - s₀|) * ρI s) =
        (∫ s in Icc α β, φe s * ρI s) - lam₂ * ∫ s in Icc α β, |s - s₀| * ρI s := by
      have hfun : (fun s ↦ (φe s - lam₂ * |s - s₀|) * ρI s) =
          fun s ↦ φe s * ρI s - lam₂ * (|s - s₀| * ρI s) := by funext s; ring
      rw [hfun, integral_sub (hint_mul φe hφe_cont)
        ((hint_mul (fun s ↦ |s - s₀|) (continuous_id.sub continuous_const).abs).const_mul lam₂),
        integral_const_mul]
    linarith
  have h1d := logConcave_four_function_Icc_general hαβ hve_cd (fun s ↦ hv_nn _)
    hφe_cont (fun s ↦ hφp_le _) (fun s hs ↦ hφp_supp _ hs)
    hρI_meas hρI_nn ⟨Mρ, hMρ⟩ hρI_lc s₀
  have hnn_d : 0 ≤ ∫ s in Icc α β, |deriv ve s| * ρI s :=
    setIntegral_nonneg measurableSet_Icc fun s _ ↦ mul_nonneg (abs_nonneg _) (hρI_nn s)
  have hnn_m : 0 ≤ ∫ s in Icc α β, |s - s₀| * ρI s :=
    setIntegral_nonneg measurableSet_Icc fun s _ ↦ mul_nonneg (abs_nonneg _) (hρI_nn s)
  have hmul_strict :
      16 * (∫ s in Icc α β, |deriv ve s| * ρI s) * (∫ s in Icc α β, |s - s₀| * ρI s) <
        (∫ s in Icc α β, ve s * ρI s) * (∫ s in Icc α β, φe s * ρI s) := by
    have hprod : (lam₁ * ∫ s in Icc α β, |deriv ve s| * ρI s) *
        (lam₂ * ∫ s in Icc α β, |s - s₀| * ρI s) <
        (∫ s in Icc α β, ve s * ρI s) * (∫ s in Icc α β, φe s * ρI s) :=
      mul_lt_mul'' hstrict1 hstrict2 (by positivity) (by positivity)
    have hrew : (lam₁ * ∫ s in Icc α β, |deriv ve s| * ρI s) *
        (lam₂ * ∫ s in Icc α β, |s - s₀| * ρI s) =
        16 * (∫ s in Icc α β, |deriv ve s| * ρI s) * (∫ s in Icc α β, |s - s₀| * ρI s) := by
      calc (lam₁ * ∫ s in Icc α β, |deriv ve s| * ρI s) *
            (lam₂ * ∫ s in Icc α β, |s - s₀| * ρI s)
          = (lam₁ * lam₂) * (∫ s in Icc α β, |deriv ve s| * ρI s) *
              (∫ s in Icc α β, |s - s₀| * ρI s) := by ring
        _ = 16 * (∫ s in Icc α β, |deriv ve s| * ρI s) *
              (∫ s in Icc α β, |s - s₀| * ρI s) := by rw [hlam_prod]
    linarith
  exact hmul_strict.not_ge h1d

end PaperLib.MeasureTheory
