/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Contact.DarbouxAtlas
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Finite Strict Darboux Covers and Smooth Unimodular Contact Metrics

This module provides the compactness, affine derivative, bi-Lipschitz, and `SL(2, ℝ)`-invariant
Gram-matrix infrastructure needed to build a uniform strict symmetric Darboux atlas on a closed
contact three-manifold `(Y, α)` modeled on `𝓘(ℝ, E)` (`finrank ℝ E = 3`).

## Main definitions and results

* `PaperLib.Contact.FiniteDarbouxCover`: a finite cover of a compact contact three-manifold by
  strict symmetric Darboux charts `(φ j, ρ j)` with 4-ball clearance and smooth cutoff functions
  `χ j` equal to `1` on `closedBall 0 (ρ j)` and supported in `ball 0 (3 * ρ j)`.
* `PaperLib.Contact.exists_finiteDarbouxCover`: existence of a `FiniteDarbouxCover`.
* `PaperLib.Contact.FiniteDarbouxCover.normGram`: the globally smooth unimodular contact metric
  `g_ξ` read in any strict symmetric Darboux chart, with `SL(2, ℝ)`-invariance, positivity,
  determinant `1`, and `C^∞` regularity (`normGram_props`, `normGram_pullback`, `normGram_smooth`).

## References

* E. Giroux, *Géométrie de contact : de la dimension trois vers les dimensions supérieures*,
  Proceedings of the International Congress of Mathematicians (Beijing, 2002), Vol. II, Higher
  Education Press, 2002, pp. 405–414, Theorem 3.
* S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*, Journal of Differential
  Geometry **44** (1996), no. 4, 666–705.
* H. Geiges, *An Introduction to Contact Topology*, Cambridge University Press, 2008.
-/

public section

open Function Set Topology Metric TauCeti
open scoped ContDiff Manifold Contact

namespace PaperLib.Contact

section CompactHelpers

/-- Compact-in-open separation in an ambient normed embedding: if `emb : Y → E'` is continuous
and injective on a compact space `Y`, and `K ⊆ U` with `K` compact and `U` open, then there is
`δ > 0` such that every point of `Y` within norm distance `δ` of `K` lies in `U`. -/
theorem exists_pos_forall_mem_of_isCompact_subset_isOpen
    {Y E' : Type*} [TopologicalSpace Y] [CompactSpace Y] [NormedAddCommGroup E']
    {emb : Y → E'} (hemb_cont : Continuous emb) (hemb_inj : Function.Injective emb)
    {K U : Set Y} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ K, ∀ y : Y, ‖emb p - emb y‖ < δ → y ∈ U := by
  by_cases hne : (K ×ˢ Uᶜ).Nonempty
  · have hcomp : IsCompact (K ×ˢ Uᶜ) := hK.prod hU.isClosed_compl.isCompact
    have hcont : ContinuousOn (fun q : Y × Y ↦ ‖emb q.1 - emb q.2‖) (K ×ˢ Uᶜ) :=
      ((hemb_cont.comp continuous_fst).sub (hemb_cont.comp continuous_snd)).norm.continuousOn
    obtain ⟨⟨p₀, y₀⟩, hp₀y₀, hmin⟩ := hcomp.exists_isMinOn hne hcont
    have hneq : p₀ ≠ y₀ := fun h ↦ hp₀y₀.2 (h ▸ hKU hp₀y₀.1)
    have hpos : 0 < ‖emb p₀ - emb y₀‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hneq (hemb_inj h))
    refine ⟨‖emb p₀ - emb y₀‖, hpos, fun p hp y hdist ↦ ?_⟩
    by_contra hyU
    exact not_lt_of_ge (hmin (show (p, y) ∈ K ×ˢ Uᶜ from ⟨hp, hyU⟩)) hdist
  · refine ⟨1, zero_lt_one, fun p hp y _ ↦ ?_⟩
    by_contra hyU
    exact hne ⟨(p, y), hp, hyU⟩

/-- Operator norm bound for `heisenbergLin w₀`: `‖heisenbergLin w₀‖ ≤ 1 + ‖w₀‖`. -/
theorem norm_heisenbergLin_le (w₀ : ℂ) : ‖heisenbergLin w₀‖ ≤ 1 + ‖w₀‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [heisenbergLin_apply, Prod.norm_def]
  refine max_le ?_ ?_
  · calc ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
      _ = 1 * ‖v‖ := (one_mul _).symm
      _ ≤ (1 + ‖w₀‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (by linarith [norm_nonneg w₀]) (norm_nonneg v)
  · dsimp only
    rw [Real.norm_eq_abs]
    have h1 : |v.2| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_snd_le v
    have h2 : |(1 / 2 : ℝ) * cpxOmega w₀ v.1| ≤ ‖w₀‖ * ‖v‖ := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      calc (1 / 2 : ℝ) * |cpxOmega w₀ v.1|
          ≤ (1 / 2 : ℝ) * (2 * ‖w₀‖ * ‖v.1‖) :=
            mul_le_mul_of_nonneg_left (abs_cpxOmega_le w₀ v.1) (by positivity)
        _ = ‖w₀‖ * ‖v.1‖ := by ring
        _ ≤ ‖w₀‖ * ‖v‖ := mul_le_mul_of_nonneg_left (norm_fst_le v) (norm_nonneg w₀)
    calc |v.2 - (1 / 2 : ℝ) * cpxOmega w₀ v.1|
        ≤ |v.2| + |(1 / 2 : ℝ) * cpxOmega w₀ v.1| := abs_sub _ _
      _ ≤ ‖v‖ + ‖w₀‖ * ‖v‖ := add_le_add h1 h2
      _ = (1 + ‖w₀‖) * ‖v‖ := by ring

/-- Operator norm bound for `sl2SymSqrt a b c` when `0 < a` and `0 < c`. -/
theorem norm_sl2SymSqrt_le {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ‖sl2SymSqrt a b c‖ ≤ a + c + 2 * |b| + 2 := by
  have hge1 : 1 ≤ Real.sqrt (a + c + 2) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hinv_le : (Real.sqrt (a + c + 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
  have hinv_nn : 0 ≤ (Real.sqrt (a + c + 2))⁻¹ := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  have hnorm_le : ∀ z : ℂ, ‖z‖ ≤ |z.re| + |z.im| := fun z ↦ by
    simpa [Real.norm_eq_abs] using Complex.norm_le_abs_re_add_abs_im z
  have hre : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
  have him : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  rw [sl2SymSqrt_apply]
  refine (hnorm_le _).trans ?_
  simp only
  have h1 : |(Real.sqrt (a + c + 2))⁻¹ * ((a + 1) * w.re + b * w.im)| ≤
      (a + 1 + |b|) * ‖w‖ := by
    rw [abs_mul, abs_of_nonneg hinv_nn]
    have hinner : |(a + 1) * w.re + b * w.im| ≤ (a + 1 + |b|) * ‖w‖ := by
      calc |(a + 1) * w.re + b * w.im|
          ≤ |(a + 1) * w.re| + |b * w.im| := abs_add_le _ _
        _ = (a + 1) * |w.re| + |b| * |w.im| := by
            rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < a + 1)]
        _ ≤ (a + 1) * ‖w‖ + |b| * ‖w‖ :=
            add_le_add (mul_le_mul_of_nonneg_left hre (by linarith))
              (mul_le_mul_of_nonneg_left him (abs_nonneg _))
        _ = (a + 1 + |b|) * ‖w‖ := by ring
    calc (Real.sqrt (a + c + 2))⁻¹ * |(a + 1) * w.re + b * w.im|
        ≤ 1 * ((a + 1 + |b|) * ‖w‖) := mul_le_mul hinv_le hinner (abs_nonneg _) zero_le_one
      _ = (a + 1 + |b|) * ‖w‖ := one_mul _
  have h2 : |(Real.sqrt (a + c + 2))⁻¹ * (b * w.re + (c + 1) * w.im)| ≤
      (|b| + c + 1) * ‖w‖ := by
    rw [abs_mul, abs_of_nonneg hinv_nn]
    have hinner : |b * w.re + (c + 1) * w.im| ≤ (|b| + c + 1) * ‖w‖ := by
      calc |b * w.re + (c + 1) * w.im|
          ≤ |b * w.re| + |(c + 1) * w.im| := abs_add_le _ _
        _ = |b| * |w.re| + (c + 1) * |w.im| := by
            rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < c + 1)]
        _ ≤ |b| * ‖w‖ + (c + 1) * ‖w‖ :=
            add_le_add (mul_le_mul_of_nonneg_left hre (abs_nonneg _))
              (mul_le_mul_of_nonneg_left him (by linarith))
        _ = (|b| + c + 1) * ‖w‖ := by ring
    calc (Real.sqrt (a + c + 2))⁻¹ * |b * w.re + (c + 1) * w.im|
        ≤ 1 * ((|b| + c + 1) * ‖w‖) := mul_le_mul hinv_le hinner (abs_nonneg _) zero_le_one
      _ = (|b| + c + 1) * ‖w‖ := one_mul _
  calc |(Real.sqrt (a + c + 2))⁻¹ * ((a + 1) * w.re + b * w.im)| +
        |(Real.sqrt (a + c + 2))⁻¹ * (b * w.re + (c + 1) * w.im)|
      ≤ (a + 1 + |b|) * ‖w‖ + (|b| + c + 1) * ‖w‖ := add_le_add h1 h2
    _ = (a + c + 2 * |b| + 2) * ‖w‖ := by ring

/-- Operator norm bound for `(sl2SymSqrtEquiv ha hdet : ℂ →L[ℝ] ℂ)`. -/
theorem norm_sl2SymSqrtEquiv_le {a b c : ℝ} (ha : 0 < a) (hdet : a * c - b ^ 2 = 1) :
    ‖(sl2SymSqrtEquiv ha hdet : ℂ →L[ℝ] ℂ)‖ ≤ a + c + 2 * |b| + 2 := by
  have hc : 0 < c := by nlinarith [sq_nonneg b]
  have heq : (sl2SymSqrtEquiv ha hdet : ℂ →L[ℝ] ℂ) = sl2SymSqrt a b c := by
    ext w; exact sl2SymSqrtEquiv_apply ha hdet w
  rw [heq]; exact norm_sl2SymSqrt_le ha hc

/-- Operator norm bound for `((sl2SymSqrtEquiv ha hdet).symm : ℂ →L[ℝ] ℂ)`. -/
theorem norm_sl2SymSqrtEquiv_symm_le {a b c : ℝ} (ha : 0 < a) (hdet : a * c - b ^ 2 = 1) :
    ‖((sl2SymSqrtEquiv ha hdet).symm : ℂ →L[ℝ] ℂ)‖ ≤ a + c + 2 * |b| + 2 := by
  have hc : 0 < c := by nlinarith [sq_nonneg b]
  have heq : ((sl2SymSqrtEquiv ha hdet).symm : ℂ →L[ℝ] ℂ) = sl2SymSqrt c (-b) a := by
    ext w; exact sl2SymSqrtEquiv_symm_apply ha hdet w
  rw [heq]
  have h := norm_sl2SymSqrt_le (a := c) (b := -b) (c := a) hc ha
  rw [abs_neg] at h
  linarith

/-- Operator norm bound for `A.prodMap (ContinuousLinearMap.id ℝ ℝ)`. -/
theorem norm_sl2ContactMap_lin_le (A : ℂ →L[ℝ] ℂ) :
    ‖A.prodMap (ContinuousLinearMap.id ℝ ℝ)‖ ≤ max ‖A‖ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  change ‖(A v.1, v.2)‖ ≤ max ‖A‖ 1 * ‖v‖
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · calc ‖A v.1‖ ≤ ‖A‖ * ‖v.1‖ := A.le_opNorm v.1
      _ ≤ max ‖A‖ 1 * ‖v‖ := mul_le_mul (le_max_left _ _) (norm_fst_le v)
          (norm_nonneg _) (by positivity)
  · calc ‖v.2‖ ≤ 1 * ‖v‖ := by rw [one_mul]; exact norm_snd_le v
      _ ≤ max ‖A‖ 1 * ‖v‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v)

/-- Chain rule for first and second Fréchet derivatives under pre- and post-composition by affine
maps `L₁(z) = c₁ + A₁ z` and `L₂(w) = c₂ + A₂ w`. -/
theorem norm_fderiv_and_fderiv2_affine_comp
    {F₁ F₂ F₃ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    {U : Set F₂} (hU : IsOpen U) {Φ : F₂ → F₃} (hΦ : ContDiffOn ℝ 2 Φ U)
    {L₁ : F₁ → F₂} {A₁ : F₁ →L[ℝ] F₂} (hL₁ : ∀ x, HasFDerivAt L₁ A₁ x)
    {L₂ : F₃ → F₁} {A₂ : F₃ →L[ℝ] F₁} (hL₂ : ∀ y, HasFDerivAt L₂ A₂ y)
    {z : F₁} (hz : L₁ z ∈ U) :
    fderiv ℝ (fun x ↦ L₂ (Φ (L₁ x))) z = A₂.comp ((fderiv ℝ Φ (L₁ z)).comp A₁) ∧
    ‖fderiv ℝ (fun x ↦ L₂ (Φ (L₁ x))) z‖ ≤ ‖A₂‖ * ‖fderiv ℝ Φ (L₁ z)‖ * ‖A₁‖ ∧
    ‖fderiv ℝ (fderiv ℝ (fun x ↦ L₂ (Φ (L₁ x)))) z‖ ≤
      ‖A₂‖ * ‖fderiv ℝ (fderiv ℝ Φ) (L₁ z)‖ * ‖A₁‖ ^ 2 := by
  have hL₁_cont : Continuous L₁ :=
    continuous_iff_continuousAt.mpr fun x ↦ (hL₁ x).continuousAt
  have hV_open : IsOpen (L₁ ⁻¹' U) := hU.preimage hL₁_cont
  have hfd_eq : ∀ x ∈ L₁ ⁻¹' U,
      fderiv ℝ (fun u ↦ L₂ (Φ (L₁ u))) x = A₂.comp ((fderiv ℝ Φ (L₁ x)).comp A₁) := by
    intro x hx
    have hΦ_at : DifferentiableAt ℝ Φ (L₁ x) :=
      (hΦ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hcomp1 : HasFDerivAt (fun u ↦ Φ (L₁ u)) ((fderiv ℝ Φ (L₁ x)).comp A₁) x :=
      hΦ_at.hasFDerivAt.comp x (hL₁ x)
    exact ((hL₂ (Φ (L₁ x))).comp x hcomp1).fderiv
  have h1 : fderiv ℝ (fun x ↦ L₂ (Φ (L₁ x))) z =
      A₂.comp ((fderiv ℝ Φ (L₁ z)).comp A₁) :=
    hfd_eq z hz
  have h1_norm : ‖fderiv ℝ (fun x ↦ L₂ (Φ (L₁ x))) z‖ ≤
      ‖A₂‖ * ‖fderiv ℝ Φ (L₁ z)‖ * ‖A₁‖ := by
    rw [h1]
    calc ‖A₂.comp ((fderiv ℝ Φ (L₁ z)).comp A₁)‖
        ≤ ‖A₂‖ * ‖(fderiv ℝ Φ (L₁ z)).comp A₁‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖A₂‖ * (‖fderiv ℝ Φ (L₁ z)‖ * ‖A₁‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ = ‖A₂‖ * ‖fderiv ℝ Φ (L₁ z)‖ * ‖A₁‖ := by ring
  let T : (F₂ →L[ℝ] F₃) →L[ℝ] (F₁ →L[ℝ] F₁) :=
    (ContinuousLinearMap.compL ℝ F₁ F₃ F₁ A₂).comp
      ((ContinuousLinearMap.compL ℝ F₁ F₂ F₃).flip A₁)
  have hT_apply : ∀ M : F₂ →L[ℝ] F₃, T M = A₂.comp (M.comp A₁) := fun _ ↦ rfl
  have hT_norm : ‖T‖ ≤ ‖A₂‖ * ‖A₁‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun M ↦ ?_
    rw [hT_apply]
    calc ‖A₂.comp (M.comp A₁)‖
        ≤ ‖A₂‖ * ‖M.comp A₁‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖A₂‖ * (‖M‖ * ‖A₁‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ = ‖A₂‖ * ‖A₁‖ * ‖M‖ := by ring
  have hev : fderiv ℝ (fun x ↦ L₂ (Φ (L₁ x))) =ᶠ[𝓝 z]
      fun x ↦ T (fderiv ℝ Φ (L₁ x)) := by
    filter_upwards [hV_open.mem_nhds hz] with x hx
    exact hfd_eq x hx
  have hDΦ_diff : DifferentiableAt ℝ (fderiv ℝ Φ) (L₁ z) :=
    ((hΦ.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by simp)
  have hD2 : HasFDerivAt (fun x ↦ T (fderiv ℝ Φ (L₁ x)))
      (T.comp ((fderiv ℝ (fderiv ℝ Φ) (L₁ z)).comp A₁)) z :=
    T.hasFDerivAt.comp z (hDΦ_diff.hasFDerivAt.comp z (hL₁ z))
  have h2_norm : ‖fderiv ℝ (fderiv ℝ (fun x ↦ L₂ (Φ (L₁ x)))) z‖ ≤
      ‖A₂‖ * ‖fderiv ℝ (fderiv ℝ Φ) (L₁ z)‖ * ‖A₁‖ ^ 2 := by
    rw [hev.fderiv_eq, hD2.fderiv]
    calc ‖T.comp ((fderiv ℝ (fderiv ℝ Φ) (L₁ z)).comp A₁)‖
        ≤ ‖T‖ * ‖(fderiv ℝ (fderiv ℝ Φ) (L₁ z)).comp A₁‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖A₂‖ * ‖A₁‖) * (‖fderiv ℝ (fderiv ℝ Φ) (L₁ z)‖ * ‖A₁‖) :=
          mul_le_mul hT_norm (ContinuousLinearMap.opNorm_comp_le _ _)
            (norm_nonneg _) (by positivity)
      _ = ‖A₂‖ * ‖fderiv ℝ (fderiv ℝ Φ) (L₁ z)‖ * ‖A₁‖ ^ 2 := by ring
  exact ⟨h1, h1_norm, h2_norm⟩

/-- Local bi-Lipschitz lower and upper bounds for a smooth injective immersion `f : ℂ × ℝ → E'`
on a compact closed ball `Metric.closedBall 0 R ⊆ U`. -/
theorem exists_biLipschitz_on_closedBall
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {R : ℝ} (hR : 0 < R) {U : Set (ℂ × ℝ)} (hU : IsOpen U)
    (hRU : Metric.closedBall (0 : ℂ × ℝ) R ⊆ U)
    {f : ℂ × ℝ → E'} (hf_cd : ContDiffOn ℝ 2 f U)
    (hf_inj : Set.InjOn f (Metric.closedBall (0 : ℂ × ℝ) R))
    (hf_imm : ∀ z ∈ Metric.closedBall (0 : ℂ × ℝ) R, Function.Injective (fderiv ℝ f z)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ z₁ ∈ Metric.closedBall (0 : ℂ × ℝ) R, ∀ z₂ ∈ Metric.closedBall (0 : ℂ × ℝ) R,
        c * ‖z₁ - z₂‖ ≤ ‖f z₁ - f z₂‖ ∧ ‖f z₁ - f z₂‖ ≤ C * ‖z₁ - z₂‖ := by
  set K : Set (ℂ × ℝ) := Metric.closedBall 0 R
  have hK : IsCompact K := isCompact_closedBall 0 R
  have hK_ne : K.Nonempty := ⟨0, mem_closedBall_self hR.le⟩
  have hDf_cd : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf_cd.fderiv_of_isOpen hU (by norm_num)
  have hDf_cont : ContinuousOn (fderiv ℝ f) U := hDf_cd.continuousOn
  have hD2f_cont : ContinuousOn (fderiv ℝ (fderiv ℝ f)) U :=
    (hDf_cd.fderiv_of_isOpen hU (m := 0) (by norm_num)).continuousOn
  obtain ⟨zC, _, hzC_max⟩ := hK.exists_isMaxOn hK_ne (hDf_cont.mono hRU).norm
  set C : ℝ := max ‖fderiv ℝ f zC‖ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hupper : ∀ z₁ ∈ K, ∀ z₂ ∈ K, ‖f z₁ - f z₂‖ ≤ C * ‖z₁ - z₂‖ := by
    intro z₁ hz₁ z₂ hz₂
    have hdiff : ∀ z ∈ K, DifferentiableAt ℝ f z := fun z hz ↦
      (hf_cd.contDiffAt (hU.mem_nhds (hRU hz))).differentiableAt (by simp)
    have hbd : ∀ z ∈ K, ‖fderiv ℝ f z‖ ≤ C := fun z hz ↦
      (hzC_max hz).trans (le_max_left _ _)
    exact Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbd (convex_closedBall 0 R) hz₂ hz₁
  set S1 : Set (ℂ × ℝ) := Metric.sphere 0 1
  have hS1 : IsCompact S1 := isCompact_sphere 0 1
  have hS1_ne : S1.Nonempty := ⟨(1, 0), by simp [S1]⟩
  have heval_cont :
      ContinuousOn (fun p : (ℂ × ℝ) × (ℂ × ℝ) ↦ ‖fderiv ℝ f p.1 p.2‖) (K ×ˢ S1) := by
    have h1 : ContinuousOn (fun p : (ℂ × ℝ) × (ℂ × ℝ) ↦ fderiv ℝ f p.1) (K ×ˢ S1) :=
      (hDf_cont.mono hRU).comp continuousOn_fst (fun _ hp ↦ hp.1)
    exact (h1.clm_apply continuousOn_snd).norm
  obtain ⟨⟨zm, vm⟩, ⟨hzm, hvm⟩, hmin⟩ :=
    (hK.prod hS1).exists_isMinOn (hK_ne.prod hS1_ne) heval_cont
  have hvm_ne : vm ≠ 0 := by
    intro h0; rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hvm; norm_num at hvm
  set m : ℝ := ‖fderiv ℝ f zm vm‖
  have hm_pos : 0 < m := norm_pos_iff.mpr fun h0 ↦
    hvm_ne ((hf_imm zm hzm) (h0.trans (map_zero _).symm))
  have hlin_lb : ∀ z ∈ K, ∀ v : ℂ × ℝ, m * ‖v‖ ≤ ‖fderiv ℝ f z v‖ := by
    intro z hz v
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hu_mem : (‖v‖⁻¹ • v) ∈ S1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_pos.ne']
      have hle : m ≤ ‖fderiv ℝ f z (‖v‖⁻¹ • v)‖ :=
        hmin (show (z, ‖v‖⁻¹ • v) ∈ K ×ˢ S1 from ⟨hz, hu_mem⟩)
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos)] at hle
      have := mul_le_mul_of_nonneg_right hle hv_pos.le
      rwa [inv_mul_eq_div, div_mul_cancel₀ _ hv_pos.ne'] at this
  obtain ⟨zM, _, hzM_max⟩ := hK.exists_isMaxOn hK_ne (hD2f_cont.mono hRU).norm
  set M2 : ℝ := max ‖fderiv ℝ (fderiv ℝ f) zM‖ 1
  have hM2_pos : 0 < M2 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set ε : ℝ := m / (2 * M2)
  have hε_pos : 0 < ε := by positivity
  have hloc : ∀ z₁ ∈ K, ∀ z₂ ∈ K, ‖z₁ - z₂‖ ≤ ε →
      (m / 2) * ‖z₁ - z₂‖ ≤ ‖f z₁ - f z₂‖ := by
    intro z₁ hz₁ z₂ hz₂ hdist
    let g : ℂ × ℝ → E' := fun z ↦ f z - fderiv ℝ f z₂ z
    have hg_diff : ∀ z ∈ K, DifferentiableAt ℝ g z := fun z hz ↦
      ((hf_cd.contDiffAt (hU.mem_nhds (hRU hz))).differentiableAt (by simp)).sub
        (fderiv ℝ f z₂).differentiableAt
    have hDf_diff : ∀ z ∈ K, DifferentiableAt ℝ (fderiv ℝ f) z := fun z hz ↦
      (hDf_cd.contDiffAt (hU.mem_nhds (hRU hz))).differentiableAt (by simp)
    let Sseg : Set (ℂ × ℝ) := K ∩ Metric.closedBall z₂ ‖z₁ - z₂‖
    have hSseg_conv : Convex ℝ Sseg :=
      (convex_closedBall 0 R).inter (convex_closedBall z₂ ‖z₁ - z₂‖)
    have hz₁_seg : z₁ ∈ Sseg := ⟨hz₁, by simp [Metric.mem_closedBall, dist_eq_norm]⟩
    have hz₂_seg : z₂ ∈ Sseg := ⟨hz₂, mem_closedBall_self (norm_nonneg _)⟩
    have hDg_bd : ∀ z ∈ Sseg, ‖fderiv ℝ g z‖ ≤ M2 * ‖z₁ - z₂‖ := fun z hz ↦ by
      have hfd : fderiv ℝ g z = fderiv ℝ f z - fderiv ℝ f z₂ :=
        (((hf_cd.contDiffAt (hU.mem_nhds (hRU hz.1))).differentiableAt (by simp)).hasFDerivAt.sub
          (fderiv ℝ f z₂).hasFDerivAt).fderiv
      rw [hfd]
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (s := K) (C := M2)
        (fun w hw ↦ hDf_diff w hw) (fun w hw ↦ (hzM_max hw).trans (le_max_left _ _))
        (convex_closedBall 0 R) hz₂ hz.1
      have hzz₂ : ‖z - z₂‖ ≤ ‖z₁ - z₂‖ := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hz.2
      exact hmvt.trans (mul_le_mul_of_nonneg_left hzz₂ hM2_pos.le)
    have hrem := Convex.norm_image_sub_le_of_norm_fderiv_le (s := Sseg)
      (C := M2 * ‖z₁ - z₂‖)
      (fun z (hz : z ∈ Sseg) ↦ hg_diff z hz.1) hDg_bd hSseg_conv hz₂_seg hz₁_seg
    have hg_sub : g z₁ - g z₂ = (f z₁ - f z₂) - fderiv ℝ f z₂ (z₁ - z₂) := by
      simp only [g, map_sub]; abel
    rw [hg_sub] at hrem
    have htri : ‖fderiv ℝ f z₂ (z₁ - z₂)‖ ≤
        ‖f z₁ - f z₂‖ + ‖(f z₁ - f z₂) - fderiv ℝ f z₂ (z₁ - z₂)‖ := by
      have h := norm_sub_le (f z₁ - f z₂) ((f z₁ - f z₂) - fderiv ℝ f z₂ (z₁ - z₂))
      simpa using h
    have hrem2 : M2 * ‖z₁ - z₂‖ * ‖z₁ - z₂‖ ≤ (m / 2) * ‖z₁ - z₂‖ := by
      have h1 : M2 * ‖z₁ - z₂‖ ≤ m / 2 := by
        have := mul_le_mul_of_nonneg_left hdist hM2_pos.le
        have hmul : M2 * ε = m / 2 := by dsimp [ε]; field_simp [hM2_pos.ne']
        linarith
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have hlb := hlin_lb z₂ hz₂ (z₁ - z₂)
    linarith
  set K₂ : Set ((ℂ × ℝ) × (ℂ × ℝ)) := (K ×ˢ K) ∩ {p | ε ≤ ‖p.1 - p.2‖}
  have hK₂ : IsCompact K₂ :=
    (hK.prod hK).inter_right (isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm)
  have hf_cont : ContinuousOn f K := (hf_cd.continuousOn).mono hRU
  by_cases hK₂_ne : K₂.Nonempty
  · have hcont2 : ContinuousOn (fun p : (ℂ × ℝ) × (ℂ × ℝ) ↦ ‖f p.1 - f p.2‖) K₂ :=
      ((hf_cont.comp continuousOn_fst (fun _ (hp : _ ∈ K₂) ↦ hp.1.1)).sub
        (hf_cont.comp continuousOn_snd (fun _ (hp : _ ∈ K₂) ↦ hp.1.2))).norm
    obtain ⟨⟨z₁₀, z₂₀⟩, hz₀, hmin₂⟩ := hK₂.exists_isMinOn hK₂_ne hcont2
    have hneq : z₁₀ ≠ z₂₀ := fun h ↦ by
      have : ε ≤ 0 := by simpa [h] using hz₀.2
      linarith
    have hglob_pos : 0 < ‖f z₁₀ - f z₂₀‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hneq (hf_inj hz₀.1.1 hz₀.1.2 h))
    set c : ℝ := min (m / 2) (‖f z₁₀ - f z₂₀‖ / (2 * R + 1))
    refine ⟨c, C, lt_min (by positivity) (by positivity), hC_pos,
      fun z₁ hz₁ z₂ hz₂ ↦ ⟨?_, hupper z₁ hz₁ z₂ hz₂⟩⟩
    by_cases hdist : ‖z₁ - z₂‖ ≤ ε
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans
        (hloc z₁ hz₁ z₂ hz₂ hdist)
    · push Not at hdist
      have hmem : (z₁, z₂) ∈ K₂ := ⟨⟨hz₁, hz₂⟩, hdist.le⟩
      have hdiam : ‖z₁ - z₂‖ ≤ 2 * R + 1 := by
        have h1 : ‖z₁‖ ≤ R := mem_closedBall_zero_iff.mp hz₁
        have h2 : ‖z₂‖ ≤ R := mem_closedBall_zero_iff.mp hz₂
        calc ‖z₁ - z₂‖ ≤ ‖z₁‖ + ‖z₂‖ := norm_sub_le z₁ z₂
          _ ≤ 2 * R + 1 := by linarith
      calc c * ‖z₁ - z₂‖
          ≤ (‖f z₁₀ - f z₂₀‖ / (2 * R + 1)) * ‖z₁ - z₂‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
        _ ≤ (‖f z₁₀ - f z₂₀‖ / (2 * R + 1)) * (2 * R + 1) :=
            mul_le_mul_of_nonneg_left hdiam (by positivity)
        _ = ‖f z₁₀ - f z₂₀‖ := div_mul_cancel₀ _ (by positivity)
        _ ≤ ‖f z₁ - f z₂‖ := hmin₂ hmem
  · refine ⟨m / 2, C, by positivity, hC_pos,
      fun z₁ hz₁ z₂ hz₂ ↦ ⟨?_, hupper z₁ hz₁ z₂ hz₂⟩⟩
    have hdist : ‖z₁ - z₂‖ ≤ ε := by
      by_contra hgt
      push Not at hgt
      exact hK₂_ne ⟨(z₁, z₂), ⟨hz₁, hz₂⟩, hgt.le⟩
    exact hloc z₁ hz₁ z₂ hz₂ hdist

end CompactHelpers

section BilinearGramAlgebra

/-- Lagrange identity for `cpxInner` and `cpxOmega` on `ℂ`:
`(‖u‖²)(‖v‖²) - (cpxInner u v)² = (cpxOmega u v)²`. -/
theorem cpxInner_gram_det (u v : ℂ) :
    cpxInner u u * cpxInner v v - (cpxInner u v) ^ 2 = (cpxOmega u v) ^ 2 := by
  simp only [cpxInner_def, cpxOmega_def]; ring

/-- Determinant invariance of a symmetric bilinear form on `ℂ` under an `ℝ`-linear map
`A : ℂ →L[ℝ] ℂ` with `cpxOmega (A 1) (A I) = 1`. -/
theorem gram_det_invariant_sl2 {a b c : ℝ} (A : ℂ →L[ℝ] ℂ)
    (hA : cpxOmega (A 1) (A Complex.I) = 1) :
    let e1 := A 1
    let e2 := A Complex.I
    let a' := a * e1.re * e1.re + 2 * b * e1.re * e1.im + c * e1.im * e1.im
    let b' := a * e1.re * e2.re + b * (e1.re * e2.im + e1.im * e2.re) + c * e1.im * e2.im
    let c' := a * e2.re * e2.re + 2 * b * e2.re * e2.im + c * e2.im * e2.im
    a' * c' - b' ^ 2 = a * c - b ^ 2 := by
  dsimp only [cpxOmega_def] at hA ⊢
  linear_combination
    (a * c - b ^ 2) * ((A 1).re * (A Complex.I).im - (A 1).im * (A Complex.I).re + 1) * hA

/-- Positivity and determinant lower bound for a finite nonnegative sum of unimodular positive
definite `2 × 2` symmetric matrices with at least one weight equal to `1`. -/
theorem gram_sum_pos_and_det_ge_one {ι : Type*} [Fintype ι]
    (w a b c : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    (ha : ∀ j, 0 < a j) (hdet : ∀ j, a j * c j - (b j) ^ 2 = 1)
    {j₀ : ι} (hj₀ : w j₀ = 1) :
    0 < ∑ j, w j * a j ∧
    1 ≤ (∑ j, w j * a j) * (∑ j, w j * c j) - (∑ j, w j * b j) ^ 2 := by
  set A := ∑ j, w j * a j
  set B := ∑ j, w j * b j
  set C := ∑ j, w j * c j
  have hA_ge : a j₀ ≤ A := by
    have h1 := Finset.single_le_sum (f := fun j ↦ w j * a j)
      (fun j _ ↦ mul_nonneg (hw j) (ha j).le) (Finset.mem_univ j₀)
    rwa [hj₀, one_mul] at h1
  have hA_pos : 0 < A := lt_of_lt_of_le (ha j₀) hA_ge
  have hquad_term : ∀ j, 0 ≤ a j * (-B) ^ 2 + 2 * b j * (-B) * A + c j * A ^ 2 := fun j ↦ by
    have h1 : a j * (a j * (-B) ^ 2 + 2 * b j * (-B) * A + c j * A ^ 2) =
        (a j * (-B) + b j * A) ^ 2 + (a j * c j - (b j) ^ 2) * A ^ 2 := by ring
    rw [hdet j, one_mul] at h1
    nlinarith [ha j, sq_nonneg (a j * (-B) + b j * A), sq_nonneg A]
  have hquad_j0 :
      A ^ 2 / a j₀ ≤ a j₀ * (-B) ^ 2 + 2 * b j₀ * (-B) * A + c j₀ * A ^ 2 := by
    have h1 : a j₀ * (a j₀ * (-B) ^ 2 + 2 * b j₀ * (-B) * A + c j₀ * A ^ 2) =
        (a j₀ * (-B) + b j₀ * A) ^ 2 + (a j₀ * c j₀ - (b j₀) ^ 2) * A ^ 2 := by ring
    rw [hdet j₀, one_mul] at h1
    have hge : A ^ 2 ≤ a j₀ * (a j₀ * (-B) ^ 2 + 2 * b j₀ * (-B) * A + c j₀ * A ^ 2) := by
      nlinarith [sq_nonneg (a j₀ * (-B) + b j₀ * A)]
    exact (div_le_iff₀ (ha j₀)).mpr (by linarith)
  have hquad_sum : A ^ 2 / a j₀ ≤ A * (-B) ^ 2 + 2 * B * (-B) * A + C * A ^ 2 := by
    have hdecomp : A * (-B) ^ 2 + 2 * B * (-B) * A + C * A ^ 2 =
        ∑ j, w j * (a j * (-B) ^ 2 + 2 * b j * (-B) * A + c j * A ^ 2) := by
      have h1 : A * (-B) ^ 2 = ∑ j, w j * (a j * (-B) ^ 2) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      have h2 : 2 * B * (-B) * A = ∑ j, w j * (2 * b j * (-B) * A) := by
        have : 2 * B * (-B) * A = B * (2 * (-B) * A) := by ring
        rw [this, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      have h3 : C * A ^ 2 = ∑ j, w j * (c j * A ^ 2) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdecomp]
    have h1 := Finset.single_le_sum
      (f := fun j ↦ w j * (a j * (-B) ^ 2 + 2 * b j * (-B) * A + c j * A ^ 2))
      (fun j _ ↦ mul_nonneg (hw j) (hquad_term j)) (Finset.mem_univ j₀)
    rw [hj₀, one_mul] at h1
    exact hquad_j0.trans h1
  have hfactor : A * (-B) ^ 2 + 2 * B * (-B) * A + C * A ^ 2 = A * (A * C - B ^ 2) := by ring
  rw [hfactor] at hquad_sum
  have h1 : A ≤ A * (A * C - B ^ 2) := by
    have hdiv : A ≤ A ^ 2 / a j₀ := by
      rw [le_div_iff₀ (ha j₀)]
      nlinarith
    exact hdiv.trans hquad_sum
  refine ⟨hA_pos, ?_⟩
  nlinarith

/-- If two strict symmetric Darboux charts `φ₁, φ₂` both contain `y` in their sources, then the
horizontal part of the differential of `φ₂ ∘ φ₁⁻¹` at `φ₁ y` preserves `cpxOmega`. -/
theorem transition_horiz_preserves_cpxOmega
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
    {α : SmoothForm 𝓘(ℝ, E) Y ℝ 1}
    {φ₁ φ₂ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) Y (ℂ × ℝ) ∞}
    (hpb₁ : ∀ x ∈ φ₁.source, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      symDarbouxForm.1 (φ₁ x) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) φ₁ x v] = α.1 x ![v])
    (hpb₂ : ∀ x ∈ φ₂.source, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      symDarbouxForm.1 (φ₂ x) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) φ₂ x v] = α.1 x ![v])
    {y : Y} (hy₁ : y ∈ φ₁.source) (hy₂ : y ∈ φ₂.source) :
    let ψ := fun z ↦ φ₂ (φ₁.symm z)
    ∀ u v : ℂ × ℝ,
      cpxOmega (fderiv ℝ ψ (φ₁ y) u).1 (fderiv ℝ ψ (φ₁ y) v).1 = cpxOmega u.1 v.1 := by
  intro ψ u v
  let U : Set (ℂ × ℝ) := φ₁.target ∩ φ₁.symm ⁻¹' φ₂.source
  have hU_open : IsOpen U :=
    φ₁.symm.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage
      φ₁.open_target φ₂.open_source
  have hli_y : φ₁.symm (φ₁ y) = y := φ₁.toPartialEquiv.left_inv hy₁
  have hy_U : φ₁ y ∈ U :=
    ⟨φ₁.map_source hy₁, by rwa [mem_preimage, hli_y]⟩
  have hψ_pb : ∀ z ∈ U, ∀ w : ℂ × ℝ,
      symDarbouxForm.1 (ψ z) ![fderiv ℝ ψ z w] = symDarbouxForm.1 z ![w] := by
    intro z hz w
    have hzt : z ∈ φ₁.target := hz.1
    have hxs₂ : φ₁.symm z ∈ φ₂.source := hz.2
    have hxs₁ : φ₁.symm z ∈ φ₁.source := φ₁.map_target hzt
    have hmd₁ : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, E) φ₁.symm z :=
      φ₁.symm.mdifferentiableAt (by simp) hzt
    have hmd₂ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) φ₂ (φ₁.symm z) :=
      φ₂.mdifferentiableAt (by simp) hxs₂
    have hfd : fderiv ℝ ψ z w =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) φ₂ (φ₁.symm z)
          (mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, E) φ₁.symm z w) := by
      have h1 : mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ψ z w = fderiv ℝ ψ z w := by
        rw [mfderiv_eq_fderiv]; rfl
      rw [← h1]
      exact mfderiv_comp_apply z hmd₂ hmd₁ w
    rw [hfd, hpb₂ (φ₁.symm z) hxs₂ _]
    have h1 := hpb₁ (φ₁.symm z) hxs₁ (mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, E) φ₁.symm z w)
    have hri_z : φ₁ (φ₁.symm z) = z := φ₁.toPartialEquiv.right_inv hzt
    rw [φ₁.mfderiv_apply_mfderiv_symm_apply (by simp) hzt w, hri_z] at h1
    exact h1.symm
  have hψ_at : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) 2 ψ (φ₁ y) := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, E) ∞ φ₁.symm (φ₁ y) :=
      (φ₁.symm.contMDiffOn).contMDiffAt (φ₁.open_target.mem_nhds (φ₁.map_source hy₁))
    have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) ∞ φ₂ (φ₁.symm (φ₁ y)) := by
      rw [hli_y]
      exact φ₂.contMDiffOn.contMDiffAt (φ₂.open_source.mem_nhds hy₂)
    exact (h2.comp (φ₁ y) h1).of_le (by simp)
  have hα_at : ContMDiffAt 𝓘(ℝ, ℂ × ℝ)
      (𝓘(ℝ, ℂ × ℝ).prod 𝓘(ℝ, (ℂ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun q ↦ Bundle.TotalSpace.mk' ((ℂ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ) q (symDarbouxForm.1 q))
      (ψ (φ₁ y)) :=
    (symDarbouxForm.contMDiff.of_le (by simp)).contMDiffAt
  have hnat := mpullback_mextDeriv_at (I := 𝓘(ℝ, ℂ × ℝ)) (I' := 𝓘(ℝ, ℂ × ℝ)) hψ_at hα_at
  have hmext_eq : mextDeriv (TauCeti.mpullback 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ψ symDarbouxForm.1)
      (φ₁ y) = mextDeriv symDarbouxForm.1 (φ₁ y) := by
    rw [mextDeriv_eq_extDeriv, mextDeriv_eq_extDeriv]
    refine congrArg ContinuousAlternatingMap.alternatizeUncurryFin
      (Filter.EventuallyEq.fderiv_eq ?_)
    filter_upwards [hU_open.mem_nhds hy_U] with q hq
    ext w
    obtain ⟨v', rfl⟩ : ∃ v' : ℂ × ℝ, w = ![v'] := ⟨w 0, funext fun i ↦ by fin_cases i; rfl⟩
    have hevq := TauCeti.mpullback_apply (I := 𝓘(ℝ, ℂ × ℝ)) (I' := 𝓘(ℝ, ℂ × ℝ)) (f := ψ)
      symDarbouxForm.1 q (![v'] : Fin 1 → TangentSpace 𝓘(ℝ, ℂ × ℝ) q)
    change TauCeti.mpullback 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ψ symDarbouxForm.1 q
      (![v'] : Fin 1 → TangentSpace 𝓘(ℝ, ℂ × ℝ) q) = _
    rw [hevq]
    trans symDarbouxForm.1 (ψ q) ![fderiv ℝ ψ q v']
    · congr 1; funext i; fin_cases i
      rw [mfderiv_eq_fderiv]; rfl
    exact hψ_pb q hq v'
  have heval := congrArg (fun η ↦ η (![u, v] : Fin 2 → TangentSpace 𝓘(ℝ, ℂ × ℝ) (φ₁ y)))
    (hnat.trans hmext_eq)
  rw [TauCeti.mpullback_apply] at heval
  have harg2 : mextDeriv symDarbouxForm.1 (ψ (φ₁ y))
      (fun i : Fin 2 ↦ mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ψ (φ₁ y)
        ((![u, v] : Fin 2 → TangentSpace 𝓘(ℝ, ℂ × ℝ) (φ₁ y)) i)) =
      mextDeriv symDarbouxForm.1 (ψ (φ₁ y)) ![fderiv ℝ ψ (φ₁ y) u, fderiv ℝ ψ (φ₁ y) v] := by
    congr 1; funext i; fin_cases i
    · rw [mfderiv_eq_fderiv]; rfl
    · rw [mfderiv_eq_fderiv]; rfl
  rw [harg2, mextDeriv_symDarbouxForm_apply, mextDeriv_symDarbouxForm_apply] at heval
  exact heval

/-- The transition differential between two strict symmetric Darboux charts sends `symR = (0, 1)`
to a vector with zero `ℂ`-part. -/
theorem transition_horiz_symR_fst_zero
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
    {α : SmoothForm 𝓘(ℝ, E) Y ℝ 1}
    {φ₁ φ₂ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) Y (ℂ × ℝ) ∞}
    (hpb₁ : ∀ x ∈ φ₁.source, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      symDarbouxForm.1 (φ₁ x) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) φ₁ x v] = α.1 x ![v])
    (hpb₂ : ∀ x ∈ φ₂.source, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      symDarbouxForm.1 (φ₂ x) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) φ₂ x v] = α.1 x ![v])
    {y : Y} (hy₁ : y ∈ φ₁.source) (hy₂ : y ∈ φ₂.source) :
    (fderiv ℝ (fun z ↦ φ₂ (φ₁.symm z)) (φ₁ y) symR).1 = 0 := by
  let ψ := fun z ↦ φ₂ (φ₁.symm z)
  have hd := transition_horiz_preserves_cpxOmega hpb₁ hpb₂ hy₁ hy₂
  have h0 : ∀ v : ℂ × ℝ,
      cpxOmega (fderiv ℝ ψ (φ₁ y) symR).1 (fderiv ℝ ψ (φ₁ y) v).1 = 0 := fun v ↦ by
    rw [hd symR v]; simp [symR_def, cpxOmega_def]
  have hsurj : Function.Surjective (fderiv ℝ ψ (φ₁ y)) := by
    have hli_y : φ₁.symm (φ₁ y) = y := φ₁.toPartialEquiv.left_inv hy₁
    have hsrc₂ : φ₁.symm (φ₁ y) ∈ φ₂.source := by rwa [hli_y]
    have hcomp : fderiv ℝ ψ (φ₁ y) =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) φ₂ (φ₁.symm (φ₁ y))).comp
          (mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, E) φ₁.symm (φ₁ y)) := by
      apply ContinuousLinearMap.ext; intro v
      have h1 : mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ψ (φ₁ y) v = fderiv ℝ ψ (φ₁ y) v := by
        rw [mfderiv_eq_fderiv]; rfl
      rw [← h1]
      have hmd₁ : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, E) φ₁.symm (φ₁ y) :=
        φ₁.symm.mdifferentiableAt (by simp) (φ₁.map_source hy₁)
      have hmd₂ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) φ₂ (φ₁.symm (φ₁ y)) :=
        φ₂.mdifferentiableAt (by simp) hsrc₂
      exact mfderiv_comp_apply (φ₁ y) hmd₂ hmd₁ v
    rw [hcomp]
    have h1 := (φ₁.symm.isInvertible_mfderiv (by simp) (φ₁.map_source hy₁)).surjective
    have h2 := (φ₂.isInvertible_mfderiv (by simp) hsrc₂).surjective
    exact h2.comp h1
  obtain ⟨v₁, hv₁⟩ := hsurj (1, 0)
  obtain ⟨v₂, hv₂⟩ := hsurj (Complex.I, 0)
  have hre : (fderiv ℝ ψ (φ₁ y) symR).1.re = 0 := by
    have := h0 v₂; rw [hv₂] at this; simpa [cpxOmega_def] using this
  have him : (fderiv ℝ ψ (φ₁ y) symR).1.im = 0 := by
    have := h0 v₁; rw [hv₁] at this; simpa [cpxOmega_def] using this
  exact Complex.ext hre him

/-- The `ℂ`-part of `fderiv ℝ (φ₂ ∘ φ₁⁻¹) (φ₁ y) v` depends only on `v.1`. -/
theorem transition_fst_eq_fst_zero
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
    {α : SmoothForm 𝓘(ℝ, E) Y ℝ 1}
    {φ₁ φ₂ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) Y (ℂ × ℝ) ∞}
    (hpb₁ : ∀ x ∈ φ₁.source, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      symDarbouxForm.1 (φ₁ x) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) φ₁ x v] = α.1 x ![v])
    (hpb₂ : ∀ x ∈ φ₂.source, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      symDarbouxForm.1 (φ₂ x) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) φ₂ x v] = α.1 x ![v])
    {y : Y} (hy₁ : y ∈ φ₁.source) (hy₂ : y ∈ φ₂.source) (v : ℂ × ℝ) :
    (fderiv ℝ (fun z ↦ φ₂ (φ₁.symm z)) (φ₁ y) v).1 =
      (fderiv ℝ (fun z ↦ φ₂ (φ₁.symm z)) (φ₁ y) (v.1, 0)).1 := by
  have hv : v = (v.1, (0 : ℝ)) + v.2 • symR := by
    ext <;> simp [symR_def]
  conv_lhs => rw [hv]
  rw [map_add, map_smul, Prod.fst_add, Prod.smul_fst,
    transition_horiz_symR_fst_zero hpb₁ hpb₂ hy₁ hy₂, smul_zero, add_zero]

end BilinearGramAlgebra

section FiniteCoverMetric

/-- A finite strict symmetric Darboux cover of a compact contact three-manifold `(Y, α)` with
4-ball clearance and smooth cutoff functions `χ j`. -/
structure FiniteDarbouxCover
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
    (α : SmoothForm 𝓘(ℝ, E) Y ℝ 1) where
  /-- Number of charts in the finite Darboux cover. -/
  J : ℕ
  J_pos : 0 < J
  /-- Strict symmetric Darboux charts covering `Y`. -/
  φ : Fin J → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) Y (ℂ × ℝ) ∞
  /-- Chart ball radii with 4-ball clearance. -/
  ρ : Fin J → ℝ
  ρ_pos : ∀ j, 0 < ρ j
  ρ_le_one : ∀ j, ρ j ≤ 1
  closedBall_subset_target : ∀ j, Metric.closedBall (0 : ℂ × ℝ) (4 * ρ j) ⊆ (φ j).target
  pullback : ∀ j, ∀ y ∈ (φ j).source, ∀ v : TangentSpace 𝓘(ℝ, E) y,
    symDarbouxForm.1 (φ j y) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) (φ j) y v] = α.1 y ![v]
  covers : ∀ y : Y, ∃ j : Fin J, y ∈ (φ j).source ∧ φ j y ∈ Metric.ball (0 : ℂ × ℝ) (ρ j)
  /-- Smooth cutoff functions subordinate to the cover. -/
  χ : Fin J → Y → ℝ
  χ_contMDiff : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (χ j)
  χ_one : ∀ j, ∀ y ∈ (φ j).symm '' Metric.closedBall (0 : ℂ × ℝ) (ρ j), χ j y = 1
  χ_tsupport : ∀ j,
    tsupport (χ j) ⊆ (φ j).source ∩ (φ j) ⁻¹' Metric.ball (0 : ℂ × ℝ) (3 * ρ j)
  χ_mem_Icc : ∀ j, ∀ y : Y, χ j y ∈ Icc (0 : ℝ) 1

/-- Existence of a `FiniteDarbouxCover` on any compact Hausdorff nonempty boundaryless $C^\infty$
contact three-manifold `(Y, α)` modeled on `𝓘(ℝ, E)`. -/
theorem exists_finiteDarbouxCover
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
    [CompactSpace Y] [T2Space Y] [Nonempty Y]
    (hdim : Module.finrank ℝ E = 3)
    {α : SmoothForm 𝓘(ℝ, E) Y ℝ 1} (hα : α.IsContactForm) :
    Nonempty (FiniteDarbouxCover α) := by
  classical
  have hex : ∀ x : Y,
      ∃ (φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) Y (ℂ × ℝ) ∞) (ρ : ℝ),
        0 < ρ ∧ ρ ≤ 1 ∧ x ∈ φ.source ∧ φ x = 0 ∧
        Metric.closedBall (0 : ℂ × ℝ) (4 * ρ) ⊆ φ.target ∧
        ∀ y ∈ φ.source, ∀ v : TangentSpace 𝓘(ℝ, E) y,
          symDarbouxForm.1 (φ y) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) φ y v] = α.1 y ![v] := by
    intro x
    obtain ⟨φ, hx, h0, hpb⟩ := exists_strictSymDarbouxChart (I := 𝓘(ℝ, E)) hα hdim x
    have h0_mem : (0 : ℂ × ℝ) ∈ φ.target := h0 ▸ φ.map_source hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp φ.open_target 0 h0_mem
    let ρ : ℝ := min (ε / 5) 1
    have hcb : Metric.closedBall (0 : ℂ × ℝ) (4 * ρ) ⊆ φ.target := fun z hz ↦
      hball (mem_ball_zero_iff.mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) (by
        have : ρ ≤ ε / 5 := min_le_left _ _
        linarith)))
    exact ⟨φ, ρ, lt_min (by positivity) zero_lt_one, min_le_right _ _, hx, h0, hcb, hpb⟩
  choose φ_pt ρ_pt hρ_pos hρ_le hsrc_pt hzero_pt hcb_pt hpb_pt using hex
  have hopen_cov : ∀ x : Y, IsOpen ((φ_pt x).source ∩ (φ_pt x) ⁻¹' Metric.ball 0 (ρ_pt x)) :=
    fun x ↦ (φ_pt x).toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage
      (φ_pt x).open_source Metric.isOpen_ball
  have hcov : (Set.univ : Set Y) ⊆
      ⋃ x : Y, (φ_pt x).source ∩ (φ_pt x) ⁻¹' Metric.ball 0 (ρ_pt x) := fun x _ ↦
    mem_iUnion.mpr ⟨x, hsrc_pt x, by simp [hzero_pt x, hρ_pos x]⟩
  obtain ⟨Sfin, hSfin⟩ := isCompact_univ.elim_finite_subcover _ hopen_cov hcov
  have hSfin_ne : Sfin.Nonempty := by
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    obtain ⟨x, hx, _⟩ := mem_iUnion₂.mp (hSfin (mem_univ y₀))
    exact ⟨x, hx⟩
  let J : ℕ := Sfin.card
  have hJ_pos : 0 < J := Finset.card_pos.mpr hSfin_ne
  let eJ : Fin J ≃ Sfin := (Fintype.equivFinOfCardEq (Fintype.card_coe Sfin)).symm
  let φ : Fin J → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) Y (ℂ × ℝ) ∞ := fun j ↦ φ_pt (eJ j).1
  let ρ : Fin J → ℝ := fun j ↦ ρ_pt (eJ j).1
  have hρ_pos' : ∀ j, 0 < ρ j := fun j ↦ hρ_pos (eJ j).1
  have hcb' : ∀ j, Metric.closedBall (0 : ℂ × ℝ) (4 * ρ j) ⊆ (φ j).target :=
    fun j ↦ hcb_pt (eJ j).1
  have hex_chi : ∀ j : Fin J,
      ∃ χ : Y → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ χ ∧
        (∀ y ∈ (φ j).symm '' Metric.closedBall (0 : ℂ × ℝ) (ρ j), χ y = 1) ∧
        tsupport χ ⊆ (φ j).source ∩ (φ j) ⁻¹' Metric.ball (0 : ℂ × ℝ) (3 * ρ j) ∧
        ∀ y : Y, χ y ∈ Icc (0 : ℝ) 1 := by
    intro j
    have hsub1 : Metric.closedBall (0 : ℂ × ℝ) (ρ j) ⊆ (φ j).target := fun z hz ↦
      hcb' j (mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans
        (by linarith [hρ_pos' j])))
    have hK : IsCompact ((φ j).symm '' Metric.closedBall (0 : ℂ × ℝ) (ρ j)) :=
      (isCompact_closedBall 0 (ρ j)).image_of_continuousOn
        ((φ j).symm.toOpenPartialHomeomorph.continuousOn.mono hsub1)
    have hW : IsOpen ((φ j).source ∩ (φ j) ⁻¹' Metric.ball (0 : ℂ × ℝ) (3 * ρ j)) :=
      (φ j).toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage
        (φ j).open_source Metric.isOpen_ball
    have hKW : (φ j).symm '' Metric.closedBall (0 : ℂ × ℝ) (ρ j) ⊆
        (φ j).source ∩ (φ j) ⁻¹' Metric.ball (0 : ℂ × ℝ) (3 * ρ j) := by
      rintro y ⟨z, hz, rfl⟩
      have hzt : z ∈ (φ j).target := hsub1 hz
      refine ⟨(φ j).map_target hzt, ?_⟩
      have hri_z : φ j ((φ j).symm z) = z := (φ j).toPartialEquiv.right_inv hzt
      rw [mem_preimage, hri_z, mem_ball_zero_iff]
      exact lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) (by linarith [hρ_pos' j])
    obtain ⟨χ, hχ_cd, hχ_one, _, hχ_supp, hχ_Icc⟩ :=
      hK.exists_contMDiff_one_nhds_tsupport_subset (I := 𝓘(ℝ, E)) hW hKW
    exact ⟨χ, hχ_cd, fun y hy ↦ hχ_one.self_of_nhdsSet y hy, hχ_supp, hχ_Icc⟩
  choose χ hχ_cd hχ_one hχ_supp hχ_Icc using hex_chi
  refine ⟨{
    J := J
    J_pos := hJ_pos
    φ := φ
    ρ := ρ
    ρ_pos := hρ_pos'
    ρ_le_one := fun j ↦ hρ_le (eJ j).1
    closedBall_subset_target := hcb'
    pullback := fun j ↦ hpb_pt (eJ j).1
    covers := fun y ↦ by
      obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp (hSfin (mem_univ y))
      exact ⟨eJ.symm ⟨x, hx⟩, by simpa [φ, ρ] using hyx⟩
    χ := χ
    χ_contMDiff := hχ_cd
    χ_one := hχ_one
    χ_tsupport := hχ_supp
    χ_mem_Icc := hχ_Icc
  }⟩

namespace FiniteDarbouxCover

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {α : SmoothForm 𝓘(ℝ, E) Y ℝ 1} (C : FiniteDarbouxCover α)

/-- Raw positive-definite symmetric bilinear form on `ker α` built from `C`, evaluated in any
strict symmetric Darboux chart `ψ` at `y ∈ ψ.source`. -/
noncomputable def rawGram
    (ψ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) Y (ℂ × ℝ) ∞) (y : Y) (w₁ w₂ : ℂ) : ℝ :=
  ∑ j : Fin C.J,
    @ite ℝ (y ∈ (C.φ j).source) (Classical.propDecidable _)
      (C.χ j y * cpxInner
        (fderiv ℝ (fun z ↦ C.φ j (ψ.symm z)) (ψ y) (w₁, 0)).1
        (fderiv ℝ (fun z ↦ C.φ j (ψ.symm z)) (ψ y) (w₂, 0)).1)
      0

@[simp] theorem rawGram_zero_left
    (ψ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) Y (ℂ × ℝ) ∞) (y : Y) (w₂ : ℂ) :
    C.rawGram ψ y 0 w₂ = 0 := by
  have h0 : ((0 : ℂ), (0 : ℝ)) = (0 : ℂ × ℝ) := rfl
  simp [rawGram, cpxInner_def, h0]

/-- Determinant of `rawGram ψ y` in the `(1, I)` basis. -/
noncomputable def detAt
    (ψ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) Y (ℂ × ℝ) ∞) (y : Y) : ℝ :=
  C.rawGram ψ y 1 1 * C.rawGram ψ y Complex.I Complex.I - (C.rawGram ψ y 1 Complex.I) ^ 2

/-- Globally smooth unimodular contact metric `g_ξ` read in any strict symmetric Darboux chart. -/
noncomputable def normGram
    (ψ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) Y (ℂ × ℝ) ∞) (y : Y) (u v : ℂ) : ℝ :=
  (Real.sqrt (C.detAt ψ y))⁻¹ * C.rawGram ψ y u v

/-- Positivity and determinant `≥ 1` for `rawGram ψ y`. -/
theorem rawGram_pos
    (ψ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) Y (ℂ × ℝ) ∞)
    (hψ_pb : ∀ x ∈ ψ.source, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      symDarbouxForm.1 (ψ x) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) ψ x v] = α.1 x ![v])
    {y : Y} (hy : y ∈ ψ.source) :
    0 < C.rawGram ψ y 1 1 ∧ 1 ≤ C.detAt ψ y := by
  classical
  obtain ⟨j₀, hj₀_src, hj₀_ball⟩ := C.covers y
  have hj₀_chi : C.χ j₀ y = 1 := C.χ_one j₀ y
    ⟨C.φ j₀ y, mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hj₀_ball).le,
      (C.φ j₀).toPartialEquiv.left_inv hj₀_src⟩
  let wfn : Fin C.J → ℝ := fun j ↦ if y ∈ (C.φ j).source then C.χ j y else 0
  let afn : Fin C.J → ℝ := fun j ↦
    if y ∈ (C.φ j).source then
      cpxInner (fderiv ℝ (fun z ↦ C.φ j (ψ.symm z)) (ψ y) (1, 0)).1
        (fderiv ℝ (fun z ↦ C.φ j (ψ.symm z)) (ψ y) (1, 0)).1
    else 1
  let bfn : Fin C.J → ℝ := fun j ↦
    if y ∈ (C.φ j).source then
      cpxInner (fderiv ℝ (fun z ↦ C.φ j (ψ.symm z)) (ψ y) (1, 0)).1
        (fderiv ℝ (fun z ↦ C.φ j (ψ.symm z)) (ψ y) (Complex.I, 0)).1
    else 0
  let cfn : Fin C.J → ℝ := fun j ↦
    if y ∈ (C.φ j).source then
      cpxInner (fderiv ℝ (fun z ↦ C.φ j (ψ.symm z)) (ψ y) (Complex.I, 0)).1
        (fderiv ℝ (fun z ↦ C.φ j (ψ.symm z)) (ψ y) (Complex.I, 0)).1
    else 1
  have hw_nn : ∀ j, 0 ≤ wfn j := fun j ↦ by
    dsimp only [wfn]; split_ifs
    · exact (C.χ_mem_Icc j y).1
    · exact le_rfl
  have hdet_j : ∀ j, afn j * cfn j - (bfn j) ^ 2 = 1 := fun j ↦ by
    dsimp only [afn, bfn, cfn]
    split_ifs with hj
    · rw [cpxInner_gram_det, transition_horiz_preserves_cpxOmega hψ_pb (C.pullback j) hy hj]
      simp [cpxOmega_def]
    · norm_num
  have ha_pos : ∀ j, 0 < afn j := fun j ↦ by
    dsimp only [afn]
    split_ifs with hj
    · have h1 := hdet_j j
      dsimp only [afn, bfn, cfn] at h1
      simp only [hj, ↓reduceIte] at h1
      have hnn : 0 ≤ cpxInner (fderiv ℝ (fun z ↦ C.φ j (ψ.symm z)) (ψ y) (1, 0)).1
          (fderiv ℝ (fun z ↦ C.φ j (ψ.symm z)) (ψ y) (1, 0)).1 := by
        simp only [cpxInner_def]; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
      have hne : cpxInner (fderiv ℝ (fun z ↦ C.φ j (ψ.symm z)) (ψ y) (1, 0)).1
          (fderiv ℝ (fun z ↦ C.φ j (ψ.symm z)) (ψ y) (1, 0)).1 ≠ 0 := fun h0 ↦ by
        rw [h0, zero_mul] at h1
        nlinarith [sq_nonneg (cpxInner
          (fderiv ℝ (fun z ↦ C.φ j (ψ.symm z)) (ψ y) (1, 0)).1
          (fderiv ℝ (fun z ↦ C.φ j (ψ.symm z)) (ψ y) (Complex.I, 0)).1)]
      exact lt_of_le_of_ne hnn hne.symm
    · exact zero_lt_one
  have hj₀_w : wfn j₀ = 1 := by simp [wfn, hj₀_src, hj₀_chi]
  have hres := gram_sum_pos_and_det_ge_one wfn afn bfn cfn hw_nn ha_pos hdet_j hj₀_w
  have hA : C.rawGram ψ y 1 1 = ∑ j, wfn j * afn j := by
    dsimp only [rawGram, wfn, afn]
    refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  have hB : C.rawGram ψ y 1 Complex.I = ∑ j, wfn j * bfn j := by
    dsimp only [rawGram, wfn, bfn]
    refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  have hC : C.rawGram ψ y Complex.I Complex.I = ∑ j, wfn j * cfn j := by
    dsimp only [rawGram, wfn, cfn]
    refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  dsimp only [detAt]; rw [hA, hB, hC]; exact hres

/-- Bilinear expansion of `rawGram ψ y` in the `(1, I)` basis. -/
theorem rawGram_bilin
    (ψ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) Y (ℂ × ℝ) ∞) (y : Y) (u v : ℂ) :
    C.rawGram ψ y u v =
      C.rawGram ψ y 1 1 * u.re * v.re +
      C.rawGram ψ y 1 Complex.I * (u.re * v.im + u.im * v.re) +
      C.rawGram ψ y Complex.I Complex.I * u.im * v.im := by
  classical
  dsimp only [rawGram]
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · set L := fderiv ℝ (fun z ↦ C.φ j (ψ.symm z)) (ψ y)
    have hu : (u, (0 : ℝ)) = u.re • ((1 : ℂ), (0 : ℝ)) + u.im • (Complex.I, (0 : ℝ)) := by
      ext <;> simp
    have hv : (v, (0 : ℝ)) = v.re • ((1 : ℂ), (0 : ℝ)) + v.im • (Complex.I, (0 : ℝ)) := by
      ext <;> simp
    have hLu : (L (u, 0)).1 = u.re • (L (1, 0)).1 + u.im • (L (Complex.I, 0)).1 := by
      conv_lhs => rw [hu]
      rw [map_add, map_smul, map_smul, Prod.fst_add, Prod.smul_fst, Prod.smul_fst]
    have hLv : (L (v, 0)).1 = v.re • (L (1, 0)).1 + v.im • (L (Complex.I, 0)).1 := by
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul, Prod.fst_add, Prod.smul_fst, Prod.smul_fst]
    rw [hLu, hLv]
    simp only [cpxInner_def, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · ring

/-- Transformation of `rawGram` between two strict symmetric Darboux charts at `y`. -/
theorem rawGram_pullback
    (ψ₁ ψ₂ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) Y (ℂ × ℝ) ∞)
    (hpb₂ : ∀ x ∈ ψ₂.source, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      symDarbouxForm.1 (ψ₂ x) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) ψ₂ x v] = α.1 x ![v])
    {y : Y} (hy₁ : y ∈ ψ₁.source) (hy₂ : y ∈ ψ₂.source) (u v : ℂ) :
    let A : ℂ →L[ℝ] ℂ :=
      (ContinuousLinearMap.fst ℝ ℂ ℝ).comp
        ((fderiv ℝ (fun z ↦ ψ₂ (ψ₁.symm z)) (ψ₁ y)).comp
          (ContinuousLinearMap.inl ℝ ℂ ℝ))
    C.rawGram ψ₁ y u v = C.rawGram ψ₂ y (A u) (A v) := by
  classical
  intro A
  dsimp only [rawGram]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · congr 1
    have hchain := PartialDiffeomorph.fderiv_comp_symm_eq_comp (C.φ j) ψ₂ ψ₁ (by simp) hj hy₂ hy₁
    have heq : ∀ w : ℂ,
        (fderiv ℝ (fun z ↦ C.φ j (ψ₁.symm z)) (ψ₁ y) (w, 0)).1 =
        (fderiv ℝ (fun z ↦ C.φ j (ψ₂.symm z)) (ψ₂ y) (A w, 0)).1 := fun w ↦ by
      rw [hchain, ContinuousLinearMap.comp_apply]
      exact transition_fst_eq_fst_zero hpb₂ (C.pullback j) hy₂ hj _
    rw [heq u, heq v]
  · rfl

/-- `detAt` is invariant across all strict symmetric Darboux charts at `y`. -/
theorem detAt_indep
    (ψ₁ ψ₂ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) Y (ℂ × ℝ) ∞)
    (hpb₁ : ∀ x ∈ ψ₁.source, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      symDarbouxForm.1 (ψ₁ x) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) ψ₁ x v] = α.1 x ![v])
    (hpb₂ : ∀ x ∈ ψ₂.source, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      symDarbouxForm.1 (ψ₂ x) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) ψ₂ x v] = α.1 x ![v])
    {y : Y} (hy₁ : y ∈ ψ₁.source) (hy₂ : y ∈ ψ₂.source) :
    C.detAt ψ₁ y = C.detAt ψ₂ y := by
  let A : ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.fst ℝ ℂ ℝ).comp
      ((fderiv ℝ (fun z ↦ ψ₂ (ψ₁.symm z)) (ψ₁ y)).comp
        (ContinuousLinearMap.inl ℝ ℂ ℝ))
  have hA_symp : cpxOmega (A 1) (A Complex.I) = 1 := by
    have h := transition_horiz_preserves_cpxOmega hpb₁ hpb₂ hy₁ hy₂ (1, 0) (Complex.I, 0)
    simpa [A, cpxOmega_def] using h
  dsimp only [detAt]
  rw [C.rawGram_pullback ψ₁ ψ₂ hpb₂ hy₁ hy₂ 1 1,
    C.rawGram_pullback ψ₁ ψ₂ hpb₂ hy₁ hy₂ Complex.I Complex.I,
    C.rawGram_pullback ψ₁ ψ₂ hpb₂ hy₁ hy₂ 1 Complex.I]
  rw [C.rawGram_bilin ψ₂ y (A 1) (A 1),
    C.rawGram_bilin ψ₂ y (A Complex.I) (A Complex.I),
    C.rawGram_bilin ψ₂ y (A 1) (A Complex.I)]
  have hinv := gram_det_invariant_sl2 (a := C.rawGram ψ₂ y 1 1)
    (b := C.rawGram ψ₂ y 1 Complex.I) (c := C.rawGram ψ₂ y Complex.I Complex.I) A hA_symp
  convert hinv using 1; ring

/-- Positivity and determinant `1` for `normGram`. -/
theorem normGram_props
    (ψ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) Y (ℂ × ℝ) ∞)
    (hψ_pb : ∀ x ∈ ψ.source, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      symDarbouxForm.1 (ψ x) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) ψ x v] = α.1 x ![v])
    {y : Y} (hy : y ∈ ψ.source) :
    0 < C.normGram ψ y 1 1 ∧
    C.normGram ψ y 1 1 * C.normGram ψ y Complex.I Complex.I -
      (C.normGram ψ y 1 Complex.I) ^ 2 = 1 := by
  obtain ⟨ha, hdet⟩ := C.rawGram_pos ψ hψ_pb hy
  have hd_pos : 0 < C.detAt ψ y := lt_of_lt_of_le zero_lt_one hdet
  have hsq : 0 < Real.sqrt (C.detAt ψ y) := Real.sqrt_pos.mpr hd_pos
  refine ⟨mul_pos (inv_pos.mpr hsq) ha, ?_⟩
  dsimp only [normGram]
  have hsq2 : (Real.sqrt (C.detAt ψ y)) ^ 2 = C.detAt ψ y := Real.sq_sqrt hd_pos.le
  field_simp [hsq.ne']
  nlinarith [hsq2, show C.detAt ψ y =
    C.rawGram ψ y 1 1 * C.rawGram ψ y Complex.I Complex.I - (C.rawGram ψ y 1 Complex.I) ^ 2
    from rfl]

/-- Bilinear expansion of `normGram`. -/
theorem normGram_bilin
    (ψ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) Y (ℂ × ℝ) ∞) (y : Y) (u v : ℂ) :
    C.normGram ψ y u v =
      C.normGram ψ y 1 1 * u.re * v.re +
      C.normGram ψ y 1 Complex.I * (u.re * v.im + u.im * v.re) +
      C.normGram ψ y Complex.I Complex.I * u.im * v.im := by
  dsimp only [normGram]; rw [C.rawGram_bilin]; ring

/-- Chart transformation of `normGram`. -/
theorem normGram_pullback
    (ψ₁ ψ₂ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) Y (ℂ × ℝ) ∞)
    (hpb₁ : ∀ x ∈ ψ₁.source, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      symDarbouxForm.1 (ψ₁ x) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) ψ₁ x v] = α.1 x ![v])
    (hpb₂ : ∀ x ∈ ψ₂.source, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      symDarbouxForm.1 (ψ₂ x) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) ψ₂ x v] = α.1 x ![v])
    {y : Y} (hy₁ : y ∈ ψ₁.source) (hy₂ : y ∈ ψ₂.source) (u v : ℂ) :
    let A : ℂ →L[ℝ] ℂ :=
      (ContinuousLinearMap.fst ℝ ℂ ℝ).comp
        ((fderiv ℝ (fun z ↦ ψ₂ (ψ₁.symm z)) (ψ₁ y)).comp
          (ContinuousLinearMap.inl ℝ ℂ ℝ))
    C.normGram ψ₁ y u v = C.normGram ψ₂ y (A u) (A v) := by
  intro A
  dsimp only [normGram]
  rw [C.detAt_indep ψ₁ ψ₂ hpb₁ hpb₂ hy₁ hy₂, C.rawGram_pullback ψ₁ ψ₂ hpb₂ hy₁ hy₂ u v]

/-- Smoothness of `z ↦ rawGram (C.φ k) ((C.φ k).symm z) w₁ w₂` on `ball 0 (4 * C.ρ k)`. -/
theorem rawGram_smooth (k : Fin C.J) (w₁ w₂ : ℂ) :
    ContDiffOn ℝ ∞ (fun z ↦ C.rawGram (C.φ k) ((C.φ k).symm z) w₁ w₂)
      (Metric.ball (0 : ℂ × ℝ) (4 * C.ρ k)) := by
  classical
  have hU_open : IsOpen (Metric.ball (0 : ℂ × ℝ) (4 * C.ρ k)) := Metric.isOpen_ball
  have hU_sub : Metric.ball (0 : ℂ × ℝ) (4 * C.ρ k) ⊆ (C.φ k).target :=
    Metric.ball_subset_closedBall.trans (C.closedBall_subset_target k)
  intro z hz
  refine ContDiffAt.contDiffWithinAt ?_
  have hev : (fun u ↦ C.rawGram (C.φ k) ((C.φ k).symm u) w₁ w₂) =ᶠ[𝓝 z]
      fun u ↦ ∑ j : Fin C.J,
        if (C.φ k).symm u ∈ (C.φ j).source then
          C.χ j ((C.φ k).symm u) * cpxInner
            (fderiv ℝ (fun t ↦ C.φ j ((C.φ k).symm t)) u (w₁, 0)).1
            (fderiv ℝ (fun t ↦ C.φ j ((C.φ k).symm t)) u (w₂, 0)).1
        else 0 := by
    filter_upwards [hU_open.mem_nhds hz] with u hu
    dsimp only [rawGram]
    have hri_u : C.φ k ((C.φ k).symm u) = u := (C.φ k).toPartialEquiv.right_inv (hU_sub hu)
    rw [hri_u]
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  refine ContDiffAt.sum fun j _ ↦ ?_
  by_cases hj : (C.φ k).symm z ∈ (C.φ j).source
  · let V : Set (ℂ × ℝ) := Metric.ball (0 : ℂ × ℝ) (4 * C.ρ k) ∩ (C.φ k).symm ⁻¹' (C.φ j).source
    have hV_open : IsOpen V :=
      ((C.φ k).symm.toOpenPartialHomeomorph.continuousOn.mono hU_sub).isOpen_inter_preimage
        hU_open (C.φ j).open_source
    have hterm_ev : (fun u ↦ if (C.φ k).symm u ∈ (C.φ j).source then
          C.χ j ((C.φ k).symm u) * cpxInner
            (fderiv ℝ (fun t ↦ C.φ j ((C.φ k).symm t)) u (w₁, 0)).1
            (fderiv ℝ (fun t ↦ C.φ j ((C.φ k).symm t)) u (w₂, 0)).1
          else 0) =ᶠ[𝓝 z]
        (fun u ↦ C.χ j ((C.φ k).symm u) * cpxInner
          (fderiv ℝ (fun t ↦ C.φ j ((C.φ k).symm t)) u (w₁, 0)).1
          (fderiv ℝ (fun t ↦ C.φ j ((C.φ k).symm t)) u (w₂, 0)).1) := by
      filter_upwards [hV_open.mem_nhds ⟨hz, hj⟩] with u hu
      have hu2 : (C.φ k).symm u ∈ (C.φ j).source := hu.2
      simp only [hu2, ↓reduceIte]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hterm_ev
    have hχ_comp : ContDiffAt ℝ ∞ (fun u ↦ C.χ j ((C.φ k).symm u)) z :=
      contMDiffAt_iff_contDiffAt.mp <|
        (C.χ_contMDiff j).contMDiffAt.comp z
          ((C.φ k).symm.contMDiffOn.contMDiffAt ((C.φ k).open_target.mem_nhds (hU_sub hz)))
    have htr_cd : ContDiffAt ℝ ∞ (fun t ↦ C.φ j ((C.φ k).symm t)) z :=
      contMDiffAt_iff_contDiffAt.mp <|
        ((C.φ j).contMDiffOn.contMDiffAt ((C.φ j).open_source.mem_nhds hj)).comp z
          ((C.φ k).symm.contMDiffOn.contMDiffAt ((C.φ k).open_target.mem_nhds (hU_sub hz)))
    have hDtr_cd : ContDiffAt ℝ ∞ (fderiv ℝ (fun t ↦ C.φ j ((C.φ k).symm t))) z :=
      htr_cd.fderiv_right (m := ∞) (by simp)
    have hev1 : ContDiffAt ℝ ∞
        (fun u ↦ (fderiv ℝ (fun t ↦ C.φ j ((C.φ k).symm t)) u (w₁, 0)).1) z :=
      (ContinuousLinearMap.fst ℝ ℂ ℝ).contDiff.contDiffAt.comp z
        (hDtr_cd.clm_apply contDiffAt_const)
    have hev2 : ContDiffAt ℝ ∞
        (fun u ↦ (fderiv ℝ (fun t ↦ C.φ j ((C.φ k).symm t)) u (w₂, 0)).1) z :=
      (ContinuousLinearMap.fst ℝ ℂ ℝ).contDiff.contDiffAt.comp z
        (hDtr_cd.clm_apply contDiffAt_const)
    exact hχ_comp.mul
      (((Complex.reCLM.contDiff.contDiffAt.comp z hev1).mul
        (Complex.reCLM.contDiff.contDiffAt.comp z hev2)).add
       ((Complex.imCLM.contDiff.contDiffAt.comp z hev1).mul
        (Complex.imCLM.contDiff.contDiffAt.comp z hev2)))
  · have hnot_supp : (C.φ k).symm z ∉ tsupport (C.χ j) := fun h ↦ hj ((C.χ_tsupport j h).1)
    have hpre_nhds : (C.φ k).symm ⁻¹' (tsupport (C.χ j))ᶜ ∈ 𝓝 z :=
      ((C.φ k).symm.toOpenPartialHomeomorph.continuousOn.continuousAt
        ((C.φ k).open_target.mem_nhds (hU_sub hz))).preimage_mem_nhds
        ((isClosed_tsupport (C.χ j)).isOpen_compl.mem_nhds hnot_supp)
    have hterm_zero : (fun u ↦ if (C.φ k).symm u ∈ (C.φ j).source then
          C.χ j ((C.φ k).symm u) * cpxInner
            (fderiv ℝ (fun t ↦ C.φ j ((C.φ k).symm t)) u (w₁, 0)).1
            (fderiv ℝ (fun t ↦ C.φ j ((C.φ k).symm t)) u (w₂, 0)).1
          else 0) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hpre_nhds] with u hu
      split_ifs
      · rw [image_eq_zero_of_notMem_tsupport hu, zero_mul]
      · rfl
    exact contDiffAt_const.congr_of_eventuallyEq hterm_zero

/-- Smoothness of `z ↦ normGram (C.φ k) ((C.φ k).symm z) w₁ w₂` on `ball 0 (4 * C.ρ k)`. -/
theorem normGram_smooth (k : Fin C.J) (w₁ w₂ : ℂ) :
    ContDiffOn ℝ ∞ (fun z ↦ C.normGram (C.φ k) ((C.φ k).symm z) w₁ w₂)
      (Metric.ball (0 : ℂ × ℝ) (4 * C.ρ k)) := by
  have hU_sub : Metric.ball (0 : ℂ × ℝ) (4 * C.ρ k) ⊆ (C.φ k).target :=
    Metric.ball_subset_closedBall.trans (C.closedBall_subset_target k)
  have hdet_cd : ContDiffOn ℝ ∞ (fun z ↦ C.detAt (C.φ k) ((C.φ k).symm z))
      (Metric.ball (0 : ℂ × ℝ) (4 * C.ρ k)) :=
    ((C.rawGram_smooth k 1 1).mul (C.rawGram_smooth k Complex.I Complex.I)).sub
      ((C.rawGram_smooth k 1 Complex.I).pow 2)
  have hdet_pos : ∀ z ∈ Metric.ball (0 : ℂ × ℝ) (4 * C.ρ k),
      0 < C.detAt (C.φ k) ((C.φ k).symm z) := fun z hz ↦
    lt_of_lt_of_le zero_lt_one
      (C.rawGram_pos (C.φ k) (C.pullback k) ((C.φ k).map_target (hU_sub hz))).2
  have hsqrt_cd : ContDiffOn ℝ ∞ (fun z ↦ (Real.sqrt (C.detAt (C.φ k) ((C.φ k).symm z)))⁻¹)
      (Metric.ball (0 : ℂ × ℝ) (4 * C.ρ k)) :=
    (hdet_cd.sqrt fun z hz ↦ (hdet_pos z hz).ne').inv fun z hz ↦
      (Real.sqrt_pos.mpr (hdet_pos z hz)).ne'
  exact hsqrt_cd.mul (C.rawGram_smooth k w₁ w₂)

end FiniteDarbouxCover

end FiniteCoverMetric

end PaperLib.Contact
