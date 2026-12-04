/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# `C¹` Boundary Regularity, Lipschitz Charts, and Linear Isometry Transport on `W^{k,p}`

Develops local `C¹` boundary regularity (`EllipticPDE.HasC1Boundary`), proves that every open set
with `C¹` boundary is locally a `1`-Lipschitz graph domain (without `C^{1,1}` hypotheses), and
constructs recursive linear-isometry transport operators on `W^{k,p}` under standard Lean axioms.

## Main declarations

* `EllipticPDE.HasC1Boundary`, `EllipticPDE.hasC1Boundary_def`, `EllipticPDE.hasC1Boundary_iff`,
  `EllipticPDE.isC1Domain_iff_hasC1Boundary`, `EllipticPDE.hasC1Boundary_ball`,
  `EllipticPDE.hasC1Boundary_empty`.
* `EllipticPDE.HasC1Boundary.isLipschitzDomainAtWith_one`,
  `EllipticPDE.HasC1Boundary.isLipschitzDomainWith_one`,
  `EllipticPDE.HasC1Boundary.exists_isLipschitzDomainWith`.
* `TauCeti.Wkp.compLinearIsometryEquivL`, `TauCeti.Wkp.compLinearIsometryEquivL_one`,
  `TauCeti.Wkp.value_compLinearIsometryEquivL_ae`, `TauCeti.Wkp.norm_compLinearIsometryEquivL_le`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal

namespace EllipticPDE

open TauCeti

/-! ### Section 1: `C¹` boundary regularity predicate -/

section C1Boundary

variable {d : ℕ}

/-- A set `Ω ⊆ ℝᵈ` has a `C¹` boundary if whenever `0 < d`, every frontier point
`x₀ ∈ frontier Ω` admits a local `C¹` boundary-flattening diffeomorphism `(Φ, Ψ)` between open
neighborhoods `U ∋ x₀` and `V` mapping `Ω ∩ U` onto `{y ∈ V | 0 < y₀}`. -/
def HasC1Boundary (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ hd : 0 < d, ∀ x₀ ∈ frontier Ω,
    ∃ (U V : Set (EuclideanSpace ℝ (Fin d)))
      (Φ Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      IsOpen U ∧ IsOpen V ∧ x₀ ∈ U ∧ MapsTo Φ U V ∧ MapsTo Ψ V U ∧
      LeftInvOn Ψ Φ U ∧ RightInvOn Ψ Φ V ∧
      ContDiffOn ℝ 1 Φ U ∧ ContDiffOn ℝ 1 Ψ V ∧ ∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x ⟨0, hd⟩

/-- Unfolding equality for `EllipticPDE.HasC1Boundary`. -/
theorem hasC1Boundary_def (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    HasC1Boundary Ω =
      (∀ hd : 0 < d, ∀ x₀ ∈ frontier Ω,
        ∃ (U V : Set (EuclideanSpace ℝ (Fin d)))
          (Φ Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
          IsOpen U ∧ IsOpen V ∧ x₀ ∈ U ∧ MapsTo Φ U V ∧ MapsTo Ψ V U ∧
          LeftInvOn Ψ Φ U ∧ RightInvOn Ψ Φ V ∧
          ContDiffOn ℝ 1 Φ U ∧ ContDiffOn ℝ 1 Ψ V ∧ ∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x ⟨0, hd⟩) := by
  rw [HasC1Boundary]

/-- Logical equivalence characterization of `EllipticPDE.HasC1Boundary`. -/
@[simp, grind =]
theorem hasC1Boundary_iff (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    HasC1Boundary Ω ↔
      ∀ hd : 0 < d, ∀ x₀ ∈ frontier Ω,
        ∃ (U V : Set (EuclideanSpace ℝ (Fin d)))
          (Φ Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
          IsOpen U ∧ IsOpen V ∧ x₀ ∈ U ∧ MapsTo Φ U V ∧ MapsTo Ψ V U ∧
          LeftInvOn Ψ Φ U ∧ RightInvOn Ψ Φ V ∧
          ContDiffOn ℝ 1 Φ U ∧ ContDiffOn ℝ 1 Ψ V ∧ ∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x ⟨0, hd⟩ := by
  rw [HasC1Boundary]

/-- Equivalence between `TauCeti.PDE.IsC1Domain` and bounded nonempty open sets with
`EllipticPDE.HasC1Boundary`. -/
theorem isC1Domain_iff_hasC1Boundary (hd : 0 < d) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    PDE.IsC1Domain hd Ω ↔
      IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧ HasC1Boundary Ω := by
  rw [PDE.isC1Domain_iff, hasC1Boundary_iff]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, fun _ ↦ h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4 hd⟩⟩

/-- Positive witness: every open Euclidean ball `ball c R` (`R > 0`) has `C¹` boundary. -/
theorem hasC1Boundary_ball (c : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    HasC1Boundary (ball c R) :=
  fun hd ↦ ((isC1Domain_iff_hasC1Boundary hd _).mp (PDE.isC1Domain_ball hd c hR)).2.2.2 hd

/-- Positive boundary-vacuity witness: the empty set has `C¹` boundary. -/
theorem hasC1Boundary_empty : HasC1Boundary (∅ : Set (EuclideanSpace ℝ (Fin d))) := by
  intro _ x₀ hx₀; simp at hx₀

end C1Boundary

/-! ### Section 2: `HasC1Boundary` implies `TauCeti` Lipschitz domain -/

section C1IsLipschitz

private lemma euclideanSplitEquiv_single_last {d : ℕ} (hd : 0 < d) :
    PDE.euclideanSplitEquiv hd
      (EuclideanSpace.single ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ (1 : ℝ)) =
      WithLp.toLp 2 (1, (0 : EuclideanSpace ℝ (Fin (d - 1)))) := by
  rw [PDE.euclideanSplitEquiv_def]; apply WithLp.ofLp_injective 2; ext
  · simp [verticalCoord_apply_of_pos hd, EuclideanSpace.single]
  · rename_i i; have hi := i.isLt
    simp only [tangentialCoord_apply, WithLp.ofLp_zero, Pi.zero_apply, EuclideanSpace.single,
      PiLp.single_apply, Fin.ext_iff, ite_eq_right_iff]
    intro h; omega

private lemma graph_chart_of_c1_submersion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set (WithLp 2 (ℝ × E))} {g : WithLp 2 (ℝ × E) → ℝ} (hW : IsOpen W) (h0W : 0 ∈ W)
    (hg_cd : ContDiffOn ℝ 1 g W) (hg0 : g 0 = 0) {c : ℝ} (hc : 0 < c)
    (hg_df0 : ∀ w, fderiv ℝ g 0 w = c * w.fst) :
    ∃ (γ : E → ℝ) (h r : ℝ), 0 < h ∧ 0 < r ∧ γ 0 = 0 ∧ LipschitzWith 1 γ ∧
      ∀ z ∈ normalCylinder h r, z ∈ W ∧ (0 < g z ↔ γ z.snd < z.fst) := by
  let δ : ℝ := c / 2; have hδ : 0 < δ := half_pos hc
  have hDg := (hg_cd.continuousOn_fderiv_of_isOpen hW le_rfl).continuousAt (hW.mem_nhds h0W)
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem (hW.mem_nhds h0W)
    ((hDg.sub (continuousAt_const (y := fderiv ℝ g 0))).norm.preimage_mem_nhds
      (isOpen_Iio.mem_nhds (by simpa using hδ)))
  let h : ℝ := ρ / 4; let r : ℝ := ρ / 8
  have hh : 0 < h := by positivity
  have hr : 0 < r := by positivity
  have h0Icc : (0 : ℝ) ∈ Icc (-h) h := ⟨neg_nonpos.mpr hh.le, hh.le⟩
  have hcyl : ∀ t ∈ Icc (-h) h, ∀ y ∈ ball (0 : E) r,
      WithLp.toLp 2 (t, y) ∈ ball (0 : WithLp 2 (ℝ × E)) ρ := fun t ht y hy ↦ by
    rw [mem_ball, dist_zero_right] at hy ⊢; dsimp only [h, r] at ht hy
    have hsq : ‖WithLp.toLp 2 (t, y)‖ ^ 2 < ρ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs]
      nlinarith [abs_le.mpr ht, sq_nonneg |t|, sq_nonneg ‖y‖, abs_nonneg t, norm_nonneg y]
    nlinarith [norm_nonneg (WithLp.toLp 2 (t, y))]
  have hg_diff : ∀ z ∈ ball (0 : WithLp 2 (ℝ × E)) ρ, DifferentiableAt ℝ g z := fun z hz ↦
    (hg_cd.differentiableOn one_ne_zero z (hρ_sub hz).1).differentiableAt
      (hW.mem_nhds (hρ_sub hz).1)
  have hdt_ge : ∀ z ∈ ball (0 : WithLp 2 (ℝ × E)) ρ,
      δ ≤ fderiv ℝ g z (WithLp.toLp 2 (1, (0 : E))) := fun z hz ↦ by
    have h1 : ‖WithLp.toLp 2 ((1 : ℝ), (0 : E))‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]; simp
    have hdiff : |fderiv ℝ g z (WithLp.toLp 2 (1, (0 : E))) - c| ≤ δ := by
      rw [show fderiv ℝ g z (WithLp.toLp 2 (1, (0 : E))) - c =
          (fderiv ℝ g z - fderiv ℝ g 0) (WithLp.toLp 2 (1, (0 : E))) by simp [hg_df0],
        ← Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (by rw [h1, mul_one]; exact (hρ_sub hz).2.le)
    dsimp only [δ] at hdiff ⊢; linarith [(abs_le.mp hdiff).1]
  let inlL := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ ℝ E)
  let inrL := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ ℝ E)
  have hline : ∀ (y : E) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (s, y))
        (WithLp.toLp 2 (1, (0 : E))) t := fun y t ↦ by
    have h2 : (fun s : ℝ ↦ WithLp.toLp 2 (s, y)) =
        fun s ↦ inlL s + WithLp.toLp 2 ((0 : ℝ), y) := funext fun _ ↦ by
      apply WithLp.ofLp_injective 2; ext <;> simp [inlL]
    have h3 : inlL (1 : ℝ) = WithLp.toLp 2 ((1 : ℝ), (0 : E)) := by
      apply WithLp.ofLp_injective 2; ext <;> simp [inlL]
    rw [h2, ← h3]; exact ((inlL.hasFDerivAt (x := t)).add_const _).hasDerivAt
  have hmono : ∀ y ∈ ball (0 : E) r, ∀ t₁ ∈ Icc (-h) h, ∀ t₂ ∈ Icc (-h) h, t₁ ≤ t₂ →
      δ * (t₂ - t₁) ≤ g (WithLp.toLp 2 (t₂, y)) - g (WithLp.toLp 2 (t₁, y)) := by
    intro y hy t₁ ht₁ t₂ ht₂ ht₁₂
    have hd_t : ∀ t ∈ Icc (-h) h, HasDerivAt (fun s ↦ g (WithLp.toLp 2 (s, y)) - δ * s)
        (fderiv ℝ g (WithLp.toLp 2 (t, y)) (WithLp.toLp 2 (1, (0 : E))) - δ) t := fun t ht ↦ by
      convert ((hg_diff _ (hcyl t ht y hy)).hasFDerivAt.comp_hasDerivAt t (hline y t)).sub
        ((hasDerivAt_id t).const_mul δ) using 1 <;> [rfl; ring]
    have hm := monotoneOn_of_deriv_nonneg (convex_Icc (-h) h)
      (fun t ht ↦ (hd_t t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd_t t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hd_t t (interior_subset ht)).deriv]
        exact sub_nonneg.mpr (hdt_ge _ (hcyl t (interior_subset ht) y hy)))
    linarith [hm ht₁ ht₂ ht₁₂]
  have hstrict : ∀ {y}, y ∈ ball (0 : E) r →
      StrictMonoOn (fun t ↦ g (WithLp.toLp 2 (t, y))) (Icc (-h) h) :=
    fun {y} hy t₁ ht₁ t₂ ht₂ hlt ↦ by
      linarith [hmono y hy t₁ ht₁ t₂ ht₂ hlt.le, mul_pos hδ (sub_pos.mpr hlt)]
  have hlip_y : ∀ t ∈ Icc (-h) h,
      LipschitzOnWith δ.toNNReal (fun y : E ↦ g (WithLp.toLp 2 (t, y))) (ball 0 r) := by
    intro t ht
    have hinr : ∀ y : E, ‖inrL y‖ = ‖y‖ := fun y ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]; simp [inrL]
    have hslice : ∀ y ∈ ball (0 : E) r, HasFDerivAt (fun y' : E ↦ g (WithLp.toLp 2 (t, y')))
        ((fderiv ℝ g (WithLp.toLp 2 (t, y))).comp inrL) y := fun y hy ↦ by
      have h1 : HasFDerivAt (fun y' : E ↦ WithLp.toLp 2 (t, y')) inrL y := by
        rw [show (fun y' : E ↦ WithLp.toLp 2 (t, y')) =
            fun y' ↦ WithLp.toLp 2 (t, (0 : E)) + inrL y'
          from funext fun _ ↦ by apply WithLp.ofLp_injective 2; ext <;> simp [inrL]]
        exact inrL.hasFDerivAt.const_add _
      exact (hg_diff _ (hcyl t ht y hy)).hasFDerivAt.comp y h1
    refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun y hy ↦ (hslice y hy).differentiableAt) (fun y hy ↦ ?_) (convex_ball 0 r)
    rw [(hslice y hy).fderiv, ← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hδ.le]
    refine ContinuousLinearMap.opNorm_le_bound _ hδ.le fun w ↦ ?_
    rw [show (fderiv ℝ g (WithLp.toLp 2 (t, y))).comp inrL w =
      (fderiv ℝ g (WithLp.toLp 2 (t, y)) - fderiv ℝ g 0) (inrL w) by simp [hg_df0, inrL]]
    exact (ContinuousLinearMap.le_opNorm _ _).trans <| by
      rw [hinr]; exact mul_le_mul_of_nonneg_right (hρ_sub (hcyl t ht y hy)).2.le (norm_nonneg w)
  have hg00 : g (WithLp.toLp 2 ((0 : ℝ), (0 : E))) = 0 := by
    rw [show WithLp.toLp 2 ((0 : ℝ), (0 : E)) = 0 from WithLp.ofLp_injective 2 rfl, hg0]
  have hex : ∀ y ∈ ball (0 : E) r, ∃ t ∈ Ioo (-h) h, g (WithLp.toLp 2 (t, y)) = 0 :=
    fun y hy ↦ by
      have h0y : |g (WithLp.toLp 2 (0, y))| < δ * h := by
        have h1 := (hlip_y 0 h0Icc).dist_le_mul y hy 0 (mem_ball_self hr)
        rw [Real.dist_eq, dist_zero_right, Real.coe_toNNReal _ hδ.le, hg00, sub_zero] at h1
        have hyr : ‖y‖ < r := by simpa [mem_ball, dist_zero_right] using hy
        exact h1.trans_lt ((mul_lt_mul_of_pos_left hyr hδ).trans
          (mul_lt_mul_of_pos_left (by dsimp [h, r]; linarith) hδ))
      have hgh : 0 < g (WithLp.toLp 2 (h, y)) := by
        linarith [hmono y hy 0 h0Icc h ⟨by linarith, le_rfl⟩ hh.le, (abs_lt.mp h0y).1]
      have hgnh : g (WithLp.toLp 2 (-h, y)) < 0 := by
        linarith [hmono y hy (-h) ⟨le_rfl, by linarith⟩ 0 h0Icc (neg_nonpos.mpr hh.le),
          (abs_lt.mp h0y).2]
      have hct : ContinuousOn (fun t : ℝ ↦ g (WithLp.toLp 2 (t, y))) (Icc (-h) h) := fun t ht ↦
        ((hg_diff _ (hcyl t ht y hy)).continuousAt.comp
          (f := fun s : ℝ ↦ WithLp.toLp 2 (s, y)) (hline y t).continuousAt).continuousWithinAt
      obtain ⟨t, ht, hgt⟩ :=
        intermediate_value_Icc (by linarith : -h ≤ h) hct ⟨hgnh.le, hgh.le⟩
      exact ⟨t, ⟨lt_of_le_of_ne ht.1 fun heq ↦ by rw [← heq] at hgt; linarith,
        lt_of_le_of_ne ht.2 fun heq ↦ by rw [heq] at hgt; linarith⟩, hgt⟩
  classical
  let γ₀ : E → ℝ := fun y ↦ if hy : y ∈ ball (0 : E) r then (hex y hy).choose else 0
  have hγ₀_mem : ∀ {y}, y ∈ ball (0 : E) r → γ₀ y ∈ Ioo (-h) h := fun {y} hy ↦ by
    simp only [γ₀, hy, ↓reduceDIte]; exact (hex y hy).choose_spec.1
  have hγ₀_eq : ∀ {y}, y ∈ ball (0 : E) r → g (WithLp.toLp 2 (γ₀ y, y)) = 0 := fun {y} hy ↦ by
    simp only [γ₀, hy, ↓reduceDIte]; exact (hex y hy).choose_spec.2
  have hγ₀_zero : γ₀ 0 = 0 :=
    (hstrict (mem_ball_self hr)).injOn (Ioo_subset_Icc_self (hγ₀_mem (mem_ball_self hr))) h0Icc
      ((hγ₀_eq (mem_ball_self hr)).trans hg00.symm)
  have hγ₀_lip : LipschitzOnWith 1 γ₀ (ball 0 r) := by
    refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    have hm₁ := Ioo_subset_Icc_self (hγ₀_mem hy₁); have hm₂ := Ioo_subset_Icc_self (hγ₀_mem hy₂)
    have hlip_eq : |g (WithLp.toLp 2 (γ₀ y₁, y₂)) - g (WithLp.toLp 2 (γ₀ y₁, y₁))| ≤
        δ * dist y₁ y₂ := by
      have h1 := (hlip_y (γ₀ y₁) hm₁).dist_le_mul y₂ hy₂ y₁ hy₁
      rwa [Real.dist_eq, Real.coe_toNNReal _ hδ.le, dist_comm] at h1
    have hgap_abs : δ * |γ₀ y₂ - γ₀ y₁| ≤
        |g (WithLp.toLp 2 (γ₀ y₂, y₂)) - g (WithLp.toLp 2 (γ₀ y₁, y₂))| := by
      rcases le_total (γ₀ y₁) (γ₀ y₂) with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        exact (hmono y₂ hy₂ (γ₀ y₁) hm₁ (γ₀ y₂) hm₂ hle).trans (le_abs_self _)
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm]
        exact (hmono y₂ hy₂ (γ₀ y₂) hm₂ (γ₀ y₁) hm₁ hle).trans (le_abs_self _)
    rw [show g (WithLp.toLp 2 (γ₀ y₂, y₂)) - g (WithLp.toLp 2 (γ₀ y₁, y₂)) =
      -(g (WithLp.toLp 2 (γ₀ y₁, y₂)) - g (WithLp.toLp 2 (γ₀ y₁, y₁))) by
        rw [hγ₀_eq hy₂, hγ₀_eq hy₁]; ring, abs_neg] at hgap_abs
    rw [abs_sub_comm]; exact le_of_mul_le_mul_left (hgap_abs.trans hlip_eq) hδ
  obtain ⟨γ, hγ_lip, hγ_ext⟩ := hγ₀_lip.extend_real
  refine ⟨γ, h, r, hh, hr, ?_, hγ_lip, fun z hz ↦ ?_⟩
  · rw [← hγ_ext (mem_ball_self hr), hγ₀_zero]
  · obtain ⟨h1, h2, h3⟩ := mem_normalCylinder.mp hz
    have hzr : z.snd ∈ ball (0 : E) r := by simpa [mem_ball, dist_zero_right] using h3
    have hz_eq : WithLp.toLp 2 (z.fst, z.snd) = z := WithLp.ofLp_injective 2 rfl
    refine ⟨(hρ_sub (hz_eq ▸ hcyl z.fst ⟨h1.le, h2.le⟩ z.snd hzr)).1, ?_⟩
    have hgz : g z = g (WithLp.toLp 2 (z.fst, z.snd)) := congrArg g hz_eq.symm
    rw [hgz, ← hγ₀_eq hzr, ← hγ_ext hzr]
    exact (hstrict hzr).lt_iff_lt (Ioo_subset_Icc_self (hγ₀_mem hzr)) ⟨h1.le, h2.le⟩

/-- Every boundary point of an open set `Ω ⊆ ℝᵈ` (`d > 0`) with `C¹` boundary admits a
centered `1`-Lipschitz boundary chart modelled on `EuclideanSpace ℝ (Fin (d - 1))`. -/
theorem HasC1Boundary.isLipschitzDomainAtWith_one {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : HasC1Boundary Ω) (hd : 0 < d) (hopen : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ frontier Ω) :
    Ω.IsLipschitzDomainAtWith (E := EuclideanSpace ℝ (Fin (d - 1))) 1 x₀ := by
  let F := EuclideanSpace ℝ (Fin d); let E := EuclideanSpace ℝ (Fin (d - 1))
  obtain ⟨U, V, Φ, Ψ, hU, hV, hx₀U, hΦUV, _, hL, hR, hΦcd, hΨcd, hchart⟩ := hΩ hd x₀ hx₀
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  let eLast : EuclideanSpace ℝ (Fin d) :=
    EuclideanSpace.single ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have heLast_norm : ‖eLast‖ = 1 := by simp [eLast]
  let v : F := (fderiv ℝ Φ x₀).adjoint e₀
  have hv_pos : 0 < ‖v‖ := by
    have hΦ0 := ((hΦcd.contDiffAt (hU.mem_nhds hx₀U)).differentiableAt one_ne_zero).hasFDerivAt
    have hΨ0 :=
      ((hΨcd.contDiffAt (hV.mem_nhds (hΦUV hx₀U))).differentiableAt one_ne_zero).hasFDerivAt
    have hΦ' : HasFDerivAt Φ (fderiv ℝ Φ (Ψ (Φ x₀))) (Ψ (Φ x₀)) := by rwa [hL hx₀U]
    have hcomp2 : (fderiv ℝ Φ x₀).comp (fderiv ℝ Ψ (Φ x₀)) = ContinuousLinearMap.id ℝ F := by
      have h := ((hΦ'.comp (Φ x₀) hΨ0).congr_of_eventuallyEq
        (Eventually.mono (hV.mem_nhds (hΦUV hx₀U)) fun y hy ↦ (hR hy).symm)).unique
        (hasFDerivAt_id (Φ x₀))
      rwa [hL hx₀U] at h
    refine norm_pos_iff.mpr fun hv0 ↦ zero_ne_one (α := ℝ) ?_
    have hinner : ⟪v, fderiv ℝ Ψ (Φ x₀) e₀⟫_ℝ = 1 := by
      dsimp only [v]; rw [ContinuousLinearMap.adjoint_inner_left]
      have hv_eq : fderiv ℝ Φ x₀ (fderiv ℝ Ψ (Φ x₀) e₀) = e₀ :=
        (congrArg (fun T : F →L[ℝ] F ↦ T e₀) hcomp2).trans (ContinuousLinearMap.id_apply e₀)
      rw [hv_eq, real_inner_self_eq_norm_sq, he₀_norm, one_pow]
    rwa [hv0, inner_zero_left] at hinner
  let u₀ : F := ‖v‖⁻¹ • v
  have hu₀_norm : ‖u₀‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_pos.ne']
  let L₀ : F ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E) :=
    ((ℝ ∙ (u₀ - eLast))ᗮ.reflection).trans (PDE.euclideanSplitEquiv hd)
  have hL₀_u₀ : L₀ u₀ = WithLp.toLp 2 (1, (0 : E)) := by
    change PDE.euclideanSplitEquiv hd ((ℝ ∙ (u₀ - eLast))ᗮ.reflection u₀) = _
    rw [Submodule.reflection_sub (hu₀_norm.trans heLast_norm.symm), euclideanSplitEquiv_single_last]
  let e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E) :=
    (AffineIsometryEquiv.constVAdd ℝ F (-x₀)).trans L₀.toAffineIsometryEquiv
  have hex₀ : e x₀ = 0 := by simp [e]
  have he_symm_zero : e.symm 0 = x₀ := by rw [← hex₀, AffineIsometryEquiv.symm_apply_apply]
  have he_symm_form : (⇑e.symm : WithLp 2 (ℝ × E) → F) = fun w ↦ L₀.symm w + x₀ :=
    funext fun w ↦ e.symm_apply_eq.2 (by simp [e, add_comm])
  let g : WithLp 2 (ℝ × E) → ℝ := fun z ↦ ⟪e₀, Φ (e.symm z)⟫_ℝ
  have hg_eq : ∀ z, g z = Φ (e.symm z) ⟨0, hd⟩ := fun z ↦ by
    rw [show g z = ⟪Φ (e.symm z), e₀⟫_ℝ from real_inner_comm _ _,
      EuclideanSpace.inner_single_right]; simp
  have hg0 : g 0 = 0 := by
    rw [hg_eq, he_symm_zero]
    refine le_antisymm
      (not_lt.mp fun hlt ↦ hx₀.2 (hopen.interior_eq.symm ▸ (hchart x₀ hx₀U).2 hlt))
      (not_lt.mp fun hneg ↦ ?_)
    have hcont : ContinuousAt ((EuclideanSpace.proj (𝕜 := ℝ) ⟨0, hd⟩) ∘ Φ) x₀ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) ⟨0, hd⟩).continuous.comp_continuousOn
        hΦcd.continuousOn).continuousAt (hU.mem_nhds hx₀U)
    obtain ⟨x, ⟨hxU, hxneg⟩, hxΩ⟩ := mem_closure_iff_nhds.mp hx₀.1 _ <| Filter.inter_mem
      (hU.mem_nhds hx₀U) (hcont.preimage_mem_nhds (isOpen_Iio.mem_nhds hneg))
    exact hxneg.not_gt ((hchart x hxU).1 hxΩ)
  have hg_cd : ContDiffOn ℝ 1 g (e '' U) :=
    (innerSL ℝ e₀).contDiff.comp_contDiffOn <| hΦcd.comp
      (by rw [he_symm_form]; exact (L₀.symm.toContinuousLinearMap.contDiff.add
        contDiff_const).contDiffOn) (by rintro _ ⟨x, hx, rfl⟩; simpa using hx)
  have hg_df0 : ∀ w : WithLp 2 (ℝ × E), fderiv ℝ g 0 w = ‖v‖ * w.fst := fun w ↦ by
    have hΦ0 : HasFDerivAt Φ (fderiv ℝ Φ x₀) (e.symm 0) := by
      rw [he_symm_zero]; exact ((hΦcd.differentiableOn one_ne_zero x₀ hx₀U).differentiableAt
        (hU.mem_nhds hx₀U)).hasFDerivAt
    have he0 : HasFDerivAt e.symm (L₀.symm : WithLp 2 (ℝ × E) →L[ℝ] F) 0 := by
      rw [he_symm_form]; exact L₀.symm.toContinuousLinearMap.hasFDerivAt.add_const x₀
    have hg_at0 := (innerSL ℝ e₀).hasFDerivAt.comp 0 (hΦ0.comp 0 he0)
    have hg_fn : g = (innerSL ℝ e₀) ∘ Φ ∘ e.symm := funext fun _ ↦ rfl
    rw [hg_fn, hg_at0.fderiv]; simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [← ContinuousLinearMap.adjoint_inner_left]
    change ⟪v, L₀.symm w⟫_ℝ = ‖v‖ * w.fst
    conv_lhs => rw [show v = ‖v‖ • u₀ by simp [u₀, smul_smul, mul_inv_cancel₀ hv_pos.ne']]
    rw [inner_smul_left, conj_trivial, ← L₀.inner_map_map u₀ (L₀.symm w), L₀.apply_symm_apply,
      hL₀_u₀, WithLp.prod_inner_apply]
    simp only [inner_zero_left, add_zero, RCLike.inner_apply, conj_trivial, mul_one]; rfl
  obtain ⟨γ, h, r, hh, hr, hγ0, hγ_lip, hcyl⟩ := graph_chart_of_c1_submersion
    (e.toHomeomorph.isOpenMap _ hU) ⟨x₀, hx₀U, hex₀⟩ hg_cd hg0 hv_pos hg_df0
  refine (Set.isLipschitzDomainAtWith_iff ..).2 ⟨e, γ, h, r, hex₀,
    (Set.isLipschitzChartWith_iff ..).2 ⟨hh, hr, hγ0, hγ_lip, fun z hz ↦ ?_⟩⟩
  obtain ⟨⟨x, hxU, hxe⟩, hiff⟩ := hcyl z hz
  have hzU : e.symm z ∈ U := by
    rwa [← show e x = z from hxe, AffineIsometryEquiv.symm_apply_apply]
  rw [hchart (e.symm z) hzU, ← hg_eq z, hiff]

/-- Every open set `Ω ⊆ ℝᵈ` (`d > 0`) with `C¹` boundary maps under any affine isometry
`g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))` to a
`TauCeti` `1`-Lipschitz domain. -/
theorem HasC1Boundary.isLipschitzDomainWith_one {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : HasC1Boundary Ω) (hd : 0 < d) (hopen : IsOpen Ω)
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :
    (g '' Ω).IsLipschitzDomainWith 1 :=
  (Set.isLipschitzDomainWith_image_iff g).2
    ⟨hopen, fun _ hx ↦ hΩ.isLipschitzDomainAtWith_one hd hopen hx⟩

/-- Every open set `Ω ⊆ ℝᵈ` (`d > 0`) with `C¹` boundary maps under any affine isometry
`g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))` to a
`TauCeti` Lipschitz domain `Set.IsLipschitzDomainWith`. -/
theorem HasC1Boundary.exists_isLipschitzDomainWith {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : HasC1Boundary Ω) (hd : 0 < d) (hopen : IsOpen Ω)
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :
    ∃ L : ℝ≥0, (g '' Ω).IsLipschitzDomainWith L :=
  ⟨1, hΩ.isLipschitzDomainWith_one hd hopen g⟩

end C1IsLipschitz

end EllipticPDE

/-! ### Section 3: Linear isometry transport on `W^{k,p}` -/

namespace TauCeti.Wkp

section LinearIsometryTransport

variable {F F' : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F']
  [MeasurableSpace F'] [BorelSpace F']
  {U : Opens F} {V : Opens F'} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private def mkWkpSuccL {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
    (k : ℕ) (prevL : X →L[ℝ] Wkp mu Omega p (k + 1))
    (derivL : X →L[ℝ] Lp (IteratedGradient E (k + 1)) p (mu.restrict Omega))
    (hweak : ∀ x, HasWeakFDerivOn mu Omega (Wkp.iteratedGradient k (prevL x)) (derivL x)) :
    X →L[ℝ] Wkp mu Omega p (k + 2) :=
  let funF : X → Wkp mu Omega p (k + 2) := fun x ↦ Wkp.mk k (prevL x) (derivL x) (hweak x)
  let linF : X →ₗ[ℝ] Wkp mu Omega p (k + 2) :=
    { toFun := funF
      map_add' := fun a b ↦ Wkp.ext_lowerOrder (k + 1) <| by
        have hlo : ∀ u₁ u₂ : Wkp mu Omega p (k + 2), Wkp.lowerOrder (k + 1) (u₁ + u₂) =
            Wkp.lowerOrder (k + 1) u₁ + Wkp.lowerOrder (k + 1) u₂ := fun u₁ u₂ ↦ by
          simp only [← Wkp.lowerOrderL_apply, map_add]
        rw [hlo, Wkp.lowerOrder_mk, Wkp.lowerOrder_mk, Wkp.lowerOrder_mk, map_add]
      map_smul' := fun c a ↦ Wkp.ext_lowerOrder (k + 1) <| by
        have hlo : ∀ (r : ℝ) (u₁ : Wkp mu Omega p (k + 2)),
            Wkp.lowerOrder (k + 1) (r • u₁) = r • Wkp.lowerOrder (k + 1) u₁ := fun r u₁ ↦ by
          simp only [← Wkp.lowerOrderL_apply, map_smul]
        rw [RingHom.id_apply, hlo, Wkp.lowerOrder_mk, Wkp.lowerOrder_mk, map_smul] }
  ⟨linF, (Wkp.continuous_iff_lowerOrder_iteratedGradient (k + 1)).2
    ⟨by simpa only [linF, funF, LinearMap.coe_mk, AddHom.coe_mk, Wkp.lowerOrder_mk] using
        prevL.continuous,
     by simpa only [linF, funF, LinearMap.coe_mk, AddHom.coe_mk, Wkp.iteratedGradient_mk] using
        derivL.continuous⟩⟩

private lemma measurePreserving_restrict_of_lie (e : F ≃ₗᵢ[ℝ] F')
    (hUV : (U : Set F) = e ⁻¹' (V : Set F')) :
    MeasurePreserving e (volume.restrict (U : Set F)) (volume.restrict (V : Set F')) := by
  have h := e.measurePreserving.restrict_preimage V.isOpen.measurableSet; rwa [← hUV] at h

private def iteratedGradientLIE (e : F ≃ₗᵢ[ℝ] F') :
    (j : ℕ) → IteratedGradient F' j ≃ₗᵢ[ℝ] IteratedGradient F j
  | 0 => e.symm
  | j + 1 =>
    let L := iteratedGradientLIE e j
    { toFun := fun A ↦ L.toContinuousLinearMap.comp (A.comp e.toContinuousLinearMap)
      invFun := fun B ↦ L.symm.toContinuousLinearMap.comp (B.comp e.symm.toContinuousLinearMap)
      left_inv := fun _ ↦ by ext _; simp
      right_inv := fun _ ↦ by ext _; simp
      map_add' := fun _ _ ↦ by ext _; simp
      map_smul' := fun _ _ ↦ by ext _; simp
      norm_map' := fun A ↦ le_antisymm
        (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ by
          change ‖L (A (e x))‖ ≤ ‖A‖ * ‖x‖; rw [L.norm_map]; simpa using A.le_opNorm (e x))
        (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ by
          have h1 := (L.toContinuousLinearMap.comp (A.comp e.toContinuousLinearMap)).le_opNorm
            (e.symm y)
          change ‖L (A (e (e.symm y)))‖ ≤ _ * ‖e.symm y‖ at h1
          change ‖A y‖ ≤
            ‖L.toContinuousLinearMap.comp (A.comp e.toContinuousLinearMap)‖ * ‖y‖
          simpa only [L.norm_map, e.apply_symm_apply, e.symm.norm_map] using h1) }

private def wkpCompLIEAux (e : F ≃ₗᵢ[ℝ] F') (hUV : (U : Set F) = e ⁻¹' (V : Set F')) :
    (k : ℕ) →
      { T : Wkp volume V p (k + 1) →L[ℝ] Wkp volume U p (k + 1) //
        (∀ u, (Wkp.value (k + 1) (T u) : F → ℝ) =ᵐ[volume.restrict (U : Set F)]
          fun x ↦ Wkp.value (k + 1) u (e x)) ∧
        (∀ u, (Wkp.iteratedGradient k (T u) : F → IteratedGradient F k) =ᵐ[volume.restrict
            (U : Set F)]
          fun x ↦ iteratedGradientLIE e k (Wkp.iteratedGradient k u (e x))) ∧
        (∀ u, ‖T u‖ ≤ ‖u‖) }
  | 0 =>
    ⟨W1p.compAffineIsometryEquivL e.toAffineIsometryEquiv hUV,
      fun u ↦ by rw [Wkp.value_one, Wkp.value_one]
                 exact W1p.value_compAffineIsometryEquivL_ae e.toAffineIsometryEquiv hUV u,
      fun u ↦ by rw [Wkp.iteratedGradient_zero, Wkp.iteratedGradient_zero]
                 exact W1p.gradient_compAffineIsometryEquivL_ae e.toAffineIsometryEquiv hUV u,
      W1p.norm_compAffineIsometryEquivL_le e.toAffineIsometryEquiv hUV⟩
  | k + 1 =>
    let prev := wkpCompLIEAux e hUV k
    let hmp := measurePreserving_restrict_of_lie e hUV
    let L := iteratedGradientLIE e (k + 1)
    let vL := prev.1.comp (Wkp.lowerOrderL (mu := volume) (Omega := V) (p := p) (k + 1))
    let DL := (L.toContinuousLinearMap.compLpL p (volume.restrict (U : Set F))).comp
      ((Lp.compMeasurePreservingₗᵢ (E := IteratedGradient F' (k + 1)) (p := p) ℝ e
        hmp).toContinuousLinearMap.comp (Wkp.iteratedGradientL (k + 1)))
    let hv_eq : ∀ u, vL u = prev.1 (Wkp.lowerOrder (k + 1) u) := fun u ↦ by
      dsimp only [vL]; rw [ContinuousLinearMap.comp_apply, Wkp.lowerOrderL_apply]
    let hDL_eq : ∀ u, DL u = (L.toContinuousLinearMap.compLpL p (volume.restrict (U : Set F)))
        (Lp.compMeasurePreserving e hmp (Wkp.iteratedGradient (k + 1) u)) := fun u ↦ by
      dsimp only [DL]; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        Wkp.iteratedGradientL_apply]; rfl
    let hD_ae : ∀ u, (DL u : F → IteratedGradient F (k + 1)) =ᵐ[volume.restrict (U : Set F)]
        fun x ↦ L (Wkp.iteratedGradient (k + 1) u (e x)) := fun u ↦ by
      filter_upwards [L.toContinuousLinearMap.coeFn_compLpL (μ := volume.restrict (U : Set F))
        (p := p) (Lp.compMeasurePreserving e hmp (Wkp.iteratedGradient (k + 1) u)),
        Lp.coeFn_compMeasurePreserving (Wkp.iteratedGradient (k + 1) u) hmp] with x hx1 hx2
      rw [hDL_eq u, hx1, hx2]; rfl
    let hweak : ∀ u, HasWeakFDerivOn volume U (Wkp.iteratedGradient k (vL u)) (DL u) := fun u ↦ by
      have hw0 := (Wkp.hasWeakFDerivOn_iteratedGradient k u).comp_continuousLinearEquiv
        e.toContinuousLinearEquiv e.measurePreserving (hUV ▸ Set.mapsTo_preimage e (V : Set F'))
      have hw1 := hw0.clm_comp (iteratedGradientLIE e k).toContinuousLinearMap
      rw [hv_eq u]
      exact (hw1.congr_ae (prev.2.2.1 (Wkp.lowerOrder (k + 1) u)).symm).congr_ae_deriv
        (hD_ae u).symm
    let T := mkWkpSuccL k vL DL hweak
    ⟨T, fun u ↦ by
      rw [Wkp.value_succ, show Wkp.lowerOrder (k + 1) (T u) = vL u from Wkp.lowerOrder_mk ..,
        hv_eq u]
      filter_upwards [prev.2.1 (Wkp.lowerOrder (k + 1) u)] with x hx; rwa [← Wkp.value_succ] at hx,
    fun u ↦ by
      rw [show Wkp.iteratedGradient (k + 1) (T u) = DL u from Wkp.iteratedGradient_mk ..]
      exact hD_ae u,
    fun u ↦ by
      have hDn : ‖DL u‖ ≤ ‖Wkp.iteratedGradient (k + 1) u‖ := by
        have hLop : ‖L.toContinuousLinearMap‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by simp
        have hle := (L.toContinuousLinearMap.compLpL p (volume.restrict (U : Set F))).le_opNorm
          (Lp.compMeasurePreserving e hmp (Wkp.iteratedGradient (k + 1) u))
        have hnop : ‖L.toContinuousLinearMap.compLpL p (volume.restrict (U : Set F))‖ ≤
            ‖L.toContinuousLinearMap‖ := ContinuousLinearMap.norm_compLpL_le _
        rw [← hDL_eq u, Lp.norm_compMeasurePreserving] at hle
        exact (hle.trans (mul_le_mul_of_nonneg_right (hnop.trans hLop) (norm_nonneg _))).trans_eq
          (one_mul _)
      have ht := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ k u
      have hv_n : ‖vL u‖ ≤ ‖Wkp.lowerOrder (k + 1) u‖ := by
        rw [hv_eq u]; exact prev.2.2.2 (Wkp.lowerOrder (k + 1) u)
      have hn := (sq_le_sq₀ (norm_nonneg (vL u)) (norm_nonneg _)).2 hv_n
      have hd := (sq_le_sq₀ (norm_nonneg (DL u)) (norm_nonneg _)).2 hDn
      have heq := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ k (T u)
      rw [show Wkp.lowerOrder (k + 1) (T u) = vL u from Wkp.lowerOrder_mk ..,
        show Wkp.iteratedGradient (k + 1) (T u) = DL u from Wkp.iteratedGradient_mk ..] at heq
      nlinarith [norm_nonneg (T u), norm_nonneg u]⟩

/-- **Linear isometry transport on `W^{k,p}`.** Precomposition with a linear isometry equivalence
`e : F ≃ₗᵢ[ℝ] F'` mapping `U = e⁻¹(V)` gives a continuous linear operator
`W^{k,p}(V) →L[ℝ] W^{k,p}(U)` of norm at most `1`. -/
def compLinearIsometryEquivL (e : F ≃ₗᵢ[ℝ] F') (hUV : (U : Set F) = e ⁻¹' (V : Set F')) :
    (k : ℕ) → Wkp volume V p k →L[ℝ] Wkp volume U p k
  | 0 => (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := p) ℝ e
      (measurePreserving_restrict_of_lie e hUV)).toContinuousLinearMap
  | k + 1 => (wkpCompLIEAux e hUV k).1

/-- At order `1`, `TauCeti.Wkp.compLinearIsometryEquivL` agrees with
`TauCeti.W1p.compAffineIsometryEquivL`. -/
@[simp]
theorem compLinearIsometryEquivL_one (e : F ≃ₗᵢ[ℝ] F')
    (hUV : (U : Set F) = e ⁻¹' (V : Set F')) :
    compLinearIsometryEquivL (p := p) e hUV 1 =
      W1p.compAffineIsometryEquivL e.toAffineIsometryEquiv hUV := by
  rw [compLinearIsometryEquivL, wkpCompLIEAux]

/-- The value of `TauCeti.Wkp.compLinearIsometryEquivL e hUV k u` agrees almost everywhere on `U`
with `(Wkp.value k u) ∘ e`. -/
theorem value_compLinearIsometryEquivL_ae (e : F ≃ₗᵢ[ℝ] F')
    (hUV : (U : Set F) = e ⁻¹' (V : Set F')) (k : ℕ) (u : Wkp volume V p k) :
    (Wkp.value k (compLinearIsometryEquivL e hUV k u) : F → ℝ) =ᵐ[volume.restrict (U : Set F)]
      fun x ↦ Wkp.value k u (e x) := by
  cases k with
  | zero =>
    rw [compLinearIsometryEquivL, Wkp.value_zero, Wkp.value_zero]
    exact Lp.coeFn_compMeasurePreserving u (measurePreserving_restrict_of_lie e hUV)
  | succ k => exact (wkpCompLIEAux e hUV k).2.1 u

/-- Linear isometry transport does not increase the `W^{k,p}` norm. -/
theorem norm_compLinearIsometryEquivL_le (e : F ≃ₗᵢ[ℝ] F')
    (hUV : (U : Set F) = e ⁻¹' (V : Set F')) (k : ℕ) (u : Wkp volume V p k) :
    ‖compLinearIsometryEquivL e hUV k u‖ ≤ ‖u‖ := by
  cases k with
  | zero =>
    exact ((Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := p) ℝ e
      (measurePreserving_restrict_of_lie e hUV)).norm_map u).le
  | succ k => exact (wkpCompLIEAux e hUV k).2.2.2 u

end LinearIsometryTransport

end TauCeti.Wkp

end
