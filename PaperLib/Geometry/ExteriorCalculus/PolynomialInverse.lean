/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ExteriorCalculus.HodgeStar
public import PaperLib.Geometry.ExteriorCalculus.PolynomialForms
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Chunky Star-Shaped Domains, Polynomial Inverse Bounds, and $L^2$-Projector Stability

Domain regularity (`IsChunkyStarShaped`), $L^2$-admissibility of polynomial differential forms,
rescaled polynomial inverse inequalities in $C^0(\overline{U})$ and $W^{t,p}(U)$
($1 \le p \le \infty$), and $L^p \to L^2$ duality bounds for `formL2Proj` onto polynomial form
subspaces.

## Main declarations

* `ExteriorCalculus.IsChunkyStarShaped`, `isChunkyStarShaped_iff`,
  `IsChunkyStarShaped.diam_pos`, `IsChunkyStarShaped.theta_le_one`, `isChunkyStarShaped_ball`,
  `IsChunkyStarShaped.measure_ne_top`, `IsChunkyStarShaped.measure_pos`.
* `ExteriorCalculus.norm_le_mul_sqrt_alternatingFormInner`, `abs_alternatingFormInner_le_mul_norm`,
  `continuousOn_alternatingFormInner`, `isL2Admissible_polyForm`,
  `IsChunkyStarShaped.isL2Admissible_polyForm`.
* `ExteriorCalculus.comp_add_smul_mem_polyForm`, `exists_polyForm_sup_inverse_le`,
  `exists_polyForm_inverse_le`, `exists_polyForm_inverse_le_of_chunky`.
* `ExteriorCalculus.exists_formL2Proj_l2_le_lpNorm`, `exists_formL2Proj_l2_le_lpNorm_of_chunky`.
-/

public section

noncomputable section

namespace ExteriorCalculus

open Filter MeasureTheory Metric Module Set TopologicalSpace TauCeti
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Section 1: Chunky star-shaped open domains and Gram-norm equivalence -/

section MetricGeometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- An open set `U : Opens V` is **chunky star-shaped** with parameter `θ > 0` if it is nonempty
and bounded, and (whenever `dim V ≥ 1`) contains an open ball of radius `θ * diam U / 2` about
every point of which `U` is star-convex. When `dim V = 0`, `V` is a subsingleton so any nonempty
open set is `univ`. -/
structure IsChunkyStarShaped (θ : ℝ) (U : Opens V) : Prop where
  /-- Positivity of the chunkiness parameter `θ`. -/
  theta_pos : 0 < θ
  /-- The open domain `U` is nonempty. -/
  nonempty : (U : Set V).Nonempty
  /-- The open domain `U` is metrically bounded. -/
  isBounded : Bornology.IsBounded (U : Set V)
  /-- Star-convexity with respect to an inscribed ball of diameter `θ * diam U`. -/
  exists_ball_starConvex :
    1 ≤ finrank ℝ V →
      ∃ x₀ : V,
        ball x₀ (θ * diam (U : Set V) / 2) ⊆ (U : Set V) ∧
        ∀ z ∈ ball x₀ (θ * diam (U : Set V) / 2), StarConvex ℝ z (U : Set V)

theorem isChunkyStarShaped_iff (θ : ℝ) (U : Opens V) :
    IsChunkyStarShaped θ U ↔
      0 < θ ∧ (U : Set V).Nonempty ∧ Bornology.IsBounded (U : Set V) ∧
      (1 ≤ finrank ℝ V →
        ∃ x₀ : V,
          ball x₀ (θ * diam (U : Set V) / 2) ⊆ (U : Set V) ∧
          ∀ z ∈ ball x₀ (θ * diam (U : Set V) / 2), StarConvex ℝ z (U : Set V)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

variable [FiniteDimensional ℝ V]

/-- In positive dimension, any nonempty bounded open set has strictly positive diameter. -/
theorem IsChunkyStarShaped.diam_pos {θ : ℝ} {U : Opens V} (hU : IsChunkyStarShaped θ U)
    (hd : 1 ≤ finrank ℝ V) : 0 < diam (U : Set V) := by
  have hnt : Nontrivial V := Module.finrank_pos_iff.mp hd
  obtain ⟨x, hx⟩ := hU.nonempty
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp U.isOpen x hx
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let y : V := x + (δ / (2 * ‖v‖)) • v
  have hy_dist : dist y x = δ / 2 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  have hy : y ∈ (U : Set V) := hball (mem_ball.mpr (by linarith))
  have hle : dist y x ≤ diam (U : Set V) := dist_le_diam_of_mem hU.isBounded hy hx
  linarith

/-- In positive dimension, the chunkiness parameter satisfies `θ ≤ 1`. -/
theorem IsChunkyStarShaped.theta_le_one {θ : ℝ} {U : Opens V} (hU : IsChunkyStarShaped θ U)
    (hd : 1 ≤ finrank ℝ V) : θ ≤ 1 := by
  have hdiam : 0 < diam (U : Set V) := hU.diam_pos hd
  obtain ⟨x₀, hball, -⟩ := hU.exists_ball_starConvex hd
  have hnt : Nontrivial V := Module.finrank_pos_iff.mp hd
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
  by_contra hgt
  have hgt' : 1 < θ := lt_of_not_ge hgt
  let r : ℝ := θ * diam (U : Set V) / 2
  let s : ℝ := (θ + 1) / 4 * diam (U : Set V)
  have hs_pos : 0 < s := by positivity
  have hsr : s < r := by
    simp only [s, r]
    nlinarith
  let y₁ : V := x₀ + (s / ‖v‖) • v
  let y₂ : V := x₀ - (s / ‖v‖) • v
  have hy₁ : y₁ ∈ (U : Set V) := hball <| by
    rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    rwa [div_mul_cancel₀ _ hv0.ne']
  have hy₂ : y₂ ∈ (U : Set V) := hball <| by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    rwa [div_mul_cancel₀ _ hv0.ne']
  have hdist : dist y₁ y₂ = 2 * s := by
    have hsub : y₁ - y₂ = (2 * s / ‖v‖) • v := by
      simp only [y₁, y₂, add_sub_sub_cancel, ← add_smul]
      congr 1; ring
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hv0.ne']
  have hle : dist y₁ y₂ ≤ diam (U : Set V) := dist_le_diam_of_mem hU.isBounded hy₁ hy₂
  rw [hdist] at hle
  simp only [s] at hle
  nlinarith

omit [FiniteDimensional ℝ V] in
/-- Every Euclidean open ball of positive radius is chunky star-shaped with parameter `θ = 1`. -/
theorem isChunkyStarShaped_ball (x₀ : V) {R : ℝ} (hR : 0 < R) :
    IsChunkyStarShaped 1 ⟨ball x₀ R, isOpen_ball⟩ where
  theta_pos := one_pos
  nonempty := ⟨x₀, mem_ball_self hR⟩
  isBounded := isBounded_ball
  exists_ball_starConvex _ := by
    have hrad : 1 * diam (ball x₀ R) / 2 ≤ R := by
      have hd : diam (ball x₀ R) ≤ 2 * R := diam_ball hR.le
      linarith
    refine ⟨x₀, ball_subset_ball hrad, fun z hz ↦ ?_⟩
    exact (convex_ball x₀ R).starConvex (ball_subset_ball hrad hz)

/-- Pointwise operator norm of an alternating `k`-form controlled by its Gram norm. -/
theorem norm_le_mul_sqrt_alternatingFormInner (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ α : V [⋀^Fin k]→L[ℝ] ℝ,
      ‖α‖ ≤ C * Real.sqrt (alternatingFormInner V k α α) := by
  let e := (alternatingFormEquiv V k).toContinuousLinearEquiv
  let C : ℝ := ‖(e : ⋀[ℝ]^k V →L[ℝ] V [⋀^Fin k]→L[ℝ] ℝ)‖ + 1
  refine ⟨C, by positivity, fun α ↦ ?_⟩
  let a : ⋀[ℝ]^k V := e.symm α
  have hα : α = e a := (e.apply_symm_apply α).symm
  have hinner : alternatingFormInner V k α α = ‖a‖ ^ 2 := by
    rw [alternatingFormInner_apply]
    change ⟪a, a⟫_ℝ = ‖a‖ ^ 2
    exact real_inner_self_eq_norm_sq a
  rw [hinner, Real.sqrt_sq (norm_nonneg a), hα]
  calc ‖(e : ⋀[ℝ]^k V →L[ℝ] V [⋀^Fin k]→L[ℝ] ℝ) a‖
      ≤ ‖(e : ⋀[ℝ]^k V →L[ℝ] V [⋀^Fin k]→L[ℝ] ℝ)‖ * ‖a‖ :=
        (e : ⋀[ℝ]^k V →L[ℝ] V [⋀^Fin k]→L[ℝ] ℝ).le_opNorm a
    _ ≤ C * ‖a‖ := mul_le_mul_of_nonneg_right (by simp only [C]; linarith) (norm_nonneg a)

/-- Pointwise Gram inner product controlled by the product of operator norms. -/
theorem abs_alternatingFormInner_le_mul_norm (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ α β : V [⋀^Fin k]→L[ℝ] ℝ,
      |alternatingFormInner V k α β| ≤ C * ‖α‖ * ‖β‖ := by
  let L : (V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ⋀[ℝ]^k V :=
    (alternatingFormEquiv V k).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let M : ℝ := ‖L‖
  refine ⟨M ^ 2 + 1, by positivity, fun α β ↦ ?_⟩
  have hinner : alternatingFormInner V k α β = ⟪L α, L β⟫_ℝ := alternatingFormInner_apply α β
  rw [hinner]
  calc |⟪L α, L β⟫_ℝ|
      ≤ ‖L α‖ * ‖L β‖ := abs_real_inner_le_norm (L α) (L β)
    _ ≤ (M * ‖α‖) * (M * ‖β‖) :=
        mul_le_mul (L.le_opNorm α) (L.le_opNorm β) (norm_nonneg _) (by positivity)
    _ = M ^ 2 * (‖α‖ * ‖β‖) := by ring
    _ ≤ (M ^ 2 + 1) * (‖α‖ * ‖β‖) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (M ^ 2 + 1) * ‖α‖ * ‖β‖ := by ring

end MetricGeometry

section MeasureAdmissibility

variable {V : Type*} [MeasurableSpace V] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [BorelSpace V]

/-- Every chunky star-shaped open set has finite Lebesgue measure. -/
theorem IsChunkyStarShaped.measure_ne_top {θ : ℝ} {U : Opens V} (hU : IsChunkyStarShaped θ U) :
    volume (U : Set V) ≠ ∞ :=
  hU.isBounded.measure_lt_top.ne

/-- Every chunky star-shaped open set has strictly positive Lebesgue measure. -/
theorem IsChunkyStarShaped.measure_pos {θ : ℝ} {U : Opens V} (hU : IsChunkyStarShaped θ U) :
    0 < volume (U : Set V) :=
  U.isOpen.measure_pos volume hU.nonempty

omit [MeasurableSpace V] [BorelSpace V] in
/-- Continuity of the pointwise Gram inner product of two continuous `k`-forms. -/
theorem continuousOn_alternatingFormInner {k : ℕ} {U : Set V}
    {η μ : DiffForm V k} (hη : ContinuousOn η U) (hμ : ContinuousOn μ U) :
    ContinuousOn (fun x ↦ alternatingFormInner V k (η x) (μ x)) U := by
  let e := (alternatingFormEquiv V k).symm.toContinuousLinearEquiv
  have heq : (fun x ↦ alternatingFormInner V k (η x) (μ x)) =
      fun x ↦ ⟪e (η x), e (μ x)⟫_ℝ := funext fun x ↦ alternatingFormInner_apply (η x) (μ x)
  rw [heq]
  exact ContinuousOn.inner (e.continuous.comp_continuousOn hη) (e.continuous.comp_continuousOn hμ)

/-- On any nonempty bounded open set `U`, `polyForm V r k` is `$L^2$-admissible`. -/
theorem isL2Admissible_polyForm {U : Set V} (hUo : IsOpen U) (hne : U.Nonempty)
    (hb : Bornology.IsBounded U) (r k : ℕ) :
    IsL2Admissible U (polyForm V r k) := by
  have hUfin : volume U ≠ ∞ := hb.measure_lt_top.ne
  rw [isL2Admissible_iff]
  refine ⟨inferInstance, ?_, ?_⟩
  · intro η hη μ hμ
    have hcont : ContinuousOn (fun x ↦ alternatingFormInner V k (η x) (μ x)) (closure U) :=
      continuousOn_alternatingFormInner
        (contDiff_of_mem_polyForm hη).continuous.continuousOn
        (contDiff_of_mem_polyForm hμ).continuous.continuousOn
    exact hcont.integrableOn_of_subset_isCompact hb.isCompact_closure
      hUo.measurableSet subset_closure hUfin
  · intro η hη h0
    have hint : IntegrableOn (fun x ↦ alternatingFormInner V k (η x) (η x)) U volume :=
      (continuousOn_alternatingFormInner
        (contDiff_of_mem_polyForm hη).continuous.continuousOn
        (contDiff_of_mem_polyForm hη).continuous.continuousOn).integrableOn_of_subset_isCompact
        hb.isCompact_closure hUo.measurableSet subset_closure hUfin
    rw [formL2Inner_def] at h0
    have hae := (integral_eq_zero_iff_of_nonneg
      (fun x ↦ alternatingFormInner_self_nonneg (η x)) hint).mp h0
    have hae0 : η =ᵐ[volume.restrict U] 0 := by
      filter_upwards [hae] with x hx
      exact alternatingFormInner_self_eq_zero.mp hx
    exact eq_zero_of_ae_eq_zero_of_mem_polyForm hη hUo hne hae0

/-- Every chunky star-shaped open domain makes `polyForm V r k` `$L^2$-admissible`. -/
theorem IsChunkyStarShaped.isL2Admissible_polyForm {θ : ℝ} {U : Opens V}
    (hU : IsChunkyStarShaped θ U) (r k : ℕ) :
    IsL2Admissible (U : Set V) (polyForm V r k) :=
  ExteriorCalculus.isL2Admissible_polyForm U.isOpen hU.nonempty hU.isBounded r k

end MeasureAdmissibility

/-! ### Section 2: Polynomial inverse inequalities and `formL2Proj` $L^p$ duality bounds -/

section InverseInequalities

variable {V : Type*} [MeasurableSpace V] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [BorelSpace V]

omit [MeasurableSpace V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
private theorem shift_mem_homogPolyScalarAt_zero [NormedSpace ℝ V] (x₀ : V) {p : ℕ} {f : V → ℝ}
    (hf : f ∈ homogPolyScalarAt V x₀ p) :
    (fun y ↦ f (x₀ + y)) ∈ homogPolyScalarAt V 0 p := by
  let T : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun g y ↦ g (x₀ + y)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  change T f ∈ homogPolyScalarAt V 0 p
  rw [homogPolyScalarAt_def] at hf ⊢
  refine Submodule.span_induction ?_ (by rw [map_zero]; exact zero_mem _)
    (fun u w _ _ ihu ihw ↦ by rw [map_add]; exact add_mem ihu ihw)
    (fun c u _ ihu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ihu) hf
  rintro _ ⟨L, rfl⟩
  exact Submodule.subset_span ⟨L, by ext y; simp [T]⟩

omit [MeasurableSpace V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
/-- Precomposing `q ∈ polyForm V r k` with an affine homothety `y ↦ x₀ + h • y` stays in
`polyForm V r k`. -/
theorem comp_add_smul_mem_polyForm [NormedSpace ℝ V] (x₀ : V) (h : ℝ) {r k : ℕ} {q : DiffForm V k}
    (hq : q ∈ polyForm V r k) :
    (fun y ↦ q (x₀ + h • y)) ∈ polyForm V r k := by
  obtain ⟨c, hc, rfl⟩ := exists_homog_decomp_of_mem_polyForm x₀ hq
  have hsum : (fun y ↦ (∑ i : Fin (r + 1), c i) (x₀ + h • y)) =
      ∑ i : Fin (r + 1), h ^ (i : ℕ) • fun y ↦ c i (x₀ + y) := by
    funext y
    simp only [Finset.sum_apply, Pi.smul_apply]
    exact Finset.sum_congr rfl fun i _ ↦ eval_add_smul_of_mem_homogPolyFormAt (hc i) y h
  rw [hsum]
  refine sum_mem fun i _ ↦ Submodule.smul_mem _ _ ?_
  refine homogPolyFormAt_le_polyForm 0 (Nat.le_of_lt_succ i.isLt) ?_
  let T : DiffForm V k →ₗ[ℝ] DiffForm V k :=
    { toFun := fun u y ↦ u (x₀ + y)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  change T (c i) ∈ homogPolyFormAt V 0 (i : ℕ) k
  have hci := hc i
  rw [homogPolyFormAt_def] at hci ⊢
  refine Submodule.span_induction ?_ (by rw [map_zero]; exact zero_mem _)
    (fun u w _ _ ihu ihw ↦ by rw [map_add]; exact add_mem ihu ihw)
    (fun a u _ ihu ↦ by rw [map_smul]; exact Submodule.smul_mem _ a ihu) hci
  rintro _ ⟨f, hf, α, rfl⟩
  exact Submodule.subset_span ⟨fun y ↦ f (x₀ + y), shift_mem_homogPolyScalarAt_zero x₀ hf, α, rfl⟩

omit [MeasurableSpace V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
/-- Iterated Fréchet derivatives under an affine homothety `y ↦ x₀ + h • y` for `h ≠ 0`. -/
private theorem iteratedFDeriv_comp_add_smul [NormedSpace ℝ V] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : V → F) (x₀ : V) {h : ℝ} (hh : h ≠ 0) (t : ℕ) (y : V) :
    iteratedFDeriv ℝ t (fun z ↦ f (x₀ + h • z)) y =
      h ^ t • iteratedFDeriv ℝ t f (x₀ + h • y) := by
  induction t generalizing y with
  | zero =>
    ext m
    simp
  | succ t ih =>
    have hfun : iteratedFDeriv ℝ t (fun z ↦ f (x₀ + h • z)) =
        fun z ↦ h ^ t • iteratedFDeriv ℝ t f (x₀ + h • z) := funext ih
    let e := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (t + 1) ↦ V) F).symm
    have hs1 : iteratedFDeriv ℝ (t + 1) (fun z ↦ f (x₀ + h • z)) y =
        e (fderiv ℝ (iteratedFDeriv ℝ t (fun z ↦ f (x₀ + h • z))) y) := by
      rw [iteratedFDeriv_succ_eq_comp_left]; rfl
    have hs2 : iteratedFDeriv ℝ (t + 1) f (x₀ + h • y) =
        e (fderiv ℝ (iteratedFDeriv ℝ t f) (x₀ + h • y)) := by
      rw [iteratedFDeriv_succ_eq_comp_left]; rfl
    have hht : h ^ t ≠ 0 := pow_ne_zero t hh
    let Φ : (V [×t]→L[ℝ] F) →L[ℝ] V [×t]→L[ℝ] F := h ^ t • ContinuousLinearMap.id ℝ _
    let Ψ : (V [×t]→L[ℝ] F) →L[ℝ] V [×t]→L[ℝ] F := (h ^ t)⁻¹ • ContinuousLinearMap.id ℝ _
    have hleft : Function.LeftInverse Ψ Φ := fun z ↦ by
      change (h ^ t)⁻¹ • (h ^ t • z) = z
      rw [smul_smul, inv_mul_cancel₀ hht, one_smul]
    have hsmul := Φ.fderiv_comp_left_of_leftInverse Ψ hleft
      (fun z ↦ iteratedFDeriv ℝ t f (x₀ + h • z)) y
    have hΦ_eq : (Φ ∘ fun z ↦ iteratedFDeriv ℝ t f (x₀ + h • z)) =
        fun z ↦ h ^ t • iteratedFDeriv ℝ t f (x₀ + h • z) := rfl
    rw [hs1, hs2, hfun, ← hΦ_eq, hsmul, fderiv_comp_add_smul]
    simp [Φ, smul_smul, pow_succ']

/-- Finite-dimensional norm equivalence on `polyForm V r k` between derivatives on the closed unit
ball and the `$L^2$` norm on `ball 0 (θ / 2)`. -/
private theorem exists_polyForm_unitBall_bound {θ : ℝ} (hθ : 0 < θ) (r k t : ℕ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ q ∈ polyForm V r k, ∀ y ∈ closedBall (0 : V) 1,
      ‖iteratedFDeriv ℝ t q y‖ ≤ C₀ * Real.sqrt (formL2Inner (ball 0 (θ / 2)) k q q) := by
  let B₀ : Set V := ball (0 : V) (θ / 2)
  have hR₀ : 0 < θ / 2 := half_pos hθ
  have hAdm : IsL2Admissible B₀ (polyForm V r k) :=
    isL2Admissible_polyForm isOpen_ball ⟨0, mem_ball_self hR₀⟩ isBounded_ball r k
  let m := finrank ℝ (polyForm V r k)
  let bX := Module.finBasis ℝ (polyForm V r k)
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · refine ⟨1, one_pos, fun q hq y _ ↦ ?_⟩
    have hsub : Subsingleton (polyForm V r k) := Module.finrank_zero_iff.mp hm0
    have hq0 : (⟨q, hq⟩ : polyForm V r k) = 0 := Subsingleton.elim _ _
    have hqe : q = 0 := congrArg Subtype.val hq0
    subst hqe
    simp
  · let E_m := Fin m → ℝ
    have hne_m : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
    have hnt : Nontrivial E_m := Function.nontrivial
    let lift : E_m → polyForm V r k := fun c ↦ ∑ i : Fin m, c i • bX i
    have hlift_eq : ∀ q : polyForm V r k, lift (bX.equivFun q) = q := fun q ↦ bX.sum_equivFun q
    let Φ : E_m → ℝ := fun c ↦ formL2Inner B₀ k (lift c).1 (lift c).1
    have hΦ_eq : ∀ c : E_m, Φ c =
        ∑ i : Fin m, ∑ j : Fin m, c i * c j * formL2Inner B₀ k (bX i).1 (bX j).1 := by
      intro c
      have hsum_val : (lift c).1 = ∑ i : Fin m, c i • (bX i).1 := by
        ext x v; simp [lift]
      have hInt : ∀ s : Finset (Fin m), ∀ μ ∈ polyForm V r k,
          IntegrableOn (fun x ↦ alternatingFormInner V k
            ((∑ i ∈ s, c i • (bX i).1) x) (μ x)) B₀ volume := by
        intro s μ hμ
        have hmem : (∑ i ∈ s, c i • (bX i).1) ∈ polyForm V r k :=
          sum_mem fun i _ ↦ Submodule.smul_mem _ _ (bX i).2
        exact hAdm.integrableOn _ hmem _ hμ
      have hleft : ∀ μ ∈ polyForm V r k,
          formL2Inner B₀ k (lift c).1 μ = ∑ i : Fin m, c i * formL2Inner B₀ k (bX i).1 μ := by
        intro μ hμ
        rw [hsum_val]
        refine Finset.induction_on Finset.univ (by simp) fun a s has ih ↦ ?_
        rw [Finset.sum_insert has, formL2Inner_add_left B₀
          (hAdm.integrableOn _ (Submodule.smul_mem _ _ (bX a).2) _ hμ) (hInt s μ hμ),
          formL2Inner_smul_left, ih, Finset.sum_insert has]
      change formL2Inner B₀ k (lift c).1 (lift c).1 = _
      rw [hleft _ (lift c).2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsymm : formL2Inner B₀ k (bX i).1 (lift c).1 =
          ∑ j : Fin m, c j * formL2Inner B₀ k (bX j).1 (bX i).1 := by
        rw [formL2Inner_symm B₀ k (bX i).1 (lift c).1, hleft _ (bX i).2]
      rw [hsymm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [formL2Inner_symm B₀ k (bX j).1 (bX i).1]
      ring
    have hΦ_cont : Continuous Φ := by
      rw [funext hΦ_eq]
      fun_prop
    have hsph_ne : (sphere (0 : E_m) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
    have hsph_cpt : IsCompact (sphere (0 : E_m) 1) := isCompact_sphere (0 : E_m) 1
    obtain ⟨c₀, hc₀_mem, hc₀_min⟩ := hsph_cpt.exists_isMinOn hsph_ne hΦ_cont.continuousOn
    have hc₀_pos : 0 < Φ c₀ := by
      have hc₀_norm : ‖c₀‖ = 1 := by simpa using hc₀_mem
      have hc₀_ne : c₀ ≠ 0 := fun h ↦ by simp [h] at hc₀_norm
      have hlift_ne : (lift c₀).1 ≠ 0 := by
        intro h0
        have hsub0 : lift c₀ = 0 := Subtype.ext h0
        have hlin := Fintype.linearIndependent_iff.mp bX.linearIndependent c₀ hsub0
        exact hc₀_ne (funext hlin)
      have hnn : 0 ≤ Φ c₀ := formL2Inner_self_nonneg B₀ k _
      exact lt_of_le_of_ne hnn fun h ↦
        hlift_ne (hAdm.eq_zero_of_inner_self_eq_zero _ (lift c₀).2 h.symm)
    have hbound_i : ∀ i : Fin m, ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ closedBall (0 : V) 1,
        ‖iteratedFDeriv ℝ t (bX i).1 y‖ ≤ M := by
      intro i
      have hcd : ContDiff ℝ (⊤ : ℕ∞) (bX i).1 :=
        (contDiff_of_mem_polyForm (bX i).2).of_le le_top
      have hcont : Continuous fun y ↦ ‖iteratedFDeriv ℝ t (bX i).1 y‖ :=
        continuous_norm.comp (hcd.continuous_iteratedFDeriv (by exact_mod_cast le_top))
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : V) 1).exists_bound_of_continuousOn
        hcont.continuousOn
      refine ⟨max M 0, le_max_right _ _, fun y hy ↦ le_trans ?_ (le_max_left M 0)⟩
      simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hM y hy
    choose M hM0 hM using hbound_i
    let S : ℝ := ∑ i : Fin m, M i
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hM0 i
    refine ⟨S / Real.sqrt (Φ c₀) + 1, by positivity, fun q hq y hy ↦ ?_⟩
    let c : E_m := bX.equivFun ⟨q, hq⟩
    have hqc : (lift c).1 = q := congrArg Subtype.val (hlift_eq ⟨q, hq⟩)
    rcases eq_or_ne c 0 with hc0 | hc0
    · have hq0 : q = 0 := by
        rw [← hqc, hc0]
        change (↑(∑ i : Fin m, (0 : ℝ) • bX i) : DiffForm V k) = 0
        simp
      subst hq0
      have h0 : ‖iteratedFDeriv ℝ t (0 : DiffForm V k) y‖ = 0 := by simp
      rw [h0]
      positivity
    · have hcnorm : 0 < ‖c‖ := norm_pos_iff.mpr hc0
      let u : E_m := ‖c‖⁻¹ • c
      have hu_sph : u ∈ sphere (0 : E_m) 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hcnorm.ne']
      have hu_le : Φ c₀ ≤ Φ u := hc₀_min hu_sph
      have hΦu : Φ u = ‖c‖⁻¹ ^ 2 * Φ c := by
        have hlu : (lift u).1 = ‖c‖⁻¹ • (lift c).1 := by
          have hlu_sub : lift u = ‖c‖⁻¹ • lift c := by
            simp only [u, lift, Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Pi.smul_apply, smul_eq_mul, mul_smul]
          rw [hlu_sub, SetLike.val_smul]
        simp only [Φ, hlu, formL2Inner_smul_left, formL2Inner_smul_right]
        ring
      have hnorm_c : ‖c‖ ≤ Real.sqrt (Φ c) / Real.sqrt (Φ c₀) := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr hc₀_pos)]
        have hsq : ‖c‖ ^ 2 * Φ c₀ ≤ Φ c := by
          rw [hΦu] at hu_le
          have h1 := mul_le_mul_of_nonneg_left hu_le (sq_nonneg ‖c‖)
          rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hcnorm.ne', one_pow, one_mul] at h1
        have hrt := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq hcnorm.le] at hrt
      have hderiv_sum :
          iteratedFDeriv ℝ t q y = ∑ i : Fin m, c i • iteratedFDeriv ℝ t (bX i).1 y := by
        rw [← hqc]
        have hval : (lift c).1 = ∑ i : Fin m, c i • (bX i).1 := by
          simp only [lift, Submodule.coe_sum, SetLike.val_smul]
        rw [hval]
        refine Finset.induction_on Finset.univ (by simp) fun a s has ih ↦ ?_
        have hba : ContDiff ℝ (⊤ : ℕ∞) (bX a).1 :=
          (contDiff_of_mem_polyForm (bX a).2).of_le le_top
        have h1 : ContDiff ℝ (⊤ : ℕ∞) (c a • (bX a).1) := contDiff_const.smul hba
        have h2 : ContDiff ℝ (⊤ : ℕ∞) (∑ i ∈ s, c i • (bX i).1) := by
          have hsum_fn : (∑ i ∈ s, c i • (bX i).1) = fun z ↦ ∑ i ∈ s, (c i • (bX i).1) z := by
            ext z v; simp
          rw [hsum_fn]
          exact ContDiff.sum fun i _ ↦
            contDiff_const.smul ((contDiff_of_mem_polyForm (bX i).2).of_le le_top)
        rw [Finset.sum_insert has, iteratedFDeriv_add_apply
          (h1.contDiffAt.of_le (by exact_mod_cast le_top))
          (h2.contDiffAt.of_le (by exact_mod_cast le_top)),
          ih, Finset.sum_insert has,
          iteratedFDeriv_const_smul_apply (hba.contDiffAt.of_le (by exact_mod_cast le_top))]
      calc ‖iteratedFDeriv ℝ t q y‖
          ≤ ∑ i : Fin m, ‖c i • iteratedFDeriv ℝ t (bX i).1 y‖ := by
            rw [hderiv_sum]; exact norm_sum_le _ _
        _ ≤ ∑ i : Fin m, ‖c‖ * M i := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul (norm_le_pi_norm c i) (hM i y hy) (norm_nonneg _) hcnorm.le
        _ = ‖c‖ * S := by rw [← Finset.mul_sum]
        _ ≤ (Real.sqrt (Φ c) / Real.sqrt (Φ c₀)) * S :=
            mul_le_mul_of_nonneg_right hnorm_c hS0
        _ ≤ (S / Real.sqrt (Φ c₀) + 1) * Real.sqrt (formL2Inner B₀ k q q) := by
            have hΦq : Φ c = formL2Inner B₀ k q q := by simp only [Φ, hqc]
            rw [hΦq]
            have hsq : 0 ≤ Real.sqrt (formL2Inner B₀ k q q) := Real.sqrt_nonneg _
            linarith [show (Real.sqrt (formL2Inner B₀ k q q) / Real.sqrt (Φ c₀)) * S =
              (S / Real.sqrt (Φ c₀)) * Real.sqrt (formL2Inner B₀ k q q) by ring]

/-- Homothety scaling of `formL2Inner` on balls. -/
private theorem formL2Inner_ball_comp_add_smul (x₀ : V) {h ρ : ℝ} (hh : 0 < h)
    (k : ℕ) (q : DiffForm V k) :
    formL2Inner (ball x₀ (h * ρ)) k q q =
      h ^ finrank ℝ V *
        formL2Inner (ball (0 : V) ρ) k (fun y ↦ q (x₀ + h • y)) (fun y ↦ q (x₀ + h • y)) := by
  rw [formL2Inner_def, formL2Inner_def]
  set g : V → ℝ := (ball x₀ (h * ρ)).indicator fun x ↦ alternatingFormInner V k (q x) (q x)
  have htrans : ∫ x, g x = ∫ z, g (x₀ + z) := (integral_add_left_eq_self g x₀).symm
  have hsub : ∫ z, g (x₀ + z) = h ^ finrank ℝ V * ∫ y, g (x₀ + h • y) := by
    have hsmul' := Measure.integral_comp_smul (μ := (volume : Measure V)) (fun z ↦ g (x₀ + z)) h
    rw [abs_of_pos (inv_pos.mpr (pow_pos hh _)), smul_eq_mul] at hsmul'
    have hcancel :
        h ^ finrank ℝ V * ((h ^ finrank ℝ V)⁻¹ * ∫ z, g (x₀ + z)) = ∫ z, g (x₀ + z) := by
      field_simp
    rw [← hcancel, ← hsmul']
  have hind : (fun y ↦ g (x₀ + h • y)) =
      (ball (0 : V) ρ).indicator fun y ↦
        alternatingFormInner V k (q (x₀ + h • y)) (q (x₀ + h • y)) := by
    ext y
    by_cases hy : y ∈ ball (0 : V) ρ
    · have hx : x₀ + h • y ∈ ball x₀ (h * ρ) := by
        rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hh.le]
        exact mul_lt_mul_of_pos_left (by simpa using hy) hh
      simp [g, hy, hx]
    · have hx : x₀ + h • y ∉ ball x₀ (h * ρ) := by
        intro hx
        rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hh.le] at hx
        exact hy (by simpa using lt_of_mul_lt_mul_left hx hh.le)
      simp [g, hy, hx]
  rw [← integral_indicator measurableSet_ball, htrans, hsub, hind,
    integral_indicator measurableSet_ball]

/-- **Pointwise polynomial inverse inequality** on any domain `U` sandwiched between
`ball x₀ R ⊆ U ⊆ closedBall x₀ h` with `θ * h ≤ 2 * R`. -/
theorem exists_polyForm_sup_inverse_le {θ : ℝ} (hθ : 0 < θ) (r k t : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : V) {R h : ℝ}, 0 < h → θ * h ≤ 2 * R →
      ∀ {U : Set V}, MeasurableSet U → ball x₀ R ⊆ U → U ⊆ closedBall x₀ h →
      ∀ q ∈ polyForm V r k, ∀ x ∈ closure U,
        ‖iteratedFDeriv ℝ t q x‖ ≤
          C * h ^ (-(finrank ℝ V : ℝ) / 2 - (t : ℝ)) * Real.sqrt (formL2Inner U k q q) := by
  obtain ⟨C₀, hC₀, hunit⟩ := exists_polyForm_unitBall_bound (V := V) hθ r k t
  refine ⟨C₀, hC₀, fun x₀ {R h} hh hR {U} hUm hBU hUh q hq x hx ↦ ?_⟩
  have hUfin : volume U ≠ ∞ := ((measure_mono hUh).trans_lt measure_closedBall_lt_top).ne
  have hcl : closure U ⊆ closedBall x₀ h := closure_minimal hUh isClosed_closedBall
  have hxB : x ∈ closedBall x₀ h := hcl hx
  let y : V := h⁻¹ • (x - x₀)
  have hy : y ∈ closedBall (0 : V) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le),
      ← dist_eq_norm]
    exact (inv_mul_le_one₀ hh).mpr (mem_closedBall.mp hxB)
  have hxy : x₀ + h • y = x := by simp [y, smul_smul, mul_inv_cancel₀ hh.ne']
  let q' : DiffForm V k := fun z ↦ q (x₀ + h • z)
  have hq' : q' ∈ polyForm V r k := comp_add_smul_mem_polyForm x₀ h hq
  have hderiv : ‖iteratedFDeriv ℝ t q x‖ = h ^ (-(t : ℝ)) * ‖iteratedFDeriv ℝ t q' y‖ := by
    have hd := iteratedFDeriv_comp_add_smul q x₀ hh.ne' t y
    rw [hxy] at hd
    have hnorm : ‖iteratedFDeriv ℝ t q' y‖ = h ^ t * ‖iteratedFDeriv ℝ t q x‖ := by
      change ‖iteratedFDeriv ℝ t (fun z ↦ q (x₀ + h • z)) y‖ = _
      rw [hd, norm_smul, Real.norm_of_nonneg (pow_nonneg hh.le _)]
    rw [hnorm, Real.rpow_neg hh.le, Real.rpow_natCast, inv_mul_cancel_left₀ (pow_ne_zero _ hh.ne')]
  have hball_sub : ball x₀ (h * (θ / 2)) ⊆ U :=
    (ball_subset_ball (by linarith)).trans hBU
  have hmono : formL2Inner (ball x₀ (h * (θ / 2))) k q q ≤ formL2Inner U k q q := by
    rw [formL2Inner_def, formL2Inner_def]
    have hintU : IntegrableOn (fun z ↦ alternatingFormInner V k (q z) (q z)) U volume :=
      (continuousOn_alternatingFormInner
        (contDiff_of_mem_polyForm hq).continuous.continuousOn
        (contDiff_of_mem_polyForm hq).continuous.continuousOn).integrableOn_of_subset_isCompact
        (isCompact_closedBall x₀ h) hUm hUh hUfin
    exact setIntegral_mono_set hintU
      (ae_of_all _ fun z ↦ alternatingFormInner_self_nonneg (q z))
      (Filter.Eventually.of_forall hball_sub)
  have hscale := formL2Inner_ball_comp_add_smul x₀ hh k q (ρ := θ / 2)
  have hl2 : Real.sqrt (formL2Inner (ball 0 (θ / 2)) k q' q') ≤
      h ^ (-(finrank ℝ V : ℝ) / 2) * Real.sqrt (formL2Inner U k q q) := by
    have h1 : formL2Inner (ball 0 (θ / 2)) k q' q' ≤
        (h ^ finrank ℝ V)⁻¹ * formL2Inner U k q q := by
      rw [le_inv_mul_iff₀ (pow_pos hh _)]
      exact hscale.symm.trans_le hmono
    calc Real.sqrt (formL2Inner (ball 0 (θ / 2)) k q' q')
        ≤ Real.sqrt ((h ^ finrank ℝ V)⁻¹ * formL2Inner U k q q) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt ((h ^ finrank ℝ V)⁻¹) * Real.sqrt (formL2Inner U k q q) :=
          Real.sqrt_mul (inv_nonneg.mpr (pow_nonneg hh.le _)) _
      _ = h ^ (-(finrank ℝ V : ℝ) / 2) * Real.sqrt (formL2Inner U k q q) := by
          congr 1
          have hpow : (h ^ finrank ℝ V)⁻¹ = (h ^ (-(finrank ℝ V : ℝ) / 2)) ^ 2 := by
            rw [sq, ← Real.rpow_add hh, show -(finrank ℝ V : ℝ) / 2 + -(finrank ℝ V : ℝ) / 2 =
              -(finrank ℝ V : ℝ) by ring, Real.rpow_neg hh.le, Real.rpow_natCast]
          rw [hpow, Real.sqrt_sq (Real.rpow_nonneg hh.le _)]
  calc ‖iteratedFDeriv ℝ t q x‖
      = h ^ (-(t : ℝ)) * ‖iteratedFDeriv ℝ t q' y‖ := hderiv
    _ ≤ h ^ (-(t : ℝ)) * (C₀ * Real.sqrt (formL2Inner (ball 0 (θ / 2)) k q' q')) :=
        mul_le_mul_of_nonneg_left (hunit q' hq' y hy) (Real.rpow_nonneg hh.le _)
    _ ≤ h ^ (-(t : ℝ)) *
          (C₀ * (h ^ (-(finrank ℝ V : ℝ) / 2) * Real.sqrt (formL2Inner U k q q))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl2 hC₀.le) (Real.rpow_nonneg hh.le _)
    _ = C₀ * h ^ (-(finrank ℝ V : ℝ) / 2 - (t : ℝ)) * Real.sqrt (formL2Inner U k q q) := by
        have hexp : h ^ (-(t : ℝ)) * h ^ (-(finrank ℝ V : ℝ) / 2) =
            h ^ (-(finrank ℝ V : ℝ) / 2 - (t : ℝ)) := by
          rw [← Real.rpow_add hh]
          congr 1; ring
        calc h ^ (-(t : ℝ)) *
              (C₀ * (h ^ (-(finrank ℝ V : ℝ) / 2) * Real.sqrt (formL2Inner U k q q)))
            = C₀ * (h ^ (-(t : ℝ)) * h ^ (-(finrank ℝ V : ℝ) / 2)) *
                Real.sqrt (formL2Inner U k q q) := by ring
          _ = _ := by rw [hexp]

/-- **Sobolev $W^{t,p}$ polynomial inverse inequality** (`1 ≤ p ≤ ∞`) on a ball-sandwiched domain,
with constant independent of both `p` and `h`. -/
theorem exists_polyForm_inverse_le {θ : ℝ} (hθ : 0 < θ) (r k t : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (x₀ : V) {R h : ℝ}, 0 < h → θ * h ≤ 2 * R →
      ∀ {U : Set V}, MeasurableSet U → ball x₀ R ⊆ U → U ⊆ closedBall x₀ h →
      ∀ q ∈ polyForm V r k,
        lpNorm (iteratedFDeriv ℝ t q) p (volume.restrict U) ≤
          C * h ^ ((finrank ℝ V : ℝ) * ((p⁻¹).toReal - 2⁻¹) - (t : ℝ)) *
            Real.sqrt (formL2Inner U k q q) := by
  obtain ⟨C₀, hC₀, hsup⟩ := exists_polyForm_sup_inverse_le (V := V) hθ r k t
  let ω_max : ℝ := max 1 (volume.real (closedBall (0 : V) 1))
  have hω_pos : 0 < ω_max := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨ω_max * C₀, mul_pos hω_pos hC₀,
    fun p _ x₀ {R h} hh hR {U} hUm hBU hUh q hq ↦ ?_⟩
  let M : ℝ := C₀ * h ^ (-(finrank ℝ V : ℝ) / 2 - (t : ℝ)) * Real.sqrt (formL2Inner U k q q)
  have hM0 : 0 ≤ M := mul_nonneg (mul_nonneg hC₀.le (Real.rpow_nonneg hh.le _)) (Real.sqrt_nonneg _)
  have hcd : ContDiff ℝ (⊤ : ℕ∞) q := (contDiff_of_mem_polyForm hq).of_le le_top
  have hmeas : AEStronglyMeasurable (iteratedFDeriv ℝ t q) (volume.restrict U) :=
    (hcd.continuous_iteratedFDeriv (by exact_mod_cast le_top)).aestronglyMeasurable
  have hae : ∀ᵐ x ∂volume.restrict U, ‖iteratedFDeriv ℝ t q x‖ ≤ M := by
    filter_upwards [ae_restrict_mem hUm] with x hx
    exact hsup x₀ hh hR hUm hBU hUh q hq x (subset_closure hx)
  have hUfin : volume U ≠ ∞ :=
    ((measure_mono hUh).trans_lt measure_closedBall_lt_top).ne
  have hlp : lpNorm (iteratedFDeriv ℝ t q) p (volume.restrict U) ≤
      (volume.real U) ^ (p⁻¹).toReal * M := by
    have he := eLpNorm_le_of_ae_bound (p := p) hmeas hae
    rw [lpNorm]
    have hfin_rhs : (volume.restrict U) univ ^ p.toReal⁻¹ * ENNReal.ofReal M ≠ ∞ := by
      refine ENNReal.mul_ne_top ?_ ENNReal.ofReal_ne_top
      rw [Measure.restrict_apply_univ]
      exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hUfin
    have hto := ENNReal.toReal_mono hfin_rhs he
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM0, Measure.restrict_apply_univ,
      ← ENNReal.toReal_rpow, ← ENNReal.toReal_inv] at hto
    exact hto
  have hvol_le :
      (volume.real U) ^ (p⁻¹).toReal ≤ ω_max * h ^ ((finrank ℝ V : ℝ) * (p⁻¹).toReal) := by
    have hexp0 : 0 ≤ (p⁻¹).toReal := ENNReal.toReal_nonneg
    have hexp1 : (p⁻¹).toReal ≤ 1 :=
      ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.mpr Fact.out)
    have hU_cb : volume.real U ≤ h ^ finrank ℝ V * volume.real (closedBall (0 : V) 1) := by
      have h2 : volume.real U ≤ volume.real (closedBall x₀ h) :=
        ENNReal.toReal_mono measure_closedBall_lt_top.ne (measure_mono hUh)
      have hcb_r : volume.real (closedBall x₀ h) =
          h ^ finrank ℝ V * volume.real (closedBall (0 : V) 1) := by
        simp only [Measure.real, Measure.addHaar_closedBall' volume x₀ hh.le,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hh.le _)]
      exact h2.trans_eq hcb_r
    calc (volume.real U) ^ (p⁻¹).toReal
        ≤ (h ^ finrank ℝ V * volume.real (closedBall (0 : V) 1)) ^ (p⁻¹).toReal :=
          Real.rpow_le_rpow measureReal_nonneg hU_cb hexp0
      _ = (h ^ finrank ℝ V) ^ (p⁻¹).toReal *
            (volume.real (closedBall (0 : V) 1)) ^ (p⁻¹).toReal :=
          Real.mul_rpow (pow_nonneg hh.le _) measureReal_nonneg
      _ ≤ h ^ ((finrank ℝ V : ℝ) * (p⁻¹).toReal) * ω_max := by
          rw [← Real.rpow_natCast h, ← Real.rpow_mul hh.le]
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hh.le _)
          calc (volume.real (closedBall (0 : V) 1)) ^ (p⁻¹).toReal
              ≤ ω_max ^ (p⁻¹).toReal :=
                Real.rpow_le_rpow measureReal_nonneg (le_max_right _ _) hexp0
            _ ≤ ω_max ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_max_left 1 _) hexp1
            _ = ω_max := Real.rpow_one _
      _ = ω_max * h ^ ((finrank ℝ V : ℝ) * (p⁻¹).toReal) := mul_comm _ _
  calc lpNorm (iteratedFDeriv ℝ t q) p (volume.restrict U)
      ≤ (volume.real U) ^ (p⁻¹).toReal * M := hlp
    _ ≤ (ω_max * h ^ ((finrank ℝ V : ℝ) * (p⁻¹).toReal)) * M :=
        mul_le_mul_of_nonneg_right hvol_le hM0
    _ = ω_max * C₀ *
          (h ^ ((finrank ℝ V : ℝ) * (p⁻¹).toReal) *
            h ^ (-(finrank ℝ V : ℝ) / 2 - (t : ℝ))) *
          Real.sqrt (formL2Inner U k q q) := by
        simp only [M]; ring
    _ = ω_max * C₀ * h ^ ((finrank ℝ V : ℝ) * ((p⁻¹).toReal - 2⁻¹) - (t : ℝ)) *
          Real.sqrt (formL2Inner U k q q) := by
        rw [← Real.rpow_add hh]
        congr 3; ring

/-- **Chunky star-shaped polynomial inverse inequality** for ALL dimensions `d = finrank ℝ V ≥ 0`
and all `1 ≤ p ≤ ∞`, using `h = diam U`. -/
theorem exists_polyForm_inverse_le_of_chunky {θ : ℝ} (hθ : 0 < θ) (r k t : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (U : Opens V), IsChunkyStarShaped θ U →
      ∀ q ∈ polyForm V r k,
        lpNorm (iteratedFDeriv ℝ t q) p (volume.restrict (U : Set V)) ≤
          C * (diam (U : Set V)) ^ ((finrank ℝ V : ℝ) * ((p⁻¹).toReal - 2⁻¹) - (t : ℝ)) *
            Real.sqrt (formL2Inner (U : Set V) k q q) := by
  rcases Nat.eq_zero_or_pos (finrank ℝ V) with hd0 | hd_pos
  · obtain ⟨C₀, hC₀, h0⟩ := norm_le_mul_sqrt_alternatingFormInner (V := V) k
    have hsub : Subsingleton V := Module.finrank_zero_iff.mp hd0
    have huniv_cb : (univ : Set V) ⊆ closedBall (0 : V) 1 := fun x _ ↦ by
      rw [Subsingleton.elim x 0]; exact mem_closedBall_self zero_le_one
    have huniv_fin : volume (univ : Set V) ≠ ∞ :=
      ((measure_mono huniv_cb).trans_lt measure_closedBall_lt_top).ne
    have hv_pos : 0 < volume.real (univ : Set V) :=
      ENNReal.toReal_pos (isOpen_univ.measure_pos volume ⟨0, mem_univ 0⟩).ne' huniv_fin
    let K : ℝ := max 1 (volume.real (univ : Set V)) * C₀ / Real.sqrt (volume.real (univ : Set V))
    have hK_pos : 0 < K := by positivity
    refine ⟨K, hK_pos, fun p _ U hU q hq ↦ ?_⟩
    have hU_univ : (U : Set V) = univ := Subsingleton.eq_univ_of_nonempty hU.nonempty
    have hdiam0 : diam (U : Set V) = 0 :=
      Metric.diam_subsingleton (Set.subsingleton_of_subsingleton)
    rw [hd0, Nat.cast_zero, zero_mul, zero_sub, hdiam0]
    cases t with
    | zero =>
      rw [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one]
      have hcd : ContDiff ℝ (⊤ : ℕ∞) q := (contDiff_of_mem_polyForm hq).of_le le_top
      have hmeas : AEStronglyMeasurable (iteratedFDeriv ℝ 0 q) (volume.restrict (U : Set V)) :=
        (hcd.continuous_iteratedFDeriv (by exact_mod_cast le_top)).aestronglyMeasurable
      have hae : ∀ᵐ x ∂volume.restrict (U : Set V), ‖iteratedFDeriv ℝ 0 q x‖ ≤ ‖q 0‖ :=
        ae_of_all _ fun x ↦ by
          rw [Subsingleton.elim x 0, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
            LinearIsometryEquiv.norm_map]
      have he := eLpNorm_le_of_ae_bound (p := p) hmeas hae
      have hfin :
          (volume.restrict (U : Set V)) univ ^ p.toReal⁻¹ * ENNReal.ofReal ‖q 0‖ ≠ ∞ := by
        refine ENNReal.mul_ne_top ?_ ENNReal.ofReal_ne_top
        rw [Measure.restrict_apply_univ, hU_univ]
        exact ENNReal.rpow_ne_top_of_nonneg (by positivity) huniv_fin
      have hto := ENNReal.toReal_mono hfin he
      rw [← lpNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _),
        Measure.restrict_apply_univ, hU_univ, ← ENNReal.toReal_rpow,
        ← ENNReal.toReal_inv] at hto
      have hexp1 : (p⁻¹).toReal ≤ 1 :=
        ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.mpr Fact.out)
      have hv_pow : (volume.real (univ : Set V)) ^ (p⁻¹).toReal ≤
          max 1 (volume.real (univ : Set V)) := by
        calc (volume.real (univ : Set V)) ^ (p⁻¹).toReal
            ≤ (max 1 (volume.real (univ : Set V))) ^ (p⁻¹).toReal :=
              Real.rpow_le_rpow measureReal_nonneg (le_max_right _ _) ENNReal.toReal_nonneg
          _ ≤ (max 1 (volume.real (univ : Set V))) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (le_max_left 1 _) hexp1
          _ = max 1 (volume.real (univ : Set V)) := Real.rpow_one _
      have hl2 : formL2Inner (U : Set V) k q q =
          volume.real (univ : Set V) * alternatingFormInner V k (q 0) (q 0) := by
        rw [formL2Inner_def, hU_univ]
        have hconst : (fun x : V ↦ alternatingFormInner V k (q x) (q x)) =
            fun _ ↦ alternatingFormInner V k (q 0) (q 0) :=
          funext fun x ↦ by rw [Subsingleton.elim x 0]
        rw [hconst, setIntegral_const, smul_eq_mul]
      calc lpNorm (iteratedFDeriv ℝ 0 q) p (volume.restrict (U : Set V))
          = lpNorm (iteratedFDeriv ℝ 0 q) p (volume.restrict (univ : Set V)) := by rw [hU_univ]
        _ ≤ (volume.real (univ : Set V)) ^ (p⁻¹).toReal * ‖q 0‖ := hto
        _ ≤ max 1 (volume.real (univ : Set V)) *
              (C₀ * Real.sqrt (alternatingFormInner V k (q 0) (q 0))) :=
            mul_le_mul hv_pow (h0 (q 0)) (norm_nonneg _) (by positivity)
        _ = K * Real.sqrt (formL2Inner (U : Set V) k q q) := by
            rw [hl2, Real.sqrt_mul hv_pos.le]
            simp only [K]
            field_simp [Real.sqrt_ne_zero'.mpr hv_pos]
    | succ t =>
      have hderiv0 : iteratedFDeriv ℝ (t + 1) q = 0 := by
        funext x
        apply ContinuousMultilinearMap.ext
        intro v
        have hv0 : v = 0 := funext fun i ↦ Subsingleton.elim (v i) 0
        rw [hv0, (iteratedFDeriv ℝ (t + 1) q x).map_coord_zero (0 : Fin (t + 1)) rfl]
        rfl
      have hne0 : -((t + 1 : ℕ) : ℝ) ≠ 0 :=
        neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero t))
      rw [hderiv0, lpNorm, eLpNorm_zero, ENNReal.toReal_zero, Real.zero_rpow hne0]
      simp
  · obtain ⟨C, hC, hinv⟩ := exists_polyForm_inverse_le (V := V) hθ r k t
    refine ⟨C, hC, fun p _ U hU q hq ↦ ?_⟩
    have hh : 0 < diam (U : Set V) := hU.diam_pos hd_pos
    obtain ⟨x₀, hBU, -⟩ := hU.exists_ball_starConvex hd_pos
    have hx₀U : x₀ ∈ (U : Set V) := hBU (mem_ball_self (by positivity))
    have hUh : (U : Set V) ⊆ closedBall x₀ (diam (U : Set V)) := fun x hx ↦
      mem_closedBall.mpr (dist_le_diam_of_mem hU.isBounded hx hx₀U)
    exact hinv p x₀ hh (by linarith) U.isOpen.measurableSet hBU hUh q hq

/-- **$L^p \to L^2$ duality bound for `formL2Proj`** onto any `$L^2$-admissible` polynomial subspace
`X ≤ polyForm V r k` (`1 ≤ p ≤ ∞`) on a ball-sandwiched domain, with constant independent of `p`
and `h`. -/
theorem exists_formL2Proj_l2_le_lpNorm {θ : ℝ} (hθ : 0 < θ) (r k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (x₀ : V) {R h : ℝ}, 0 < h → θ * h ≤ 2 * R →
      ∀ {U : Set V}, MeasurableSet U → ball x₀ R ⊆ U → U ⊆ closedBall x₀ h →
      ∀ {X : Submodule ℝ (DiffForm V k)}, X ≤ polyForm V r k →
      ∀ (hAdm : IsL2Admissible U X) {η : DiffForm V k}, MemLp η p (volume.restrict U) →
        (∀ μ ∈ X, IntegrableOn (fun x ↦ alternatingFormInner V k (η x) (μ x)) U volume) ∧
        Real.sqrt (formL2Inner U k (formL2Proj U hAdm η : DiffForm V k)
          (formL2Proj U hAdm η : DiffForm V k)) ≤
          C * h ^ ((finrank ℝ V : ℝ) * (2⁻¹ - (p⁻¹).toReal)) * lpNorm η p (volume.restrict U) := by
  obtain ⟨C₀, hC₀, hsup⟩ := exists_polyForm_sup_inverse_le (V := V) hθ r k 0
  obtain ⟨N_k, hNk, hGram⟩ := abs_alternatingFormInner_le_mul_norm (V := V) k
  let ω_max : ℝ := max 1 (volume.real (closedBall (0 : V) 1))
  have hω_pos : 0 < ω_max := lt_of_lt_of_le one_pos (le_max_left _ _)
  let C_tot : ℝ := N_k * C₀ * ω_max
  have hC_pos : 0 < C_tot := by positivity
  refine ⟨C_tot, hC_pos, fun p _ x₀ {R h} hh hR {U} hUm hBU hUh {X} hXsub hAdm {η} hη ↦ ?_⟩
  have hUfin : volume U ≠ ∞ := ((measure_mono hUh).trans_lt measure_closedBall_lt_top).ne
  have hfin_inst : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUfin
  have hη1 : MemLp η 1 (volume.restrict U) := hη.mono_exponent Fact.out
  have hint_pair : ∀ μ ∈ X,
      IntegrableOn (fun x ↦ alternatingFormInner V k (η x) (μ x)) U volume := by
    intro μ hμ
    have hμ_poly : μ ∈ polyForm V r k := hXsub hμ
    let M_μ : ℝ := C₀ * h ^ (-(finrank ℝ V : ℝ) / 2 - ((0 : ℕ) : ℝ)) *
      Real.sqrt (formL2Inner U k μ μ)
    have hμ_bound : ∀ x ∈ U, ‖μ x‖ ≤ M_μ := by
      intro x hx
      have h0 := hsup x₀ hh hR hUm hBU hUh μ hμ_poly x (subset_closure hx)
      rwa [iteratedFDeriv_zero_eq_comp, Function.comp_apply, LinearIsometryEquiv.norm_map] at h0
    let e := (alternatingFormEquiv V k).symm.toContinuousLinearEquiv
    have hmeas : AEStronglyMeasurable (fun x ↦ alternatingFormInner V k (η x) (μ x))
        (volume.restrict U) := by
      have heq : (fun x ↦ alternatingFormInner V k (η x) (μ x)) =
          fun x ↦ ⟪e (η x), e (μ x)⟫_ℝ := funext fun x ↦ alternatingFormInner_apply (η x) (μ x)
      rw [heq]
      exact continuous_inner.comp_aestronglyMeasurable
        ((e.continuous.comp_aestronglyMeasurable hη.aestronglyMeasurable).prodMk
          (e.continuous.comp_aestronglyMeasurable
            (contDiff_of_mem_polyForm hμ_poly).continuous.aestronglyMeasurable))
    refine Integrable.mono' (hη1.integrable le_rfl |>.norm.const_mul (N_k * M_μ)) hmeas ?_
    filter_upwards [ae_restrict_mem hUm] with x hx
    rw [Real.norm_eq_abs]
    calc |alternatingFormInner V k (η x) (μ x)|
        ≤ N_k * ‖η x‖ * ‖μ x‖ := hGram (η x) (μ x)
      _ ≤ N_k * ‖η x‖ * M_μ :=
          mul_le_mul_of_nonneg_left (hμ_bound x hx) (mul_nonneg hNk.le (norm_nonneg _))
      _ = N_k * M_μ * ‖η x‖ := by ring
  refine ⟨hint_pair, ?_⟩
  let πη : DiffForm V k := (formL2Proj U hAdm η : DiffForm V k)
  have hπη_mem : πη ∈ X := (formL2Proj U hAdm η).2
  have hπη_poly : πη ∈ polyForm V r k := hXsub hπη_mem
  let S : ℝ := Real.sqrt (formL2Inner U k πη πη)
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (formL2Inner U k πη πη)) with hS0 | hS_pos
  · have hS0' : S = 0 := hS0.symm
    change S ≤ _
    rw [hS0']
    exact mul_nonneg (mul_nonneg hC_pos.le (Real.rpow_nonneg hh.le _))
      (by rw [lpNorm]; exact ENNReal.toReal_nonneg)
  · have horth : formL2Inner U k πη πη = formL2Inner U k η πη :=
      formL2Inner_formL2Proj U hAdm hint_pair hπη_mem
    let M_π : ℝ := C₀ * h ^ (-(finrank ℝ V : ℝ) / 2 - ((0 : ℕ) : ℝ)) * S
    have hπ_bound : ∀ x ∈ U, ‖πη x‖ ≤ M_π := by
      intro x hx
      have h0 := hsup x₀ hh hR hUm hBU hUh πη hπη_poly x (subset_closure hx)
      rwa [iteratedFDeriv_zero_eq_comp, Function.comp_apply, LinearIsometryEquiv.norm_map] at h0
    have hS_sq : S ^ 2 = formL2Inner U k η πη := by
      rw [← horth]
      exact Real.sq_sqrt (formL2Inner_self_nonneg U k πη)
    have hint_norm : Integrable (fun x ↦ ‖η x‖) (volume.restrict U) :=
      (hη1.integrable le_rfl).norm
    have hinner_le : formL2Inner U k η πη ≤
        N_k * M_π * ∫ x in U, ‖η x‖ := by
      rw [formL2Inner_def]
      calc ∫ x in U, alternatingFormInner V k (η x) (πη x)
          ≤ ∫ x in U, |alternatingFormInner V k (η x) (πη x)| :=
            integral_mono (hint_pair πη hπη_mem) (hint_pair πη hπη_mem).abs fun x ↦ le_abs_self _
        _ ≤ ∫ x in U, N_k * M_π * ‖η x‖ := by
            refine setIntegral_mono_on (hint_pair πη hπη_mem).abs
              (hint_norm.const_mul (N_k * M_π)) hUm fun x hx ↦ ?_
            calc |alternatingFormInner V k (η x) (πη x)|
                ≤ N_k * ‖η x‖ * ‖πη x‖ := hGram (η x) (πη x)
              _ ≤ N_k * ‖η x‖ * M_π :=
                  mul_le_mul_of_nonneg_left (hπ_bound x hx) (mul_nonneg hNk.le (norm_nonneg _))
              _ = N_k * M_π * ‖η x‖ := by ring
        _ = N_k * M_π * ∫ x in U, ‖η x‖ := integral_const_mul _ _
    have hL1_le : ∫ x in U, ‖η x‖ ≤
        ω_max * h ^ ((finrank ℝ V : ℝ) * (1 - (p⁻¹).toReal)) *
          lpNorm η p (volume.restrict U) := by
      have he1 : eLpNorm η 1 (volume.restrict U) ≤
          eLpNorm η p (volume.restrict U) *
            (volume.restrict U) univ ^ (1 - 1 / p.toReal) := by
        simpa only [ENNReal.toReal_one, div_one] using
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ (Fact.out : (1 : ℝ≥0∞) ≤ p)
            hη.aestronglyMeasurable
      have h1_eq : ∫ x in U, ‖η x‖ = lpNorm η 1 (volume.restrict U) :=
        (integral_norm_eq_lintegral_eNorm hη.aestronglyMeasurable).trans
          (by rw [lpNorm, eLpNorm_one_eq_lintegral_eNorm hη.aestronglyMeasurable])
      have hexp_eq : 1 - 1 / p.toReal = 1 - (p⁻¹).toReal := by
        rw [one_div, ENNReal.toReal_inv]
      have hexp0 : 0 ≤ 1 - (p⁻¹).toReal :=
        sub_nonneg.mpr (ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.mpr Fact.out))
      have hfin_r : eLpNorm η p (volume.restrict U) *
          (volume.restrict U) univ ^ (1 - 1 / p.toReal) ≠ ∞ := by
        refine ENNReal.mul_ne_top hη.eLpNorm_lt_top.ne ?_
        rw [Measure.restrict_apply_univ, hexp_eq]
        exact ENNReal.rpow_ne_top_of_nonneg hexp0 hUfin
      have hto := ENNReal.toReal_mono hfin_r he1
      rw [← lpNorm, ENNReal.toReal_mul, ← lpNorm,
        Measure.restrict_apply_univ, ← ENNReal.toReal_rpow, hexp_eq] at hto
      rw [h1_eq]
      have hexp1 : 1 - (p⁻¹).toReal ≤ 1 := sub_le_self _ ENNReal.toReal_nonneg
      have hU_cb : volume.real U ≤ h ^ finrank ℝ V * volume.real (closedBall (0 : V) 1) := by
        have h2 : volume.real U ≤ volume.real (closedBall x₀ h) :=
          ENNReal.toReal_mono measure_closedBall_lt_top.ne (measure_mono hUh)
        have hcb_r : volume.real (closedBall x₀ h) =
            h ^ finrank ℝ V * volume.real (closedBall (0 : V) 1) := by
          simp only [Measure.real, Measure.addHaar_closedBall' volume x₀ hh.le,
            ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hh.le _)]
        exact h2.trans_eq hcb_r
      have hvol_le : (volume.real U) ^ (1 - (p⁻¹).toReal) ≤
          ω_max * h ^ ((finrank ℝ V : ℝ) * (1 - (p⁻¹).toReal)) := by
        calc (volume.real U) ^ (1 - (p⁻¹).toReal)
            ≤ (h ^ finrank ℝ V * volume.real (closedBall (0 : V) 1)) ^ (1 - (p⁻¹).toReal) :=
              Real.rpow_le_rpow measureReal_nonneg hU_cb hexp0
          _ = h ^ ((finrank ℝ V : ℝ) * (1 - (p⁻¹).toReal)) *
                (volume.real (closedBall (0 : V) 1)) ^ (1 - (p⁻¹).toReal) := by
              rw [Real.mul_rpow (pow_nonneg hh.le _) measureReal_nonneg, ← Real.rpow_natCast h,
                ← Real.rpow_mul hh.le]
          _ ≤ h ^ ((finrank ℝ V : ℝ) * (1 - (p⁻¹).toReal)) * ω_max := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hh.le _)
              calc (volume.real (closedBall (0 : V) 1)) ^ (1 - (p⁻¹).toReal)
                  ≤ ω_max ^ (1 - (p⁻¹).toReal) :=
                    Real.rpow_le_rpow measureReal_nonneg (le_max_right _ _) hexp0
                _ ≤ ω_max ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_max_left 1 _) hexp1
                _ = ω_max := Real.rpow_one _
          _ = ω_max * h ^ ((finrank ℝ V : ℝ) * (1 - (p⁻¹).toReal)) := mul_comm _ _
      calc lpNorm η 1 (volume.restrict U)
          ≤ lpNorm η p (volume.restrict U) * (volume.real U) ^ (1 - (p⁻¹).toReal) := hto
        _ ≤ lpNorm η p (volume.restrict U) *
              (ω_max * h ^ ((finrank ℝ V : ℝ) * (1 - (p⁻¹).toReal))) :=
            mul_le_mul_of_nonneg_left hvol_le (by rw [lpNorm]; exact ENNReal.toReal_nonneg)
        _ = ω_max * h ^ ((finrank ℝ V : ℝ) * (1 - (p⁻¹).toReal)) *
              lpNorm η p (volume.restrict U) := by ring
    have hcomb : S * S ≤
        (C_tot * h ^ ((finrank ℝ V : ℝ) * (2⁻¹ - (p⁻¹).toReal)) *
          lpNorm η p (volume.restrict U)) * S := by
      calc S * S = S ^ 2 := (sq S).symm
        _ = formL2Inner U k η πη := hS_sq
        _ ≤ N_k * M_π * ∫ x in U, ‖η x‖ := hinner_le
        _ ≤ N_k * M_π *
              (ω_max * h ^ ((finrank ℝ V : ℝ) * (1 - (p⁻¹).toReal)) *
                lpNorm η p (volume.restrict U)) :=
            mul_le_mul_of_nonneg_left hL1_le (by positivity)
        _ = C_tot *
              (h ^ (-(finrank ℝ V : ℝ) / 2 - ((0 : ℕ) : ℝ)) *
                h ^ ((finrank ℝ V : ℝ) * (1 - (p⁻¹).toReal))) *
              lpNorm η p (volume.restrict U) * S := by
            simp only [M_π, C_tot]; ring
        _ = (C_tot * h ^ ((finrank ℝ V : ℝ) * (2⁻¹ - (p⁻¹).toReal)) *
              lpNorm η p (volume.restrict U)) * S := by
            rw [← Real.rpow_add hh]
            have hexp_id : -(finrank ℝ V : ℝ) / 2 - ((0 : ℕ) : ℝ) +
                (finrank ℝ V : ℝ) * (1 - (p⁻¹).toReal) =
                (finrank ℝ V : ℝ) * (2⁻¹ - (p⁻¹).toReal) := by
              rw [Nat.cast_zero]; ring
            rw [hexp_id]
    exact le_of_mul_le_mul_right hcomb hS_pos

/-- **Chunky star-shaped `$L^p \to L^2$` duality bound for `formL2Proj`** for ALL dimensions
`d = finrank ℝ V ≥ 0` and all `1 ≤ p ≤ ∞`, using `h = diam U`. -/
theorem exists_formL2Proj_l2_le_lpNorm_of_chunky {θ : ℝ} (hθ : 0 < θ) (r k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (U : Opens V), IsChunkyStarShaped θ U →
      ∀ {X : Submodule ℝ (DiffForm V k)}, X ≤ polyForm V r k →
      ∀ (hAdm : IsL2Admissible (U : Set V) X) {η : DiffForm V k},
        MemLp η p (volume.restrict (U : Set V)) →
        (∀ μ ∈ X, IntegrableOn (fun x ↦ alternatingFormInner V k (η x) (μ x)) (U : Set V) volume) ∧
        Real.sqrt (formL2Inner (U : Set V) k (formL2Proj (U : Set V) hAdm η : DiffForm V k)
          (formL2Proj (U : Set V) hAdm η : DiffForm V k)) ≤
          C * (diam (U : Set V)) ^ ((finrank ℝ V : ℝ) * (2⁻¹ - (p⁻¹).toReal)) *
            lpNorm η p (volume.restrict (U : Set V)) := by
  obtain ⟨C, hC, hproj⟩ := exists_formL2Proj_l2_le_lpNorm (V := V) hθ r k
  rcases Nat.eq_zero_or_pos (finrank ℝ V) with hd0 | hd_pos
  · refine ⟨C, hC, fun p _ U hU {X} hXsub hAdm {η} hη ↦ ?_⟩
    have hsub : Subsingleton V := Module.finrank_zero_iff.mp hd0
    have hU_univ : (U : Set V) = univ := Subsingleton.eq_univ_of_nonempty hU.nonempty
    have hBU : ball (0 : V) (θ / 2) ⊆ (U : Set V) := by rw [hU_univ]; exact subset_univ _
    have hUh : (U : Set V) ⊆ closedBall (0 : V) 1 := fun x _ ↦ by
      rw [Subsingleton.elim x 0]; exact mem_closedBall_self zero_le_one
    obtain ⟨hint, hbound⟩ := hproj p (0 : V) (R := θ / 2) (h := 1) one_pos (by linarith)
      U.isOpen.measurableSet hBU hUh hXsub hAdm hη
    refine ⟨hint, ?_⟩
    simpa only [hd0, Nat.cast_zero, zero_mul, Real.rpow_zero] using hbound
  · refine ⟨C, hC, fun p _ U hU {X} hXsub hAdm {η} hη ↦ ?_⟩
    have hh : 0 < diam (U : Set V) := hU.diam_pos hd_pos
    obtain ⟨x₀, hBU, -⟩ := hU.exists_ball_starConvex hd_pos
    have hx₀U : x₀ ∈ (U : Set V) := hBU (mem_ball_self (by positivity))
    have hUh : (U : Set V) ⊆ closedBall x₀ (diam (U : Set V)) := fun x hx ↦
      mem_closedBall.mpr (dist_le_diam_of_mem hU.isBounded hx hx₀U)
    exact hproj p x₀ hh (by linarith) U.isOpen.measurableSet hBU hUh hXsub hAdm hη

end InverseInequalities

end ExteriorCalculus
