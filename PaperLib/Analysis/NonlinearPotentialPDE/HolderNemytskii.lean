/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.BallHolderSpace

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nemytskii Operators and Strict Fréchet Differentiability in `HolderSpace`

Defines pointwise linear evaluation `holderApplyCLM` and nonlinear Nemytskii composition
`nemytskiiHolder` on `HolderSpace α X Y` for a compact metric space `X`, and proves strict
Fréchet differentiability `hasStrictFDerivAt_nemytskiiHolder` for `C³` maps on open sets.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal

namespace TauCeti.PDE

section NemytskiiHolder

theorem holderWith_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C r : ℝ≥0} {f : X → Y} (h : ∀ x y, dist (f x) (f y) ≤ (C : ℝ) * dist x y ^ (r : ℝ)) :
    HolderWith C r f := fun x y => by
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h x y)

variable {X Y : Type*} [MetricSpace X] [CompactSpace X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {α : ℝ≥0}

/-- Pointwise evaluation of a `HolderSpace α X (Y →L[ℝ] ℝ)` field on a `HolderSpace α X Y`
field as a continuous linear map `HolderSpace α X Y →L[ℝ] HolderSpace α X ℝ`. -/
def holderApplyCLM (a : HolderSpace α X (Y →L[ℝ] ℝ)) :
    HolderSpace α X Y →L[ℝ] HolderSpace α X ℝ := by
  have hhol : ∀ h : HolderSpace α X Y,
      HolderWith (‖a‖₊ * ‖h‖₊ + ‖a‖₊ * ‖h‖₊) α (fun x : X => a x (h x)) := fun h => by
    refine holderWith_of_dist_le fun x y => ?_
    rw [dist_eq_norm, Real.norm_eq_abs]
    have h1 : |a x (h x) - a y (h y)| ≤ ‖a x - a y‖ * ‖h x‖ + ‖a y‖ * ‖h x - h y‖ := by
      have hsplit : a x (h x) - a y (h y) = (a x - a y) (h x) + a y (h x - h y) := by
        simp [map_sub]
      rw [hsplit, ← Real.norm_eq_abs]
      exact (norm_add_le _ _).trans (add_le_add
        (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _))
    have ha_hol : ‖a x - a y‖ ≤ ‖a‖ * dist x y ^ (α : ℝ) := by
      simpa [dist_eq_norm] using a.holderWith_nnnorm.dist_le x y
    have hh_hol : ‖h x - h y‖ ≤ ‖h‖ * dist x y ^ (α : ℝ) := by
      simpa [dist_eq_norm] using h.holderWith_nnnorm.dist_le x y
    have hmul1 : ‖a x - a y‖ * ‖h x‖ ≤ (‖a‖ * ‖h‖) * dist x y ^ (α : ℝ) := by
      calc ‖a x - a y‖ * ‖h x‖
          ≤ (‖a‖ * dist x y ^ (α : ℝ)) * ‖h‖ :=
            mul_le_mul ha_hol (HolderSpace.norm_apply_le h x) (norm_nonneg _) (by positivity)
        _ = (‖a‖ * ‖h‖) * dist x y ^ (α : ℝ) := by ring
    have hmul2 : ‖a y‖ * ‖h x - h y‖ ≤ (‖a‖ * ‖h‖) * dist x y ^ (α : ℝ) := by
      calc ‖a y‖ * ‖h x - h y‖
          ≤ ‖a‖ * (‖h‖ * dist x y ^ (α : ℝ)) :=
            mul_le_mul (HolderSpace.norm_apply_le a y) hh_hol (norm_nonneg _) (norm_nonneg _)
        _ = (‖a‖ * ‖h‖) * dist x y ^ (α : ℝ) := by ring
    have hcoe : ((‖a‖₊ * ‖h‖₊ + ‖a‖₊ * ‖h‖₊ : ℝ≥0) : ℝ) = ‖a‖ * ‖h‖ + ‖a‖ * ‖h‖ := by
      push_cast; rfl
    rw [hcoe, add_mul]; linarith
  have hcont : ∀ h : HolderSpace α X Y, Continuous (fun x : X => a x (h x)) := fun h =>
    a.continuous.clm_apply h.continuous
  let mk : HolderSpace α X Y → HolderSpace α X ℝ := fun h =>
    HolderSpace.ofBoundedContinuousFunction
      (BoundedContinuousFunction.mkOfCompact ⟨fun x => a x (h x), hcont h⟩) ⟨_, hhol h⟩
  have hmk : ∀ (h : HolderSpace α X Y) (x : X), mk h x = a x (h x) := fun h x =>
    HolderSpace.ofBoundedContinuousFunction_apply _ _ x
  let L : HolderSpace α X Y →ₗ[ℝ] HolderSpace α X ℝ :=
    { toFun := mk
      map_add' := fun h₁ h₂ => HolderSpace.ext fun x => by
        rw [hmk, HolderSpace.add_apply, HolderSpace.add_apply, hmk, hmk, map_add]
      map_smul' := fun c h => HolderSpace.ext fun x => by
        rw [hmk, RingHom.id_apply, HolderSpace.smul_apply, HolderSpace.smul_apply, hmk, map_smul] }
  refine L.mkContinuous (3 * ‖a‖) fun h => ?_
  refine (HolderSpace.norm_le_of_norm_le_of_holderWith (M := ‖a‖ * ‖h‖)
    (K := ‖a‖₊ * ‖h‖₊ + ‖a‖₊ * ‖h‖₊) (by positivity) (fun x => ?_) ?_).trans ?_
  · rw [show L h x = a x (h x) from hmk h x]
    exact (ContinuousLinearMap.le_opNorm (a x) (h x)).trans
      (mul_le_mul (HolderSpace.norm_apply_le a x) (HolderSpace.norm_apply_le h x)
        (norm_nonneg _) (norm_nonneg _))
  · refine holderWith_of_dist_le fun x y => ?_
    rw [show L h x = a x (h x) from hmk h x, show L h y = a y (h y) from hmk h y]
    exact (hhol h).dist_le x y
  · push_cast; linarith

@[simp] theorem holderApplyCLM_apply (a : HolderSpace α X (Y →L[ℝ] ℝ))
    (h : HolderSpace α X Y) (x : X) :
    holderApplyCLM a h x = a x (h x) := by
  simp only [holderApplyCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact HolderSpace.ofBoundedContinuousFunction_apply _ _ x

/-- Nemytskii composition operator `f ↦ G ∘ f` on `HolderSpace α X Y`, returning `0` whenever
`G ∘ f` is not continuous and `α`-Hölder. -/
def nemytskiiHolder (G : Y → ℝ) (f : HolderSpace α X Y) : HolderSpace α X ℝ := by
  classical
  exact if h : Continuous (fun x => G (f x)) ∧ MemHolder α (fun x => G (f x)) then
    HolderSpace.ofBoundedContinuousFunction
      (BoundedContinuousFunction.mkOfCompact ⟨fun x => G (f x), h.1⟩) h.2
  else 0

theorem nemytskiiHolder_apply_of_memHolder {G : Y → ℝ} {f : HolderSpace α X Y}
    (hcont : Continuous (fun x => G (f x))) (hhol : MemHolder α (fun x => G (f x))) (x : X) :
    nemytskiiHolder G f x = G (f x) := by
  classical
  unfold nemytskiiHolder
  split_ifs with h
  · exact HolderSpace.ofBoundedContinuousFunction_apply _ _ x
  · exact absurd ⟨hcont, hhol⟩ h

theorem exists_compact_tube_subset [Nonempty X] [ProperSpace Y] {U : Set Y} (hU : IsOpen U)
    {f₀ : HolderSpace α X Y} (hf₀ : ∀ x : X, f₀ x ∈ U) :
    ∃ (δ : ℝ) (K : Set Y), 0 < δ ∧ IsCompact K ∧ K ⊆ U ∧
      ∀ x : X, closedBall (f₀ x) δ ⊆ K := by
  have hr : ∀ x : X, ∃ r : ℝ, 0 < r ∧ closedBall (f₀ x) (3 * r) ⊆ U := fun x => by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU (f₀ x) (hf₀ x)
    refine ⟨ε / 4, by positivity, fun y hy => hball ?_⟩
    rw [mem_ball]
    exact (mem_closedBall.1 hy).trans_lt (by linarith)
  choose r hr_pos hr_sub using hr
  have hcov : (univ : Set X) ⊆ ⋃ x : X, f₀ ⁻¹' ball (f₀ x) (r x) := fun x _ =>
    mem_iUnion.2 ⟨x, by simp [mem_ball, hr_pos x]⟩
  obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun x => f₀ ⁻¹' ball (f₀ x) (r x))
    (fun x => isOpen_ball.preimage f₀.continuous) hcov
  have hs_ne : s.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have hx₀ := hs_cov (mem_univ x₀)
    simp only [mem_iUnion] at hx₀
    obtain ⟨x, hx, _⟩ := hx₀
    exact ⟨x, hx⟩
  set δ : ℝ := (s.image r).min' (hs_ne.image r)
  have hδ_pos : 0 < δ := by
    obtain ⟨x, hx, hrx⟩ := Finset.mem_image.1 (Finset.min'_mem (s.image r) (hs_ne.image r))
    dsimp only [δ]; rw [← hrx]; exact hr_pos x
  have hδ_le : ∀ x ∈ s, δ ≤ r x := fun x hx => Finset.min'_le _ _ (Finset.mem_image_of_mem r hx)
  let K : Set Y := ⋃ x ∈ s, closedBall (f₀ x) (2 * r x)
  have hK_comp : IsCompact K := s.isCompact_biUnion fun x _ => isCompact_closedBall _ _
  have hK_sub : K ⊆ U := iUnion₂_subset fun x _ y hy =>
    hr_sub x (closedBall_subset_closedBall (by linarith [hr_pos x]) hy)
  refine ⟨δ, K, hδ_pos, hK_comp, hK_sub, fun x y hy => ?_⟩
  have hx_mem := hs_cov (mem_univ x)
  simp only [mem_iUnion, mem_preimage, mem_ball] at hx_mem
  obtain ⟨xi, hxi, hdist⟩ := hx_mem
  refine mem_biUnion hxi ?_
  rw [mem_closedBall] at hy ⊢
  calc dist y (f₀ xi) ≤ dist y (f₀ x) + dist (f₀ x) (f₀ xi) := dist_triangle _ _ _
    _ ≤ δ + r xi := add_le_add hy hdist.le
    _ ≤ 2 * r xi := by linarith [hδ_le xi hxi]

private theorem norm_sub_le_of_convex_ball_fderiv {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {F : Y → Z} {U K : Set Y} {M : ℝ} (hU : IsOpen U) (hK : K ⊆ U)
    (hF : DifferentiableOn ℝ F U) (hM : ∀ z ∈ K, ‖_root_.fderiv ℝ F z‖ ≤ M)
    {c p q : Y} {r : ℝ} (hball : closedBall c r ⊆ K)
    (hp : p ∈ closedBall c r) (hq : q ∈ closedBall c r) :
    ‖F p - F q‖ ≤ M * ‖p - q‖ := by
  have hconv : Convex ℝ (closedBall c r) := convex_closedBall c r
  have hdiff : ∀ z ∈ closedBall c r, HasFDerivWithinAt F (_root_.fderiv ℝ F z) (closedBall c r) z :=
    fun z hz => (hF.differentiableAt (hU.mem_nhds (hK (hball hz)))).hasFDerivAt.hasFDerivWithinAt
  have hbd : ∀ z ∈ closedBall c r, ‖_root_.fderiv ℝ F z‖ ≤ M := fun z hz => hM z (hball hz)
  exact hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff hbd hq hp

private theorem sub_eq_intervalIntegral_fderiv {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [CompleteSpace Z] {F : Y → Z} {U K : Set Y} (hU : IsOpen U) (hK : K ⊆ U)
    (hF : ContDiffOn ℝ 1 F U) {c p q : Y} {r : ℝ} (hball : closedBall c r ⊆ K)
    (hp : p ∈ closedBall c r) (hq : q ∈ closedBall c r) :
    F p - F q = ∫ t in (0 : ℝ)..1, _root_.fderiv ℝ F (q + t • (p - q)) (p - q) := by
  let γ : ℝ → Y := fun t => q + t • (p - q)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closedBall c r := fun t ht => by
    have hEq : γ t = (1 - t) • q + t • p := by simp only [γ]; module
    rw [hEq]
    exact convex_closedBall c r hq hp (by linarith [ht.2]) ht.1 (by ring)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (F ∘ γ) (_root_.fderiv ℝ F (γ t) (p - q)) t := fun t ht => by
    rw [uIcc_of_le zero_le_one] at ht
    have h1 : HasDerivAt γ (p - q) t := by
      have hsm := (hasDerivAt_id t).smul_const (p - q)
      rw [one_smul] at hsm
      exact hsm.const_add q
    exact ((hF.contDiffAt (hU.mem_nhds (hK (hball (hγ_mem t ht))))).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt t h1
  have hint : IntervalIntegrable (fun t => _root_.fderiv ℝ F (γ t) (p - q)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hfd_cont : ContinuousOn (_root_.fderiv ℝ F) U := hF.continuousOn_fderiv_of_isOpen hU le_rfl
    exact ((hfd_cont.comp hγ_cont.continuousOn fun t ht =>
      hK (hball (hγ_mem t ht))).clm_apply continuousOn_const)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simpa [γ] using hftc.symm

omit [CompactSpace X] in
theorem memHolder_comp_of_tube {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : Y → Z} {U K : Set Y} {δ : ℝ} {f₀ f : HolderSpace α X Y}
    (hU : IsOpen U) (hK_comp : IsCompact K) (hK_sub : K ⊆ U) (hδ : 0 < δ)
    (htube : ∀ x : X, closedBall (f₀ x) δ ⊆ K)
    (hF : ContDiffOn ℝ 1 F U) (hf : ∀ x : X, ‖f x - f₀ x‖ ≤ δ / 2) :
    Continuous (fun x => F (f x)) ∧ MemHolder α (fun x => F (f x)) := by
  have hf_mem : ∀ x : X, f x ∈ K := fun x =>
    htube x (by rw [mem_closedBall, dist_eq_norm]; exact (hf x).trans (by linarith))
  have hcont : Continuous (fun x => F (f x)) :=
    (hF.continuousOn.mono hK_sub).comp_continuous f.continuous hf_mem
  obtain ⟨M₀, hM₀⟩ := hK_comp.exists_bound_of_continuousOn (hF.continuousOn.mono hK_sub)
  obtain ⟨M₁, hM₁⟩ := hK_comp.exists_bound_of_continuousOn
    ((hF.continuousOn_fderiv_of_isOpen hU le_rfl).mono hK_sub)
  set C₀ : ℝ := max M₀ 0
  set C₁ : ℝ := max M₁ 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  have hC₁ : 0 ≤ C₁ := le_max_right _ _
  set L : ℝ := max C₁ (4 * C₀ / δ)
  have hL : 0 ≤ L := hC₁.trans (le_max_left _ _)
  have hlip : ∀ x y : X, ‖F (f x) - F (f y)‖ ≤ L * ‖f x - f y‖ := fun x y => by
    by_cases hxy : ‖f x - f y‖ ≤ δ / 2
    · have hfx : f x ∈ closedBall (f₀ x) δ := by
        rw [mem_closedBall, dist_eq_norm]; exact (hf x).trans (by linarith)
      have hfy : f y ∈ closedBall (f₀ x) δ := by
        rw [mem_closedBall, dist_eq_norm]
        have htri : ‖f y - f₀ x‖ ≤ ‖f y - f x‖ + ‖f x - f₀ x‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (f y - f x) (f x - f₀ x)
        rw [norm_sub_rev (f y) (f x)] at htri
        linarith [hf x]
      have hmv := norm_sub_le_of_convex_ball_fderiv hU hK_sub (hF.differentiableOn one_ne_zero)
        (fun z hz => (hM₁ z hz).trans (le_max_left M₁ 0)) (htube x) hfx hfy
      exact hmv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · have hgt : δ / 2 < ‖f x - f y‖ := not_le.1 hxy
      have htri : ‖F (f x) - F (f y)‖ ≤ 2 * C₀ := by
        calc ‖F (f x) - F (f y)‖ ≤ ‖F (f x)‖ + ‖F (f y)‖ := norm_sub_le _ _
          _ ≤ C₀ + C₀ := add_le_add ((hM₀ _ (hf_mem x)).trans (le_max_left _ _))
              ((hM₀ _ (hf_mem y)).trans (le_max_left _ _))
          _ = 2 * C₀ := by ring
      have h1 : 2 * C₀ ≤ (4 * C₀ / δ) * ‖f x - f y‖ := by
        have h2 : 1 ≤ (2 / δ) * ‖f x - f y‖ := by
          rw [div_mul_eq_mul_div, one_le_div hδ]; linarith
        calc 2 * C₀ = (2 * C₀) * 1 := (mul_one _).symm
          _ ≤ (2 * C₀) * ((2 / δ) * ‖f x - f y‖) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (4 * C₀ / δ) * ‖f x - f y‖ := by ring
      exact htri.trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  refine ⟨hcont, (L * ‖f‖).toNNReal, holderWith_of_dist_le fun x y => ?_⟩
  rw [dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  have hf_hol : ‖f x - f y‖ ≤ ‖f‖ * dist x y ^ (α : ℝ) := by
    simpa [dist_eq_norm] using f.holderWith_nnnorm.dist_le x y
  calc ‖F (f x) - F (f y)‖ ≤ L * ‖f x - f y‖ := hlip x y
    _ ≤ L * (‖f‖ * dist x y ^ (α : ℝ)) := mul_le_mul_of_nonneg_left hf_hol hL
    _ = (L * ‖f‖) * dist x y ^ (α : ℝ) := by ring

/-- **Strict Fréchet differentiability of smooth Nemytskii operators on `HolderSpace`.**
If `G ∈ C³(U, ℝ)` on an open set `U ⊆ Y` and `f₀ ∈ HolderSpace α X Y` maps compact `X` into `U`,
then `nemytskiiHolder G` has strict Fréchet derivative `h ↦ (x ↦ fderiv ℝ G (f₀ x) (h x))`
at `f₀`. -/
theorem hasStrictFDerivAt_nemytskiiHolder [Nonempty X] [ProperSpace Y] {U : Set Y} {G : Y → ℝ}
    {f₀ : HolderSpace α X Y}
    (hU : IsOpen U) (hG : ContDiffOn ℝ 3 G U) (hf₀ : ∀ x : X, f₀ x ∈ U) :
    ∃ (DG₀ : HolderSpace α X (Y →L[ℝ] ℝ)),
      (∀ x : X, DG₀ x = _root_.fderiv ℝ G (f₀ x)) ∧
      HasStrictFDerivAt (nemytskiiHolder G) (holderApplyCLM DG₀) f₀ := by
  obtain ⟨δ, K, hδ, hK_comp, hK_sub, htube⟩ := exists_compact_tube_subset hU hf₀
  have hG1 : ContDiffOn ℝ 1 G U := hG.of_le (by norm_num)
  have hDG_c2 : ContDiffOn ℝ 2 (_root_.fderiv ℝ G) U :=
    hG.fderiv_of_isOpen hU (m := 2) (by norm_num)
  have hDG_c1 : ContDiffOn ℝ 1 (_root_.fderiv ℝ G) U := hDG_c2.of_le (by norm_num)
  have hD2G_c1 : ContDiffOn ℝ 1 (_root_.fderiv ℝ (_root_.fderiv ℝ G)) U :=
    hDG_c2.fderiv_of_isOpen hU (m := 1) le_rfl
  obtain ⟨hDG0_cont, hDG0_hol⟩ := memHolder_comp_of_tube (f₀ := f₀) (f := f₀)
    hU hK_comp hK_sub hδ htube hDG_c1 (fun x => by simp; linarith)
  let DG₀ : HolderSpace α X (Y →L[ℝ] ℝ) := HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact ⟨fun x => _root_.fderiv ℝ G (f₀ x), hDG0_cont⟩)
    hDG0_hol
  have hDG0_eq : ∀ x : X, DG₀ x = _root_.fderiv ℝ G (f₀ x) := fun x =>
    HolderSpace.ofBoundedContinuousFunction_apply _ _ x
  refine ⟨DG₀, hDG0_eq, ?_⟩
  -- Bounds on D²G and D³G on compact K
  obtain ⟨M₂', hM₂'⟩ := hK_comp.exists_bound_of_continuousOn (hD2G_c1.continuousOn.mono hK_sub)
  obtain ⟨M₃', hM₃'⟩ := hK_comp.exists_bound_of_continuousOn
    ((hD2G_c1.continuousOn_fderiv_of_isOpen hU le_rfl).mono hK_sub)
  set M₂ : ℝ := max M₂' 0
  set M₃ : ℝ := max M₃' 0
  have hM₂ : 0 ≤ M₂ := le_max_right _ _
  have hM₃ : 0 ≤ M₃ := le_max_right _ _
  have hD2G_bd : ∀ z ∈ K, ‖_root_.fderiv ℝ (_root_.fderiv ℝ G) z‖ ≤ M₂ := fun z hz =>
    (hM₂' z hz).trans (le_max_left _ _)
  have hD3G_bd : ∀ z ∈ K, ‖_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ G)) z‖ ≤ M₃ :=
    fun z hz => (hM₃' z hz).trans (le_max_left _ _)
  set C₁ : ℝ := max (8 * M₂ * ‖f₀‖ / δ) (M₃ * (‖f₀‖ + δ) + 2 * M₂)
  have hC₁ : 0 ≤ C₁ := (by positivity : 0 ≤ M₃ * (‖f₀‖ + δ) + 2 * M₂).trans (le_max_right _ _)
  set C_tot : ℝ := C₁ + 2 * M₂
  have hC_tot : 0 ≤ C_tot := by positivity
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  set ρ : ℝ := min (δ / 4) (ε / (C_tot + 1))
  have hρ : 0 < ρ := lt_min (by positivity) (div_pos hε (by linarith))
  have hρ_le_δ : ρ ≤ δ / 4 := min_le_left _ _
  have hρ_eps : C_tot * ρ ≤ ε := by
    have h1 : ρ ≤ ε / (C_tot + 1) := min_le_right _ _
    have h2 : C_tot * (ε / (C_tot + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith : (0 : ℝ) < C_tot + 1)]; nlinarith
    exact (mul_le_mul_of_nonneg_left h1 hC_tot).trans h2
  rw [nhds_prod_eq, Filter.eventually_prod_iff]
  refine ⟨fun f₁ => f₁ ∈ ball f₀ ρ, Metric.ball_mem_nhds f₀ hρ,
    fun f₂ => f₂ ∈ ball f₀ ρ, Metric.ball_mem_nhds f₀ hρ, fun {f₁} hf₁ {f₂} hf₂ => ?_⟩
  have hf₁_dist : ‖f₁ - f₀‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hf₁
  have hf₂_dist : ‖f₂ - f₀‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hf₂
  have hf₁_pt : ∀ x : X, ‖f₁ x - f₀ x‖ ≤ δ / 2 := fun x =>
    (HolderSpace.norm_apply_le (f₁ - f₀) x).trans (by linarith [hf₁_dist, hρ_le_δ])
  have hf₂_pt : ∀ x : X, ‖f₂ x - f₀ x‖ ≤ δ / 2 := fun x =>
    (HolderSpace.norm_apply_le (f₂ - f₀) x).trans (by linarith [hf₂_dist, hρ_le_δ])
  obtain ⟨hGf1_c, hGf1_h⟩ := memHolder_comp_of_tube hU hK_comp hK_sub hδ htube hG1 hf₁_pt
  obtain ⟨hGf2_c, hGf2_h⟩ := memHolder_comp_of_tube hU hK_comp hK_sub hδ htube hG1 hf₂_pt
  set h : HolderSpace α X Y := f₁ - f₂
  set R : HolderSpace α X ℝ :=
    nemytskiiHolder G f₁ - nemytskiiHolder G f₂ - holderApplyCLM DG₀ h
  -- Integral representation R x = (D x) (h x)
  let z : X → ℝ → Y := fun x t => f₂ x + t • h x
  let φ : X → ℝ → (Y →L[ℝ] ℝ) := fun x t => _root_.fderiv ℝ G (z x t) - _root_.fderiv ℝ G (f₀ x)
  let D : X → (Y →L[ℝ] ℝ) := fun x => ∫ t in (0 : ℝ)..1, φ x t
  have hz_mem : ∀ (x : X) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → ‖z x t - f₀ x‖ ≤ ρ := fun x t ht => by
    have hEq : z x t - f₀ x = (1 - t) • (f₂ x - f₀ x) + t • (f₁ x - f₀ x) := by
      simp only [z, h, HolderSpace.sub_apply]; module
    rw [hEq]
    calc ‖(1 - t) • (f₂ x - f₀ x) + t • (f₁ x - f₀ x)‖
        ≤ ‖(1 - t) • (f₂ x - f₀ x)‖ + ‖t • (f₁ x - f₀ x)‖ := norm_add_le _ _
      _ = (1 - t) * ‖f₂ x - f₀ x‖ + t * ‖f₁ x - f₀ x‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]),
            Real.norm_of_nonneg ht.1]
      _ ≤ (1 - t) * ρ + t * ρ := add_le_add
          (mul_le_mul_of_nonneg_left ((HolderSpace.norm_apply_le (f₂ - f₀) x).trans hf₂_dist.le)
            (by linarith [ht.2]))
          (mul_le_mul_of_nonneg_left ((HolderSpace.norm_apply_le (f₁ - f₀) x).trans hf₁_dist.le)
            ht.1)
      _ = ρ := by ring
  have hφ_int : ∀ x : X, IntervalIntegrable (φ x) volume 0 1 := fun x => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    have hz_c : Continuous (z x) := continuous_const.add (continuous_id.smul continuous_const)
    exact ((hDG_c1.continuousOn.comp hz_c.continuousOn fun t ht =>
      hK_sub (htube x (by rw [mem_closedBall, dist_eq_norm]; linarith [hz_mem x t ht]))).sub
      continuousOn_const)
  have hR_eq : ∀ x : X, R x = D x (h x) := fun x => by
    have hRx : R x = G (f₁ x) - G (f₂ x) - _root_.fderiv ℝ G (f₀ x) (h x) := by
      simp only [R, HolderSpace.sub_apply, holderApplyCLM_apply, hDG0_eq,
        nemytskiiHolder_apply_of_memHolder hGf1_c hGf1_h,
        nemytskiiHolder_apply_of_memHolder hGf2_c hGf2_h]
    have hftc := sub_eq_intervalIntegral_fderiv hU hK_sub hG1 (htube x)
      (by rw [mem_closedBall, dist_eq_norm]; linarith [hf₁_pt x])
      (by rw [mem_closedBall, dist_eq_norm]; linarith [hf₂_pt x])
    have hcomm := (ContinuousLinearMap.apply ℝ ℝ (h x)).intervalIntegral_comp_comm (hφ_int x)
    have hconst : ∫ _t in (0 : ℝ)..1, _root_.fderiv ℝ G (f₀ x) (h x) =
        _root_.fderiv ℝ G (f₀ x) (h x) := by simp
    rw [hRx, hftc]
    change (∫ t in (0 : ℝ)..1, _root_.fderiv ℝ G (z x t) (h x)) - _root_.fderiv ℝ G (f₀ x) (h x) =
      (ContinuousLinearMap.apply ℝ ℝ (h x)) (∫ t in (0 : ℝ)..1, φ x t)
    rw [← hcomm, ← hconst, ← intervalIntegral.integral_sub]
    · rfl
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      have hz_c : Continuous (z x) := continuous_const.add (continuous_id.smul continuous_const)
      exact (ContinuousLinearMap.apply ℝ ℝ (h x)).continuous.comp_continuousOn
        (hDG_c1.continuousOn.comp hz_c.continuousOn fun t ht =>
          hK_sub (htube x (by rw [mem_closedBall, dist_eq_norm]; linarith [hz_mem x t ht])))
    · exact intervalIntegrable_const
  -- Uniform bound ‖φ x t‖ ≤ M₂ * ρ and ‖D x‖ ≤ M₂ * ρ
  have hφ_bd : ∀ (x : X) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → ‖φ x t‖ ≤ M₂ * ρ := fun x t ht => by
    have hmv := norm_sub_le_of_convex_ball_fderiv hU hK_sub (hDG_c1.differentiableOn one_ne_zero)
      hD2G_bd (htube x)
      (by rw [mem_closedBall, dist_eq_norm]; linarith [hz_mem x t ht])
      (mem_closedBall_self hδ.le)
    exact hmv.trans (mul_le_mul_of_nonneg_left (hz_mem x t ht) hM₂)
  have hD_bd : ∀ x : X, ‖D x‖ ≤ M₂ * ρ := fun x => by
    simpa only [sub_zero, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := M₂ * ρ) fun t ht => by
          rw [Set.uIoc_of_le zero_le_one] at ht
          exact hφ_bd x t ⟨ht.1.le, ht.2⟩
  -- Hölder bound ‖φ x t - φ y t‖ ≤ C₁ * ρ * dist x y ^ α and ‖D x - D y‖ ≤ C₁ * ρ * dist x y ^ α
  have hφ_hol : ∀ (x y : X) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      ‖φ x t - φ y t‖ ≤ C₁ * ρ * dist x y ^ (α : ℝ) := fun x y t ht => by
    by_cases hfar : δ / 4 < ‖f₀ x - f₀ y‖
    · have hf0_hol : ‖f₀ x - f₀ y‖ ≤ ‖f₀‖ * dist x y ^ (α : ℝ) := by
        simpa [dist_eq_norm] using f₀.holderWith_nnnorm.dist_le x y
      have h1 : 1 ≤ (4 * ‖f₀‖ / δ) * dist x y ^ (α : ℝ) := by
        rw [div_mul_eq_mul_div, one_le_div hδ]; linarith
      calc ‖φ x t - φ y t‖ ≤ ‖φ x t‖ + ‖φ y t‖ := norm_sub_le _ _
        _ ≤ M₂ * ρ + M₂ * ρ := add_le_add (hφ_bd x t ht) (hφ_bd y t ht)
        _ = (2 * M₂ * ρ) * 1 := by ring
        _ ≤ (2 * M₂ * ρ) * ((4 * ‖f₀‖ / δ) * dist x y ^ (α : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (8 * M₂ * ‖f₀‖ / δ) * ρ * dist x y ^ (α : ℝ) := by ring
        _ ≤ C₁ * ρ * dist x y ^ (α : ℝ) := by
            gcongr; exact le_max_left _ _
    · have hclose : ‖f₀ x - f₀ y‖ ≤ δ / 4 := not_lt.1 hfar
      set ux : Y := z x t - f₀ x
      set uy : Y := z y t - f₀ y
      have hux_bd : ‖ux‖ ≤ ρ := hz_mem x t ht
      have huy_bd : ‖uy‖ ≤ ρ := hz_mem y t ht
      have hux_sub : ‖ux - uy‖ ≤ 2 * ρ * dist x y ^ (α : ℝ) := by
        have hEq : ux - uy =
            (1 - t) • ((f₂ - f₀) x - (f₂ - f₀) y) + t • ((f₁ - f₀) x - (f₁ - f₀) y) := by
          simp only [ux, uy, z, h, HolderSpace.sub_apply]; module
        rw [hEq]
        have h2_hol' : ‖(f₂ - f₀) x - (f₂ - f₀) y‖ ≤ ‖f₂ - f₀‖ * dist x y ^ (α : ℝ) := by
          simpa [dist_eq_norm] using (f₂ - f₀).holderWith_nnnorm.dist_le x y
        have h2_hol : ‖(f₂ - f₀) x - (f₂ - f₀) y‖ ≤ ρ * dist x y ^ (α : ℝ) :=
          h2_hol'.trans (mul_le_mul_of_nonneg_right hf₂_dist.le (by positivity))
        have h1_hol' : ‖(f₁ - f₀) x - (f₁ - f₀) y‖ ≤ ‖f₁ - f₀‖ * dist x y ^ (α : ℝ) := by
          simpa [dist_eq_norm] using (f₁ - f₀).holderWith_nnnorm.dist_le x y
        have h1_hol : ‖(f₁ - f₀) x - (f₁ - f₀) y‖ ≤ ρ * dist x y ^ (α : ℝ) :=
          h1_hol'.trans (mul_le_mul_of_nonneg_right hf₁_dist.le (by positivity))
        have hd_nn : 0 ≤ dist x y ^ (α : ℝ) := by positivity
        calc ‖(1 - t) • ((f₂ - f₀) x - (f₂ - f₀) y) + t • ((f₁ - f₀) x - (f₁ - f₀) y)‖
            ≤ (1 - t) * ‖(f₂ - f₀) x - (f₂ - f₀) y‖ + t * ‖(f₁ - f₀) x - (f₁ - f₀) y‖ := by
              refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
              · rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.2])]
              · rw [norm_smul, Real.norm_of_nonneg ht.1]
          _ ≤ (1 - t) * (ρ * dist x y ^ (α : ℝ)) + t * (ρ * dist x y ^ (α : ℝ)) :=
              add_le_add (mul_le_mul_of_nonneg_left h2_hol (by linarith [ht.2]))
                (mul_le_mul_of_nonneg_left h1_hol ht.1)
          _ = ρ * dist x y ^ (α : ℝ) := by ring
          _ ≤ 2 * ρ * dist x y ^ (α : ℝ) := by nlinarith
      have hzx_ball : z x t ∈ closedBall (f₀ x) δ := by
        rw [mem_closedBall, dist_eq_norm]; linarith
      have hfx_ball : f₀ x ∈ closedBall (f₀ x) δ := mem_closedBall_self hδ.le
      have hfy_ball : f₀ y ∈ closedBall (f₀ x) δ := by
        rw [mem_closedBall, dist_eq_norm, norm_sub_rev]; linarith
      have hzy_ball : z y t ∈ closedBall (f₀ x) δ := by
        rw [mem_closedBall, dist_eq_norm]
        have htri : ‖z y t - f₀ x‖ ≤ ‖z y t - f₀ y‖ + ‖f₀ y - f₀ x‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (z y t - f₀ y) (f₀ y - f₀ x)
        rw [norm_sub_rev (f₀ y) (f₀ x)] at htri
        linarith
      have hftc_x := sub_eq_intervalIntegral_fderiv hU hK_sub hDG_c1 (htube x) hzx_ball hfx_ball
      have hftc_y := sub_eq_intervalIntegral_fderiv hU hK_sub hDG_c1 (htube x) hzy_ball hfy_ball
      let px : ℝ → Y := fun s => f₀ x + s • ux
      let py : ℝ → Y := fun s => f₀ y + s • uy
      have hpx_mem : ∀ s ∈ Icc (0 : ℝ) 1, px s ∈ closedBall (f₀ x) δ := fun s hs => by
        have hEq : px s = (1 - s) • f₀ x + s • z x t := by simp only [px, ux]; module
        rw [hEq]; exact convex_closedBall _ _ hfx_ball hzx_ball (by linarith [hs.2]) hs.1 (by ring)
      have hpy_mem : ∀ s ∈ Icc (0 : ℝ) 1, py s ∈ closedBall (f₀ x) δ := fun s hs => by
        have hEq : py s = (1 - s) • f₀ y + s • z y t := by simp only [py, uy]; module
        rw [hEq]; exact convex_closedBall _ _ hfy_ball hzy_ball (by linarith [hs.2]) hs.1 (by ring)
      have hint_x : IntervalIntegrable
          (fun s => _root_.fderiv ℝ (_root_.fderiv ℝ G) (px s) ux) volume 0 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le zero_le_one]
        exact (hD2G_c1.continuousOn.comp
          (continuous_const.add (continuous_id.smul continuous_const)).continuousOn fun s hs =>
            hK_sub (htube x (hpx_mem s hs))).clm_apply continuousOn_const
      have hint_y : IntervalIntegrable
          (fun s => _root_.fderiv ℝ (_root_.fderiv ℝ G) (py s) uy) volume 0 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le zero_le_one]
        exact (hD2G_c1.continuousOn.comp
          (continuous_const.add (continuous_id.smul continuous_const)).continuousOn fun s hs =>
            hK_sub (htube x (hpy_mem s hs))).clm_apply continuousOn_const
      have hdiff_eq : φ x t - φ y t = ∫ s in (0 : ℝ)..1,
          (_root_.fderiv ℝ (_root_.fderiv ℝ G) (px s) ux -
            _root_.fderiv ℝ (_root_.fderiv ℝ G) (py s) uy) := by
        rw [show φ x t = _root_.fderiv ℝ G (z x t) - _root_.fderiv ℝ G (f₀ x) from rfl,
          show φ y t = _root_.fderiv ℝ G (z y t) - _root_.fderiv ℝ G (f₀ y) from rfl,
          hftc_x, hftc_y, ← intervalIntegral.integral_sub hint_x hint_y]
      rw [hdiff_eq]
      have hint_bd : ‖∫ s in (0 : ℝ)..1,
          (_root_.fderiv ℝ (_root_.fderiv ℝ G) (px s) ux -
            _root_.fderiv ℝ (_root_.fderiv ℝ G) (py s) uy)‖ ≤
          (M₃ * (‖f₀‖ + δ) + 2 * M₂) * ρ * dist x y ^ (α : ℝ) := by
        simpa only [sub_zero, abs_one, mul_one] using
          intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
            (C := (M₃ * (‖f₀‖ + δ) + 2 * M₂) * ρ * dist x y ^ (α : ℝ)) fun s hs => by
              rw [Set.uIoc_of_le zero_le_one] at hs
              have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
              have hsplit : _root_.fderiv ℝ (_root_.fderiv ℝ G) (px s) ux -
                  _root_.fderiv ℝ (_root_.fderiv ℝ G) (py s) uy =
                  (_root_.fderiv ℝ (_root_.fderiv ℝ G) (px s) -
                    _root_.fderiv ℝ (_root_.fderiv ℝ G) (py s)) ux +
                  _root_.fderiv ℝ (_root_.fderiv ℝ G) (py s) (ux - uy) := by
                simp [map_sub]
              rw [hsplit]
              have hmv2 := norm_sub_le_of_convex_ball_fderiv hU hK_sub
                (hD2G_c1.differentiableOn one_ne_zero) hD3G_bd (htube x)
                (hpx_mem s hsI) (hpy_mem s hsI)
              have hpxpy : ‖px s - py s‖ ≤ (‖f₀‖ + δ) * dist x y ^ (α : ℝ) := by
                have hEq : px s - py s = (f₀ x - f₀ y) + s • (ux - uy) := by
                  simp only [px, py]; module
                rw [hEq]
                have hf0_hol : ‖f₀ x - f₀ y‖ ≤ ‖f₀‖ * dist x y ^ (α : ℝ) := by
                  simpa [dist_eq_norm] using f₀.holderWith_nnnorm.dist_le x y
                calc ‖(f₀ x - f₀ y) + s • (ux - uy)‖
                    ≤ ‖f₀ x - f₀ y‖ + s * ‖ux - uy‖ := by
                      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
                      rw [norm_smul, Real.norm_of_nonneg hsI.1]
                  _ ≤ ‖f₀‖ * dist x y ^ (α : ℝ) + 1 * (2 * ρ * dist x y ^ (α : ℝ)) :=
                      add_le_add hf0_hol (mul_le_mul hsI.2 hux_sub (norm_nonneg _) zero_le_one)
                  _ = (‖f₀‖ + 2 * ρ) * dist x y ^ (α : ℝ) := by ring
                  _ ≤ (‖f₀‖ + δ) * dist x y ^ (α : ℝ) := by
                      gcongr; linarith
              have ht1 : ‖(_root_.fderiv ℝ (_root_.fderiv ℝ G) (px s) -
                  _root_.fderiv ℝ (_root_.fderiv ℝ G) (py s)) ux‖ ≤
                  M₃ * (‖f₀‖ + δ) * ρ * dist x y ^ (α : ℝ) := by
                calc ‖(_root_.fderiv ℝ (_root_.fderiv ℝ G) (px s) -
                        _root_.fderiv ℝ (_root_.fderiv ℝ G) (py s)) ux‖
                    ≤ ‖_root_.fderiv ℝ (_root_.fderiv ℝ G) (px s) -
                        _root_.fderiv ℝ (_root_.fderiv ℝ G) (py s)‖ * ‖ux‖ :=
                      ContinuousLinearMap.le_opNorm _ _
                  _ ≤ (M₃ * ((‖f₀‖ + δ) * dist x y ^ (α : ℝ))) * ρ :=
                      mul_le_mul (hmv2.trans (mul_le_mul_of_nonneg_left hpxpy hM₃)) hux_bd
                        (norm_nonneg _) (by positivity)
                  _ = M₃ * (‖f₀‖ + δ) * ρ * dist x y ^ (α : ℝ) := by ring
              have ht2 : ‖_root_.fderiv ℝ (_root_.fderiv ℝ G) (py s) (ux - uy)‖ ≤
                  2 * M₂ * ρ * dist x y ^ (α : ℝ) := by
                calc ‖_root_.fderiv ℝ (_root_.fderiv ℝ G) (py s) (ux - uy)‖
                    ≤ ‖_root_.fderiv ℝ (_root_.fderiv ℝ G) (py s)‖ * ‖ux - uy‖ :=
                      ContinuousLinearMap.le_opNorm _ _
                  _ ≤ M₂ * (2 * ρ * dist x y ^ (α : ℝ)) :=
                      mul_le_mul (hD2G_bd _ (htube x (hpy_mem s hsI))) hux_sub
                        (norm_nonneg _) hM₂
                  _ = 2 * M₂ * ρ * dist x y ^ (α : ℝ) := by ring
              exact (norm_add_le _ _).trans (by linarith)
      exact hint_bd.trans (by
        have hle : M₃ * (‖f₀‖ + δ) + 2 * M₂ ≤ C₁ := le_max_right _ _
        gcongr)
  have hD_hol : ∀ x y : X, ‖D x - D y‖ ≤ C₁ * ρ * dist x y ^ (α : ℝ) := fun x y => by
    have hsub : D x - D y = ∫ t in (0 : ℝ)..1, (φ x t - φ y t) :=
      (intervalIntegral.integral_sub (hφ_int x) (hφ_int y)).symm
    rw [hsub]
    simpa only [sub_zero, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := C₁ * ρ * dist x y ^ (α : ℝ)) fun t ht => by
          rw [Set.uIoc_of_le zero_le_one] at ht
          exact hφ_hol x y t ⟨ht.1.le, ht.2⟩
  -- Assemble the HolderSpace norm bound ‖R‖ ≤ C_tot * ρ * ‖h‖ ≤ ε * ‖h‖
  have hR_norm : ‖R‖ ≤ C_tot * ρ * ‖h‖ := by
    refine (HolderSpace.norm_le_of_norm_le_of_holderWith (M := M₂ * ρ * ‖h‖)
      (K := ((C₁ + M₂) * ρ * ‖h‖).toNNReal) (by positivity) (fun x => ?_) ?_).trans ?_
    · rw [hR_eq x]
      exact (ContinuousLinearMap.le_opNorm (D x) (h x)).trans
        (mul_le_mul (hD_bd x) (HolderSpace.norm_apply_le h x) (norm_nonneg _) (by positivity))
    · refine holderWith_of_dist_le fun x y => ?_
      rw [dist_eq_norm, hR_eq x, hR_eq y, Real.coe_toNNReal _ (by positivity)]
      have hsplit : D x (h x) - D y (h y) = (D x - D y) (h x) + D y (h x - h y) := by
        simp [map_sub]
      rw [hsplit]
      have hh_hol : ‖h x - h y‖ ≤ ‖h‖ * dist x y ^ (α : ℝ) := by
        simpa [dist_eq_norm] using h.holderWith_nnnorm.dist_le x y
      have h1 : ‖(D x - D y) (h x)‖ ≤ C₁ * ρ * ‖h‖ * dist x y ^ (α : ℝ) :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          ((mul_le_mul (hD_hol x y) (HolderSpace.norm_apply_le h x) (norm_nonneg _)
            (by positivity)).trans (by ring_nf; rfl))
      have h2 : ‖D y (h x - h y)‖ ≤ M₂ * ρ * ‖h‖ * dist x y ^ (α : ℝ) :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          ((mul_le_mul (hD_bd y) hh_hol (norm_nonneg _) (by positivity)).trans (by ring_nf; rfl))
      exact (norm_add_le _ _).trans (by linarith)
    · rw [Real.coe_toNNReal _ (by positivity)]
      simp only [C_tot]; linarith
  exact hR_norm.trans (mul_le_mul_of_nonneg_right hρ_eps (norm_nonneg _))

end NemytskiiHolder

end TauCeti.PDE
