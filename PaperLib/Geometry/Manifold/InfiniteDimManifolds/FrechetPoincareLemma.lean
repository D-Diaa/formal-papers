/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.InfiniteDimManifolds.FrechetExteriorCartan

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Parametric Fréchet Integrals and the Fréchet Poincaré Lemma

This module develops smoothness and differentiation under the integral sign for parametric
Fréchet-valued interval integrals via local Banach completions, constructs the Fréchet Poincaré
homotopy operator $K_{x_0}$ on convex open subsets of real topological vector spaces, proves the
homotopy identity $d(K_{x_0}\alpha) + K_{x_0}(d\alpha) = \alpha$, and deduces the Fréchet
Poincaré lemma for closed smooth differential forms, proved unconditionally under standard Lean
axioms.

## Main definitions

* `PaperLib.Geometry.Manifold.frechetPoincareHomotopy`: the Fréchet Poincaré homotopy operator
  $K_{x_0} \colon \Omega^{k+1}(U, F) \to \Omega^k(U, F)$ on a convex open set $U$ with
  basepoint $x_0 \in U$.

## Main results

* `PaperLib.Geometry.Manifold.frechetPoincareHomotopy_def`,
  `PaperLib.Geometry.Manifold.frechetPoincareHomotopy_apply`,
  `PaperLib.Geometry.Manifold.frechetPoincareHomotopy_apply_of_notMem`,
  `PaperLib.Geometry.Manifold.frechetPoincareHomotopy_apply_self`: pointwise local-completion,
  Fréchet interval-integral, off-domain, and basepoint characterizations of $K_{x_0}$.
* `PaperLib.Geometry.Manifold.frechetPoincareHomotopy_zero`,
  `PaperLib.Geometry.Manifold.frechetPoincareHomotopy_add`,
  `PaperLib.Geometry.Manifold.frechetPoincareHomotopy_neg`,
  `PaperLib.Geometry.Manifold.frechetPoincareHomotopy_sub`,
  `PaperLib.Geometry.Manifold.frechetPoincareHomotopy_smul`: $\mathbb{R}$-linearity of $K_{x_0}$.
* `PaperLib.Geometry.Manifold.frechetExtDeriv_poincareHomotopy_add_poincareHomotopy_extDeriv`:
  the Fréchet Poincaré homotopy identity $d(K_{x_0}\alpha)_x + K_{x_0}(d\alpha)_x = \alpha_x$ for
  $x \in U$.
* `PaperLib.Geometry.Manifold.exists_frechetExtDeriv_eq_of_convex`: the Fréchet Poincaré lemma
  on convex open sets $U$ in real topological vector spaces with values in a real Fréchet space.

## References

* [J. Lee, *Introduction to Smooth Manifolds*][lee2012] (2012), Springer New York,
  doi:10.1007/978-1-4419-9982-5.
* [A. Schmeding, *An introduction to infinite-dimensional differential geometry*][schmeding2023]
  (2023), Cambridge Studies in Advanced Mathematics 202, xiv+267, ISBN 978-1-316-51488-7, MR4505843.

## Tags

Fréchet space, Poincaré lemma, differential forms, homotopy operator, Bastiani calculus
-/

public section

open Filter MeasureTheory Set Topology
open BastianiDiff
open scoped ContDiff unitInterval BastianiDiff

namespace PaperLib.Geometry.Manifold

/-! ### Local completion separation helper -/

section PrivateHelpers

private theorem eq_of_toLocalCompletion_eq {F : Type*} [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] [hF : IsFrechetSpace ℝ F] {a b : F}
    (h : ∀ q : Seminorm ℝ F, Continuous q → q.toLocalCompletion a = q.toLocalCompletion b) :
    a = b := by
  by_contra hne
  obtain ⟨⟨q, hq⟩, hne_q⟩ :=
    (PolynormableSpace.withSeminorms ℝ F).separating_of_T1 _ (sub_ne_zero.mpr hne)
  exact hne_q (by rw [← q.norm_toLocalCompletion, map_sub, norm_eq_zero, sub_eq_zero]; exact h q hq)

end PrivateHelpers

/-! ### Parametric Fréchet integrals and differentiation under the integral sign -/

section ParametricIntegralHelpers

private theorem exists_nhds_forall_Icc_dist_le {X B : Type*} [TopologicalSpace X]
    [NormedAddCommGroup B] {Ω : Set (X × ℝ)} (hΩ : IsOpen Ω) {Ψ : X × ℝ → B}
    (hΨ : ContinuousOn Ψ Ω) {x : X} (hx : ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ Ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ V ∈ 𝓝 x, ∀ y ∈ V, ∀ r ∈ Icc (0 : ℝ) 1, (y, r) ∈ Ω ∧ ‖Ψ (y, r) - Ψ (x, r)‖ ≤ ε := by
  have hloc : ∀ t ∈ Icc (0 : ℝ) 1, ∃ U : Set ℝ, ∃ V : Set X,
      IsOpen U ∧ t ∈ U ∧ IsOpen V ∧ x ∈ V ∧
      ∀ y ∈ V, ∀ s ∈ U, (y, s) ∈ Ω ∧ dist (Ψ (y, s)) (Ψ (x, t)) < ε / 2 := fun t ht ↦ by
    have hcont := hΨ.continuousAt (hΩ.mem_nhds (hx t ht))
    have hev : ∀ᶠ p in 𝓝 (x, t), p ∈ Ω ∧ dist (Ψ p) (Ψ (x, t)) < ε / 2 :=
      Filter.eventually_and.mpr
        ⟨hΩ.mem_nhds (hx t ht), Metric.tendsto_nhds.mp hcont.tendsto (ε / 2) (by positivity)⟩
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev
    obtain ⟨pX, hpX, pR, hpR, himp⟩ := hev
    obtain ⟨V, hVp, hV_open, hxV⟩ := mem_nhds_iff.mp hpX
    obtain ⟨U, hUp, hU_open, htU⟩ := mem_nhds_iff.mp hpR
    exact ⟨U, V, hU_open, htU, hV_open, hxV, fun y hy s hs ↦ himp (hVp hy) (hUp hs)⟩
  choose U V hU_open htU hV_open hxV hUV using hloc
  obtain ⟨fin, hfin⟩ := isCompact_Icc.elim_finite_subcover (fun t : Icc (0 : ℝ) 1 ↦ U t.1 t.2)
    (fun t ↦ hU_open t.1 t.2) (fun r hr ↦ Set.mem_iUnion.mpr ⟨⟨r, hr⟩, htU r hr⟩)
  refine ⟨⋂ t ∈ fin, V t.1 t.2,
    (Filter.biInter_finset_mem fin).mpr fun t _ ↦ (hV_open t.1 t.2).mem_nhds (hxV t.1 t.2),
    fun y hy r hr ↦ ?_⟩
  obtain ⟨t, ht_fin, hrU⟩ := Set.mem_iUnion₂.mp (hfin hr)
  have h1 := hUV t.1 t.2 y (Set.mem_iInter₂.mp hy t ht_fin) r hrU
  have h2 := hUV t.1 t.2 x (hxV t.1 t.2) r hrU
  refine ⟨h1.1, ?_⟩
  rw [← dist_eq_norm]
  exact ((dist_triangle_right (Ψ (y, r)) (Ψ (x, r)) (Ψ (x, t.1))).trans_lt (by linarith)).le

private theorem hasDerivAt_affine_param {X B : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {Ψ : X × ℝ → B} {DΨ : (X × ℝ) → (X × ℝ) →L[ℝ] B} {x u : X} {h t θ : ℝ}
    (hdir : HasDirectionalDerivAt Ψ (DΨ (x + (θ * h) • u, t)) (x + (θ * h) • u, t)) :
    HasDerivAt (fun s : ℝ ↦ Ψ (x + (s * h) • u, t)) (h • DΨ (x + (θ * h) • u, t) (u, 0)) θ := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h1 := hasDirectionalDerivAt_iff_tendsto.mp hdir (h • u, 0)
  rw [show DΨ (x + (θ * h) • u, t) (h • u, 0) = h • DΨ (x + (θ * h) • u, t) (u, 0) by
    rw [← map_smul, Prod.smul_mk, smul_zero]] at h1
  refine h1.congr fun τ ↦ ?_
  rw [show (x + (θ * h) • u, t) + τ • (h • u, (0 : ℝ)) = (x + ((θ + τ) * h) • u, t) from
    Prod.ext (by simp only [Prod.fst_add, Prod.smul_fst, smul_smul, add_mul, add_smul, add_assoc])
      (by simp)]

private theorem banach_param_integral_continuousOn {X B : Type*}
    [TopologicalSpace X] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {W : Set X} {Ω : Set (X × ℝ)} (hΩ : IsOpen Ω)
    (hsub : W ×ˢ Icc (0 : ℝ) 1 ⊆ Ω) {Ψ : X × ℝ → B} (hΨ : ContinuousOn Ψ Ω) :
    ContinuousOn (fun x : X ↦ ∫ t in (0 : ℝ)..1, Ψ (x, t)) W := fun x hx ↦ by
  refine ContinuousAt.continuousWithinAt (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_)
  obtain ⟨V, hV, hbound⟩ := exists_nhds_forall_Icc_dist_le hΩ hΨ (fun t ht ↦ hsub ⟨hx, ht⟩)
    (show 0 < ε / 2 by positivity)
  filter_upwards [hV] with y hy
  have hint_y : IntervalIntegrable (fun r : ℝ ↦ Ψ (y, r)) volume 0 1 :=
    (hΨ.comp (continuous_const.prodMk continuous_id).continuousOn
      fun r hr ↦ (hbound y hy r (by rwa [uIcc_of_le zero_le_one] at hr)).1).intervalIntegrable
  have hint_x : IntervalIntegrable (fun r : ℝ ↦ Ψ (x, r)) volume 0 1 :=
    (hΨ.comp (continuous_const.prodMk continuous_id).continuousOn
      fun r hr ↦ hsub ⟨hx, by rwa [uIcc_of_le zero_le_one] at hr⟩).intervalIntegrable
  rw [dist_eq_norm, ← intervalIntegral.integral_sub hint_y hint_x]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2) fun r hr ↦ ?_).trans_lt
    (by norm_num; linarith)
  rw [uIoc_of_le zero_le_one] at hr
  exact (hbound y hy r ⟨hr.1.le, hr.2⟩).2

private theorem banach_param_integral_hasDirectionalDerivAt {X B : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℝ X] [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {W : Set X} {Ω : Set (X × ℝ)} (hΩ : IsOpen Ω) (hsub : W ×ˢ Icc (0 : ℝ) 1 ⊆ Ω)
    {Ψ : X × ℝ → B} {DΨ : (X × ℝ) → (X × ℝ) →L[ℝ] B}
    (hΨ_cont : ContinuousOn Ψ Ω) (hΨ_dir : ∀ p ∈ Ω, HasDirectionalDerivAt Ψ (DΨ p) p)
    (hDΨ_cont : ContinuousOn (fun r : (X × ℝ) × (X × ℝ) ↦ DΨ r.1 r.2) (Ω ×ˢ Set.univ))
    {x : X} (hx : x ∈ W) :
    ∃ L : X →L[ℝ] B, (∀ u : X, L u = ∫ t in (0 : ℝ)..1, DΨ (x, t) (u, 0)) ∧
      HasDirectionalDerivAt (fun y : X ↦ ∫ t in (0 : ℝ)..1, Ψ (y, t)) L x := by
  -- Step 1: Assemble the candidate continuous linear derivative `L u = ∫ t in 0..1, DΨ(x,t)(u,0)`.
  have hint_D : ∀ u : X, IntervalIntegrable (fun t : ℝ ↦ DΨ (x, t) (u, 0)) volume 0 1 := fun u ↦
    (hDΨ_cont.comp (((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousOn)
      fun t ht ↦ ⟨hsub ⟨hx, by rwa [uIcc_of_le zero_le_one] at ht⟩, trivial⟩).intervalIntegrable
  have hcont_u : Continuous (fun u : X ↦ ∫ t in (0 : ℝ)..1, DΨ (x, t) (u, 0)) := by
    let Ω₁ : Set ((X × X) × ℝ) := {r | (r.1.1, r.2) ∈ Ω}
    have hΩ₁ : IsOpen Ω₁ := hΩ.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have hcont₁ : ContinuousOn (fun r : (X × X) × ℝ ↦ DΨ (r.1.1, r.2) (r.1.2, 0)) Ω₁ :=
      hDΨ_cont.comp ((((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_const)).continuousOn)
        fun _ hr ↦ ⟨hr, trivial⟩
    exact (banach_param_integral_continuousOn hΩ₁ (W := W ×ˢ Set.univ)
      (fun _ hr ↦ hsub ⟨hr.1.1, hr.2⟩) hcont₁).comp_continuous
      (continuous_const.prodMk continuous_id) fun _ ↦ ⟨hx, trivial⟩
  let L : X →L[ℝ] B :=
    { toFun := fun u ↦ ∫ t in (0 : ℝ)..1, DΨ (x, t) (u, 0)
      map_add' := fun u₁ u₂ ↦ by
        rw [← intervalIntegral.integral_add (hint_D u₁) (hint_D u₂)]
        exact intervalIntegral.integral_congr fun _ _ ↦ by rw [← map_add, Prod.mk_add_mk, add_zero]
      map_smul' := fun r u ↦ by
        rw [RingHom.id_apply, ← intervalIntegral.integral_smul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by rw [← map_smul, Prod.smul_mk, smul_zero]
      cont := hcont_u }
  refine ⟨L, fun _ ↦ rfl, hasDirectionalDerivAt_iff_tendsto.mpr fun u ↦
    Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_⟩
  -- Step 2: Obtain a uniform modulus `δ₀ > 0` for `DΨ (x + τ • u, r) (u, 0)` on `r ∈ [0, 1]`.
  let Ω' : Set (ℝ × ℝ) := {p | (x + p.1 • u, p.2) ∈ Ω}
  have hΩ' : IsOpen Ω' := hΩ.preimage
    ((continuous_const.add (continuous_fst.smul continuous_const)).prodMk continuous_snd)
  have hg_cont : ContinuousOn (fun p : ℝ × ℝ ↦ DΨ (x + p.1 • u, p.2) (u, 0)) Ω' :=
    hDΨ_cont.comp ((((continuous_const.add (continuous_fst.smul continuous_const)).prodMk
      continuous_snd).prodMk continuous_const).continuousOn) fun _ hp ↦ ⟨hp, trivial⟩
  obtain ⟨V, hV, hbound⟩ := exists_nhds_forall_Icc_dist_le (x := (0 : ℝ)) hΩ' hg_cont
    (fun t ht ↦ by simpa [Ω'] using hsub ⟨hx, ht⟩) (show 0 < ε / 2 by positivity)
  obtain ⟨δ₀, hδ₀_pos, hball⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨δ₀, hδ₀_pos, fun h hh0 hdist ↦ ?_⟩
  have hne0 : h ≠ 0 := hh0
  have hh_lt : |h| < δ₀ := by simpa [Real.dist_eq] using hdist
  have hmem_τ : ∀ τ : ℝ, |τ| < δ₀ → ∀ r ∈ Icc (0 : ℝ) 1,
      (x + τ • u, r) ∈ Ω ∧ ‖DΨ (x + τ • u, r) (u, 0) - DΨ (x, r) (u, 0)‖ ≤ ε / 2 :=
    fun τ hτ r hr ↦ by
      simpa [Ω'] using hbound τ (hball (by simpa [Metric.mem_ball, Real.dist_eq] using hτ)) r hr
  -- Step 3: Bound the pointwise difference quotient on each fiber `r ∈ [0, 1]` by the FTC.
  have hpt_bound : ∀ r ∈ Icc (0 : ℝ) 1,
      ‖h⁻¹ • (Ψ (x + h • u, r) - Ψ (x, r)) - DΨ (x, r) (u, 0)‖ ≤ ε / 2 := fun r hr ↦ by
    have hθh : ∀ θ ∈ Icc (0 : ℝ) 1, |θ * h| < δ₀ := fun θ hθ ↦ by
      rw [abs_mul, abs_of_nonneg hθ.1]
      exact (mul_le_of_le_one_left (abs_nonneg h) hθ.2).trans_lt hh_lt
    have hγ_int : IntervalIntegrable (fun θ : ℝ ↦ h • DΨ (x + (θ * h) • u, r) (u, 0))
        volume 0 1 :=
      (ContinuousOn.const_smul (hDΨ_cont.comp
        (((continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)).prodMk
          continuous_const).prodMk continuous_const).continuousOn fun θ hθ ↦ by
            rw [uIcc_of_le zero_le_one] at hθ
            exact ⟨(hmem_τ (θ * h) (hθh θ hθ) r hr).1, trivial⟩) h).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ hθ ↦ by
      rw [uIcc_of_le zero_le_one] at hθ
      exact hasDerivAt_affine_param (hΨ_dir _ (hmem_τ (θ * h) (hθh θ hθ) r hr).1)) hγ_int
    have hsimp : (fun θ : ℝ ↦ h⁻¹ • h • DΨ (x + (θ * h) • u, r) (u, 0)) =
        fun θ : ℝ ↦ DΨ (x + (θ * h) • u, r) (u, 0) := funext fun θ ↦ inv_smul_smul₀ hne0 _
    have hint1 : IntervalIntegrable (fun θ : ℝ ↦ DΨ (x + (θ * h) • u, r) (u, 0)) volume 0 1 := by
      convert hγ_int.smul h⁻¹ using 1
      exact hsimp.symm
    have hdiff : h⁻¹ • (Ψ (x + h • u, r) - Ψ (x, r)) - DΨ (x, r) (u, 0) =
        ∫ θ in (0 : ℝ)..1, (DΨ (x + (θ * h) • u, r) (u, 0) - DΨ (x, r) (u, 0)) := by
      rw [show Ψ (x + h • u, r) - Ψ (x, r) =
          ∫ θ in (0 : ℝ)..1, h • DΨ (x + (θ * h) • u, r) (u, 0) by simpa using hftc.symm,
        ← intervalIntegral.integral_smul, hsimp,
        intervalIntegral.integral_sub hint1 intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, one_smul]
    rw [hdiff]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2) fun θ hθ ↦ ?_).trans_eq
      (by norm_num)
    rw [uIoc_of_le zero_le_one] at hθ
    exact (hmem_τ (θ * h) (hθh θ ⟨hθ.1.le, hθ.2⟩) r hr).2
  -- Step 4: Integrate the fiberwise remainder estimate over `t ∈ [0, 1]`.
  have hint_xh : IntervalIntegrable (fun r : ℝ ↦ Ψ (x + h • u, r)) volume 0 1 :=
    (hΨ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun r hr ↦ (hmem_τ h hh_lt r (by rwa [uIcc_of_le zero_le_one] at hr)).1).intervalIntegrable
  have hint_x : IntervalIntegrable (fun r : ℝ ↦ Ψ (x, r)) volume 0 1 :=
    (hΨ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun r hr ↦ hsub ⟨hx, by rwa [uIcc_of_le zero_le_one] at hr⟩).intervalIntegrable
  rw [dist_eq_norm, show h⁻¹ • ((∫ t in (0 : ℝ)..1, Ψ (x + h • u, t)) -
        ∫ t in (0 : ℝ)..1, Ψ (x, t)) - L u =
      ∫ t in (0 : ℝ)..1, (h⁻¹ • (Ψ (x + h • u, t) - Ψ (x, t)) - DΨ (x, t) (u, 0)) by
    rw [← intervalIntegral.integral_sub hint_xh hint_x, ← intervalIntegral.integral_smul]
    change (∫ t in (0 : ℝ)..1, h⁻¹ • (Ψ (x + h • u, t) - Ψ (x, t))) -
        ∫ t in (0 : ℝ)..1, DΨ (x, t) (u, 0) = _
    exact (intervalIntegral.integral_sub ((hint_xh.sub hint_x).smul h⁻¹) (hint_D u)).symm]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2) fun r hr ↦ ?_).trans_lt
    (by norm_num; linarith)
  rw [uIoc_of_le zero_le_one] at hr
  exact hpt_bound r ⟨hr.1.le, hr.2⟩

private theorem banach_param_integral_contDiffOnNat {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] :
    ∀ (m : ℕ) {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
      [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
      {W : Set X}, IsOpen W → ∀ {Ω : Set (X × ℝ)}, IsOpen Ω →
      W ×ˢ Icc (0 : ℝ) 1 ⊆ Ω → ∀ {Ψ : X × ℝ → B},
      ContDiffOnNat m Ψ Ω → ContDiffOnNat m (fun x : X ↦ ∫ t in (0 : ℝ)..1, Ψ (x, t)) W
  | 0, _, _, _, _, _, _, _, _, _, hΩ, hsub, _, hΨ =>
    contDiffOnNat_zero.mpr (banach_param_integral_continuousOn hΩ hsub (contDiffOnNat_zero.mp hΨ))
  | m + 1, X, _, _, _, _, _, W, hW, Ω, hΩ, hsub, Ψ, hΨ => by
    obtain ⟨hΨ_cont, DΨ, hDΨ_dir, hDΨ_smooth⟩ := contDiffOnNat_succ.mp hΨ
    have hDΨ_cont : ContinuousOn (fun r : (X × ℝ) × (X × ℝ) ↦ DΨ r.1 r.2) (Ω ×ˢ Set.univ) :=
      ((contDiffOn_nat_iff.mpr hDΨ_smooth).of_le bot_le).continuousOn
    have hL : ∀ x ∈ W, ∃ L : X →L[ℝ] B, (∀ u : X, L u = ∫ t in (0 : ℝ)..1, DΨ (x, t) (u, 0)) ∧
        HasDirectionalDerivAt (fun y : X ↦ ∫ t in (0 : ℝ)..1, Ψ (y, t)) L x :=
      fun x hx ↦ banach_param_integral_hasDirectionalDerivAt hΩ hsub hΨ_cont hDΨ_dir hDΨ_cont hx
    classical
    let dJ : X → X →L[ℝ] B := fun x ↦ if hx : x ∈ W then (hL x hx).choose else 0
    have hdJ_dir : ∀ x ∈ W, HasDirectionalDerivAt (fun y : X ↦ ∫ t in (0 : ℝ)..1, Ψ (y, t))
        (dJ x) x := fun x hx ↦ by
      dsimp only [dJ]
      split_ifs
      exact (hL x hx).choose_spec.2
    let Ω₁ : Set ((X × X) × ℝ) := {r | (r.1.1, r.2) ∈ Ω}
    have hΩ₁ : IsOpen Ω₁ := hΩ.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    let A : ((X × X) × ℝ) →L[ℝ] (X × ℝ) × (X × ℝ) :=
      (((ContinuousLinearMap.fst ℝ X X).comp (ContinuousLinearMap.fst ℝ (X × X) ℝ)).prod
        (ContinuousLinearMap.snd ℝ (X × X) ℝ)).prod
      (((ContinuousLinearMap.snd ℝ X X).comp (ContinuousLinearMap.fst ℝ (X × X) ℝ)).prod 0)
    have hih := banach_param_integral_contDiffOnNat m (hW.prod isOpen_univ) hΩ₁
      (fun _ hr ↦ hsub ⟨hr.1.1, hr.2⟩)
      (contDiffOn_nat_iff.mp ((contDiffOn_nat_iff.mpr hDΨ_smooth).comp_clm A
        fun _ hr ↦ ⟨hr, trivial⟩))
    have hcongr : ContDiffOnNat m (fun p : X × X ↦ dJ p.1 p.2) (W ×ˢ Set.univ) :=
      contDiffOn_nat_iff.mp ((contDiffOn_nat_iff.mpr hih).congr (hW.prod isOpen_univ) fun p hp ↦ by
        dsimp only [dJ]
        split_ifs with h
        · exact (hL p.1 h).choose_spec.1 p.2
        · exact absurd hp.1 h)
    exact contDiffOnNat_succ.mpr
      ⟨banach_param_integral_continuousOn hΩ hsub hΨ_cont, dJ, hdJ_dir, hcongr⟩

private theorem frechet_param_integral_contDiffOn {X F : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℝ X] [AddCommGroup F] [Module ℝ F] [UniformSpace F] [hF : IsFrechetSpace ℝ F]
    {W : Set X} (hW : IsOpen W) {Ω : Set (X × ℝ)} (hΩ : IsOpen Ω)
    (hsub : W ×ˢ Icc (0 : ℝ) 1 ⊆ Ω) {Φ : X × ℝ → F} (hΦ : ContDiffOn ⊤ Φ Ω) {I_fun : X → F}
    (hI : ∀ x ∈ W, ∀ q : Seminorm ℝ F, Continuous q →
      q.toLocalCompletion (I_fun x) = ∫ t in (0 : ℝ)..1, q.toLocalCompletion (Φ (x, t))) :
    ContDiffOn ⊤ I_fun W := by
  have := PolynormableSpace.continuousSMul ℝ F
  refine contDiffOn_of_toLocalCompletion (PolynormableSpace.withSeminorms ℝ F) hW fun ⟨q, hq⟩ ↦ ?_
  let π : F →L[ℝ] q.LocalCompletion := ⟨q.toLocalCompletion, q.continuous_toLocalCompletion hq⟩
  have hsmooth : ContDiffOn ⊤ (fun x : X ↦ ∫ t in (0 : ℝ)..1, π (Φ (x, t))) W :=
    contDiffOn_top_iff.mpr fun m ↦ banach_param_integral_contDiffOnNat m hW hΩ hsub
      (contDiffOn_top_iff.mp (hΦ.clm_comp π) m)
  exact hsmooth.congr hW fun x hx ↦ hI x hx q hq

private theorem frechet_param_integral_toLocalCompletion_deriv {X F : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℝ X] [AddCommGroup F] [Module ℝ F] [UniformSpace F] [hF : IsFrechetSpace ℝ F]
    {W : Set X} (hW : IsOpen W) {Ω : Set (X × ℝ)} (hΩ : IsOpen Ω)
    (hsub : W ×ˢ Icc (0 : ℝ) 1 ⊆ Ω) {Φ : X × ℝ → F} (hΦ : ContDiffOn ⊤ Φ Ω)
    {I_fun : X → F} (hI_smooth : ContDiffOn ⊤ I_fun W)
    (hI : ∀ x ∈ W, ∀ q : Seminorm ℝ F, Continuous q →
      q.toLocalCompletion (I_fun x) = ∫ t in (0 : ℝ)..1, q.toLocalCompletion (Φ (x, t)))
    {x : X} (hx : x ∈ W) (u : X) (q : Seminorm ℝ F) (hq : Continuous q) :
    q.toLocalCompletion (bastianiDeriv I_fun x u) =
      ∫ t in (0 : ℝ)..1, q.toLocalCompletion (bastianiDeriv Φ (x, t) (u, 0)) := by
  have := PolynormableSpace.continuousSMul ℝ F
  let π : F →L[ℝ] q.LocalCompletion := ⟨q.toLocalCompletion, q.continuous_toLocalCompletion hq⟩
  have hI_dir := ((hI_smooth.of_le le_top).hasDirectionalDerivAt_bastianiDeriv hx).clm_comp π
  have hev : (fun y : X ↦ ∫ t in (0 : ℝ)..1, π (Φ (y, t))) =ᶠ[𝓝 x] (fun y : X ↦ π (I_fun y)) := by
    filter_upwards [hW.mem_nhds hx] with y hy
    exact (hI y hy q hq).symm
  obtain ⟨L, hL_eq, hL_dir⟩ := banach_param_integral_hasDirectionalDerivAt hΩ hsub
    (hΦ.clm_comp π).continuousOn
    (fun p hp ↦ ((hΦ.of_le le_top).hasDirectionalDerivAt_bastianiDeriv hp).clm_comp π)
    (π.continuous.comp_continuousOn (hΦ.contDiffOn_top_bastianiDeriv hΩ).continuousOn) hx
  simpa [π, hL_eq u] using DFunLike.congr_fun ((hI_dir.congr_of_eventuallyEq hev).unique hL_dir) u

end ParametricIntegralHelpers

/-! ### The Fréchet Poincaré homotopy operator and Poincaré lemma -/

section PoincareHomotopy

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F] [hF : IsFrechetSpace ℝ F]

private noncomputable def poincareIntegrand {U : Set E} (hU_conv : Convex ℝ U) {x₀ : E}
    (hx₀ : x₀ ∈ U) {k : ℕ} (α : FrechetForm E F U (k + 1)) {x : E} (hx : x ∈ U)
    (v : Fin k → E) : C(unitInterval, F) :=
  ⟨fun t : unitInterval ↦ (t : ℝ) ^ k • α (x₀ + (t : ℝ) • (x - x₀)) (Fin.cons (x - x₀) v), by
    have hseg : Continuous (fun t : ℝ ↦
        (x₀ + t • (x - x₀), (Fin.cons (x - x₀) v : Fin (k + 1) → E))) :=
      (continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const
    exact ((continuous_pow k).continuousOn.smul
      (α.contDiffOn.continuousOn.comp hseg.continuousOn fun t ht ↦
        ⟨hU_conv.add_smul_sub_mem hx₀ hx ht, trivial⟩)).comp_continuous
      continuous_subtype_val fun t ↦ t.2⟩

private noncomputable def poincareAltAt {U : Set E} (hU_conv : Convex ℝ U) {x₀ : E}
    (hx₀ : x₀ ∈ U) {k : ℕ} (α : FrechetForm E F U (k + 1)) {x : E} (hx : x ∈ U) :
    E [⋀^Fin k]→ₗ[ℝ] F where
  toFun v := FrechetLie.frechetIntervalIntegral
    (FrechetLie.extendUnitInterval (poincareIntegrand hU_conv hx₀ α hx v)) 1
  map_update_add' := fun {_} v i a b ↦ by
    cases Subsingleton.elim ‹DecidableEq (Fin k)› (instDecidableEqFin k)
    refine (FrechetLie.eq_frechetIntervalIntegral_of_toLocalCompletion fun q hq ↦ ?_).symm
    let π : F →L[ℝ] q.LocalCompletion := ⟨q.toLocalCompletion, q.continuous_toLocalCompletion hq⟩
    have hint : ∀ w : Fin k → E, IntervalIntegrable (fun t : ℝ ↦ q.toLocalCompletion
        (FrechetLie.extendUnitInterval (poincareIntegrand hU_conv hx₀ α hx w) t)) volume 0 1 :=
      fun w ↦ (π.continuous.comp (FrechetLie.extendUnitInterval _).continuous).intervalIntegrable
        0 1
    rw [map_add, FrechetLie.toLocalCompletion_frechetIntervalIntegral q hq,
      FrechetLie.toLocalCompletion_frechetIntervalIntegral q hq,
      ← intervalIntegral.integral_add (hint _) (hint _)]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp only [FrechetLie.extendUnitInterval_apply_mem _ ht, poincareIntegrand,
      ContinuousMap.coe_mk, ← map_add]
    congr 1
    rw [← smul_add]
    congr 1
    rw [Fin.cons_update, Fin.cons_update, Fin.cons_update, (α _).map_update_add]
  map_update_smul' := fun {_} v i r a ↦ by
    cases Subsingleton.elim ‹DecidableEq (Fin k)› (instDecidableEqFin k)
    refine (FrechetLie.eq_frechetIntervalIntegral_of_toLocalCompletion fun q hq ↦ ?_).symm
    rw [map_smul, FrechetLie.toLocalCompletion_frechetIntervalIntegral q hq,
      ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp only [FrechetLie.extendUnitInterval_apply_mem _ ht, poincareIntegrand,
      ContinuousMap.coe_mk, ← map_smul]
    congr 1
    rw [smul_comm]
    congr 1
    rw [Fin.cons_update, Fin.cons_update, (α _).map_update_smul]
    rfl
  map_eq_zero_of_eq' v i j hij hne := by
    refine (FrechetLie.eq_frechetIntervalIntegral_of_toLocalCompletion fun q hq ↦ ?_).symm
    rw [map_zero]
    symm
    refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le zero_le_one] at ht
    simp only [FrechetLie.extendUnitInterval_apply_mem _ ht, poincareIntegrand,
      ContinuousMap.coe_mk]
    have h0 : α (x₀ + t • (x - x₀)) (Fin.cons (x - x₀) v) = 0 :=
      (α _).map_eq_zero_of_eq (Fin.cons (x - x₀) v) (i := i.succ) (j := j.succ)
        (by simpa using hij) (Fin.succ_inj.ne.mpr hne)
    rw [h0, smul_zero, map_zero]

private theorem poincare_integrand_contDiffOn {U : Set E} (hU_open : IsOpen U) {x₀ : E}
    {k : ℕ} (α : FrechetForm E F U (k + 1)) :
    let Ω : Set ((E × (Fin k → E)) × ℝ) := {p | x₀ + p.2 • (p.1.1 - x₀) ∈ U}
    IsOpen Ω ∧ ContDiffOn ⊤ (fun p : (E × (Fin k → E)) × ℝ ↦
      p.2 ^ k • α (x₀ + p.2 • (p.1.1 - x₀)) (Fin.cons (p.1.1 - x₀) p.1.2)) Ω := by
  have := PolynormableSpace.continuousSMul ℝ F
  intro Ω
  have hΩ_open : IsOpen Ω := hU_open.preimage (continuous_const.add
    (continuous_snd.smul ((continuous_fst.comp continuous_fst).sub continuous_const)))
  refine ⟨hΩ_open, ?_⟩
  have hpow : ∀ n : ℕ, ContDiffOn ⊤ (fun p : (E × (Fin k → E)) × ℝ ↦ p.2 ^ n) Ω := by
    intro n
    induction n with
    | zero =>
      have h0 : (fun p : (E × (Fin k → E)) × ℝ ↦ p.2 ^ 0) = fun _ ↦ (1 : ℝ) :=
        funext fun _ ↦ pow_zero _
      rw [h0]
      exact ContDiffOn.const (1 : ℝ)
    | succ n ih =>
      have hrew : (fun p : (E × (Fin k → E)) × ℝ ↦ p.2 ^ (n + 1)) =
          fun p ↦ (p.2 ^ n) • p.2 := funext fun p ↦ by rw [pow_succ, smul_eq_mul]
      rw [hrew]
      exact ih.smul (ContDiffOn.clm (ContinuousLinearMap.snd ℝ (E × (Fin k → E)) ℝ))
  have hbase : ContDiffOn ⊤ (fun p : (E × (Fin k → E)) × ℝ ↦ x₀ + p.2 • (p.1.1 - x₀)) Ω :=
    (ContDiffOn.const x₀).add ((ContDiffOn.clm (ContinuousLinearMap.snd ℝ (E × (Fin k → E)) ℝ)).smul
      ((ContDiffOn.clm ((ContinuousLinearMap.fst ℝ E (Fin k → E)).comp
        (ContinuousLinearMap.fst ℝ (E × (Fin k → E)) ℝ))).sub (ContDiffOn.const x₀)))
  have hvec : ContDiffOn ⊤
      (fun p : (E × (Fin k → E)) × ℝ ↦ (Fin.cons (p.1.1 - x₀) p.1.2 : Fin (k + 1) → E)) Ω := by
    rw [contDiffOn_pi]
    intro i
    refine Fin.cases ((ContDiffOn.clm ((ContinuousLinearMap.fst ℝ E (Fin k → E)).comp
        (ContinuousLinearMap.fst ℝ (E × (Fin k → E)) ℝ))).sub (ContDiffOn.const x₀))
      (fun j ↦ ContDiffOn.clm ((ContinuousLinearMap.proj (R := ℝ) j).comp
        ((ContinuousLinearMap.snd ℝ E (Fin k → E)).comp
          (ContinuousLinearMap.fst ℝ (E × (Fin k → E)) ℝ)))) i
  exact (hpow k).smul (α.contDiffOn.comp (hbase.prodMk hvec) hΩ_open (hU_open.prod isOpen_univ)
    fun _ hp ↦ ⟨hp, trivial⟩)

/-- **Fréchet Poincaré homotopy operator** $K_{x_0}\alpha$ of a smooth `(k + 1)`-form
`α : FrechetForm E F U (k + 1)` on a convex open subset `U` with basepoint `x₀ ∈ U`. -/
noncomputable def frechetPoincareHomotopy {U : Set E} (hU_open : IsOpen U)
    (hU_conv : Convex ℝ U) {x₀ : E} (hx₀ : x₀ ∈ U) {k : ℕ}
    (α : FrechetForm E F U (k + 1)) : FrechetForm E F U k where
  toFun x := by
    classical
    exact if hx : x ∈ U then poincareAltAt hU_conv hx₀ α hx else 0
  contDiffOn := by
    have := PolynormableSpace.continuousSMul ℝ F
    obtain ⟨hΩ_open, hΦ⟩ := poincare_integrand_contDiffOn hU_open (x₀ := x₀) α
    refine frechet_param_integral_contDiffOn (hU_open.prod isOpen_univ) hΩ_open
      (fun p hp ↦ hU_conv.add_smul_sub_mem hx₀ hp.1.1 hp.2) hΦ fun ⟨x, v⟩ hx q hq ↦ ?_
    classical
    change q.toLocalCompletion ((if h : x ∈ U then poincareAltAt hU_conv hx₀ α h else 0) v) = _
    split_ifs with h
    · change q.toLocalCompletion (FrechetLie.frechetIntervalIntegral
        (FrechetLie.extendUnitInterval (poincareIntegrand hU_conv hx₀ α h v)) 1) = _
      rw [FrechetLie.toLocalCompletion_frechetIntervalIntegral q hq]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le zero_le_one] at ht
      simp [FrechetLie.extendUnitInterval_apply_mem _ ht, poincareIntegrand]
    · exact absurd hx.1 h

section PoincareAPI

variable {U : Set E} (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {x₀ : E} (hx₀ : x₀ ∈ U)

/-- Pointwise local-completion characterization of `frechetPoincareHomotopy` on `U`. -/
theorem frechetPoincareHomotopy_def {k : ℕ} (α : FrechetForm E F U (k + 1))
    {x : E} (hx : x ∈ U) (v : Fin k → E) :
    ∀ q : Seminorm ℝ F, Continuous q →
      q.toLocalCompletion (frechetPoincareHomotopy hU_open hU_conv hx₀ α x v) =
        ∫ t in (0 : ℝ)..1, q.toLocalCompletion
          (t ^ k • α (x₀ + t • (x - x₀)) (Fin.cons (x - x₀) v)) := by
  intro q hq
  classical
  change q.toLocalCompletion ((if h : x ∈ U then poincareAltAt hU_conv hx₀ α h else 0) v) = _
  split_ifs
  change q.toLocalCompletion (FrechetLie.frechetIntervalIntegral
    (FrechetLie.extendUnitInterval (poincareIntegrand hU_conv hx₀ α hx v)) 1) = _
  rw [FrechetLie.toLocalCompletion_frechetIntervalIntegral q hq]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  simp [FrechetLie.extendUnitInterval_apply_mem _ ht, poincareIntegrand]

/-- Pointwise evaluation of `frechetPoincareHomotopy` at `x ∈ U` via `frechetIntervalIntegral`. -/
@[simp, grind =]
theorem frechetPoincareHomotopy_apply {k : ℕ} (α : FrechetForm E F U (k + 1))
    {x : E} (hx : x ∈ U) (v : Fin k → E)
    (hcont : Continuous fun t : unitInterval ↦
      (t : ℝ) ^ k • α (x₀ + (t : ℝ) • (x - x₀)) (Fin.cons (x - x₀) v)) :
    frechetPoincareHomotopy hU_open hU_conv hx₀ α x v =
      FrechetLie.frechetIntervalIntegral (FrechetLie.extendUnitInterval ⟨_, hcont⟩) 1 := by
  refine FrechetLie.eq_frechetIntervalIntegral_of_toLocalCompletion fun q hq ↦ ?_
  rw [frechetPoincareHomotopy_def hU_open hU_conv hx₀ α hx v q hq]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  simp [FrechetLie.extendUnitInterval_apply_mem _ ht]

/-- `frechetPoincareHomotopy` vanishes outside `U`. -/
@[simp, grind =]
theorem frechetPoincareHomotopy_apply_of_notMem {k : ℕ} (α : FrechetForm E F U (k + 1))
    {x : E} (hx : x ∉ U) : frechetPoincareHomotopy hU_open hU_conv hx₀ α x = 0 := by
  classical
  ext v
  change (if h : x ∈ U then poincareAltAt hU_conv hx₀ α h else 0) v = 0
  split_ifs
  rfl

/-- `frechetPoincareHomotopy` vanishes at the basepoint `x₀`. -/
@[simp, grind =]
theorem frechetPoincareHomotopy_apply_self {k : ℕ} (α : FrechetForm E F U (k + 1)) :
    frechetPoincareHomotopy hU_open hU_conv hx₀ α x₀ = 0 := by
  ext v
  refine eq_of_toLocalCompletion_eq fun q hq ↦ ?_
  rw [frechetPoincareHomotopy_def hU_open hU_conv hx₀ α hx₀ v q hq, zero_apply, map_zero]
  refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans intervalIntegral.integral_zero
  rw [sub_self, smul_zero, add_zero, (α x₀).map_coord_zero 0 rfl, smul_zero, map_zero]

/-- Poincaré homotopy of the zero form vanishes. -/
@[simp, grind =]
theorem frechetPoincareHomotopy_zero (k : ℕ) :
    frechetPoincareHomotopy hU_open hU_conv hx₀ (0 : FrechetForm E F U (k + 1)) = 0 := by
  ext x v
  by_cases hx : x ∈ U
  · refine eq_of_toLocalCompletion_eq fun q hq ↦ ?_
    rw [frechetPoincareHomotopy_def hU_open hU_conv hx₀ _ hx v q hq]
    simp
  · simp [frechetPoincareHomotopy_apply_of_notMem hU_open hU_conv hx₀ _ hx]

/-- Additivity of `frechetPoincareHomotopy`. -/
@[simp, grind =]
theorem frechetPoincareHomotopy_add {k : ℕ} (α₁ α₂ : FrechetForm E F U (k + 1)) :
    frechetPoincareHomotopy hU_open hU_conv hx₀ (α₁ + α₂) =
      frechetPoincareHomotopy hU_open hU_conv hx₀ α₁ +
        frechetPoincareHomotopy hU_open hU_conv hx₀ α₂ := by
  ext x v
  by_cases hx : x ∈ U
  · refine eq_of_toLocalCompletion_eq fun q hq ↦ ?_
    let π : F →L[ℝ] q.LocalCompletion := ⟨q.toLocalCompletion, q.continuous_toLocalCompletion hq⟩
    have hint : ∀ α : FrechetForm E F U (k + 1), IntervalIntegrable
        (fun t : ℝ ↦ q.toLocalCompletion
          (t ^ k • α (x₀ + t • (x - x₀)) (Fin.cons (x - x₀) v))) volume 0 1 := fun α ↦
      (π.continuous.comp_continuousOn ((continuous_pow k).continuousOn.smul
        (α.contDiffOn.continuousOn.comp
          ((continuous_const.add (continuous_id.smul continuous_const)).prodMk
            (continuous_const : Continuous fun _ : ℝ ↦
              (Fin.cons (x - x₀) v : Fin (k + 1) → E))).continuousOn fun t ht ↦
          ⟨hU_conv.add_smul_sub_mem hx₀ hx (by rwa [uIcc_of_le zero_le_one] at ht),
            trivial⟩))).intervalIntegrable
    rw [FrechetForm.add_apply, add_apply, map_add,
      frechetPoincareHomotopy_def hU_open hU_conv hx₀ (α₁ + α₂) hx v q hq,
      frechetPoincareHomotopy_def hU_open hU_conv hx₀ α₁ hx v q hq,
      frechetPoincareHomotopy_def hU_open hU_conv hx₀ α₂ hx v q hq,
      ← intervalIntegral.integral_add (hint α₁) (hint α₂)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by simp [smul_add, map_add]
  · simp [frechetPoincareHomotopy_apply_of_notMem hU_open hU_conv hx₀ _ hx]

/-- Scalar homogeneity of `frechetPoincareHomotopy`. -/
@[simp, grind =]
theorem frechetPoincareHomotopy_smul (r : ℝ) {k : ℕ} (α : FrechetForm E F U (k + 1)) :
    frechetPoincareHomotopy hU_open hU_conv hx₀ (r • α) =
      r • frechetPoincareHomotopy hU_open hU_conv hx₀ α := by
  ext x v
  by_cases hx : x ∈ U
  · refine eq_of_toLocalCompletion_eq fun q hq ↦ ?_
    rw [FrechetForm.smul_apply, smul_apply, map_smul,
      frechetPoincareHomotopy_def hU_open hU_conv hx₀ (r • α) hx v q hq,
      frechetPoincareHomotopy_def hU_open hU_conv hx₀ α hx v q hq,
      ← intervalIntegral.integral_smul]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      simp only [FrechetForm.smul_apply, smul_apply]
      rw [smul_comm (t ^ k) r, map_smul]
  · simp [frechetPoincareHomotopy_apply_of_notMem hU_open hU_conv hx₀ _ hx]

/-- Negation compatibility of `frechetPoincareHomotopy`. -/
@[simp, grind =]
theorem frechetPoincareHomotopy_neg {k : ℕ} (α : FrechetForm E F U (k + 1)) :
    frechetPoincareHomotopy hU_open hU_conv hx₀ (-α) =
      -frechetPoincareHomotopy hU_open hU_conv hx₀ α := by
  have h : -α = (-1 : ℝ) • α := (neg_one_smul ℝ α).symm
  rw [h, frechetPoincareHomotopy_smul, neg_one_smul]

/-- Subtraction compatibility of `frechetPoincareHomotopy`. -/
@[simp, grind =]
theorem frechetPoincareHomotopy_sub {k : ℕ} (α₁ α₂ : FrechetForm E F U (k + 1)) :
    frechetPoincareHomotopy hU_open hU_conv hx₀ (α₁ - α₂) =
      frechetPoincareHomotopy hU_open hU_conv hx₀ α₁ -
        frechetPoincareHomotopy hU_open hU_conv hx₀ α₂ := by
  rw [sub_eq_add_neg, frechetPoincareHomotopy_add, frechetPoincareHomotopy_neg, ← sub_eq_add_neg]

private theorem poincare_homotopy_component_deriv_toLocalCompletion
    {k : ℕ} (α : FrechetForm E F U (k + 1)) {x : E} (hx : x ∈ U) (v : Fin (k + 1) → E)
    (i : Fin (k + 1)) (q : Seminorm ℝ F) (hq : Continuous q) :
    q.toLocalCompletion (bastianiDeriv (fun y : E ↦
      frechetPoincareHomotopy hU_open hU_conv hx₀ α y (i.removeNth v)) x (v i)) =
      ∫ t in (0 : ℝ)..1, q.toLocalCompletion
        (t ^ (k + 1) • bastianiDeriv (fun y : E ↦ α y (Fin.cons (x - x₀) (i.removeNth v)))
          (x₀ + t • (x - x₀)) (v i) +
          t ^ k • α (x₀ + t • (x - x₀)) (Fin.cons (v i) (i.removeNth v))) := by
  let Φ_i : E × ℝ → F := fun p ↦
    p.2 ^ k • α (x₀ + p.2 • (p.1 - x₀)) (Fin.cons (p.1 - x₀) (i.removeNth v))
  let Ω_i : Set (E × ℝ) := {p | x₀ + p.2 • (p.1 - x₀) ∈ U}
  obtain ⟨hΩ_open, hΦ_all⟩ := poincare_integrand_contDiffOn hU_open (x₀ := x₀) α
  have hΩ_i_open : IsOpen Ω_i := hU_open.preimage
    (continuous_const.add (continuous_snd.smul (continuous_fst.sub continuous_const)))
  have hΦ_i : ContDiffOn ⊤ Φ_i Ω_i := hΦ_all.comp
    (((ContDiff.fst.contDiffOn).prodMk (ContDiffOn.const (i.removeNth v))).prodMk
      ContDiff.snd.contDiffOn) hΩ_i_open hΩ_open fun _ hp ↦ hp
  have hI_smooth : ContDiffOn ⊤ (fun y : E ↦
      frechetPoincareHomotopy hU_open hU_conv hx₀ α y (i.removeNth v)) U :=
    (frechetPoincareHomotopy hU_open hU_conv hx₀ α).contDiffOn.comp
      ((ContDiff.id.contDiffOn).prodMk (ContDiffOn.const (i.removeNth v)))
      hU_open (hU_open.prod isOpen_univ) fun _ hy ↦ ⟨hy, trivial⟩
  rw [frechet_param_integral_toLocalCompletion_deriv hU_open hΩ_i_open
    (fun _ hp ↦ hU_conv.add_smul_sub_mem hx₀ hp.1 hp.2) hΦ_i hI_smooth
    (fun _ hy q' hq' ↦
      frechetPoincareHomotopy_def hU_open hU_conv hx₀ α hy (i.removeNth v) q' hq')
    hx (v i) q hq]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  congr 1
  have hxt : x₀ + t • (x - x₀) ∈ U := hU_conv.add_smul_sub_mem hx₀ hx ht
  have hh : HasDirectionalDerivAt (fun y : E ↦ x₀ + t • (y - x₀))
      (t • ContinuousLinearMap.id ℝ E) x := by
    have := ((HasDirectionalDerivAt.id x).sub (HasDirectionalDerivAt.const x₀ x)).const_smul t
    simpa using (HasDirectionalDerivAt.const x₀ x).add this
  let dg : E →L[ℝ] Fin (k + 1) → E :=
    ContinuousLinearMap.pi fun m ↦ Fin.cases (ContinuousLinearMap.id ℝ E) (fun _ ↦ 0) m
  have hdg : HasDirectionalDerivAt
      (fun y : E ↦ (Fin.cons (y - x₀) (i.removeNth v) : Fin (k + 1) → E)) dg x := by
    rw [hasDirectionalDerivAt_iff_tendsto]
    intro u
    rw [tendsto_pi_nhds]
    intro m
    refine Fin.cases ?_ (fun _ ↦ ?_) m
    · have := (HasDirectionalDerivAt.id x).sub (HasDirectionalDerivAt.const x₀ x)
      simpa [dg] using hasDirectionalDerivAt_iff_tendsto.mp this u
    · simpa [dg] using tendsto_const_nhds (x := (0 : E)) (f := 𝓝[≠] (0 : ℝ))
  have hcomp_d := α.comp_hasDirectionalDerivAt (h := fun y : E ↦ x₀ + t • (y - x₀))
    hU_open hxt hh hdg
  have h1 := (hΦ_i.of_le le_top).hasDirectionalDerivAt_bastianiDeriv (x := (x, t)) hxt
  have h2 : HasDirectionalDerivAt (fun y : E ↦ Φ_i (y, t))
      ((bastianiDeriv Φ_i (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x := by
    rw [hasDirectionalDerivAt_iff_tendsto] at h1 ⊢
    intro u
    simpa using h1 (u, 0)
  have hbase_eq : bastianiDeriv Φ_i (x, t) (v i, 0) =
      t ^ k • bastianiDeriv (fun y : E ↦
        α (x₀ + t • (y - x₀)) (Fin.cons (y - x₀) (i.removeNth v))) x (v i) := by
    have h3 := (hcomp_d.const_smul (t ^ k)).unique h2
    have h4 := DFunLike.congr_fun h3 (v i)
    rw [hcomp_d.bastianiDeriv]
    simpa using h4.symm
  rw [hbase_eq, α.comp_bastianiDeriv (h := fun y : E ↦ x₀ + t • (y - x₀))
    hU_open hxt hh hdg (v i), Fin.sum_univ_succ]
  have htail : ∑ r : Fin k, α (x₀ + t • (x - x₀))
      (Function.update (Fin.cons (x - x₀) (i.removeNth v)) r.succ (dg (v i) r.succ)) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ (α _).map_update_zero _ _
  have hhead : Function.update (Fin.cons (x - x₀) (i.removeNth v) : Fin (k + 1) → E) 0
      (dg (v i) 0) = Fin.cons (v i) (i.removeNth v) := by
    ext m
    refine Fin.cases (by simp [dg]) (fun _ ↦ by simp) m
  rw [htail, add_zero, hhead, smul_add]
  congr 1
  rw [smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_smul, pow_succ]

include hU_conv hx₀ in
private theorem poincare_homotopy_integrand_sum_eq
    {k : ℕ} (α : FrechetForm E F U (k + 1)) {x : E} (hx : x ∈ U) (v : Fin (k + 1) → E)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) •
      (t ^ (k + 1) • bastianiDeriv (fun y : E ↦ α y (Fin.cons (x - x₀) (i.removeNth v)))
        (x₀ + t • (x - x₀)) (v i) +
        t ^ k • α (x₀ + t • (x - x₀)) (Fin.cons (v i) (i.removeNth v)))) +
      t ^ (k + 1) • frechetExtDeriv hU_open α (x₀ + t • (x - x₀)) (Fin.cons (x - x₀) v) =
      ((k + 1 : ℝ) * t ^ k) • α (x₀ + t • (x - x₀)) v +
        t ^ (k + 1) • bastianiDeriv (fun y : E ↦ α y v) (x₀ + t • (x - x₀)) (x - x₀) := by
  have := PolynormableSpace.continuousSMul ℝ F
  have hxt : x₀ + t • (x - x₀) ∈ U := hU_conv.add_smul_sub_mem hx₀ hx ht
  rw [frechetExtDeriv_apply hU_open α hxt]
  conv_lhs => rhs; rw [Fin.sum_univ_succ]
  have hcons0 : (0 : Fin (k + 2)).removeNth (Fin.cons (x - x₀) v : Fin (k + 2) → E) = v := by
    ext j
    simp [Fin.removeNth]
  have hcons_succ : ∀ j : Fin (k + 1),
      j.succ.removeNth (Fin.cons (x - x₀) v : Fin (k + 2) → E) =
        Fin.cons (x - x₀) (j.removeNth v) := fun j ↦ by
    ext m
    refine Fin.cases (by simp [Fin.removeNth]) (fun _ ↦ by simp [Fin.removeNth]) m
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero, hcons0, Fin.cons_succ, hcons_succ]
  set A : Fin (k + 1) → F := fun i ↦ (-1 : ℝ) ^ (i : ℕ) • t ^ (k + 1) •
    bastianiDeriv (fun y : E ↦ α y (Fin.cons (x - x₀) (i.removeNth v))) (x₀ + t • (x - x₀)) (v i)
  set B : Fin (k + 1) → F := fun i ↦ (-1 : ℝ) ^ (i : ℕ) • t ^ k •
    α (x₀ + t • (x - x₀)) (Fin.cons (v i) (i.removeNth v))
  set C : Fin (k + 1) → F := fun j ↦ t ^ (k + 1) • (-1 : ℝ) ^ (j.succ : ℕ) •
    bastianiDeriv (fun y : E ↦ α y (Fin.cons (x - x₀) (j.removeNth v))) (x₀ + t • (x - x₀)) (v j)
  have hAC : (∑ i, A i) + ∑ j, C j = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ ↦ by
      dsimp only [A, C]
      rw [Fin.val_succ, pow_succ (-1 : ℝ), mul_neg_one, neg_smul, smul_neg,
        smul_comm (t ^ (k + 1)), add_neg_cancel]
  have hB : ∑ i, B i = ((k + 1 : ℝ) * t ^ k) • α (x₀ + t • (x - x₀)) v := by
    have ht_eq : ∀ i, B i = t ^ k • α (x₀ + t • (x - x₀)) v := fun i ↦ by
      dsimp only [B]
      rw [smul_comm, alternatingMap_cons_removeNth, Function.update_eq_self]
    simp_rw [ht_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ (k + 1), Nat.cast_add, Nat.cast_one, smul_smul]
  simp_rw [smul_add, Finset.sum_add_distrib, Finset.smul_sum]
  change ((∑ i, A i) + ∑ i, B i) +
      (t ^ (k + 1) • bastianiDeriv (fun y : E ↦ α y v) (x₀ + t • (x - x₀)) (x - x₀) +
        ∑ j, C j) = _
  rw [show ((∑ i, A i) + ∑ i, B i) +
      (t ^ (k + 1) • bastianiDeriv (fun y : E ↦ α y v) (x₀ + t • (x - x₀)) (x - x₀) +
        ∑ j, C j) = ((∑ i, A i) + ∑ j, C j) + ((∑ i, B i) +
      t ^ (k + 1) • bastianiDeriv (fun y : E ↦ α y v) (x₀ + t • (x - x₀)) (x - x₀)) by abel,
    hAC, zero_add, hB]

/-- **Fréchet Poincaré homotopy identity** ($d(K_{x_0}\alpha) + K_{x_0}(d\alpha) = \alpha$). -/
theorem frechetExtDeriv_poincareHomotopy_add_poincareHomotopy_extDeriv
    {k : ℕ} (α : FrechetForm E F U (k + 1)) {x : E} (hx : x ∈ U) :
    frechetExtDeriv hU_open (frechetPoincareHomotopy hU_open hU_conv hx₀ α) x +
      frechetPoincareHomotopy hU_open hU_conv hx₀ (frechetExtDeriv hU_open α) x = α x := by
  have := PolynormableSpace.continuousSMul ℝ F
  ext v
  refine eq_of_toLocalCompletion_eq fun q hq ↦ ?_
  let π : F →L[ℝ] q.LocalCompletion := ⟨q.toLocalCompletion, q.continuous_toLocalCompletion hq⟩
  rw [add_apply, map_add, frechetExtDeriv_apply hU_open _ hx, map_sum,
    frechetPoincareHomotopy_def hU_open hU_conv hx₀ (frechetExtDeriv hU_open α) hx v q hq]
  -- Step 1: Express each `d(K_{x₀}α)` summand as an interval integral in `q.LocalCompletion`.
  set G : Fin (k + 1) → ℝ → F := fun i t ↦
    t ^ (k + 1) • bastianiDeriv (fun y : E ↦
        α y (Fin.cons (x - x₀) (i.removeNth v))) (x₀ + t • (x - x₀)) (v i) +
      t ^ k • α (x₀ + t • (x - x₀)) (Fin.cons (v i) (i.removeNth v))
  have hDα_cont := (α.contDiffOn.contDiffOn_top_bastianiDeriv
    (hU_open.prod isOpen_univ)).continuousOn
  have hcont_seg : ∀ (w : Fin (k + 1) → E), ContinuousOn
      (fun t : ℝ ↦ α (x₀ + t • (x - x₀)) w) (Set.uIcc 0 1) := fun w ↦
    α.contDiffOn.continuousOn.comp
      ((continuous_const.add (continuous_id.smul continuous_const)).prodMk
        continuous_const).continuousOn
      fun _ ht ↦ ⟨hU_conv.add_smul_sub_mem hx₀ hx (by rwa [uIcc_of_le zero_le_one] at ht), trivial⟩
  have hcont_dseg : ∀ (w : Fin (k + 1) → E) (u : E), ContinuousOn
      (fun t : ℝ ↦ bastianiDeriv (fun y : E ↦ α y w) (x₀ + t • (x - x₀)) u) (Set.uIcc 0 1) :=
    fun w u ↦ by
      have hmap : Continuous (fun t : ℝ ↦
          ((x₀ + t • (x - x₀), w), (u, (0 : Fin (k + 1) → E)))) :=
        ((continuous_const.add (continuous_id.smul continuous_const)).prodMk
          continuous_const).prodMk continuous_const
      refine (hDα_cont.comp hmap.continuousOn fun _ ht ↦
        ⟨⟨hU_conv.add_smul_sub_mem hx₀ hx (by rwa [uIcc_of_le zero_le_one] at ht), trivial⟩,
          trivial⟩).congr fun t ht ↦ ?_
      rw [uIcc_of_le zero_le_one] at ht
      exact α.baseDeriv_eq (hU_conv.add_smul_sub_mem hx₀ hx ht) w u
  have hint_term : ∀ i : Fin (k + 1), IntervalIntegrable
      (fun t : ℝ ↦ q.toLocalCompletion ((-1 : ℝ) ^ (i : ℕ) • G i t)) volume 0 1 := fun i ↦
    (π.continuous.comp_continuousOn
      ((((continuous_pow (k + 1)).continuousOn.smul (hcont_dseg _ _)).add
        ((continuous_pow k).continuousOn.smul (hcont_seg _))).const_smul
          ((-1 : ℝ) ^ (i : ℕ)))).intervalIntegrable
  have hint_Kda : IntervalIntegrable (fun t : ℝ ↦ q.toLocalCompletion
      (t ^ (k + 1) • frechetExtDeriv hU_open α (x₀ + t • (x - x₀)) (Fin.cons (x - x₀) v)))
      volume 0 1 :=
    (π.continuous.comp_continuousOn ((continuous_pow (k + 1)).continuousOn.smul
      ((frechetExtDeriv hU_open α).contDiffOn.continuousOn.comp
        ((continuous_const.add (continuous_id.smul continuous_const)).prodMk
          (continuous_const : Continuous fun _ : ℝ ↦
            (Fin.cons (x - x₀) v : Fin (k + 2) → E))).continuousOn
        fun _ ht ↦ ⟨hU_conv.add_smul_sub_mem hx₀ hx (by rwa [uIcc_of_le zero_le_one] at ht),
          trivial⟩))).intervalIntegrable
  -- Step 2: Combine the alternating sum and `K_{x₀}(dα)` into a single Bochner integral.
  have hsum_int : ∑ i : Fin (k + 1), q.toLocalCompletion ((-1 : ℝ) ^ (i : ℕ) •
        bastianiDeriv (fun y : E ↦
          frechetPoincareHomotopy hU_open hU_conv hx₀ α y (i.removeNth v)) x (v i)) =
      ∫ t in (0 : ℝ)..1, (∑ i : Fin (k + 1), fun t : ℝ ↦
        q.toLocalCompletion ((-1 : ℝ) ^ (i : ℕ) • G i t)) t := by
    simp only [Finset.sum_apply]
    rw [intervalIntegral.integral_finsetSum fun i _ ↦ hint_term i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul,
      poincare_homotopy_component_deriv_toLocalCompletion hU_open hU_conv hx₀ α hx v i q hq,
      ← intervalIntegral.integral_smul]
    exact intervalIntegral.integral_congr fun _ _ ↦ (map_smul q.toLocalCompletion _ _).symm
  rw [hsum_int, ← intervalIntegral.integral_add
    (IntervalIntegrable.sum Finset.univ fun i _ ↦ hint_term i) hint_Kda]
  -- Step 3: Simplify the combined integrand pointwise to `γ'(t)` via the alternating sum identity.
  let γ : ℝ → q.LocalCompletion := fun t ↦ t ^ (k + 1) • π (α (x₀ + t • (x - x₀)) v)
  let γ' : ℝ → q.LocalCompletion := fun t ↦
    ((k + 1 : ℝ) * t ^ k) • π (α (x₀ + t • (x - x₀)) v) +
      t ^ (k + 1) • π (bastianiDeriv (fun y : E ↦ α y v) (x₀ + t • (x - x₀)) (x - x₀))
  have hcongr_int : ∫ t in (0 : ℝ)..1,
      ((∑ i : Fin (k + 1), fun t : ℝ ↦
          q.toLocalCompletion ((-1 : ℝ) ^ (i : ℕ) • G i t)) t +
        q.toLocalCompletion (t ^ (k + 1) •
          frechetExtDeriv hU_open α (x₀ + t • (x - x₀)) (Fin.cons (x - x₀) v))) =
      ∫ t in (0 : ℝ)..1, γ' t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp only [Finset.sum_apply, ← map_sum, ← map_add]
    change π _ = γ' t
    rw [poincare_homotopy_integrand_sum_eq hU_open hU_conv hx₀ α hx v ht,
      map_add, map_smul, map_smul]
  rw [hcongr_int]
  -- Step 4: Evaluate `∫ t in 0..1, γ'(t) = γ(1) - γ(0) = π(α_x(v))` by the FTC.
  have hγ_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt γ (γ' t) t := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    have hxt : x₀ + t • (x - x₀) ∈ U := hU_conv.add_smul_sub_mem hx₀ hx ht
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ (k + 1)) ((k + 1 : ℝ) * t ^ k) t := by
      have hp := hasDerivAt_pow (k + 1) t
      simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using hp
    have h2 : HasDerivAt (fun s : ℝ ↦ π (α (x₀ + s • (x - x₀)) v))
        (π (bastianiDeriv (fun y : E ↦ α y v) (x₀ + t • (x - x₀)) (x - x₀))) t := by
      have hslope := hasDirectionalDerivAt_iff_tendsto.mp
        ((α.eval_hasDirectionalDerivAt hxt v).clm_comp π) (x - x₀)
      rw [hasDerivAt_iff_tendsto_slope_zero]
      rw [show (π.comp ((bastianiDeriv (fun p : E × (Fin (k + 1) → E) ↦ α p.1 p.2)
            (x₀ + t • (x - x₀), v)).comp (ContinuousLinearMap.inl ℝ E (Fin (k + 1) →
              E)))) (x - x₀) =
          π (bastianiDeriv (fun y : E ↦ α y v) (x₀ + t • (x - x₀)) (x - x₀)) by
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.inl_apply, α.baseDeriv_eq hxt v (x - x₀)]] at hslope
      exact hslope.congr fun _ ↦ by rw [add_smul, ← add_assoc]
    exact (HasDerivAt.smul h1 h2).congr_deriv (add_comm _ _)
  have hγ'_int : IntervalIntegrable γ' volume 0 1 :=
    (((continuous_const.mul (continuous_pow k)).continuousOn.smul
        (π.continuous.comp_continuousOn (hcont_seg v))).add
      ((continuous_pow (k + 1)).continuousOn.smul
        (π.continuous.comp_continuousOn (hcont_dseg v (x - x₀))))).intervalIntegrable
  simpa [γ, π] using intervalIntegral.integral_eq_sub_of_hasDerivAt hγ_deriv hγ'_int

include hU_conv hx₀ in
/-- **Fréchet Poincaré lemma**: every closed smooth Fréchet-valued `(k + 1)`-form on a convex open
set `U` with basepoint `x₀ ∈ U` is exact on `U`. -/
theorem exists_frechetExtDeriv_eq_of_convex {k : ℕ} (α : FrechetForm E F U (k + 1))
    (hclosed : ∀ x ∈ U, frechetExtDeriv hU_open α x = 0) :
    ∃ β : FrechetForm E F U k, ∀ x ∈ U, frechetExtDeriv hU_open β x = α x := by
  refine ⟨frechetPoincareHomotopy hU_open hU_conv hx₀ α, fun x hx ↦ ?_⟩
  have hhom := frechetExtDeriv_poincareHomotopy_add_poincareHomotopy_extDeriv
    hU_open hU_conv hx₀ α hx
  have hda0 : frechetExtDeriv hU_open α = 0 := by
    ext y v
    by_cases hy : y ∈ U
    · rw [hclosed y hy]
      rfl
    · rw [frechetExtDeriv_apply_of_notMem hU_open α hy]
      rfl
  rw [hda0, frechetPoincareHomotopy_zero, FrechetForm.zero_apply, add_zero] at hhom
  exact hhom

end PoincareAPI

end PoincareHomotopy

/-! ### Non-degenerate infinite-dimensional sanity check on `ℕ → ℝ` -/

section Examples

-- Sanity check on the non-normed Fréchet space `ℕ → ℝ`: `α(x)(v) = (x 0 * v 0 1) • (fun _ ↦ 1)`
-- satisfies `dα ≠ 0`, `d(dα) = 0`, and `d(K₀ α) + K₀(dα) = α` everywhere on `Set.univ`.
example :
    let : IsFrechetSpace ℝ ℝ := IsFrechetSpace.of_normed
    let : IsFrechetSpace ℝ (ℕ → ℝ) := IsFrechetSpace.pi (𝕜 := ℝ) (E := fun _ : ℕ ↦ ℝ)
    ¬ Module.Finite ℝ (ℕ → ℝ) ∧
    ∃ α : FrechetForm (ℕ → ℝ) (ℕ → ℝ) Set.univ 1,
      frechetExtDeriv isOpen_univ α ≠ 0 ∧
      frechetExtDeriv isOpen_univ (frechetExtDeriv isOpen_univ α) = 0 ∧
      ∀ x : ℕ → ℝ,
        frechetExtDeriv isOpen_univ
          (frechetPoincareHomotopy isOpen_univ convex_univ (mem_univ (0 : ℕ → ℝ)) α) x +
        frechetPoincareHomotopy isOpen_univ convex_univ (mem_univ (0 : ℕ → ℝ))
          (frechetExtDeriv isOpen_univ α) x = α x := by
  have : IsFrechetSpace ℝ ℝ := IsFrechetSpace.of_normed
  have : IsFrechetSpace ℝ (ℕ → ℝ) := IsFrechetSpace.pi (𝕜 := ℝ) (E := fun _ : ℕ ↦ ℝ)
  refine ⟨fun (_ : Module.Finite ℝ (ℕ → ℝ)) ↦
      Module.Finite.not_linearIndependent_of_infinite _ (Pi.linearIndependent_single_one ℕ ℝ), ?_⟩
  let α : FrechetForm (ℕ → ℝ) (ℕ → ℝ) Set.univ 1 :=
    { toFun := fun x ↦
        { toFun := fun v _ ↦ x 0 * v 0 1
          map_update_add' := fun _ i _ _ ↦ by fin_cases i; funext _; simp [mul_add]
          map_update_smul' := fun _ i _ _ ↦ by fin_cases i; funext _; simp [mul_left_comm]
          map_eq_zero_of_eq' :=
            fun _ i j _ hij ↦ by fin_cases i; fin_cases j; exact absurd rfl hij }
      contDiffOn := by
        have hx0 : ContDiffOn ⊤ (fun p : (ℕ → ℝ) × (Fin 1 → ℕ → ℝ) ↦ p.1 0)
            (Set.univ ×ˢ Set.univ) :=
          ContDiffOn.clm ((ContinuousLinearMap.proj (R := ℝ) (0 : ℕ)).comp
            (ContinuousLinearMap.fst ℝ (ℕ → ℝ) (Fin 1 → ℕ → ℝ)))
        have hv1 : ContDiffOn ⊤ (fun p : (ℕ → ℝ) × (Fin 1 → ℕ → ℝ) ↦ p.2 0 1)
            (Set.univ ×ˢ Set.univ) :=
          ContDiffOn.clm ((ContinuousLinearMap.proj (R := ℝ) (1 : ℕ)).comp
            ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
              (ContinuousLinearMap.snd ℝ (ℕ → ℝ) (Fin 1 → ℕ → ℝ))))
        exact ((hx0.smul hv1).smul (ContDiffOn.const (fun _ : ℕ ↦ (1 : ℝ)))).congr
          (isOpen_univ.prod isOpen_univ) fun _ _ ↦ by funext _; simp }
  refine ⟨α, ?_, frechetExtDeriv_frechetExtDeriv isOpen_univ α,
    fun x ↦ frechetExtDeriv_poincareHomotopy_add_poincareHomotopy_extDeriv
      isOpen_univ convex_univ (mem_univ (0 : ℕ → ℝ)) α (mem_univ x)⟩
  intro h0
  let e0 : ℕ → ℝ := Pi.single (0 : ℕ) 1
  let e1 : ℕ → ℝ := Pi.single (1 : ℕ) 1
  have heval := congrArg (fun f : ℕ → ℝ ↦ f 0)
    (DFunLike.congr_fun
      (congrArg (fun φ : FrechetForm (ℕ → ℝ) (ℕ → ℝ) Set.univ 2 ↦ φ 0) h0) ![e0, e1])
  rw [frechetExtDeriv_apply isOpen_univ α (mem_univ 0), Fin.sum_univ_two] at heval
  have hd_clm : ∀ (c : ℝ), HasDirectionalDerivAt (fun y : ℕ → ℝ ↦ fun _ : ℕ ↦ y 0 * c)
      ((ContinuousLinearMap.proj (R := ℝ) (0 : ℕ)).smulRight (fun _ : ℕ ↦ c)) 0 := fun c ↦ by
    rw [show (fun y : ℕ → ℝ ↦ fun _ : ℕ ↦ y 0 * c) =
      ((ContinuousLinearMap.proj (R := ℝ) (0 : ℕ)).smulRight (fun _ : ℕ ↦ c)) by
        funext _ _; simp [smul_eq_mul]]
    exact HasDirectionalDerivAt.clm _ 0
  have h1 : bastianiDeriv (fun y : ℕ → ℝ ↦ α y ((0 : Fin 2).removeNth ![e0, e1])) 0 e0 =
      fun _ : ℕ ↦ (1 : ℝ) := by
    rw [show (fun y : ℕ → ℝ ↦ α y ((0 : Fin 2).removeNth ![e0, e1])) =
      fun y : ℕ → ℝ ↦ fun _ : ℕ ↦ y 0 * (1 : ℝ) by funext _ _; simp [α, e1],
      (hd_clm 1).bastianiDeriv]
    funext _
    simp [e0]
  have h2 : bastianiDeriv (fun y : ℕ → ℝ ↦ α y ((1 : Fin 2).removeNth ![e0, e1])) 0 e1 = 0 := by
    rw [show (fun y : ℕ → ℝ ↦ α y ((1 : Fin 2).removeNth ![e0, e1])) =
      fun y : ℕ → ℝ ↦ fun _ : ℕ ↦ y 0 * (0 : ℝ) by
        funext _ _; simp [α, e0, Fin.removeNth, Fin.succAbove],
      (hd_clm 0).bastianiDeriv]
    funext _
    simp [e1]
  simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero, Fin.val_one, pow_one,
    neg_smul, Matrix.cons_val_one, h1, h2, neg_zero, add_zero, FrechetForm.zero_apply,
    zero_apply, Pi.zero_apply] at heval
  norm_num at heval

end Examples

end PaperLib.Geometry.Manifold
