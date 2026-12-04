/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Sphere.Degree

import TauCeti.Analysis.Normed.Module.Ball.Exterior

/-!
# Sphere Degree of Radial Normalizations and Connectedness of Hyperbolic Level Sets

This module extends `PaperLib.AlgebraicTopology.Sphere.Degree` with two complementary sets of
results, proved unconditionally under standard Lean axioms:

1. **Mapping-degree calculus for radial normalizations and linear isometries**:
   - Positive radial maps `f : sphere (0 : E) 1 → E` (`∀ x, ∃ c > 0, f x = c • x`) normalize to
     the identity map and therefore have mapping degree `1`.
   - Nowhere-zero maps `f : sphere (0 : E) 1 → E` lying in an open half-space (`0 < ⟪f x, v⟫`)
     normalize into a punctured sphere omitting `-(‖v‖⁻¹ • v)`, hence are null-homotopic with
     mapping degree `0`.
   - Along any path-connected parameter set `s ⊆ C`, continuous nowhere-zero families
     `H : C(C × sphere (0 : E) 1, E)` induce locally constant sphere mapping degree.
   - Post-composition by a linear isometry `ψ : E →ₗᵢ[ℝ] E` multiplies the sphere mapping degree by
     `SignType.sign (LinearMap.det ψ.toLinearMap)` (negating it when `det ψ = -1`).

2. **Exterior-of-ball connectedness and hyperbolic quadratic level sets**:
   - Path-connectedness of `{x : E | R < ‖x‖}` whenever `1 < Module.finrank ℝ E`, paired with the
     `finrank = 1` counterexample `{x : ℝ | 1 < ‖x‖}`.
   - Path-connectedness of the hyperbolic level set
     `hypLevelSet H K N := {c : H × K | ‖c.1‖ ^ 2 - ‖c.2‖ ^ 2 = N}` away from a ball across all
     three regimes `N > 0`, `N = 0`, and `N < 0` (together with compactness of the closed-ball
     cutoff `{c ∈ hypLevelSet H K N | ‖c.1‖ ^ 2 + ‖c.2‖ ^ 2 ≤ R}` and nonemptiness of its
     complement), plus `[Nontrivial]` concrete witnesses and `finrank = 1` sharpness
     counterexamples.

## Main definitions

- `ContinuousMap.unitSphereMap`: bundled continuous restriction of a linear isometry
  `ψ : E →ₗᵢ[R] F` to unit spheres.
- `TauCeti.hypLevelSet`: the hyperbolic quadratic level set
  `{(h, k) ∈ H × K | ‖h‖ ^ 2 - ‖k‖ ^ 2 = N}`.

## Main results

- `ContinuousMap.unitSphereMap_id`, `ContinuousMap.unitSphereMap_comp`,
  `ContinuousMap.normalizeToSphere_eq_id_of_pos_smul`,
  `ContinuousMap.sphereDegree_normalize_pos_smul`,
  `ContinuousMap.neg_normalize_notMem_range_of_pos_inner`,
  `ContinuousMap.nullhomotopic_normalize_pos_inner`,
  `ContinuousMap.sphereDegree_normalize_pos_inner`,
  `ContinuousMap.homotopic_normalize_of_joinedIn`,
  `ContinuousMap.sphereDegree_normalize_eq_of_isPathConnected`,
  `ContinuousMap.sphereDegree_comp_unitSphereMap`,
  `ContinuousMap.sphereDegree_comp_unitSphereMap_of_det_eq_one`,
  `ContinuousMap.sphereDegree_comp_unitSphereMap_of_det_eq_neg_one`.
- `TauCeti.isPathConnected_norm_gt`, `TauCeti.not_isPathConnected_norm_gt_real`,
  `TauCeti.not_isPathConnected_norm_gt_one_real`.
- `TauCeti.isPathConnected_hypLevelSet_of_pos`,
  `TauCeti.isPathConnected_hypLevelSet_sdiff_zero_of_pos`,
  `TauCeti.isPathConnected_hypLevelSet_zero_sdiff_zero`,
  `TauCeti.isPathConnected_hypLevelSet_inter_normSq_gt_of_neg`,
  `TauCeti.isCompact_hypLevelSet_inter_normSq_le`,
  `TauCeti.nonempty_hypLevelSet_inter_normSq_gt_of_neg`.

## References

- E. Outerelo and J. Ruíz, *Mapping Degree Theory*, Graduate Studies in Mathematics 108,
  American Mathematical Society, 2009, `doi:10.1090/gsm/108`.
- V. Guillemin and A. Pollack, *Differential Topology*, AMS Chelsea Publishing 370,
  American Mathematical Society, 2010, `doi:10.1090/chel/370`.
- J. R. Munkres, *Topology*, 2nd ed., Prentice Hall, Upper Saddle River, NJ, 2000,
  `ISBN 0-13-181629-2`.
-/

public section

noncomputable section

open Metric Module NormedSpace Set
open scoped unitInterval RealInnerProductSpace

universe w

/-! ### 1. Sphere degree of radial normalizations and linear-isometry post-composition -/

namespace ContinuousMap

section UnitSphereMap

variable {R E F G : Type*} [Semiring R] [SeminormedAddCommGroup E]
  [SeminormedAddCommGroup F] [SeminormedAddCommGroup G] [Module R E] [Module R F] [Module R G]

/-- Bundled continuous restriction of a linear isometry `ψ : E →ₗᵢ[R] F` to unit spheres. -/
def unitSphereMap (ψ : E →ₗᵢ[R] F) : C(sphere (0 : E) 1, sphere (0 : F) 1) :=
  ⟨ψ.unitSphereMap, ψ.continuous_unitSphereMap⟩

/-- Explicit definition of `ContinuousMap.unitSphereMap`. -/
theorem unitSphereMap_def (ψ : E →ₗᵢ[R] F) :
    unitSphereMap ψ = ⟨ψ.unitSphereMap, ψ.continuous_unitSphereMap⟩ := (rfl)

/-- Pointwise evaluation of `ContinuousMap.unitSphereMap`. -/
@[simp, grind =]
theorem unitSphereMap_apply (ψ : E →ₗᵢ[R] F) (x : sphere (0 : E) 1) :
    unitSphereMap ψ x = ψ.unitSphereMap x := (rfl)

/-- The unit sphere restriction of the identity linear isometry is the identity map. -/
@[simp]
theorem unitSphereMap_id :
    unitSphereMap (LinearIsometry.id : E →ₗᵢ[R] E) = ContinuousMap.id (sphere (0 : E) 1) := by
  ext x; simp

/-- Unit sphere restriction is functorial under composition of linear isometries. -/
@[simp]
theorem unitSphereMap_comp (φ : F →ₗᵢ[R] G) (ψ : E →ₗᵢ[R] F) :
    unitSphereMap (φ.comp ψ) = (unitSphereMap φ).comp (unitSphereMap ψ) := by
  ext x; simp

end UnitSphereMap

section NormalizeDegree

/-- If every value of `f : sphere (0 : E) 1 → E` is a positive scalar multiple of the input unit
vector, then `TauCeti.normalizeToSphere f hf h0` equals `ContinuousMap.id`. -/
theorem normalizeToSphere_eq_id_of_pos_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : sphere (0 : E) 1 → E) (hf : Continuous f)
    (h0 : ∀ x, f x ≠ 0) (hpos : ∀ x : sphere (0 : E) 1, ∃ c : ℝ, 0 < c ∧ f x = c • (x : E)) :
    TauCeti.normalizeToSphere f hf h0 = ContinuousMap.id (sphere (0 : E) 1) := by
  ext x
  obtain ⟨c, hc, hfx⟩ := hpos x
  rw [TauCeti.coe_normalizeToSphere_apply, hfx, normalize_smul_of_pos hc,
    normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp x.2)]
  rfl

/-- If `f : sphere (0 : E) 1 → E` maps every unit vector `x` to a positive multiple of `x`, then
its radial normalization has mapping degree `1`. -/
theorem sphereDegree_normalize_pos_smul {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (f : sphere (0 : E) 1 → E) (hf : Continuous f)
    (h0 : ∀ x, f x ≠ 0) (hpos : ∀ x : sphere (0 : E) 1, ∃ c : ℝ, 0 < c ∧ f x = c • (x : E)) :
    (TauCeti.normalizeToSphere f hf h0).sphereDegree = 1 := by
  rw [normalizeToSphere_eq_id_of_pos_smul f hf h0 hpos, sphereDegree_id]

/-- If `f : sphere (0 : E) 1 → E` lies in the open half-space `0 < ⟪·, v⟫`, then `v ≠ 0` and the
unit vector `-(‖v‖⁻¹ • v)` is not in the range of `TauCeti.normalizeToSphere f hf h0`. -/
theorem neg_normalize_notMem_range_of_pos_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] (f : sphere (0 : E) 1 → E) (hf : Continuous f)
    (h0 : ∀ x, f x ≠ 0) {v : E} (hv : ∀ x : sphere (0 : E) 1, 0 < ⟪f x, v⟫) :
    ∃ hv0 : v ≠ 0,
      (⟨-NormedSpace.normalize v,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_neg]; exact norm_normalize hv0)⟩ :
          sphere (0 : E) 1) ∉ Set.range (TauCeti.normalizeToSphere f hf h0) := by
  obtain ⟨x₀, hx₀⟩ := NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1) |>.mpr zero_le_one
  have hv0 : v ≠ 0 := by
    intro hveq
    have hlt := hv ⟨x₀, hx₀⟩
    rw [hveq, inner_zero_right] at hlt
    exact lt_irrefl 0 hlt
  refine ⟨hv0, ?_⟩
  rintro ⟨x, hx⟩
  have hval := congrArg (fun u : sphere (0 : E) 1 ↦ ⟪(u : E), NormedSpace.normalize v⟫) hx
  simp only [TauCeti.coe_normalizeToSphere_apply] at hval
  have hpos : 0 < ⟪NormedSpace.normalize (f x), NormedSpace.normalize v⟫ := by
    simp only [NormedSpace.normalize, real_inner_smul_left, real_inner_smul_right]
    have hfx : 0 < ‖f x‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (h0 x))
    have hnv : 0 < ‖v‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hv0)
    exact mul_pos hnv (mul_pos hfx (hv x))
  have hneg : ⟪-NormedSpace.normalize v, NormedSpace.normalize v⟫ = -1 := by
    rw [inner_neg_left, real_inner_self_eq_norm_sq, norm_normalize hv0, one_pow]
  linarith

/-- A continuous nowhere-zero map `f : sphere (0 : E) 1 → E` lying in an open half-space
`0 < ⟪f x, v⟫` has null-homotopic radial normalization. -/
theorem nullhomotopic_normalize_pos_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] (f : sphere (0 : E) 1 → E) (hf : Continuous f)
    (h0 : ∀ x, f x ≠ 0) (hv : ∃ v : E, ∀ x : sphere (0 : E) 1, 0 < ⟪f x, v⟫) :
    (TauCeti.normalizeToSphere f hf h0).Nullhomotopic := by
  obtain ⟨v, hv⟩ := hv
  obtain ⟨hv0, hp⟩ := neg_normalize_notMem_range_of_pos_inner f hf h0 hv
  let p : sphere (0 : E) 1 :=
    ⟨-NormedSpace.normalize v,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_neg]; exact norm_normalize hv0)⟩
  let g : C(sphere (0 : E) 1, ({p}ᶜ : Set (sphere (0 : E) 1))) :=
    ⟨fun x ↦ ⟨TauCeti.normalizeToSphere f hf h0 x,
      fun hx ↦ hp ⟨x, Set.mem_singleton_iff.mp hx⟩⟩,
      (TauCeti.normalizeToSphere f hf h0).continuous.subtype_mk _⟩
  have hfac : TauCeti.normalizeToSphere f hf h0 =
      (ContinuousMap.mk (Subtype.val : ({p}ᶜ : Set (sphere (0 : E) 1)) → sphere (0 : E) 1)
        continuous_subtype_val).comp g := rfl
  rw [hfac]
  exact (TauCeti.nullhomotopic_inclusion_sphere_compl_singleton p).comp_left g

/-- If `f : sphere (0 : E) 1 → E` is nowhere zero and satisfies `∃ v, ∀ x, 0 < ⟪f x, v⟫`, then
its radial normalization has mapping degree `0`. -/
theorem sphereDegree_normalize_pos_inner {E : Type w} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] (f : sphere (0 : E) 1 → E)
    (hf : Continuous f) (h0 : ∀ x, f x ≠ 0)
    (hv : ∃ v : E, ∀ x : sphere (0 : E) 1, 0 < ⟪f x, v⟫) :
    (TauCeti.normalizeToSphere f hf h0).sphereDegree = 0 :=
  (nullhomotopic_normalize_pos_inner f hf h0 hv).sphereDegree_eq_zero

/-- Along any path inside a subset `s ⊆ C` where a continuous family
`H : C(C × sphere (0 : E) 1, E)` stays nonzero, the radial normalizations at the endpoints are
homotopic. -/
theorem homotopic_normalize_of_joinedIn {C : Type*} [TopologicalSpace C] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set C} (H : C(C × sphere (0 : E) 1, E))
    (hH : ∀ c ∈ s, ∀ x, H (c, x) ≠ 0) {c₁ c₂ : C} (hjoin : JoinedIn s c₁ c₂)
    {hf₁ : Continuous (fun x ↦ H (c₁, x))} {h0₁ : ∀ x, H (c₁, x) ≠ 0}
    {hf₂ : Continuous (fun x ↦ H (c₂, x))} {h0₂ : ∀ x, H (c₂, x) ≠ 0} :
    (TauCeti.normalizeToSphere (fun x ↦ H (c₁, x)) hf₁ h0₁).Homotopic
      (TauCeti.normalizeToSphere (fun x ↦ H (c₂, x)) hf₂ h0₂) := by
  obtain ⟨γ, hγ⟩ := hjoin
  let G : I × sphere (0 : E) 1 → E := fun z ↦ H (γ z.1, z.2)
  have hG_cont : Continuous G := H.continuous.comp ((γ.continuous.comp continuous_fst).prodMk
    continuous_snd)
  have hG_ne : ∀ z, G z ≠ 0 := fun z ↦ hH (γ z.1) (hγ z.1) z.2
  refine ⟨{
    toFun := TauCeti.normalizeToSphere G hG_cont hG_ne
    continuous_toFun := (TauCeti.normalizeToSphere G hG_cont hG_ne).continuous
    map_zero_left x := Subtype.ext <| by
      simp [G, TauCeti.coe_normalizeToSphere_apply]
    map_one_left x := Subtype.ext <| by
      simp [G, TauCeti.coe_normalizeToSphere_apply] }⟩

/-- If `s : Set C` is path-connected and `H : C(C × sphere (0 : E) 1, E)` is nowhere zero on
`s × sphere (0 : E) 1`, then the mapping degree of the normalized slice `x ↦ H (c, x)` is
constant on `s`. -/
theorem sphereDegree_normalize_eq_of_isPathConnected {C : Type*} [TopologicalSpace C] {E : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {s : Set C} (hs : IsPathConnected s) (H : C(C × sphere (0 : E) 1, E))
    (hH : ∀ c ∈ s, ∀ x, H (c, x) ≠ 0) {c₁ c₂ : C} (hc₁ : c₁ ∈ s) (hc₂ : c₂ ∈ s)
    {hf₁ : Continuous (fun x ↦ H (c₁, x))} {h0₁ : ∀ x, H (c₁, x) ≠ 0}
    {hf₂ : Continuous (fun x ↦ H (c₂, x))} {h0₂ : ∀ x, H (c₂, x) ≠ 0} :
    (TauCeti.normalizeToSphere (fun x ↦ H (c₁, x)) hf₁ h0₁).sphereDegree =
      (TauCeti.normalizeToSphere (fun x ↦ H (c₂, x)) hf₂ h0₂).sphereDegree :=
  (homotopic_normalize_of_joinedIn H hH (hs.joinedIn c₁ hc₁ c₂ hc₂)).sphereDegree_eq

/-- Post-composing a continuous self-map of `sphere (0 : E) 1` with the unit sphere restriction of
a linear isometry `ψ : E →ₗᵢ[ℝ] E` multiplies its mapping degree by `sign (det ψ)`. -/
theorem sphereDegree_comp_unitSphereMap {E : Type w} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] (ψ : E →ₗᵢ[ℝ] E)
    (f : C(sphere (0 : E) 1, sphere (0 : E) 1)) :
    ((unitSphereMap ψ).comp f).sphereDegree =
      (SignType.sign (LinearMap.det ψ.toLinearMap) : ℤ) * f.sphereDegree := by
  rw [sphereDegree_comp]
  exact congrArg (· * f.sphereDegree) (sphereDegree_unitSphereMap ψ)

/-- Post-composing with a linear isometry of determinant `1` preserves `sphereDegree`. -/
theorem sphereDegree_comp_unitSphereMap_of_det_eq_one {E : Type w} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] {ψ : E →ₗᵢ[ℝ] E}
    (hψ : LinearMap.det ψ.toLinearMap = 1) (f : C(sphere (0 : E) 1, sphere (0 : E) 1)) :
    ((unitSphereMap ψ).comp f).sphereDegree = f.sphereDegree := by
  rw [sphereDegree_comp_unitSphereMap, hψ]
  simp

/-- Post-composing with a linear isometry of determinant `-1` negates `sphereDegree`. -/
theorem sphereDegree_comp_unitSphereMap_of_det_eq_neg_one {E : Type w} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] {ψ : E →ₗᵢ[ℝ] E}
    (hψ : LinearMap.det ψ.toLinearMap = -1) (f : C(sphere (0 : E) 1, sphere (0 : E) 1)) :
    ((unitSphereMap ψ).comp f).sphereDegree = -f.sphereDegree := by
  rw [sphereDegree_comp_unitSphereMap, hψ]
  simp

end NormalizeDegree

end ContinuousMap

/-! ### 2. Exterior-of-ball connectedness and hyperbolic quadratic level sets -/

namespace TauCeti

section Helpers

private lemma rank_one_lt_of_finrank {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : 1 < Module.finrank ℝ E) : 1 < Module.rank ℝ E := by
  rw [← Module.finrank_eq_rank]
  exact_mod_cast hE

private lemma isPathConnected_unitSphere_of_finrank {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hE : 1 < Module.finrank ℝ E) :
    IsPathConnected (sphere (0 : E) 1) :=
  isPathConnected_sphere (rank_one_lt_of_finrank hE) 0 zero_le_one

private lemma inv_norm_smul_mem_unitSphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E} (hv : 0 < ‖v‖) : ‖v‖⁻¹ • v ∈ sphere (0 : E) 1 := by
  simp [norm_smul, hv.ne']

private lemma sqrt_sq_smul_inv_norm_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E} {a : ℝ} (ha : ‖v‖ ^ 2 = a) (hv : 0 < ‖v‖) :
    Real.sqrt a • (‖v‖⁻¹ • v) = v := by
  rw [← ha, Real.sqrt_sq (norm_nonneg v), smul_smul, mul_inv_cancel₀ hv.ne', one_smul]

private lemma exists_mem_zero_of_joinedIn {X : Type*} [TopologicalSpace X] {s : Set X}
    {f : X → ℝ} (hf : Continuous f) {a b : X} (ha : f a ≤ 0) (hb : 0 ≤ f b)
    (hjoin : JoinedIn s a b) : ∃ x ∈ s, f x = 0 := by
  obtain ⟨γ, hγ⟩ := hjoin
  have hivt :=
    intermediate_value_Icc (zero_le_one (α := ℝ)) (hf.comp γ.continuous_extend).continuousOn
  rw [Function.comp_apply, γ.extend_zero, Function.comp_apply, γ.extend_one] at hivt
  obtain ⟨t, htI, ht⟩ := hivt ⟨ha, hb⟩
  exact ⟨γ ⟨t, htI⟩, hγ ⟨t, htI⟩, by simpa [← γ.extend_apply htI] using ht⟩

end Helpers

section BallExterior

/-- The exterior `{x : E | R < ‖x‖}` of any ball in a finite-dimensional real normed space of
dimension at least `2` is path-connected. -/
theorem isPathConnected_norm_gt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : 1 < Module.finrank ℝ E) (R : ℝ) :
    IsPathConnected {x : E | R < ‖x‖} := by
  convert TauCeti.isPathConnected_compl_closedBall (rank_one_lt_of_finrank hE) (0 : E) R using 1
  ext x
  simp [mem_closedBall, dist_zero_right]

/-- Sharpness counterexample in dimension `1`: `{x : ℝ | r < ‖x‖}` is never path-connected when
`0 ≤ r`. -/
theorem not_isPathConnected_norm_gt_real {r : ℝ} (hr : 0 ≤ r) :
    ¬ IsPathConnected {x : ℝ | r < ‖x‖} := by
  intro hpc
  have hm : -(r + 1) ∈ {x : ℝ | r < ‖x‖} := by
    rw [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
    linarith
  have hp : r + 1 ∈ {x : ℝ | r < ‖x‖} := by
    rw [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  obtain ⟨z, hmem, hz⟩ :=
    exists_mem_zero_of_joinedIn continuous_id (by dsimp; linarith) (by dsimp; linarith)
      (hpc.joinedIn (-(r + 1)) hm (r + 1) hp)
  simp only [Set.mem_ofPred_eq, id_eq] at hmem hz
  rw [hz, norm_zero] at hmem
  linarith

/-- Concrete `finrank = 1` sharpness witness: `{x : ℝ | 1 < ‖x‖}` is not path-connected. -/
theorem not_isPathConnected_norm_gt_one_real : ¬ IsPathConnected {x : ℝ | 1 < ‖x‖} :=
  not_isPathConnected_norm_gt_real zero_le_one

end BallExterior

section HyperbolicLevelSet

/-- The hyperbolic quadratic level set `{(h, k) ∈ H × K | ‖h‖^2 - ‖k‖^2 = N}`. -/
def hypLevelSet (H K : Type*) [NormedAddCommGroup H] [NormedAddCommGroup K] (N : ℝ) :
    Set (H × K) :=
  {c | ‖c.1‖ ^ 2 - ‖c.2‖ ^ 2 = N}

/-- Explicit definition of `TauCeti.hypLevelSet`. -/
theorem hypLevelSet_def (H K : Type*) [NormedAddCommGroup H] [NormedAddCommGroup K] (N : ℝ) :
    hypLevelSet H K N = {c | ‖c.1‖ ^ 2 - ‖c.2‖ ^ 2 = N} := (rfl)

/-- Membership criterion for `TauCeti.hypLevelSet`. -/
@[simp, grind =]
theorem mem_hypLevelSet_iff {H K : Type*} [NormedAddCommGroup H] [NormedAddCommGroup K]
    {N : ℝ} {c : H × K} : c ∈ hypLevelSet H K N ↔ ‖c.1‖ ^ 2 - ‖c.2‖ ^ 2 = N := Iff.rfl

/-- When `N ≠ 0`, the origin `(0, 0)` does not lie in `hypLevelSet H K N`. -/
theorem zero_notMem_hypLevelSet {H K : Type*} [NormedAddCommGroup H] [NormedAddCommGroup K]
    {N : ℝ} (hN : N ≠ 0) : (0 : H × K) ∉ hypLevelSet H K N := by
  simp [hN.symm]

/-- When `N ≠ 0`, removing `{0}` from `hypLevelSet H K N` leaves `hypLevelSet H K N` unchanged. -/
theorem hypLevelSet_sdiff_zero_eq_of_ne_zero {H K : Type*} [NormedAddCommGroup H]
    [NormedAddCommGroup K] {N : ℝ} (hN : N ≠ 0) :
    hypLevelSet H K N \ {0} = hypLevelSet H K N :=
  sdiff_singleton_eq_self (zero_notMem_hypLevelSet hN)

/-- In the positive regime `0 < N`, if `1 < Module.finrank ℝ H`, then `hypLevelSet H K N` is
path-connected (parametrized continuously by `(u, k) ↦ (√(‖k‖^2 + N) • u, k)`). -/
theorem isPathConnected_hypLevelSet_of_pos {H K : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [FiniteDimensional ℝ H] [NormedAddCommGroup K] [NormedSpace ℝ K]
    {N : ℝ} (hN : 0 < N) (hH : 1 < Module.finrank ℝ H) :
    IsPathConnected (hypLevelSet H K N) := by
  let Φ : H × K → H × K := fun p ↦ (Real.sqrt (‖p.2‖ ^ 2 + N) • p.1, p.2)
  have hΦ_cont : Continuous Φ := by fun_prop
  have hsH : IsPathConnected (sphere (0 : H) 1) := isPathConnected_unitSphere_of_finrank hH
  have himg : Φ '' (sphere (0 : H) 1 ×ˢ (univ : Set K)) = hypLevelSet H K N := by
    ext ⟨h, k⟩
    simp only [mem_image, mem_prod, mem_sphere_zero_iff_norm, mem_univ, and_true, Prod.exists,
      mem_hypLevelSet_iff, Φ]
    refine ⟨?_, fun hhk ↦ ?_⟩
    · rintro ⟨u, k', hu, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      simp only [norm_smul, hu, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [Real.sq_sqrt (by positivity)]
      ring
    · have hhsq : ‖h‖ ^ 2 = ‖k‖ ^ 2 + N := by linarith
      have hhpos : 0 < ‖h‖ := by
        rw [← Real.sqrt_sq (norm_nonneg h), hhsq]
        exact Real.sqrt_pos.mpr (by positivity)
      refine ⟨‖h‖⁻¹ • h, k, ?_, Prod.ext ?_ rfl⟩
      · simpa [mem_sphere_zero_iff_norm] using inv_norm_smul_mem_unitSphere hhpos
      · exact sqrt_sq_smul_inv_norm_smul hhsq hhpos
  rw [← himg]
  exact (hsH.prod isPathConnected_univ).image hΦ_cont

/-- In the positive regime `0 < N`, if `1 < Module.finrank ℝ H`, then `hypLevelSet H K N \ {0}`
is path-connected. -/
theorem isPathConnected_hypLevelSet_sdiff_zero_of_pos {H K : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [FiniteDimensional ℝ H] [NormedAddCommGroup K] [NormedSpace ℝ K]
    {N : ℝ} (hN : 0 < N) (hH : 1 < Module.finrank ℝ H) :
    IsPathConnected (hypLevelSet H K N \ {0}) := by
  rw [hypLevelSet_sdiff_zero_eq_of_ne_zero hN.ne']
  exact isPathConnected_hypLevelSet_of_pos hN hH

/-- On the null cone `N = 0`, if `1 < Module.finrank ℝ H` and `1 < Module.finrank ℝ K`, then
`hypLevelSet H K 0 \ {0}` is path-connected (parametrized by
`(u, v, t) ↦ (t • u, t • v)` on `S(H) × S(K) × (0, ∞)`). -/
theorem isPathConnected_hypLevelSet_zero_sdiff_zero {H K : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [FiniteDimensional ℝ H] [NormedAddCommGroup K] [NormedSpace ℝ K]
    [FiniteDimensional ℝ K] (hH : 1 < Module.finrank ℝ H) (hK : 1 < Module.finrank ℝ K) :
    IsPathConnected (hypLevelSet H K 0 \ {0}) := by
  let Φ : (H × K) × ℝ → H × K := fun z ↦ (z.2 • z.1.1, z.2 • z.1.2)
  have hΦ_cont : Continuous Φ := by fun_prop
  have hsH : IsPathConnected (sphere (0 : H) 1) := isPathConnected_unitSphere_of_finrank hH
  have hsK : IsPathConnected (sphere (0 : K) 1) := isPathConnected_unitSphere_of_finrank hK
  have hIoi : IsPathConnected (Ioi (0 : ℝ)) := (convex_Ioi (0 : ℝ)).isPathConnected nonempty_Ioi
  have himg : Φ '' ((sphere (0 : H) 1 ×ˢ sphere (0 : K) 1) ×ˢ Ioi (0 : ℝ)) =
      hypLevelSet H K 0 \ {0} := by
    ext ⟨h, k⟩
    simp only [mem_image, mem_prod, mem_sphere_zero_iff_norm, mem_Ioi, Prod.exists, mem_sdiff,
      mem_hypLevelSet_iff, mem_singleton_iff, Prod.mk_eq_zero, Φ]
    refine ⟨?_, fun ⟨hhk, hne⟩ ↦ ?_⟩
    · rintro ⟨u, v, t, ⟨⟨hu, hv⟩, ht⟩, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      refine ⟨?_, fun ⟨h0, _⟩ ↦ ?_⟩
      · simp [norm_smul, hu, hv]
      · have hnorm : ‖t • u‖ = 0 := by rw [h0, norm_zero]
        rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos ht] at hnorm
        exact ht.ne' hnorm
    · have hnorm_eq : ‖h‖ = ‖k‖ := by
        nlinarith [sub_eq_zero.mp hhk, norm_nonneg h, norm_nonneg k]
      have ht : 0 < ‖h‖ := by
        by_contra hle
        have h0 : ‖h‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg h)
        have k0 : ‖k‖ = 0 := hnorm_eq.symm.trans h0
        exact hne ⟨norm_eq_zero.mp h0, norm_eq_zero.mp k0⟩
      refine ⟨‖h‖⁻¹ • h, ‖h‖⁻¹ • k, ‖h‖, ⟨⟨?_, ?_⟩, ht⟩, Prod.ext ?_ ?_⟩
      · simpa [mem_sphere_zero_iff_norm] using inv_norm_smul_mem_unitSphere ht
      · simp [norm_smul, ← hnorm_eq, ht.ne']
      · simp [smul_smul, ht.ne']
      · simp [smul_smul, ht.ne']
  rw [← himg]
  exact ((hsH.prod hsK).prod hIoi).image hΦ_cont

private lemma isPathConnected_hypLevelSet_of_neg {H K : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    {N : ℝ} (hN : N < 0) (hK : 1 < Module.finrank ℝ K) :
    IsPathConnected (hypLevelSet H K N) := by
  let Φ : H × K → H × K := fun p ↦ (p.1, Real.sqrt (‖p.1‖ ^ 2 - N) • p.2)
  have hΦ_cont : Continuous Φ := by fun_prop
  have hsK : IsPathConnected (sphere (0 : K) 1) := isPathConnected_unitSphere_of_finrank hK
  have himg : Φ '' ((univ : Set H) ×ˢ sphere (0 : K) 1) = hypLevelSet H K N := by
    ext ⟨h, k⟩
    simp only [mem_image, mem_prod, mem_univ, mem_sphere_zero_iff_norm, true_and, Prod.exists,
      mem_hypLevelSet_iff, Φ]
    refine ⟨?_, fun hhk ↦ ?_⟩
    · rintro ⟨h', v, hv, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      simp only [norm_smul, hv, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [Real.sq_sqrt (by linarith [sq_nonneg ‖h'‖])]
      ring
    · have hksq : ‖k‖ ^ 2 = ‖h‖ ^ 2 - N := by linarith
      have hkpos : 0 < ‖k‖ := by
        rw [← Real.sqrt_sq (norm_nonneg k), hksq]
        exact Real.sqrt_pos.mpr (by linarith [sq_nonneg ‖h‖])
      refine ⟨h, ‖k‖⁻¹ • k, ?_, Prod.ext rfl ?_⟩
      · simpa [mem_sphere_zero_iff_norm] using inv_norm_smul_mem_unitSphere hkpos
      · exact sqrt_sq_smul_inv_norm_smul hksq hkpos
  rw [← himg]
  exact (isPathConnected_univ.prod hsK).image hΦ_cont

private lemma isPathConnected_hypLevelSet_inter_normSq_gt_of_add_nonneg {H K : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H] [NormedAddCommGroup K]
    [NormedSpace ℝ K] [FiniteDimensional ℝ K] {N : ℝ} (hN : N < 0) (hH : 1 < Module.finrank ℝ H)
    (hK : 1 < Module.finrank ℝ K) {R : ℝ} (hRN : 0 ≤ R + N) :
    IsPathConnected {c ∈ hypLevelSet H K N | R < ‖c.1‖ ^ 2 + ‖c.2‖ ^ 2} := by
  have hRN_nonneg : 0 ≤ (R + N) / 2 := by linarith
  let t₀ : ℝ := Real.sqrt ((R + N) / 2)
  let Φ : (H × K) × ℝ → H × K := fun z ↦ (z.2 • z.1.1, Real.sqrt (z.2 ^ 2 - N) • z.1.2)
  have hΦ_cont : Continuous Φ := by fun_prop
  have hsH : IsPathConnected (sphere (0 : H) 1) := isPathConnected_unitSphere_of_finrank hH
  have hsK : IsPathConnected (sphere (0 : K) 1) := isPathConnected_unitSphere_of_finrank hK
  have hIoi : IsPathConnected (Ioi t₀) := (convex_Ioi t₀).isPathConnected nonempty_Ioi
  have himg : Φ '' ((sphere (0 : H) 1 ×ˢ sphere (0 : K) 1) ×ˢ Ioi t₀) =
      {c ∈ hypLevelSet H K N | R < ‖c.1‖ ^ 2 + ‖c.2‖ ^ 2} := by
    ext ⟨h, k⟩
    simp only [mem_image, mem_prod, mem_sphere_zero_iff_norm, mem_Ioi, Prod.exists,
      Set.mem_ofPred_eq, mem_hypLevelSet_iff, Φ]
    refine ⟨?_, fun ⟨hhk, hR⟩ ↦ ?_⟩
    · rintro ⟨u, v, t, ⟨⟨hu, hv⟩, ht⟩, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      have ht0 : 0 ≤ t := (Real.sqrt_nonneg _).trans ht.le
      have ht2 : (R + N) / 2 < t ^ 2 := Real.lt_sq_of_sqrt_lt ht
      have hk2_nonneg : 0 ≤ t ^ 2 - N := by linarith [sq_nonneg t]
      simp only [norm_smul, hu, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg ht0,
        abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hk2_nonneg]
      exact ⟨by ring, by linarith⟩
    · have hh2 : (R + N) / 2 < ‖h‖ ^ 2 := by linarith [hhk, hR]
      have ht : t₀ < ‖h‖ := by
        rw [← Real.sqrt_sq (norm_nonneg h)]
        exact Real.sqrt_lt_sqrt hRN_nonneg hh2
      have hhpos : 0 < ‖h‖ := (Real.sqrt_nonneg _).trans_lt ht
      have hksq : ‖k‖ ^ 2 = ‖h‖ ^ 2 - N := by linarith [hhk]
      have hkpos : 0 < ‖k‖ := by
        rw [← Real.sqrt_sq (norm_nonneg k), hksq]
        exact Real.sqrt_pos.mpr (by linarith [sq_nonneg ‖h‖])
      refine ⟨‖h‖⁻¹ • h, ‖k‖⁻¹ • k, ‖h‖, ⟨⟨?_, ?_⟩, ht⟩, Prod.ext ?_ ?_⟩
      · simpa [mem_sphere_zero_iff_norm] using inv_norm_smul_mem_unitSphere hhpos
      · simpa [mem_sphere_zero_iff_norm] using inv_norm_smul_mem_unitSphere hkpos
      · simp [smul_smul, hhpos.ne']
      · exact sqrt_sq_smul_inv_norm_smul hksq hkpos
  rw [← himg]
  exact ((hsH.prod hsK).prod hIoi).image hΦ_cont

/-- In the negative regime `N < 0`, if `1 < Module.finrank ℝ H` and `1 < Module.finrank ℝ K`, then
for any `R : ℝ`, the ball exterior `{c ∈ hypLevelSet H K N | R < ‖c.1‖ ^ 2 + ‖c.2‖ ^ 2}` is
path-connected. -/
theorem isPathConnected_hypLevelSet_inter_normSq_gt_of_neg {H K : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [FiniteDimensional ℝ H] [NormedAddCommGroup K] [NormedSpace ℝ K]
    [FiniteDimensional ℝ K] {N : ℝ} (hN : N < 0) (hH : 1 < Module.finrank ℝ H)
    (hK : 1 < Module.finrank ℝ K) (R : ℝ) :
    IsPathConnected {c ∈ hypLevelSet H K N | R < ‖c.1‖ ^ 2 + ‖c.2‖ ^ 2} := by
  by_cases hRN : R + N < 0
  · have heq : {c ∈ hypLevelSet H K N | R < ‖c.1‖ ^ 2 + ‖c.2‖ ^ 2} = hypLevelSet H K N := by
      ext ⟨h, k⟩
      simp only [Set.mem_ofPred_eq, mem_hypLevelSet_iff, and_iff_left_iff_imp]
      intro hhk
      linarith [hhk, sq_nonneg ‖h‖]
    rw [heq]
    exact isPathConnected_hypLevelSet_of_neg hN hK
  · exact isPathConnected_hypLevelSet_inter_normSq_gt_of_add_nonneg hN hH hK (not_lt.mp hRN)

/-- For any finite-dimensional real normed spaces `H` and `K` and any `N, R : ℝ`, the closed
ball cutoff `{c ∈ hypLevelSet H K N | ‖c.1‖ ^ 2 + ‖c.2‖ ^ 2 ≤ R}` is compact. -/
theorem isCompact_hypLevelSet_inter_normSq_le {H K : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [FiniteDimensional ℝ H] [NormedAddCommGroup K] [NormedSpace ℝ K]
    [FiniteDimensional ℝ K] (N R : ℝ) :
    IsCompact {c ∈ hypLevelSet H K N | ‖c.1‖ ^ 2 + ‖c.2‖ ^ 2 ≤ R} := by
  have hclosed1 : IsClosed (hypLevelSet H K N) :=
    isClosed_eq (by fun_prop) continuous_const
  have hclosed2 : IsClosed {c : H × K | ‖c.1‖ ^ 2 + ‖c.2‖ ^ 2 ≤ R} :=
    isClosed_le (by fun_prop) continuous_const
  have hsub : {c ∈ hypLevelSet H K N | ‖c.1‖ ^ 2 + ‖c.2‖ ^ 2 ≤ R} ⊆
      closedBall (0 : H × K) (Real.sqrt (max R 0)) := by
    intro ⟨h, k⟩ ⟨_, hle⟩
    simp only [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    have hR : ‖h‖ ^ 2 + ‖k‖ ^ 2 ≤ max R 0 := hle.trans (le_max_left R 0)
    exact ⟨Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖k‖]),
      Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖h‖])⟩
  exact (isCompact_closedBall (0 : H × K) (Real.sqrt (max R 0))).of_isClosed_subset
    (hclosed1.inter hclosed2) hsub

/-- In the negative regime `N < 0`, when `H` and `K` are nontrivial, the exterior
`{c ∈ hypLevelSet H K N | R < ‖c.1‖ ^ 2 + ‖c.2‖ ^ 2}` is nonempty for every `R : ℝ`. -/
theorem nonempty_hypLevelSet_inter_normSq_gt_of_neg {H K : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [Nontrivial H] [NormedAddCommGroup K] [NormedSpace ℝ K] [Nontrivial K]
    {N : ℝ} (hN : N < 0) (R : ℝ) :
    {c ∈ hypLevelSet H K N | R < ‖c.1‖ ^ 2 + ‖c.2‖ ^ 2}.Nonempty := by
  obtain ⟨u, hu⟩ := NormedSpace.sphere_nonempty (E := H) (x := 0) (r := 1) |>.mpr zero_le_one
  obtain ⟨v, hv⟩ := NormedSpace.sphere_nonempty (E := K) (x := 0) (r := 1) |>.mpr zero_le_one
  rw [mem_sphere_zero_iff_norm] at hu hv
  let t : ℝ := Real.sqrt (max R 0 + 1)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have htsq : t ^ 2 = max R 0 + 1 := Real.sq_sqrt (by positivity)
  have hksq : 0 ≤ t ^ 2 - N := by linarith [sq_nonneg t]
  refine ⟨(t • u, Real.sqrt (t ^ 2 - N) • v), ?_⟩
  simp only [Set.mem_ofPred_eq, mem_hypLevelSet_iff, norm_smul, hu, hv, mul_one, Real.norm_eq_abs,
    abs_of_nonneg ht0, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hksq]
  exact ⟨by ring, by linarith [sq_nonneg t, le_max_left R 0, htsq]⟩

end HyperbolicLevelSet

end TauCeti

/-! ### 3. Concrete `[Nontrivial]` witnesses and `finrank = 1` sharpness counterexamples -/

section ConcreteWitnesses

namespace ContinuousMap

/-- Active `[Nontrivial]` witness for `ContinuousMap.sphereDegree_normalize_pos_smul`: radially
normalizing the inclusion of `S¹ ⊆ EuclideanSpace ℝ (Fin 2)` has mapping degree `1`. -/
theorem sphereDegree_normalize_id_euclideanSpace_two :
    (TauCeti.normalizeToSphere
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ (x : EuclideanSpace ℝ (Fin 2)))
      continuous_subtype_val (fun x ↦ ne_zero_of_mem_unit_sphere x)).sphereDegree = 1 :=
  sphereDegree_normalize_pos_smul _ continuous_subtype_val _
    fun _ ↦ ⟨1, one_pos, (one_smul _ _).symm⟩

/-- Active `[Nontrivial]` witness for `ContinuousMap.sphereDegree_normalize_pos_inner`: radially
normalizing the constant map `x ↦ e₀` on `S¹ ⊆ EuclideanSpace ℝ (Fin 2)` has mapping degree `0`. -/
theorem sphereDegree_normalize_const_euclideanSpace_two :
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    (TauCeti.normalizeToSphere
      (fun _ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ e0)
      continuous_const (fun _ ↦ by simp [e0])).sphereDegree = 0 := by
  intro e0
  refine sphereDegree_normalize_pos_inner _ continuous_const _ ⟨e0, fun _ ↦ ?_⟩
  simp [e0]

/-- Active `[Nontrivial]` witness for
`ContinuousMap.sphereDegree_comp_unitSphereMap_of_det_eq_neg_one`: composing with reflection across
`(ℝ ∙ e₀)ᗮ` on `S¹ ⊆ EuclideanSpace ℝ (Fin 2)` negates `sphereDegree`. -/
theorem sphereDegree_comp_reflection_euclideanSpace_two
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    ((unitSphereMap (ℝ ∙ e0)ᗮ.reflection.toLinearIsometry).comp f).sphereDegree =
      -f.sphereDegree := by
  intro e0
  have he0 : e0 ≠ 0 := by simp [e0]
  have hdet : LinearMap.det (ℝ ∙ e0)ᗮ.reflection.toLinearIsometry.toLinearMap = -1 := by
    change LinearMap.det (ℝ ∙ e0)ᗮ.reflection.toLinearMap = -1
    rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton he0,
      pow_one]
  exact sphereDegree_comp_unitSphereMap_of_det_eq_neg_one hdet f

end ContinuousMap

namespace TauCeti

/-- Active `[Nontrivial]` witness for `TauCeti.isPathConnected_norm_gt`: the exterior of any ball
in `EuclideanSpace ℝ (Fin 2)` is path-connected. -/
theorem isPathConnected_norm_gt_euclideanSpace_two (R : ℝ) :
    IsPathConnected {x : EuclideanSpace ℝ (Fin 2) | R < ‖x‖} :=
  isPathConnected_norm_gt (by simp) R

/-- Active `[Nontrivial]` witness for `TauCeti.isPathConnected_hypLevelSet_sdiff_zero_of_pos`:
`hypLevelSet (EuclideanSpace ℝ (Fin 2)) ℝ 1 \ {0}` is path-connected. -/
theorem isPathConnected_hypLevelSet_sdiff_zero_euclideanSpace_two_one :
    IsPathConnected (hypLevelSet (EuclideanSpace ℝ (Fin 2)) ℝ 1 \ {0}) :=
  isPathConnected_hypLevelSet_sdiff_zero_of_pos one_pos (by simp)

/-- Active `[Nontrivial]` witness for `TauCeti.isPathConnected_hypLevelSet_zero_sdiff_zero`:
the punctured null cone `hypLevelSet (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 0 \ {0}`
is path-connected. -/
theorem isPathConnected_hypLevelSet_zero_sdiff_zero_euclideanSpace_two :
    IsPathConnected
      (hypLevelSet (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 0 \ {0}) :=
  isPathConnected_hypLevelSet_zero_sdiff_zero (by simp) (by simp)

/-- Active `[Nontrivial]` witness for
`TauCeti.isPathConnected_hypLevelSet_inter_normSq_gt_of_neg`: the exterior of the ball of radius
`√2` in `hypLevelSet (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) (-1)` is
path-connected. -/
theorem isPathConnected_hypLevelSet_inter_normSq_gt_euclideanSpace_two :
    IsPathConnected
      {c ∈ hypLevelSet (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) (-1) |
        2 < ‖c.1‖ ^ 2 + ‖c.2‖ ^ 2} :=
  isPathConnected_hypLevelSet_inter_normSq_gt_of_neg (by norm_num) (by simp) (by simp) 2

/-- Active `[Nontrivial]` witness for `TauCeti.isCompact_hypLevelSet_inter_normSq_le`. -/
theorem isCompact_hypLevelSet_inter_normSq_le_euclideanSpace_two :
    IsCompact
      {c ∈ hypLevelSet (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) (-1) |
        ‖c.1‖ ^ 2 + ‖c.2‖ ^ 2 ≤ 2} :=
  isCompact_hypLevelSet_inter_normSq_le (-1) 2

/-- Sharpness witness for `N > 0`: when `Module.finrank ℝ H = 1` (`H = ℝ`), `hypLevelSet ℝ ℝ 1`
is not path-connected because `(1, 0)` and `(-1, 0)` lie in opposite components. -/
theorem not_isPathConnected_hypLevelSet_real_one :
    ¬ IsPathConnected (hypLevelSet ℝ ℝ 1) := by
  intro hpc
  have hm : ((-1 : ℝ), (0 : ℝ)) ∈ hypLevelSet ℝ ℝ 1 := by simp
  have hp : ((1 : ℝ), (0 : ℝ)) ∈ hypLevelSet ℝ ℝ 1 := by simp
  obtain ⟨z, hz_mem, hz0⟩ :=
    exists_mem_zero_of_joinedIn continuous_fst (by norm_num) (by norm_num)
      (hpc.joinedIn (-1, 0) hm (1, 0) hp)
  have hmem := mem_hypLevelSet_iff.mp hz_mem
  rw [hz0, norm_zero, zero_pow two_ne_zero, zero_sub] at hmem
  nlinarith [sq_nonneg ‖z.2‖]

/-- Sharpness witness for `N = 0`: when `Module.finrank ℝ K = 1` (`K = ℝ`),
`hypLevelSet (EuclideanSpace ℝ (Fin 2)) ℝ 0 \ {0}` is not path-connected. -/
theorem not_isPathConnected_hypLevelSet_zero_sdiff_zero_euclideanSpace_two_real :
    ¬ IsPathConnected (hypLevelSet (EuclideanSpace ℝ (Fin 2)) ℝ 0 \ {0}) := by
  intro hpc
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hm : (e0, (-1 : ℝ)) ∈ hypLevelSet (EuclideanSpace ℝ (Fin 2)) ℝ 0 \ {0} := by
    simp [he0]
  have hp : (e0, (1 : ℝ)) ∈ hypLevelSet (EuclideanSpace ℝ (Fin 2)) ℝ 0 \ {0} := by
    simp [he0]
  obtain ⟨z, hz_mem, hzero⟩ :=
    exists_mem_zero_of_joinedIn continuous_snd (by norm_num) (by norm_num)
      (hpc.joinedIn (e0, -1) hm (e0, 1) hp)
  have h1 : ‖z.1‖ ^ 2 - ‖z.2‖ ^ 2 = 0 := mem_hypLevelSet_iff.mp hz_mem.1
  rw [hzero, norm_zero, zero_pow two_ne_zero, sub_zero] at h1
  have hfst : z.1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
  exact hz_mem.2 (by simp [Prod.ext_iff, hfst, hzero])

/-- Sharpness witness for `N < 0`: when `Module.finrank ℝ H = 1` (`H = ℝ`),
`{c ∈ hypLevelSet ℝ (EuclideanSpace ℝ (Fin 2)) (-1) | 1 < ‖c.1‖ ^ 2 + ‖c.2‖ ^ 2}` is not
path-connected. -/
theorem not_isPathConnected_hypLevelSet_inter_normSq_gt_real_euclideanSpace_two :
    ¬ IsPathConnected
      {c ∈ hypLevelSet ℝ (EuclideanSpace ℝ (Fin 2)) (-1) | 1 < ‖c.1‖ ^ 2 + ‖c.2‖ ^ 2} := by
  intro hpc
  let k0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (Real.sqrt 2)
  have hk0 : ‖k0‖ ^ 2 = 2 := by
    simp [k0, abs_of_nonneg (Real.sqrt_nonneg 2)]
  have hm : ((-1 : ℝ), k0) ∈
      {c ∈ hypLevelSet ℝ (EuclideanSpace ℝ (Fin 2)) (-1) | 1 < ‖c.1‖ ^ 2 + ‖c.2‖ ^ 2} := by
    simp only [Set.mem_ofPred_eq, mem_hypLevelSet_iff, norm_neg, norm_one, one_pow, hk0]
    norm_num
  have hp : ((1 : ℝ), k0) ∈
      {c ∈ hypLevelSet ℝ (EuclideanSpace ℝ (Fin 2)) (-1) | 1 < ‖c.1‖ ^ 2 + ‖c.2‖ ^ 2} := by
    simp only [Set.mem_ofPred_eq, mem_hypLevelSet_iff, norm_one, one_pow, hk0]
    norm_num
  obtain ⟨z, ⟨hlev, hgt⟩, hzero⟩ :=
    exists_mem_zero_of_joinedIn continuous_fst (by norm_num) (by norm_num)
      (hpc.joinedIn (-1, k0) hm (1, k0) hp)
  rw [mem_hypLevelSet_iff] at hlev
  rw [hzero, norm_zero, zero_pow two_ne_zero] at hlev hgt
  linarith

end TauCeti

end ConcreteWitnesses

end
