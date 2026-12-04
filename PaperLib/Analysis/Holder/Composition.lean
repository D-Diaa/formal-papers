/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Holder.Normed
public import TauCeti.Topology.MetricSpace.Holder

import TauCeti.Analysis.SpecialFunctions.Pow.Holder

/-!
# Regularity and Discontinuity of Nemytskii Composition Operators on Hölder Spaces

This module formalizes Krylov's regularity and discontinuity results for nonlinear Nemytskii
composition operators `u ↦ (x ↦ F x (u x))` acting between Hölder spaces, proved unconditionally
under standard Lean axioms:

1. **Global Hölder and Lipschitz composition regularity**:
   - If `F x ξ` is uniformly `(δ₁ * δ₂)`-Hölder in `x` with constant `C₁` and uniformly
     `δ₂`-Hölder in `ξ` with constant `C₂`, then for every `δ₁`-Hölder map `u`, the composition
     `x ↦ F x (u x)` is `(δ₁ * δ₂)`-Hölder with constant `C₁ + C₂ * [u]_{δ₁}^{δ₂}`
     (`PaperLib.HolderWith.comp_nemytskii`, `PaperLib.MemHolder.comp_nemytskii`,
     `PaperLib.nnHolderNorm_comp_nemytskii_le`). When `F · 0` is uniformly bounded and
     `δ₁ * δ₂ > 0`, this induces `PaperLib.HolderSpace.compNemytskii` with the corresponding
     seminorm estimate `PaperLib.HolderSpace.nnHolderNorm_compNemytskii_le`.
   - For any exponent `α ∈ [0, ∞)` (including `α = 0`) and any `L`-Lipschitz map `f : Y → Z`,
     postcomposition `u ↦ f ∘ u` induces `PaperLib.HolderSpace.compLipschitz` satisfying
     `[f ∘ u]_α ≤ L * [u]_α` (`PaperLib.HolderSpace.nnHolderNorm_compLipschitz_le`) and
     `‖f ∘ u‖ ≤ ‖f 0‖ + L * ‖u‖` (`PaperLib.HolderSpace.norm_compLipschitz_le`).
2. **Discontinuity of Lipschitz and Hölder Nemytskii composition**:
   - **Lipschitz (`β = 1`) discontinuity**: for every `α ∈ (0, 1)`, the `1`-Lipschitz map
     `u ↦ |u|` on `HolderSpace α (Set.Icc (0 : ℝ) 1) ℝ` is discontinuous at `u₀(x) = x ^ α`
     (`PaperLib.HolderSpace.not_continuous_compLipschitz_abs`).
   - **Hölder (`δ₂ ∈ (0, 1)`) discontinuity**: whenever `0 < δ₁ < 1`, `0 < δ₂ < 1`, and `E, E₁`
     are nontrivial real normed spaces, the explicit autonomous map `u ↦ (x ↦ ‖u x‖ ^ δ₂)` is
     discontinuous both on `HolderSpace δ₁ E E₁ → HolderSpace (δ₁ * δ₂) E ℝ`
     (`PaperLib.HolderSpace.not_continuous_compNemytskii_norm_rpow`, with existential corollary
     `PaperLib.HolderSpace.exists_not_continuous_compNemytskii`) and in the unbounded
     basepoint-plus-seminorm topology (`PaperLib.not_continuous_holder_composition_norm_rpow`, with
     existential corollary `PaperLib.exists_holder_composition_not_continuous`).

## Main definitions

* `PaperLib.HolderSpace.compLipschitz`: autonomous Lipschitz composition operator
  `HolderSpace α X Y → HolderSpace α X Z` for every `α : ℝ≥0` (including `α = 0`).
* `PaperLib.HolderSpace.compNemytskii`: general non-autonomous Nemytskii composition operator
  between canonical bounded Hölder Banach spaces `TauCeti.HolderSpace`.

## Main results

* `PaperLib.HolderWith.comp_nemytskii`: quantitative Hölder bound for `x ↦ F x (u x)` on
  arbitrary pseudo-emetric spaces.
* `PaperLib.MemHolder.comp_nemytskii`: membership in `C^{0, δ₁ δ₂}` for `x ↦ F x (u x)`.
* `PaperLib.nnHolderNorm_comp_nemytskii_le`: seminorm bound
  `[x ↦ F x (u x)]_{δ₁ δ₂} ≤ C₁ + C₂ * [u]_{δ₁}^{δ₂}`.
* `PaperLib.HolderSpace.compLipschitz_def`, `PaperLib.HolderSpace.compLipschitz_apply`,
  `PaperLib.HolderSpace.compLipschitz_id`, `PaperLib.HolderSpace.compLipschitz_comp`,
  `PaperLib.HolderSpace.compLipschitz_const`,
  `PaperLib.HolderSpace.nnHolderNorm_compLipschitz_le`,
  `PaperLib.HolderSpace.norm_compLipschitz_le`: evaluation, functoriality, seminorm, and full
  norm estimates for `PaperLib.HolderSpace.compLipschitz`.
* `PaperLib.HolderSpace.compNemytskii_def`, `PaperLib.HolderSpace.compNemytskii_apply`,
  `PaperLib.HolderSpace.nnHolderNorm_compNemytskii_le`: evaluation and seminorm bound for
  `PaperLib.HolderSpace.compNemytskii`.
* `PaperLib.HolderSpace.not_continuous_compLipschitz_abs`: discontinuity of the `1`-Lipschitz
  composition map `u ↦ |u|` on `HolderSpace α (Set.Icc (0 : ℝ) 1) ℝ` for `α ∈ (0, 1)`.
* `PaperLib.HolderSpace.not_continuous_compNemytskii_norm_rpow`: discontinuity of the explicit
  autonomous operator `u ↦ (x ↦ ‖u x‖ ^ δ₂)` in `TauCeti.HolderSpace` for nontrivial real
  normed spaces and `δ₁, δ₂ ∈ (0, 1)` (with existential corollary
  `PaperLib.HolderSpace.exists_not_continuous_compNemytskii`).
* `PaperLib.not_continuous_holder_composition_norm_rpow`: discontinuity of
  `u ↦ (x ↦ ‖u x‖ ^ δ₂)` in the unbounded basepoint-plus-seminorm topology (with existential
  corollary `PaperLib.exists_holder_composition_not_continuous`).

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Hölder Spaces*, Graduate Studies
  in Mathematics 12, American Mathematical Society, Providence, RI, 1996, ISBN 0-8218-0569-X.

## Tags

Holder space, Nemytskii operator, superposition operator, Lipschitz composition, discontinuity
-/

public section

noncomputable section

open TauCeti (HolderSpace)
open TauCeti.HolderSpace
open scoped NNReal ENNReal BoundedContinuousFunction

namespace PaperLib

/-! ### General metric-space regularity of Nemytskii compositions -/

section MetricRegularity

variable {X Y Z : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [PseudoEMetricSpace Z]

/-- **Nemytskii composition preserves Hölder continuity with explicit constant.**
If `F : X → Y → Z` is `(δ₁ * δ₂)`-Hölder in `x` with uniform constant `C₁` and `δ₂`-Hölder in
`ξ` with uniform constant `C₂`, and `u : X → Y` is `δ₁`-Hölder with constant `C_u`, then
`x ↦ F x (u x)` is `(δ₁ * δ₂)`-Hölder with constant `C₁ + C₂ * C_u ^ (δ₂ : ℝ)`. -/
theorem HolderWith.comp_nemytskii {C₁ C₂ C_u δ₁ δ₂ : ℝ≥0} {F : X → Y → Z} {u : X → Y}
    (hFx : ∀ ξ, HolderWith C₁ (δ₁ * δ₂) fun x ↦ F x ξ)
    (hFξ : ∀ x, HolderWith C₂ δ₂ (F x))
    (hu : HolderWith C_u δ₁ u) :
    HolderWith (C₁ + C₂ * C_u ^ (δ₂ : ℝ)) (δ₁ * δ₂) fun x ↦ F x (u x) := by
  intro x y
  have h1 : edist (F x (u x)) (F x (u y)) ≤
      (C₂ * C_u ^ (δ₂ : ℝ) : ℝ≥0) * edist x y ^ ((δ₁ * δ₂ : ℝ≥0) : ℝ) := by
    calc
      edist (F x (u x)) (F x (u y))
          ≤ (C₂ : ℝ≥0∞) * edist (u x) (u y) ^ (δ₂ : ℝ) := hFξ x (u x) (u y)
      _ ≤ (C₂ : ℝ≥0∞) * ((C_u : ℝ≥0∞) * edist x y ^ (δ₁ : ℝ)) ^ (δ₂ : ℝ) := by
            gcongr
            exact hu x y
      _ = (C₂ : ℝ≥0∞) * ((C_u : ℝ≥0∞) ^ (δ₂ : ℝ) * (edist x y ^ (δ₁ : ℝ)) ^ (δ₂ : ℝ)) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ δ₂.coe_nonneg]
      _ = ((C₂ * C_u ^ (δ₂ : ℝ) : ℝ≥0) : ℝ≥0∞) * edist x y ^ ((δ₁ * δ₂ : ℝ≥0) : ℝ) := by
            rw [← ENNReal.rpow_mul, ← mul_assoc, ENNReal.coe_mul,
              ENNReal.coe_rpow_of_nonneg _ δ₂.coe_nonneg, NNReal.coe_mul]
  have h2 : edist (F x (u y)) (F y (u y)) ≤
      (C₁ : ℝ≥0∞) * edist x y ^ ((δ₁ * δ₂ : ℝ≥0) : ℝ) := hFx (u y) x y
  calc
    edist (F x (u x)) (F y (u y))
        ≤ edist (F x (u x)) (F x (u y)) + edist (F x (u y)) (F y (u y)) := edist_triangle _ _ _
    _ ≤ ((C₂ * C_u ^ (δ₂ : ℝ) : ℝ≥0) : ℝ≥0∞) * edist x y ^ ((δ₁ * δ₂ : ℝ≥0) : ℝ) +
          (C₁ : ℝ≥0∞) * edist x y ^ ((δ₁ * δ₂ : ℝ≥0) : ℝ) := add_le_add h1 h2
    _ = ((C₁ + C₂ * C_u ^ (δ₂ : ℝ) : ℝ≥0) : ℝ≥0∞) * edist x y ^ ((δ₁ * δ₂ : ℝ≥0) : ℝ) := by
          rw [ENNReal.coe_add, add_mul, add_comm]

/-- Qualitative version of `PaperLib.HolderWith.comp_nemytskii`: `MemHolder` is preserved under
Nemytskii composition with product exponent `δ₁ * δ₂`. -/
theorem MemHolder.comp_nemytskii {C₁ C₂ δ₁ δ₂ : ℝ≥0} {F : X → Y → Z} {u : X → Y}
    (hFx : ∀ ξ, HolderWith C₁ (δ₁ * δ₂) fun x ↦ F x ξ)
    (hFξ : ∀ x, HolderWith C₂ δ₂ (F x))
    (hu : MemHolder δ₁ u) :
    MemHolder (δ₁ * δ₂) fun x ↦ F x (u x) := by
  obtain ⟨C_u, huC⟩ := hu
  exact (HolderWith.comp_nemytskii hFx hFξ huC).memHolder

end MetricRegularity

/-- Explicit Hölder seminorm bound for Nemytskii composition. -/
theorem nnHolderNorm_comp_nemytskii_le {X Y Z : Type*} [MetricSpace X] [EMetricSpace Y]
    [EMetricSpace Z] {C₁ C₂ δ₁ δ₂ : ℝ≥0} {F : X → Y → Z} {u : X → Y}
    (hFx : ∀ ξ, HolderWith C₁ (δ₁ * δ₂) fun x ↦ F x ξ)
    (hFξ : ∀ x, HolderWith C₂ δ₂ (F x))
    (hu : MemHolder δ₁ u) :
    nnHolderNorm (δ₁ * δ₂) (fun x ↦ F x (u x)) ≤
      C₁ + C₂ * (nnHolderNorm δ₁ u) ^ (δ₂ : ℝ) :=
  (HolderWith.comp_nemytskii hFx hFξ hu.holderWith).nnholderNorm_le

/-! ### Private cusp and unit-vector helpers -/

section Helpers

private lemma holderWith_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C α : ℝ≥0} {f : X → Y} (h : ∀ x y, dist (f x) (f y) ≤ (C : ℝ) * dist x y ^ (α : ℝ)) :
    HolderWith C α f :=
  holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ h x y)

private lemma holderWith_min_one_norm_rpow {E : Type*} [SeminormedAddCommGroup E]
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) :
    HolderWith 1 α (fun x : E ↦ min 1 (‖x‖ ^ (α : ℝ))) := by
  have hmin : LipschitzWith 1 (fun t : ℝ ↦ min (1 : ℝ) t) :=
    (LipschitzWith.id (α := ℝ)).const_min 1
  have h := hmin.holderWith.comp (TauCeti.holderWith_norm_rpow (E := E) hα1)
  simpa only [NNReal.one_rpow, one_mul, Function.comp_def] using h

private lemma exists_unit_vector (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : ∃ e : E, ‖e‖ = 1 := by
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : E)
  refine ⟨‖e₀‖⁻¹ • e₀, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr he₀)]

private lemma memHolder_coe {α : ℝ≥0} {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (u : HolderSpace α X Y) : MemHolder α (u : X → Y) := by
  rw [← coe_toBoundedContinuousFunction]
  exact u.memHolder

private lemma cusp_nnHolderNorm_lower_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ₁ δ₂ : ℝ≥0} (hδ₁₀ : 0 < (δ₁ : ℝ)) {e : E} (he : ‖e‖ = 1) {c : ℝ} (hc : 0 < c)
    {g : E → ℝ} (hg : MemHolder (δ₁ * δ₂) g)
    (hdiff : |g ((c ^ (1 / (δ₁ : ℝ))) • e) - g 0| = (2 - (2 : ℝ) ^ (δ₂ : ℝ)) * c ^ (δ₂ : ℝ)) :
    2 - (2 : ℝ) ^ (δ₂ : ℝ) ≤ (nnHolderNorm (δ₁ * δ₂) g : ℝ) := by
  let xc : E := (c ^ (1 / (δ₁ : ℝ))) • e
  have hxc_norm : ‖xc‖ = c ^ (1 / (δ₁ : ℝ)) := by
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg (Real.rpow_nonneg hc.le _)]
  have hxc_pow1 : ‖xc‖ ^ (δ₁ : ℝ) = c := by
    rw [hxc_norm, ← Real.rpow_mul hc.le, one_div_mul_cancel hδ₁₀.ne', Real.rpow_one]
  have hxc_pow12 : ‖xc‖ ^ ((δ₁ * δ₂ : ℝ≥0) : ℝ) = c ^ (δ₂ : ℝ) := by
    rw [NNReal.coe_mul, Real.rpow_mul (norm_nonneg xc), hxc_pow1]
  have hhold := hg.holderWith.dist_le xc 0
  rw [Real.dist_eq, dist_zero_right, hdiff, hxc_pow12] at hhold
  exact le_of_mul_le_mul_right hhold (Real.rpow_pos_of_pos hc _)

end Helpers

/-! ### Bounded Hölder Banach space Nemytskii operator and Krylov's discontinuity theorem -/

namespace HolderSpace

variable {X Y Z : Type*} [MetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- **Autonomous Lipschitz composition operator between bounded Hölder Banach spaces.**
For any exponent `α ∈ [0, ∞)` (including `α = 0`) and any `L`-Lipschitz function `f : Y → Z`,
postcomposition `u ↦ f ∘ u` maps `HolderSpace α X Y` into `HolderSpace α X Z`. -/
def compLipschitz {L α : ℝ≥0} (f : Y → Z) (hf : LipschitzWith L f)
    (u : HolderSpace α X Y) : HolderSpace α X Z :=
  have hmem : MemHolder α (f ∘ u) := by
    simpa only [one_mul] using (memHolder_coe u).comp hf.holderWith.memHolder
  have hcont : Continuous (f ∘ u) := hf.continuous.comp u.continuous
  have hbdd : ∀ x y : X, dist (f (u x)) (f (u y)) ≤
      (L : ℝ) * (2 * ‖u.toBoundedContinuousFunction‖) := fun x y ↦ by
    calc
      dist (f (u x)) (f (u y)) ≤ (L : ℝ) * dist (u x) (u y) := hf.dist_le_mul (u x) (u y)
      _ ≤ (L : ℝ) * (2 * ‖u.toBoundedContinuousFunction‖) := by
            gcongr
            rw [dist_eq_norm]
            exact (norm_sub_le _ _).trans (by
              have hx := u.toBoundedContinuousFunction.norm_coe_le_norm x
              have hy := u.toBoundedContinuousFunction.norm_coe_le_norm y
              simp only [toBoundedContinuousFunction_apply] at hx hy
              linarith)
  ofBoundedContinuousFunction
    (BoundedContinuousFunction.mkOfBound ⟨f ∘ u, hcont⟩ _ hbdd) hmem

/-- Function-coercion characterization of `PaperLib.HolderSpace.compLipschitz`. -/
theorem compLipschitz_def {L α : ℝ≥0} (f : Y → Z) (hf : LipschitzWith L f)
    (u : HolderSpace α X Y) :
    (compLipschitz f hf u : X → Z) = f ∘ u :=
  funext fun x ↦ ofBoundedContinuousFunction_apply _ _ x

/-- Pointwise evaluation of `PaperLib.HolderSpace.compLipschitz`. -/
@[simp, grind =]
theorem compLipschitz_apply {L α : ℝ≥0} (f : Y → Z) (hf : LipschitzWith L f)
    (u : HolderSpace α X Y) (x : X) :
    compLipschitz f hf u x = f (u x) :=
  ofBoundedContinuousFunction_apply _ _ x

/-- Postcomposition with the identity map fixes `HolderSpace α X Y`. -/
@[simp]
theorem compLipschitz_id {α : ℝ≥0} (u : HolderSpace α X Y) :
    compLipschitz (id : Y → Y) LipschitzWith.id u = u := by
  ext x
  simp

/-- Functoriality of `PaperLib.HolderSpace.compLipschitz` under composition of Lipschitz maps. -/
theorem compLipschitz_comp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {L₁ L₂ α : ℝ≥0} {g : Z → W} {f : Y → Z}
    (hg : LipschitzWith L₁ g) (hf : LipschitzWith L₂ f) (u : HolderSpace α X Y) :
    compLipschitz g hg (compLipschitz f hf u) = compLipschitz (g ∘ f) (hg.comp hf) u := by
  ext x
  simp

/-- Postcomposition sends constant functions to constant functions. -/
@[simp]
theorem compLipschitz_const {L α : ℝ≥0} (f : Y → Z) (hf : LipschitzWith L f) (y : Y) :
    compLipschitz f hf (const (α := α) (X := X) y) = const (α := α) (X := X) (f y) := by
  ext x
  simp

/-- Hölder seminorm bound `[f ∘ u]_α ≤ L [u]_α` for `PaperLib.HolderSpace.compLipschitz`. -/
theorem nnHolderNorm_compLipschitz_le {L α : ℝ≥0} (f : Y → Z) (hf : LipschitzWith L f)
    (u : HolderSpace α X Y) :
    nnHolderNorm α (compLipschitz f hf u : X → Z) ≤ L * nnHolderNorm α (u : X → Y) := by
  rw [compLipschitz_def]
  have hFx (ξ : Y) : HolderWith 0 (α * 1) fun _ : X ↦ f ξ := HolderWith.const
  have hFξ (_ : X) : HolderWith L 1 f := hf.holderWith
  simpa only [mul_one, zero_add, NNReal.coe_one, NNReal.rpow_one, Function.comp_def] using
    PaperLib.nnHolderNorm_comp_nemytskii_le hFx hFξ (memHolder_coe u)

/-- Full `HolderSpace` norm bound `‖f ∘ u‖ ≤ ‖f 0‖ + L * ‖u‖` for
`PaperLib.HolderSpace.compLipschitz`. -/
theorem norm_compLipschitz_le {L α : ℝ≥0} (f : Y → Z) (hf : LipschitzWith L f)
    (u : HolderSpace α X Y) :
    ‖compLipschitz f hf u‖ ≤ ‖f 0‖ + (L : ℝ) * ‖u‖ := by
  let v := compLipschitz f hf u
  have hv_pt (x : X) : ‖v x‖ ≤ ‖f 0‖ + (L : ℝ) * ‖u.toBoundedContinuousFunction‖ := by
    calc
      ‖v x‖ = ‖f (u x)‖ := by rw [compLipschitz_apply]
      _ ≤ ‖f 0‖ + ‖f (u x) - f 0‖ := norm_le_norm_add_norm_sub' (f (u x)) (f 0)
      _ ≤ ‖f 0‖ + (L : ℝ) * dist (u x) 0 := by
            gcongr
            simpa only [dist_eq_norm] using hf.dist_le_mul (u x) 0
      _ ≤ ‖f 0‖ + (L : ℝ) * ‖u.toBoundedContinuousFunction‖ := by
            gcongr
            simpa only [dist_zero_right, toBoundedContinuousFunction_apply] using
              u.toBoundedContinuousFunction.norm_coe_le_norm x
  have hsup : ‖v.toBoundedContinuousFunction‖ ≤ ‖f 0‖ + (L : ℝ) * ‖u.toBoundedContinuousFunction‖ :=
    (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x ↦ by
      simpa only [toBoundedContinuousFunction_apply] using hv_pt x
  have hsemi : (nnHolderNorm α (v.toBoundedContinuousFunction : X → Z) : ℝ) ≤
      (L : ℝ) * (nnHolderNorm α (u.toBoundedContinuousFunction : X → Y) : ℝ) := by
    rw [coe_toBoundedContinuousFunction, coe_toBoundedContinuousFunction]
    exact_mod_cast nnHolderNorm_compLipschitz_le f hf u
  rw [norm_def v, norm_def u, mul_add]
  linarith

/-- **Discontinuity of the `1`-Lipschitz composition operator `u ↦ |u|` on `C_b^{0,α}([0, 1], ℝ)`.**
For any `α ∈ (0, 1)`, the absolute-value composition map `u ↦ |u|` from
`HolderSpace α (Set.Icc (0 : ℝ) 1) ℝ` to itself is not continuous (discontinuous at
`u₀(x) = x ^ α`). -/
theorem not_continuous_compLipschitz_abs
    {α : ℝ≥0} (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1) :
    ¬ Continuous (compLipschitz (X := Set.Icc (0 : ℝ) 1) (L := 1) (α := α) (abs : ℝ → ℝ)
      (LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa [Real.dist_eq] using abs_abs_sub_abs_le x y)) := by
  intro hcont
  let I := Set.Icc (0 : ℝ) 1
  have habs : LipschitzWith 1 (abs : ℝ → ℝ) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by simpa [Real.dist_eq] using abs_abs_sub_abs_le x y
  -- Step 1: Construct `u₀(x) = x ^ α` in `HolderSpace α [0, 1] ℝ`.
  let u₀Fun : I → ℝ := fun x ↦ (x : ℝ) ^ (α : ℝ)
  have hu₀_holder : HolderWith 1 α u₀Fun := by
    refine holderWith_of_dist_le fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq, Real.dist_eq]
    exact Real.abs_rpow_sub_rpow_le x.2.1 y.2.1 hα₀.le hα₁.le
  have hu₀_cont : Continuous u₀Fun := hu₀_holder.continuous (NNReal.coe_pos.mp hα₀)
  have hu₀_bdd : ∀ x y : I, dist (u₀Fun x) (u₀Fun y) ≤ 2 := fun x y ↦ by
    have hbound (z : I) : ‖u₀Fun z‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg z.2.1 _)]
      exact Real.rpow_le_one z.2.1 z.2.2 hα₀.le
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hbound x, hbound y])
  let u₀ : HolderSpace α I ℝ :=
    ofBoundedContinuousFunction (BoundedContinuousFunction.mkOfBound ⟨u₀Fun, hu₀_cont⟩ 2 hu₀_bdd)
      hu₀_holder.memHolder
  -- Step 2: Shift `u₀` by a small constant `ε` and lower-bound `[|u_ε| - |u₀|]_α ≥ 2`.
  rw [Metric.continuous_iff] at hcont
  obtain ⟨η, hη_pos, hη⟩ := hcont u₀ 2 two_pos
  let ε : ℝ := min (η / 2) 1
  have hε_pos : 0 < ε := lt_min (half_pos hη_pos) zero_lt_one
  have hε_le_one : ε ≤ 1 := min_le_right _ _
  have hε_lt_η : ε < η := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη_pos)
  let uε : HolderSpace α I ℝ := u₀ - const (α := α) (X := I) ε
  have hdist_u : dist uε u₀ < η := by
    rw [dist_eq_norm, show uε - u₀ = -const (α := α) (X := I) ε by simp [uε],
      norm_neg, norm_const, Real.norm_of_nonneg hε_pos.le]
    exact hε_lt_η
  let w : HolderSpace α I ℝ :=
    compLipschitz (X := I) (α := α) (abs : ℝ → ℝ) habs uε -
      compLipschitz (X := I) (α := α) (abs : ℝ → ℝ) habs u₀
  have hw_lt : ‖w‖ < 2 := by simpa [w, dist_eq_norm] using hη uε hdist_u
  let x₀ : I := ⟨0, le_rfl, zero_le_one⟩
  let xε : I := ⟨ε ^ (1 / (α : ℝ)), Real.rpow_nonneg hε_pos.le _,
    Real.rpow_le_one hε_pos.le hε_le_one (by positivity)⟩
  have hu₀_eval (x : I) : u₀ x = (x : ℝ) ^ (α : ℝ) := ofBoundedContinuousFunction_apply _ _ x
  have huε_eval (x : I) : uε x = (x : ℝ) ^ (α : ℝ) - ε := by
    rw [TauCeti.HolderSpace.sub_apply, hu₀_eval x, const_apply]
  have hw_eval (x : I) : w x = |(x : ℝ) ^ (α : ℝ) - ε| - |(x : ℝ) ^ (α : ℝ)| := by
    rw [TauCeti.HolderSpace.sub_apply, compLipschitz_apply, compLipschitz_apply, huε_eval x,
      hu₀_eval x]
  have hxε_pow : (xε : ℝ) ^ (α : ℝ) = ε := by
    change (ε ^ (1 / (α : ℝ))) ^ (α : ℝ) = ε
    rw [← Real.rpow_mul hε_pos.le, one_div_mul_cancel hα₀.ne', Real.rpow_one]
  have hw_x₀ : w x₀ = ε := by
    rw [hw_eval x₀]
    change |(0 : ℝ) ^ (α : ℝ) - ε| - |(0 : ℝ) ^ (α : ℝ)| = ε
    rw [Real.zero_rpow hα₀.ne', zero_sub, abs_neg, abs_zero, sub_zero, abs_of_pos hε_pos]
  have hw_xε : w xε = -ε := by
    rw [hw_eval xε, hxε_pow, sub_self, abs_zero, zero_sub, abs_of_pos hε_pos]
  have hdist_w : dist (w xε) (w x₀) = 2 * ε := by
    rw [Real.dist_eq, hw_xε, hw_x₀, show -ε - ε = -(2 * ε) by ring, abs_neg,
      abs_of_pos (mul_pos two_pos hε_pos)]
  have hdist_x : dist xε x₀ ^ (α : ℝ) = ε := by
    rw [Subtype.dist_eq, Real.dist_eq]
    change |ε ^ (1 / (α : ℝ)) - 0| ^ (α : ℝ) = ε
    rw [sub_zero, abs_of_nonneg (Real.rpow_nonneg hε_pos.le _),
      ← Real.rpow_mul hε_pos.le, one_div_mul_cancel hα₀.ne', Real.rpow_one]
  have hhold := w.holderWith.dist_le xε x₀
  rw [hdist_w, hdist_x] at hhold
  have hsemi_ge : 2 ≤ (nnHolderNorm α (w : I → ℝ) : ℝ) :=
    le_of_mul_le_mul_right hhold hε_pos
  have hnorm_ge : 2 ≤ ‖w‖ := by
    rw [norm_def, coe_toBoundedContinuousFunction]
    linarith [norm_nonneg w.toBoundedContinuousFunction]
  linarith

/-- **Nemytskii composition operator between bounded Hölder Banach spaces.**
Given `F : X → Y → Z` that is uniformly `(δ₁ * δ₂)`-Hölder in `x`, uniformly `δ₂`-Hölder in `ξ`,
and uniformly bounded along `ξ = 0`, composition `u ↦ (x ↦ F x (u x))` maps
`HolderSpace δ₁ X Y` into `HolderSpace (δ₁ * δ₂) X Z`. -/
def compNemytskii {C₁ C₂ δ₁ δ₂ : ℝ≥0} (hδ₁₂ : 0 < (δ₁ * δ₂ : ℝ≥0))
    (F : X → Y → Z) (hFx : ∀ ξ, HolderWith C₁ (δ₁ * δ₂) fun x ↦ F x ξ)
    (hFξ : ∀ x, HolderWith C₂ δ₂ (F x))
    (hF0 : ∃ M : ℝ, ∀ x : X, ‖F x 0‖ ≤ M)
    (u : HolderSpace δ₁ X Y) : HolderSpace (δ₁ * δ₂) X Z :=
  have hmem : MemHolder (δ₁ * δ₂) (fun x ↦ F x (u x)) :=
    PaperLib.MemHolder.comp_nemytskii hFx hFξ (memHolder_coe u)
  have hcont : Continuous (fun x ↦ F x (u x)) := hmem.holderWith.continuous hδ₁₂
  let M : ℝ := Classical.choose hF0
  have hM : ∀ x : X, ‖F x 0‖ ≤ M := Classical.choose_spec hF0
  have hbdd : ∀ x y : X, dist (F x (u x)) (F y (u y)) ≤
      2 * (max M 0 + C₂ * ‖u.toBoundedContinuousFunction‖ ^ (δ₂ : ℝ)) := fun x y ↦ by
    have hnorm (z : X) :
        ‖F z (u z)‖ ≤ max M 0 + C₂ * ‖u.toBoundedContinuousFunction‖ ^ (δ₂ : ℝ) := by
      have h1 : ‖F z (u z) - F z 0‖ ≤ (C₂ : ℝ) * ‖u z‖ ^ (δ₂ : ℝ) := by
        simpa [dist_eq_norm] using (hFξ z).dist_le (u z) 0
      have h2 : ‖u z‖ ^ (δ₂ : ℝ) ≤ ‖u.toBoundedContinuousFunction‖ ^ (δ₂ : ℝ) := by
        refine Real.rpow_le_rpow (norm_nonneg _) ?_ δ₂.coe_nonneg
        rw [← toBoundedContinuousFunction_apply]
        exact u.toBoundedContinuousFunction.norm_coe_le_norm z
      have h3 : ‖F z (u z)‖ ≤ ‖F z 0‖ + ‖F z (u z) - F z 0‖ :=
        norm_le_norm_add_norm_sub' (F z (u z)) (F z 0)
      have h4 : (C₂ : ℝ) * ‖u z‖ ^ (δ₂ : ℝ) ≤
          (C₂ : ℝ) * ‖u.toBoundedContinuousFunction‖ ^ (δ₂ : ℝ) :=
        mul_le_mul_of_nonneg_left h2 C₂.coe_nonneg
      linarith [hM z, le_max_left M 0]
    calc
      dist (F x (u x)) (F y (u y)) = ‖F x (u x) - F y (u y)‖ := dist_eq_norm _ _
      _ ≤ ‖F x (u x)‖ + ‖F y (u y)‖ := norm_sub_le _ _
      _ ≤ _ := by linarith [hnorm x, hnorm y]
  ofBoundedContinuousFunction (BoundedContinuousFunction.mkOfBound ⟨_, hcont⟩ _ hbdd) hmem

/-- Function-coercion characterization of `PaperLib.HolderSpace.compNemytskii`. -/
theorem compNemytskii_def {C₁ C₂ δ₁ δ₂ : ℝ≥0} (hδ₁₂ : 0 < (δ₁ * δ₂ : ℝ≥0))
    (F : X → Y → Z) (hFx : ∀ ξ, HolderWith C₁ (δ₁ * δ₂) fun x ↦ F x ξ)
    (hFξ : ∀ x, HolderWith C₂ δ₂ (F x))
    (hF0 : ∃ M : ℝ, ∀ x : X, ‖F x 0‖ ≤ M)
    (u : HolderSpace δ₁ X Y) :
    (compNemytskii hδ₁₂ F hFx hFξ hF0 u : X → Z) = fun x ↦ F x (u x) :=
  funext fun x ↦ ofBoundedContinuousFunction_apply _ _ x

/-- Pointwise evaluation of `PaperLib.HolderSpace.compNemytskii`. -/
@[simp, grind =]
theorem compNemytskii_apply {C₁ C₂ δ₁ δ₂ : ℝ≥0} (hδ₁₂ : 0 < (δ₁ * δ₂ : ℝ≥0))
    (F : X → Y → Z) (hFx : ∀ ξ, HolderWith C₁ (δ₁ * δ₂) fun x ↦ F x ξ)
    (hFξ : ∀ x, HolderWith C₂ δ₂ (F x))
    (hF0 : ∃ M : ℝ, ∀ x : X, ‖F x 0‖ ≤ M)
    (u : HolderSpace δ₁ X Y) (x : X) :
    compNemytskii hδ₁₂ F hFx hFξ hF0 u x = F x (u x) :=
  ofBoundedContinuousFunction_apply _ _ x

/-- Hölder seminorm bound `[x ↦ F x (u x)]_{δ₁ δ₂} ≤ C₁ + C₂ [u]_{δ₁}^{δ₂}` for
`PaperLib.HolderSpace.compNemytskii`. -/
theorem nnHolderNorm_compNemytskii_le {C₁ C₂ δ₁ δ₂ : ℝ≥0} (hδ₁₂ : 0 < (δ₁ * δ₂ : ℝ≥0))
    (F : X → Y → Z) (hFx : ∀ ξ, HolderWith C₁ (δ₁ * δ₂) fun x ↦ F x ξ)
    (hFξ : ∀ x, HolderWith C₂ δ₂ (F x))
    (hF0 : ∃ M : ℝ, ∀ x : X, ‖F x 0‖ ≤ M)
    (u : HolderSpace δ₁ X Y) :
    nnHolderNorm (δ₁ * δ₂) (compNemytskii hδ₁₂ F hFx hFξ hF0 u : X → Z) ≤
      C₁ + C₂ * (nnHolderNorm δ₁ (u : X → Y)) ^ (δ₂ : ℝ) := by
  rw [compNemytskii_def]
  exact PaperLib.nnHolderNorm_comp_nemytskii_le hFx hFξ (memHolder_coe u)

/-- **Discontinuity of the autonomous Hölder Nemytskii operator `u ↦ (x ↦ ‖u x‖ ^ δ₂)` on
`TauCeti.HolderSpace`.**
For any nontrivial real normed spaces `E` and `E₁` and any exponents `δ₁, δ₂ ∈ (0, 1)`, the
explicit autonomous map `F x ξ = ‖ξ‖ ^ (δ₂ : ℝ)` (constant in `x`, `(1, δ₂)`-Hölder in `ξ`, with
`F x 0 = 0`) induces a discontinuous operator
`compNemytskii : HolderSpace δ₁ E E₁ → HolderSpace (δ₁ * δ₂) E ℝ`. -/
theorem not_continuous_compNemytskii_norm_rpow
    {E E₁ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [Nontrivial E₁]
    {δ₁ δ₂ : ℝ≥0} (hδ₁₀ : 0 < (δ₁ : ℝ)) (hδ₁₁ : (δ₁ : ℝ) < 1)
    (hδ₂₀ : 0 < (δ₂ : ℝ)) (hδ₂₁ : (δ₂ : ℝ) < 1) :
    ¬ Continuous (compNemytskii (C₁ := 0) (C₂ := 1) (δ₁ := δ₁) (δ₂ := δ₂)
      (mul_pos (NNReal.coe_pos.mp hδ₁₀) (NNReal.coe_pos.mp hδ₂₀))
      (fun (_ : E) (ξ : E₁) ↦ ‖ξ‖ ^ (δ₂ : ℝ))
      (fun _ ↦ HolderWith.const)
      (fun _ ↦ TauCeti.holderWith_norm_rpow hδ₂₁.le)
      ⟨0, fun _ ↦ by simp [Real.zero_rpow hδ₂₀.ne']⟩) := by
  let F : E → E₁ → ℝ := fun _ ξ ↦ ‖ξ‖ ^ (δ₂ : ℝ)
  have hFx (ξ : E₁) : HolderWith 0 (δ₁ * δ₂) fun _ : E ↦ F 0 ξ := HolderWith.const
  have hFξ (x : E) : HolderWith 1 δ₂ (F x) := TauCeti.holderWith_norm_rpow hδ₂₁.le
  have hF0 : ∃ M : ℝ, ∀ x : E, ‖F x 0‖ ≤ M :=
    ⟨0, fun _ ↦ by simp [F, Real.zero_rpow hδ₂₀.ne']⟩
  have hδ₁₂ : 0 < (δ₁ * δ₂ : ℝ≥0) := mul_pos (NNReal.coe_pos.mp hδ₁₀) (NNReal.coe_pos.mp hδ₂₀)
  intro hcont
  obtain ⟨e, he_norm⟩ := exists_unit_vector E
  obtain ⟨e₁, he₁_norm⟩ := exists_unit_vector E₁
  -- Step 1: Build the truncated cusp profile `u(x) = min 1 ‖x‖^δ₁ • e₁` in `HolderSpace`.
  let uFun : E → E₁ := fun x ↦ (min 1 (‖x‖ ^ (δ₁ : ℝ))) • e₁
  have hu_holder : HolderWith 1 δ₁ uFun := by
    refine holderWith_of_dist_le fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hsub : uFun x - uFun y = (min 1 (‖x‖ ^ (δ₁ : ℝ)) - min 1 (‖y‖ ^ (δ₁ : ℝ))) • e₁ :=
      (sub_smul _ _ _).symm
    rw [hsub, norm_smul, he₁_norm, mul_one, Real.norm_eq_abs]
    simpa [Real.dist_eq, dist_eq_norm] using
      (holderWith_min_one_norm_rpow (E := E) hδ₁₁.le).dist_le x y
  have hu_cont : Continuous uFun := hu_holder.continuous (NNReal.coe_pos.mp hδ₁₀)
  have hu_bdd : ∀ x y : E, dist (uFun x) (uFun y) ≤ 2 := fun x y ↦ by
    have hbound (z : E) : ‖uFun z‖ ≤ 1 := by
      rw [norm_smul, he₁_norm, mul_one, Real.norm_of_nonneg
        (le_min zero_le_one (Real.rpow_nonneg (norm_nonneg z) _))]
      exact min_le_left _ _
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hbound x, hbound y])
  let u : HolderSpace δ₁ E E₁ :=
    ofBoundedContinuousFunction (BoundedContinuousFunction.mkOfBound ⟨uFun, hu_cont⟩ 2 hu_bdd)
      hu_holder.memHolder
  -- Step 2: Shift `u` by `c • e₁` and bound the `(δ₁ * δ₂)`-Hölder seminorm below by `2 - 2^δ₂`.
  have h2pow_lt : (2 : ℝ) ^ (δ₂ : ℝ) < 2 := by
    calc
      (2 : ℝ) ^ (δ₂ : ℝ) < (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hδ₂₁
      _ = 2 := Real.rpow_one 2
  have hε_pos : 0 < 2 - (2 : ℝ) ^ (δ₂ : ℝ) := by linarith
  rw [Metric.continuous_iff] at hcont
  obtain ⟨η, hη_pos, hη⟩ := hcont u (2 - (2 : ℝ) ^ (δ₂ : ℝ)) hε_pos
  let c : ℝ := min (η / 2) 1
  have hc_pos : 0 < c := lt_min (half_pos hη_pos) zero_lt_one
  have hc_le_one : c ≤ 1 := min_le_right _ _
  have hc_lt_η : c < η := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη_pos)
  let v : HolderSpace δ₁ E E₁ := u + const (α := δ₁) (X := E) (c • e₁)
  have hdist_uv : dist v u < η := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_const, norm_smul, he₁_norm, mul_one,
      Real.norm_of_nonneg hc_pos.le]
    exact hc_lt_η
  let g : HolderSpace (δ₁ * δ₂) E ℝ :=
    compNemytskii hδ₁₂ F hFx hFξ hF0 v - compNemytskii hδ₁₂ F hFx hFξ hF0 u
  have hg_lt : ‖g‖ < 2 - (2 : ℝ) ^ (δ₂ : ℝ) := by
    simpa [g, dist_eq_norm] using hη v hdist_uv
  let xc : E := (c ^ (1 / (δ₁ : ℝ))) • e
  have hxc_pow1 : ‖xc‖ ^ (δ₁ : ℝ) = c := by
    rw [norm_smul, he_norm, mul_one, Real.norm_of_nonneg (Real.rpow_nonneg hc_pos.le _),
      ← Real.rpow_mul hc_pos.le, one_div_mul_cancel hδ₁₀.ne', Real.rpow_one]
  have hmin_xc : min 1 (‖xc‖ ^ (δ₁ : ℝ)) = c := by rw [hxc_pow1, min_eq_right hc_le_one]
  have hmin_0 : min 1 (‖(0 : E)‖ ^ (δ₁ : ℝ)) = 0 := by
    rw [norm_zero, Real.zero_rpow hδ₁₀.ne', min_eq_right zero_le_one]
  have hu_eval (x : E) : u x = (min 1 (‖x‖ ^ (δ₁ : ℝ))) • e₁ :=
    ofBoundedContinuousFunction_apply _ _ x
  have hv_eval (x : E) : v x = (min 1 (‖x‖ ^ (δ₁ : ℝ)) + c) • e₁ := by
    rw [TauCeti.HolderSpace.add_apply, hu_eval x, const_apply, add_smul]
  have hval_u (x : E) : F x (u x) = (min 1 (‖x‖ ^ (δ₁ : ℝ))) ^ (δ₂ : ℝ) := by
    rw [hu_eval x]
    simp only [F, norm_smul, he₁_norm, mul_one, Real.norm_of_nonneg
      (le_min zero_le_one (Real.rpow_nonneg (norm_nonneg x) _))]
  have hval_v (x : E) : F x (v x) = (min 1 (‖x‖ ^ (δ₁ : ℝ)) + c) ^ (δ₂ : ℝ) := by
    rw [hv_eval x]
    simp only [F, norm_smul, he₁_norm, mul_one, Real.norm_of_nonneg
      (add_nonneg (le_min zero_le_one (Real.rpow_nonneg (norm_nonneg x) _)) hc_pos.le)]
  have hg_eval (x : E) : g x = F x (v x) - F x (u x) := by
    rw [TauCeti.HolderSpace.sub_apply, compNemytskii_apply, compNemytskii_apply]
  have hg_xc : g xc = (2 : ℝ) ^ (δ₂ : ℝ) * c ^ (δ₂ : ℝ) - c ^ (δ₂ : ℝ) := by
    rw [hg_eval xc, hval_v xc, hval_u xc, hmin_xc, show c + c = 2 * c by ring,
      Real.mul_rpow zero_le_two hc_pos.le]
  have hg_0 : g 0 = c ^ (δ₂ : ℝ) := by
    rw [hg_eval 0, hval_v 0, hval_u 0, hmin_0, zero_add, Real.zero_rpow hδ₂₀.ne', sub_zero]
  have hdiff : |g xc - g 0| = (2 - (2 : ℝ) ^ (δ₂ : ℝ)) * c ^ (δ₂ : ℝ) := by
    rw [hg_xc, hg_0, show ((2 : ℝ) ^ (δ₂ : ℝ) * c ^ (δ₂ : ℝ) - c ^ (δ₂ : ℝ)) - c ^ (δ₂ : ℝ) =
      -((2 - (2 : ℝ) ^ (δ₂ : ℝ)) * c ^ (δ₂ : ℝ)) by ring, abs_neg,
      abs_of_pos (mul_pos hε_pos (Real.rpow_pos_of_pos hc_pos _))]
  have hg_mem : MemHolder (δ₁ * δ₂) (g : E → ℝ) := memHolder_coe g
  have hsemi_ge : 2 - (2 : ℝ) ^ (δ₂ : ℝ) ≤ (nnHolderNorm (δ₁ * δ₂) (g : E → ℝ) : ℝ) :=
    cusp_nnHolderNorm_lower_bound hδ₁₀ he_norm hc_pos hg_mem hdiff
  have hnorm_ge : 2 - (2 : ℝ) ^ (δ₂ : ℝ) ≤ ‖g‖ := by
    rw [norm_def, coe_toBoundedContinuousFunction]
    linarith [norm_nonneg g.toBoundedContinuousFunction]
  linarith

/-- Existential corollary of `PaperLib.HolderSpace.not_continuous_compNemytskii_norm_rpow` with
unit Hölder constants in both variables. -/
theorem exists_not_continuous_compNemytskii
    {E E₁ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [Nontrivial E₁]
    {δ₁ δ₂ : ℝ≥0} (hδ₁₀ : 0 < (δ₁ : ℝ)) (hδ₁₁ : (δ₁ : ℝ) < 1)
    (hδ₂₀ : 0 < (δ₂ : ℝ)) (hδ₂₁ : (δ₂ : ℝ) < 1) :
    ∃ (F : E → E₁ → ℝ)
      (hFx : ∀ ξ, HolderWith 1 (δ₁ * δ₂) fun x ↦ F x ξ)
      (hFξ : ∀ x, HolderWith 1 δ₂ (F x))
      (hF0 : ∃ M : ℝ, ∀ x : E, ‖F x 0‖ ≤ M),
      ¬ Continuous (compNemytskii (mul_pos (NNReal.coe_pos.mp hδ₁₀) (NNReal.coe_pos.mp hδ₂₀))
        F hFx hFξ hF0) := by
  let F : E → E₁ → ℝ := fun _ ξ ↦ ‖ξ‖ ^ (δ₂ : ℝ)
  have hFx (ξ : E₁) : HolderWith 1 (δ₁ * δ₂) fun _ : E ↦ F 0 ξ :=
    (HolderWith.const (C := (0 : ℝ≥0)) (r := δ₁ * δ₂) (y := F 0 ξ)).mono zero_le_one
  have hFξ (_ : E) : HolderWith 1 δ₂ (fun ξ : E₁ ↦ ‖ξ‖ ^ (δ₂ : ℝ)) :=
    TauCeti.holderWith_norm_rpow hδ₂₁.le
  have hF0 : ∃ M : ℝ, ∀ x : E, ‖F x 0‖ ≤ M :=
    ⟨0, fun _ ↦ by simp [F, Real.zero_rpow hδ₂₀.ne']⟩
  have hδ₁₂ : 0 < (δ₁ * δ₂ : ℝ≥0) := mul_pos (NNReal.coe_pos.mp hδ₁₀) (NNReal.coe_pos.mp hδ₂₀)
  refine ⟨F, hFx, hFξ, hF0, ?_⟩
  have heq : compNemytskii hδ₁₂ F hFx hFξ hF0 =
      compNemytskii (C₁ := 0) hδ₁₂ F (fun _ ↦ HolderWith.const) hFξ hF0 := by
    funext u
    ext x
    exact (compNemytskii_apply hδ₁₂ F hFx hFξ hF0 u x).trans
      (compNemytskii_apply hδ₁₂ F (fun _ ↦ HolderWith.const) hFξ hF0 u x).symm
  rw [heq]
  exact not_continuous_compNemytskii_norm_rpow hδ₁₀ hδ₁₁ hδ₂₀ hδ₂₁

end HolderSpace

/-! ### Unbounded basepoint-plus-seminorm discontinuity -/

/-- **Discontinuity of `u ↦ (x ↦ ‖u x‖ ^ δ₂)` in the unbounded basepoint-plus-seminorm topology.**
For any nontrivial real normed spaces `E, E₁` and any `δ₁, δ₂ ∈ (0, 1)`, there exist `u : E → E₁`
with `MemHolder δ₁ u` and `ε > 0` such that arbitrarily close to `u` in the topology
`f ↦ ‖f 0‖ + nnHolderNorm δ₁ f` there are `v` with `MemHolder δ₁ v` whose images
`x ↦ ‖u x‖ ^ δ₂` and `x ↦ ‖v x‖ ^ δ₂` remain at distance at least `ε` in
`g ↦ ‖g 0‖ + nnHolderNorm (δ₁ * δ₂) g`. -/
theorem not_continuous_holder_composition_norm_rpow
    {E E₁ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [Nontrivial E₁]
    {δ₁ δ₂ : ℝ≥0} (hδ₁₀ : 0 < (δ₁ : ℝ)) (hδ₁₁ : (δ₁ : ℝ) < 1)
    (hδ₂₀ : 0 < (δ₂ : ℝ)) (hδ₂₁ : (δ₂ : ℝ) < 1) :
    ∃ (u : E → E₁), MemHolder δ₁ u ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η →
        ∃ v : E → E₁, MemHolder δ₁ v ∧
          ‖(u - v) 0‖ + (nnHolderNorm δ₁ (u - v) : ℝ) < η ∧
          ε ≤ ‖((fun x ↦ ‖u x‖ ^ (δ₂ : ℝ)) - (fun x ↦ ‖v x‖ ^ (δ₂ : ℝ))) 0‖ +
            (nnHolderNorm (δ₁ * δ₂)
              ((fun x ↦ ‖u x‖ ^ (δ₂ : ℝ)) - (fun x ↦ ‖v x‖ ^ (δ₂ : ℝ))) : ℝ) := by
  -- Step 1: Build the radial cusp `u x = ‖x‖^δ₁ • e₁` and fix `ε = 2 - 2^δ₂`.
  let F : E → E₁ → ℝ := fun _ ξ ↦ ‖ξ‖ ^ (δ₂ : ℝ)
  have hFx (ξ : E₁) : HolderWith 1 (δ₁ * δ₂) fun _ : E ↦ F 0 ξ :=
    (HolderWith.const (C := (0 : ℝ≥0)) (r := δ₁ * δ₂) (y := F 0 ξ)).mono zero_le_one
  have hFξ (x : E) : HolderWith 1 δ₂ (F x) := TauCeti.holderWith_norm_rpow hδ₂₁.le
  obtain ⟨e, he_norm⟩ := exists_unit_vector E
  obtain ⟨e₁, he₁_norm⟩ := exists_unit_vector E₁
  let u : E → E₁ := fun x ↦ (‖x‖ ^ (δ₁ : ℝ)) • e₁
  have hu : MemHolder δ₁ u := by
    refine ⟨1, holderWith_of_dist_le fun x y ↦ ?_⟩
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hsub : u x - u y = (‖x‖ ^ (δ₁ : ℝ) - ‖y‖ ^ (δ₁ : ℝ)) • e₁ := (sub_smul _ _ _).symm
    rw [hsub, norm_smul, he₁_norm, mul_one, Real.norm_eq_abs]
    simpa [Real.dist_eq, dist_eq_norm] using
      (TauCeti.holderWith_norm_rpow (E := E) hδ₁₁.le).dist_le x y
  have h2pow_lt : (2 : ℝ) ^ (δ₂ : ℝ) < 2 := by
    calc
      (2 : ℝ) ^ (δ₂ : ℝ) < (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hδ₂₁
      _ = 2 := Real.rpow_one 2
  refine ⟨u, hu, 2 - (2 : ℝ) ^ (δ₂ : ℝ), by linarith, ?_⟩
  intro η hη
  -- Step 2: Shift `u` by `c • e₁` so `‖(u - v) 0‖ + nnHolderNorm δ₁ (u - v) < η`.
  let c : ℝ := η / 2
  have hc_pos : 0 < c := half_pos hη
  let v : E → E₁ := fun x ↦ (‖x‖ ^ (δ₁ : ℝ) + c) • e₁
  have huv : u - v = Function.const E ((-c) • e₁) := by
    ext x
    change (‖x‖ ^ (δ₁ : ℝ)) • e₁ - (‖x‖ ^ (δ₁ : ℝ) + c) • e₁ = (-c) • e₁
    rw [← sub_smul]
    congr 1
    ring
  have hv : MemHolder δ₁ v := by
    have hv_eq : v = fun x ↦ u x + c • e₁ := by ext x; simp [u, v, add_smul]
    rw [hv_eq]
    exact hu.add memHolder_const
  refine ⟨v, hv, ?_, ?_⟩
  · rw [huv, nnHolderNorm_const, NNReal.coe_zero, add_zero]
    simp only [Function.const_apply, norm_smul, he₁_norm, mul_one, Real.norm_eq_abs, abs_neg,
      abs_of_pos hc_pos, c]
    linarith
  · -- Step 3: Bound `nnHolderNorm (δ₁ * δ₂) g` below by `2 - 2^δ₂` via `x = 0` and `x = xc`.
    let g : E → ℝ := (fun x ↦ F x (u x)) - (fun x ↦ F x (v x))
    have hg_mem : MemHolder (δ₁ * δ₂) g :=
      (MemHolder.comp_nemytskii hFx hFξ hu).sub (MemHolder.comp_nemytskii hFx hFξ hv)
    let xc : E := (c ^ (1 / (δ₁ : ℝ))) • e
    have hxc_pow1 : ‖xc‖ ^ (δ₁ : ℝ) = c := by
      rw [norm_smul, he_norm, mul_one, Real.norm_of_nonneg (Real.rpow_nonneg hc_pos.le _),
        ← Real.rpow_mul hc_pos.le, one_div_mul_cancel hδ₁₀.ne', Real.rpow_one]
    have hxc_pow12 : ‖xc‖ ^ ((δ₁ * δ₂ : ℝ≥0) : ℝ) = c ^ (δ₂ : ℝ) := by
      rw [NNReal.coe_mul, Real.rpow_mul (norm_nonneg xc), hxc_pow1]
    have hFu (x : E) : F x (u x) = ‖x‖ ^ ((δ₁ * δ₂ : ℝ≥0) : ℝ) := by
      change ‖(‖x‖ ^ (δ₁ : ℝ)) • e₁‖ ^ (δ₂ : ℝ) = _
      rw [norm_smul, he₁_norm, mul_one, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _),
        ← Real.rpow_mul (norm_nonneg x), NNReal.coe_mul]
    have hFv (x : E) : F x (v x) = (‖x‖ ^ (δ₁ : ℝ) + c) ^ (δ₂ : ℝ) := by
      change ‖(‖x‖ ^ (δ₁ : ℝ) + c) • e₁‖ ^ (δ₂ : ℝ) = _
      rw [norm_smul, he₁_norm, mul_one,
        Real.norm_of_nonneg (add_nonneg (Real.rpow_nonneg (norm_nonneg x) _) hc_pos.le)]
    have hg_xc : g xc = c ^ (δ₂ : ℝ) - (2 : ℝ) ^ (δ₂ : ℝ) * c ^ (δ₂ : ℝ) := by
      change F xc (u xc) - F xc (v xc) = _
      rw [hFu xc, hFv xc, hxc_pow12, hxc_pow1, show c + c = 2 * c by ring,
        Real.mul_rpow zero_le_two hc_pos.le]
    have hg_0 : g 0 = -c ^ (δ₂ : ℝ) := by
      change F 0 (u 0) - F 0 (v 0) = _
      rw [hFu 0, hFv 0, norm_zero, NNReal.coe_mul,
        Real.zero_rpow (mul_pos hδ₁₀ hδ₂₀).ne', Real.zero_rpow hδ₁₀.ne', zero_add, zero_sub]
    have hdiff : |g xc - g 0| = (2 - (2 : ℝ) ^ (δ₂ : ℝ)) * c ^ (δ₂ : ℝ) := by
      rw [hg_xc, hg_0, show c ^ (δ₂ : ℝ) - (2 : ℝ) ^ (δ₂ : ℝ) * c ^ (δ₂ : ℝ) - -c ^ (δ₂ : ℝ) =
        (2 - (2 : ℝ) ^ (δ₂ : ℝ)) * c ^ (δ₂ : ℝ) by ring,
        abs_of_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hc_pos _))]
    have hsemi_ge : 2 - (2 : ℝ) ^ (δ₂ : ℝ) ≤ (nnHolderNorm (δ₁ * δ₂) g : ℝ) :=
      cusp_nnHolderNorm_lower_bound hδ₁₀ he_norm hc_pos hg_mem hdiff
    linarith [norm_nonneg (g 0)]

/-- Existential corollary of `PaperLib.not_continuous_holder_composition_norm_rpow` with unit
Hölder constants in both variables. -/
theorem exists_holder_composition_not_continuous
    {E E₁ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [Nontrivial E₁]
    {δ₁ δ₂ : ℝ≥0} (hδ₁₀ : 0 < (δ₁ : ℝ)) (hδ₁₁ : (δ₁ : ℝ) < 1)
    (hδ₂₀ : 0 < (δ₂ : ℝ)) (hδ₂₁ : (δ₂ : ℝ) < 1) :
    ∃ (F : E → E₁ → ℝ),
      (∀ ξ, HolderWith 1 (δ₁ * δ₂) fun x ↦ F x ξ) ∧
      (∀ x, HolderWith 1 δ₂ (F x)) ∧
      ∃ (u : E → E₁), MemHolder δ₁ u ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η →
          ∃ v : E → E₁, MemHolder δ₁ v ∧
            ‖(u - v) 0‖ + (nnHolderNorm δ₁ (u - v) : ℝ) < η ∧
            ε ≤ ‖((fun x ↦ F x (u x)) - (fun x ↦ F x (v x))) 0‖ +
              (nnHolderNorm (δ₁ * δ₂) ((fun x ↦ F x (u x)) - (fun x ↦ F x (v x))) : ℝ) :=
  ⟨fun _ ξ ↦ ‖ξ‖ ^ (δ₂ : ℝ),
    fun ξ ↦ (HolderWith.const (C := (0 : ℝ≥0)) (r := δ₁ * δ₂)
      (y := ‖ξ‖ ^ (δ₂ : ℝ))).mono zero_le_one,
    fun _ ↦ TauCeti.holderWith_norm_rpow hδ₂₁.le,
    not_continuous_holder_composition_norm_rpow hδ₁₀ hδ₁₁ hδ₂₀ hδ₂₁⟩

/-! ### Non-vacuity and sanity examples -/

example :
    ∃ (u : HolderSpace (1 / 2 : ℝ≥0) (Set.Icc (0 : ℝ) 1) ℝ),
      u (0 : Set.Icc (0 : ℝ) 1) = 0 ∧
      HolderSpace.compLipschitz (id : ℝ → ℝ) LipschitzWith.id u = u :=
  ⟨0, rfl, HolderSpace.compLipschitz_id 0⟩

example :
    ¬ Continuous (HolderSpace.compLipschitz (X := Set.Icc (0 : ℝ) 1) (L := 1)
      (α := (1 / 2 : ℝ≥0)) (abs : ℝ → ℝ)
      (LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa [Real.dist_eq] using abs_abs_sub_abs_le x y)) :=
  HolderSpace.not_continuous_compLipschitz_abs (by norm_num) (by norm_num)

end PaperLib
