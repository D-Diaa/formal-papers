/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Planar Partial Derivatives, Schwarz Symmetry, and Poincaré Exactness on Rectangles

This module develops first-order partial differentiation on the plane `ℝ × ℝ` for maps valued in a
real normed space `E`, together with scalar Poincaré exactness and linear first-order planar PDE
solvability on open rectangles `I ×ˢ J`.

## Main declarations

* `partialFst`, `partialSnd`: first-order partial derivatives of `F : ℝ × ℝ → E` in the first and
  second coordinates, with definitional equations (`partialFst_def`, `partialSnd_def`), elementary
  `@[simp]` rules, congruence lemmas (`partialFst_congr_of_eventuallyEq`, `partialFst_congrOn`),
  and algebraic differentiation rules (`partialFst_add`, `partialFst_mul`, `partialFst_div`,
  `partialFst_comp_scalar`, and their `partialSnd` counterparts).
* `HasFDerivAt.partialFst_eq`, `HasFDerivAt.partialSnd_eq`, `ContDiffOn.partialFst_eq_fderiv`,
  `ContDiffOn.partialSnd_eq_fderiv`, `ContDiffOn.partialFst`, `ContDiffOn.partialSnd`,
  `ContDiffOn.hasFDerivAt_of_partial`, `ContDiffOn.hasFDerivAt_of_partial_real`:
  bridges between planar partial derivatives, Fréchet derivatives, and `ContDiffOn` regularity.
* `partialFst_partialSnd_eq_partialSnd_partialFst`: Schwarz–Clairaut mixed-partial symmetry on an
  open set for `C²` maps valued in a real normed space `E`.
* `hasDerivAt_comp_curve`, `hasDerivAt_comp_graph`, `hasDerivAt_comp_graph_real`:
  chain rules along planar curves `t ↦ (x t, y t)` and graphs `t ↦ (t, y t)`.
* `eq_of_partialFst_eq_zero`, `eq_of_partialSnd_eq_zero`,
  `eq_const_of_partialFst_partialSnd_eq_zero`: constancy laws on open rectangles `I ×ˢ J`.
* `rectPotential`, `hasDerivAt_rectPotential_snd`, `partialSnd_rectPotential`,
  `hasDerivAt_rectPotential_fst`, `partialFst_rectPotential`, `hasFDerivAt_rectPotential`,
  `contDiffOn_rectPotential`, `exists_potential_of_closed_rect`:
  the explicit rectangular path-integral potential and Poincaré lemma for closed `C^n` 1-forms
  `P dz + Q dy` on open rectangles `I ×ˢ J` (`1 ≤ n`, `n : ℕ∞`), yielding a `C^(n+1)` potential.
* `exists_solution_linear_planar_system`: integrating-factor solver for the compatible linear
  first-order planar system `∂_y A = f`, `∂_z A + c(z) A = M` on an open rectangle `I ×ˢ J`.
* `rectPotential_poly_witness`, `partialFst_rectPotential_poly_witness`,
  `partialSnd_rectPotential_poly_witness`, `partialSnd_ne_partialFst_witness`,
  `not_exists_potential_of_nonclosed`: non-vacuity and sharpness witnesses.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

/-! ### 1. First-Order Planar Partial Derivatives -/

section PlanarPartialDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First-order partial derivative of `F : ℝ × ℝ → E` in the first coordinate at `p = (x, y)`,
defined as the ordinary derivative of the horizontal slice `x ↦ F (x, p.2)` at `p.1`.
Takes the totalized fallback value `0` when the horizontal slice is not differentiable at `p.1`. -/
noncomputable def partialFst (F : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  deriv (fun x ↦ F (x, p.2)) p.1

/-- First-order partial derivative of `F : ℝ × ℝ → E` in the second coordinate at `p = (x, y)`,
defined as the ordinary derivative of the vertical slice `y ↦ F (p.1, y)` at `p.2`.
Takes the totalized fallback value `0` when the vertical slice is not differentiable at `p.2`. -/
noncomputable def partialSnd (F : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  deriv (fun y ↦ F (p.1, y)) p.2

/-- Definitional unfolding of `partialFst`. -/
theorem partialFst_def (F : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialFst F p = deriv (fun x ↦ F (x, p.2)) p.1 := rfl

/-- Definitional unfolding of `partialSnd`. -/
theorem partialSnd_def (F : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialSnd F p = deriv (fun y ↦ F (p.1, y)) p.2 := rfl

@[simp high]
theorem partialFst_const (c : E) (p : ℝ × ℝ) : partialFst (fun _ ↦ c) p = 0 := by
  simp [partialFst_def]

@[simp high]
theorem partialSnd_const (c : E) (p : ℝ × ℝ) : partialSnd (fun _ ↦ c) p = 0 := by
  simp [partialSnd_def]

@[simp high]
theorem partialFst_fst (p : ℝ × ℝ) : partialFst Prod.fst p = 1 := by
  simp [partialFst_def]

@[simp high]
theorem partialFst_snd (p : ℝ × ℝ) : partialFst Prod.snd p = 0 := by
  simp [partialFst_def]

@[simp high]
theorem partialSnd_fst (p : ℝ × ℝ) : partialSnd Prod.fst p = 0 := by
  simp [partialSnd_def]

@[simp high]
theorem partialSnd_snd (p : ℝ × ℝ) : partialSnd Prod.snd p = 1 := by
  simp [partialSnd_def]

@[simp]
theorem partialFst_comp_fst (f : ℝ → E) (p : ℝ × ℝ) :
    partialFst (fun q : ℝ × ℝ ↦ f q.1) p = deriv f p.1 := rfl

@[simp]
theorem partialSnd_comp_fst (f : ℝ → E) (p : ℝ × ℝ) :
    partialSnd (fun q : ℝ × ℝ ↦ f q.1) p = 0 := by
  simp [partialSnd_def]

@[simp]
theorem partialFst_comp_snd (f : ℝ → E) (p : ℝ × ℝ) :
    partialFst (fun q : ℝ × ℝ ↦ f q.2) p = 0 := by
  simp [partialFst_def]

@[simp]
theorem partialSnd_comp_snd (f : ℝ → E) (p : ℝ × ℝ) :
    partialSnd (fun q : ℝ × ℝ ↦ f q.2) p = deriv f p.2 := rfl

/-- If two planar functions agree eventually along the horizontal slice through `p`, they have the
same first partial derivative at `p`. -/
theorem partialFst_congr_of_eventuallyEq {F G : ℝ × ℝ → E} {p : ℝ × ℝ}
    (h : (fun x ↦ F (x, p.2)) =ᶠ[𝓝 p.1] fun x ↦ G (x, p.2)) :
    partialFst F p = partialFst G p :=
  h.deriv_eq

/-- If two planar functions agree eventually along the vertical slice through `p`, they have the
same second partial derivative at `p`. -/
theorem partialSnd_congr_of_eventuallyEq {F G : ℝ × ℝ → E} {p : ℝ × ℝ}
    (h : (fun y ↦ F (p.1, y)) =ᶠ[𝓝 p.2] fun y ↦ G (p.1, y)) :
    partialSnd F p = partialSnd G p :=
  h.deriv_eq

/-- If two planar functions agree on an open set `Ω` containing `p`, they have the same first
partial derivative at `p`. -/
theorem partialFst_congrOn {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {F G : ℝ × ℝ → E}
    {p : ℝ × ℝ} (hp : p ∈ Ω) (h : EqOn F G Ω) :
    partialFst F p = partialFst G p := by
  refine partialFst_congr_of_eventuallyEq ?_
  have hmem : {x : ℝ | (x, p.2) ∈ Ω} ∈ 𝓝 p.1 :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hp)
  filter_upwards [hmem] with x hx
  exact h hx

/-- If two planar functions agree on an open set `Ω` containing `p`, they have the same second
partial derivative at `p`. -/
theorem partialSnd_congrOn {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {F G : ℝ × ℝ → E}
    {p : ℝ × ℝ} (hp : p ∈ Ω) (h : EqOn F G Ω) :
    partialSnd F p = partialSnd G p := by
  refine partialSnd_congr_of_eventuallyEq ?_
  have hmem : {y : ℝ | (p.1, y) ∈ Ω} ∈ 𝓝 p.2 :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hp)
  filter_upwards [hmem] with y hy
  exact h hy

end PlanarPartialDefs

/-! ### 2. Bridges to Fréchet Derivatives and `ContDiffOn` -/

section FréchetBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A Fréchet derivative of `F : ℝ × ℝ → E` at `p` induces the horizontal slice derivative
`L (1, 0)` at `p.1`. -/
theorem HasFDerivAt.hasDerivAt_fst {F : ℝ × ℝ → E} {L : ℝ × ℝ →L[ℝ] E} {p : ℝ × ℝ}
    (hF : HasFDerivAt F L p) :
    HasDerivAt (fun x ↦ F (x, p.2)) (L (1, 0)) p.1 :=
  hF.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))

/-- A Fréchet derivative `L` of `F : ℝ × ℝ → E` at `p` evaluates to `partialFst F p` on `(1, 0)`. -/
theorem HasFDerivAt.partialFst_eq {F : ℝ × ℝ → E} {L : ℝ × ℝ →L[ℝ] E} {p : ℝ × ℝ}
    (hF : HasFDerivAt F L p) :
    partialFst F p = L (1, 0) :=
  hF.hasDerivAt_fst.deriv

/-- A Fréchet derivative of `F : ℝ × ℝ → E` at `p` induces the vertical slice derivative
`L (0, 1)` at `p.2`. -/
theorem HasFDerivAt.hasDerivAt_snd {F : ℝ × ℝ → E} {L : ℝ × ℝ →L[ℝ] E} {p : ℝ × ℝ}
    (hF : HasFDerivAt F L p) :
    HasDerivAt (fun y ↦ F (p.1, y)) (L (0, 1)) p.2 :=
  hF.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))

/-- A Fréchet derivative `L` of `F : ℝ × ℝ → E` at `p` evaluates to `partialSnd F p` on `(0, 1)`. -/
theorem HasFDerivAt.partialSnd_eq {F : ℝ × ℝ → E} {L : ℝ × ℝ →L[ℝ] E} {p : ℝ × ℝ}
    (hF : HasFDerivAt F L p) :
    partialSnd F p = L (0, 1) :=
  hF.hasDerivAt_snd.deriv

/-- The horizontal slice of a `C^n` map (`1 ≤ n`) on an open set `Ω` is differentiable at every
point `p ∈ Ω`. -/
theorem ContDiffOn.differentiableAt_fst {n : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)}
    {F : ℝ × ℝ → E} (hF : ContDiffOn ℝ n F Ω) (hΩ : IsOpen Ω) (hn : 1 ≤ n)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    DifferentiableAt ℝ (fun x ↦ F (x, p.2)) p.1 :=
  ((hF.contDiffAt (hΩ.mem_nhds hp)).differentiableAt
    (ne_of_gt (lt_of_lt_of_le zero_lt_one hn))).hasFDerivAt.hasDerivAt_fst.differentiableAt

/-- The vertical slice of a `C^n` map (`1 ≤ n`) on an open set `Ω` is differentiable at every
point `p ∈ Ω`. -/
theorem ContDiffOn.differentiableAt_snd {n : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)}
    {F : ℝ × ℝ → E} (hF : ContDiffOn ℝ n F Ω) (hΩ : IsOpen Ω) (hn : 1 ≤ n)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    DifferentiableAt ℝ (fun y ↦ F (p.1, y)) p.2 :=
  ((hF.contDiffAt (hΩ.mem_nhds hp)).differentiableAt
    (ne_of_gt (lt_of_lt_of_le zero_lt_one hn))).hasFDerivAt.hasDerivAt_snd.differentiableAt

/-- On an open set `Ω`, the first partial derivative of a `C^n` map (`1 ≤ n`) equals its Fréchet
derivative evaluated at `(1, 0)`. -/
theorem ContDiffOn.partialFst_eq_fderiv {n : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)}
    {F : ℝ × ℝ → E} (hF : ContDiffOn ℝ n F Ω) (hΩ : IsOpen Ω) (hn : 1 ≤ n)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    _root_.partialFst F p = fderiv ℝ F p (1, 0) :=
  ((hF.contDiffAt (hΩ.mem_nhds hp)).differentiableAt
    (ne_of_gt (lt_of_lt_of_le zero_lt_one hn))).hasFDerivAt.partialFst_eq

/-- On an open set `Ω`, the second partial derivative of a `C^n` map (`1 ≤ n`) equals its Fréchet
derivative evaluated at `(0, 1)`. -/
theorem ContDiffOn.partialSnd_eq_fderiv {n : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)}
    {F : ℝ × ℝ → E} (hF : ContDiffOn ℝ n F Ω) (hΩ : IsOpen Ω) (hn : 1 ≤ n)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    _root_.partialSnd F p = fderiv ℝ F p (0, 1) :=
  ((hF.contDiffAt (hΩ.mem_nhds hp)).differentiableAt
    (ne_of_gt (lt_of_lt_of_le zero_lt_one hn))).hasFDerivAt.partialSnd_eq

/-- If `F : ℝ × ℝ → E` is `C^(n + 1)` on an open set `Ω`, then `partialFst F` is `C^n` on `Ω`. -/
theorem ContDiffOn.partialFst {n : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)}
    {F : ℝ × ℝ → E} (hF : ContDiffOn ℝ (n + 1) F Ω) (hΩ : IsOpen Ω) :
    ContDiffOn ℝ n (_root_.partialFst F) Ω := by
  have h1 : (1 : WithTop ℕ∞) ≤ n + 1 := le_add_of_nonneg_left zero_le
  exact ((hF.fderiv_of_isOpen hΩ le_rfl).clm_apply contDiffOn_const).congr fun p hp ↦
    hF.partialFst_eq_fderiv hΩ h1 hp

/-- If `F : ℝ × ℝ → E` is `C^(n + 1)` on an open set `Ω`, then `partialSnd F` is `C^n` on `Ω`. -/
theorem ContDiffOn.partialSnd {n : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)}
    {F : ℝ × ℝ → E} (hF : ContDiffOn ℝ (n + 1) F Ω) (hΩ : IsOpen Ω) :
    ContDiffOn ℝ n (_root_.partialSnd F) Ω := by
  have h1 : (1 : WithTop ℕ∞) ≤ n + 1 := le_add_of_nonneg_left zero_le
  exact ((hF.fderiv_of_isOpen hΩ le_rfl).clm_apply contDiffOn_const).congr fun p hp ↦
    hF.partialSnd_eq_fderiv hΩ h1 hp

/-- Reconstructs a Fréchet derivative on `ℝ × ℝ` from the two coordinate partial derivatives. -/
theorem HasFDerivAt.hasFDerivAt_of_partial {F : ℝ × ℝ → E} {L : ℝ × ℝ →L[ℝ] E} {p : ℝ × ℝ}
    (hF : HasFDerivAt F L p) :
    HasFDerivAt F
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (partialFst F p) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (partialSnd F p)) p := by
  convert hF using 1
  ext <;> simp [hF.partialFst_eq, hF.partialSnd_eq]

/-- On an open set `Ω`, a `C¹` map `F : ℝ × ℝ → E` has Fréchet derivative at `p ∈ Ω` given
explicitly in terms of `partialFst F p` and `partialSnd F p`. -/
theorem ContDiffOn.hasFDerivAt_of_partial {Ω : Set (ℝ × ℝ)}
    {F : ℝ × ℝ → E} (hF : ContDiffOn ℝ 1 F Ω) (hΩ : IsOpen Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    HasFDerivAt F
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (_root_.partialFst F p) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (_root_.partialSnd F p)) p :=
  ((hF.contDiffAt (hΩ.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivAt_of_partial

/-- Scalar specialization of `ContDiffOn.hasFDerivAt_of_partial`: for `F : ℝ × ℝ → ℝ`, the
Fréchet derivative at `p ∈ Ω` is `partialFst F p • fst + partialSnd F p • snd`. -/
theorem ContDiffOn.hasFDerivAt_of_partial_real {Ω : Set (ℝ × ℝ)}
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 1 F Ω) (hΩ : IsOpen Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    HasFDerivAt F
      (_root_.partialFst F p • ContinuousLinearMap.fst ℝ ℝ ℝ +
        _root_.partialSnd F p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  convert hF.hasFDerivAt_of_partial hΩ hp using 1
  ext <;> simp

end FréchetBridge

/-! ### 3. Algebraic Differentiation Rules -/

section AlgebraicRules

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First partial derivative of a sum of two functions differentiable along the horizontal slice. -/
theorem partialFst_add {F G : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ (fun x ↦ F (x, p.2)) p.1)
    (hG : DifferentiableAt ℝ (fun x ↦ G (x, p.2)) p.1) :
    partialFst (fun q ↦ F q + G q) p = partialFst F p + partialFst G p :=
  deriv_fun_add hF hG

/-- Second partial derivative of a sum of two functions differentiable along the vertical slice. -/
theorem partialSnd_add {F G : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ (fun y ↦ F (p.1, y)) p.2)
    (hG : DifferentiableAt ℝ (fun y ↦ G (p.1, y)) p.2) :
    partialSnd (fun q ↦ F q + G q) p = partialSnd F p + partialSnd G p :=
  deriv_fun_add hF hG

/-- First partial derivative of a difference of two functions differentiable along the horizontal
slice. -/
theorem partialFst_sub {F G : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ (fun x ↦ F (x, p.2)) p.1)
    (hG : DifferentiableAt ℝ (fun x ↦ G (x, p.2)) p.1) :
    partialFst (fun q ↦ F q - G q) p = partialFst F p - partialFst G p :=
  deriv_fun_sub hF hG

/-- Second partial derivative of a difference of two functions differentiable along the vertical
slice. -/
theorem partialSnd_sub {F G : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ (fun y ↦ F (p.1, y)) p.2)
    (hG : DifferentiableAt ℝ (fun y ↦ G (p.1, y)) p.2) :
    partialSnd (fun q ↦ F q - G q) p = partialSnd F p - partialSnd G p :=
  deriv_fun_sub hF hG

@[simp]
theorem partialFst_neg (F : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialFst (fun q ↦ -F q) p = -partialFst F p :=
  deriv.neg (f := fun x ↦ F (x, p.2)) (x := p.1)

@[simp]
theorem partialSnd_neg (F : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialSnd (fun q ↦ -F q) p = -partialSnd F p :=
  deriv.neg (f := fun y ↦ F (p.1, y)) (x := p.2)

@[simp]
theorem partialFst_const_smul (c : ℝ) (F : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialFst (fun q ↦ c • F q) p = c • partialFst F p :=
  deriv_const_smul_field c (fun x ↦ F (x, p.2))

@[simp]
theorem partialSnd_const_smul (c : ℝ) (F : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialSnd (fun q ↦ c • F q) p = c • partialSnd F p :=
  deriv_const_smul_field c (fun y ↦ F (p.1, y))

@[simp]
theorem partialFst_comp_snd_smul (g : ℝ → ℝ) (F : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialFst (fun q ↦ g q.2 • F q) p = g p.2 • partialFst F p :=
  deriv_const_smul_field (g p.2) (fun x ↦ F (x, p.2))

@[simp]
theorem partialSnd_comp_fst_smul (g : ℝ → ℝ) (F : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialSnd (fun q ↦ g q.1 • F q) p = g p.1 • partialSnd F p :=
  deriv_const_smul_field (g p.1) (fun y ↦ F (p.1, y))

/-- Product rule for `partialFst` of a scalar multiple `c • F`. -/
theorem partialFst_smul {c : ℝ × ℝ → ℝ} {F : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hc : DifferentiableAt ℝ (fun x ↦ c (x, p.2)) p.1)
    (hF : DifferentiableAt ℝ (fun x ↦ F (x, p.2)) p.1) :
    partialFst (fun q ↦ c q • F q) p = partialFst c p • F p + c p • partialFst F p := by
  have heq : (fun x ↦ c (x, p.2) • F (x, p.2)) = (fun x ↦ c (x, p.2)) • fun x ↦ F (x, p.2) := rfl
  rw [partialFst_def, heq, deriv_smul hc hF, add_comm]
  rfl

/-- Product rule for `partialSnd` of a scalar multiple `c • F`. -/
theorem partialSnd_smul {c : ℝ × ℝ → ℝ} {F : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hc : DifferentiableAt ℝ (fun y ↦ c (p.1, y)) p.2)
    (hF : DifferentiableAt ℝ (fun y ↦ F (p.1, y)) p.2) :
    partialSnd (fun q ↦ c q • F q) p = partialSnd c p • F p + c p • partialSnd F p := by
  have heq : (fun y ↦ c (p.1, y) • F (p.1, y)) = (fun y ↦ c (p.1, y)) • fun y ↦ F (p.1, y) := rfl
  rw [partialSnd_def, heq, deriv_smul hc hF, add_comm]
  rfl

/-- Product rule for `partialFst` of a real-valued product. -/
theorem partialFst_mul {F G : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ (fun x ↦ F (x, p.2)) p.1)
    (hG : DifferentiableAt ℝ (fun x ↦ G (x, p.2)) p.1) :
    partialFst (fun q ↦ F q * G q) p = partialFst F p * G p + F p * partialFst G p :=
  deriv_fun_mul hF hG

/-- Product rule for `partialSnd` of a real-valued product. -/
theorem partialSnd_mul {F G : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ (fun y ↦ F (p.1, y)) p.2)
    (hG : DifferentiableAt ℝ (fun y ↦ G (p.1, y)) p.2) :
    partialSnd (fun q ↦ F q * G q) p = partialSnd F p * G p + F p * partialSnd G p :=
  deriv_fun_mul hF hG

/-- Power rule for `partialFst` of a real-valued function. -/
theorem partialFst_pow {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (m : ℕ)
    (hF : DifferentiableAt ℝ (fun x ↦ F (x, p.2)) p.1) :
    partialFst (fun q ↦ F q ^ m) p = (m : ℝ) * F p ^ (m - 1) * partialFst F p :=
  deriv_fun_pow hF m

/-- Power rule for `partialSnd` of a real-valued function. -/
theorem partialSnd_pow {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (m : ℕ)
    (hF : DifferentiableAt ℝ (fun y ↦ F (p.1, y)) p.2) :
    partialSnd (fun q ↦ F q ^ m) p = (m : ℝ) * F p ^ (m - 1) * partialSnd F p :=
  deriv_fun_pow hF m

/-- Reciprocal rule for `partialFst` of a nonvanishing real-valued function. -/
theorem partialFst_inv {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ (fun x ↦ F (x, p.2)) p.1) (h0 : F p ≠ 0) :
    partialFst (fun q ↦ (F q)⁻¹) p = -partialFst F p / F p ^ 2 :=
  deriv_fun_inv'' hF h0

/-- Reciprocal rule for `partialSnd` of a nonvanishing real-valued function. -/
theorem partialSnd_inv {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ (fun y ↦ F (p.1, y)) p.2) (h0 : F p ≠ 0) :
    partialSnd (fun q ↦ (F q)⁻¹) p = -partialSnd F p / F p ^ 2 :=
  deriv_fun_inv'' hF h0

/-- Quotient rule for `partialFst` of two real-valued functions with nonvanishing denominator. -/
theorem partialFst_div {F G : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ (fun x ↦ F (x, p.2)) p.1)
    (hG : DifferentiableAt ℝ (fun x ↦ G (x, p.2)) p.1) (h0 : G p ≠ 0) :
    partialFst (fun q ↦ F q / G q) p =
      (partialFst F p * G p - F p * partialFst G p) / G p ^ 2 :=
  deriv_fun_div hF hG h0

/-- Quotient rule for `partialSnd` of two real-valued functions with nonvanishing denominator. -/
theorem partialSnd_div {F G : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ (fun y ↦ F (p.1, y)) p.2)
    (hG : DifferentiableAt ℝ (fun y ↦ G (p.1, y)) p.2) (h0 : G p ≠ 0) :
    partialSnd (fun q ↦ F q / G q) p =
      (partialSnd F p * G p - F p * partialSnd G p) / G p ^ 2 :=
  deriv_fun_div hF hG h0

/-- Chain rule for `partialFst` of a scalar post-composition `g ∘ F`. -/
theorem partialFst_comp_scalar {g : ℝ → ℝ} {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hg : DifferentiableAt ℝ g (F p))
    (hF : DifferentiableAt ℝ (fun x ↦ F (x, p.2)) p.1) :
    partialFst (fun q ↦ g (F q)) p = deriv g (F p) * partialFst F p :=
  deriv_comp p.1 hg hF

/-- Chain rule for `partialSnd` of a scalar post-composition `g ∘ F`. -/
theorem partialSnd_comp_scalar {g : ℝ → ℝ} {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hg : DifferentiableAt ℝ g (F p))
    (hF : DifferentiableAt ℝ (fun y ↦ F (p.1, y)) p.2) :
    partialSnd (fun q ↦ g (F q)) p = deriv g (F p) * partialSnd F p :=
  deriv_comp p.2 hg hF

/-! #### `ContDiffOn` convenience forms of algebraic partial derivative rules -/

/-- `ContDiffOn` convenience form of `partialFst_add` on an open planar domain. -/
theorem ContDiffOn.partialFst_add {Ω : Set (ℝ × ℝ)} {F G : ℝ × ℝ → E}
    (hF : ContDiffOn ℝ 1 F Ω) (hG : ContDiffOn ℝ 1 G Ω) (hΩ : IsOpen Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    _root_.partialFst (fun q ↦ F q + G q) p = _root_.partialFst F p + _root_.partialFst G p :=
  _root_.partialFst_add (hF.differentiableAt_fst hΩ le_rfl hp)
    (hG.differentiableAt_fst hΩ le_rfl hp)

/-- `ContDiffOn` convenience form of `partialSnd_add` on an open planar domain. -/
theorem ContDiffOn.partialSnd_add {Ω : Set (ℝ × ℝ)} {F G : ℝ × ℝ → E}
    (hF : ContDiffOn ℝ 1 F Ω) (hG : ContDiffOn ℝ 1 G Ω) (hΩ : IsOpen Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    _root_.partialSnd (fun q ↦ F q + G q) p = _root_.partialSnd F p + _root_.partialSnd G p :=
  _root_.partialSnd_add (hF.differentiableAt_snd hΩ le_rfl hp)
    (hG.differentiableAt_snd hΩ le_rfl hp)

/-- `ContDiffOn` convenience form of `partialFst_sub` on an open planar domain. -/
theorem ContDiffOn.partialFst_sub {Ω : Set (ℝ × ℝ)} {F G : ℝ × ℝ → E}
    (hF : ContDiffOn ℝ 1 F Ω) (hG : ContDiffOn ℝ 1 G Ω) (hΩ : IsOpen Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    _root_.partialFst (fun q ↦ F q - G q) p = _root_.partialFst F p - _root_.partialFst G p :=
  _root_.partialFst_sub (hF.differentiableAt_fst hΩ le_rfl hp)
    (hG.differentiableAt_fst hΩ le_rfl hp)

/-- `ContDiffOn` convenience form of `partialSnd_sub` on an open planar domain. -/
theorem ContDiffOn.partialSnd_sub {Ω : Set (ℝ × ℝ)} {F G : ℝ × ℝ → E}
    (hF : ContDiffOn ℝ 1 F Ω) (hG : ContDiffOn ℝ 1 G Ω) (hΩ : IsOpen Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    _root_.partialSnd (fun q ↦ F q - G q) p = _root_.partialSnd F p - _root_.partialSnd G p :=
  _root_.partialSnd_sub (hF.differentiableAt_snd hΩ le_rfl hp)
    (hG.differentiableAt_snd hΩ le_rfl hp)

/-- `ContDiffOn` convenience form of `partialFst_mul` on an open planar domain. -/
theorem ContDiffOn.partialFst_mul {Ω : Set (ℝ × ℝ)} {F G : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F Ω) (hG : ContDiffOn ℝ 1 G Ω) (hΩ : IsOpen Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    _root_.partialFst (fun q ↦ F q * G q) p =
      _root_.partialFst F p * G p + F p * _root_.partialFst G p :=
  _root_.partialFst_mul (hF.differentiableAt_fst hΩ le_rfl hp)
    (hG.differentiableAt_fst hΩ le_rfl hp)

/-- `ContDiffOn` convenience form of `partialSnd_mul` on an open planar domain. -/
theorem ContDiffOn.partialSnd_mul {Ω : Set (ℝ × ℝ)} {F G : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F Ω) (hG : ContDiffOn ℝ 1 G Ω) (hΩ : IsOpen Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    _root_.partialSnd (fun q ↦ F q * G q) p =
      _root_.partialSnd F p * G p + F p * _root_.partialSnd G p :=
  _root_.partialSnd_mul (hF.differentiableAt_snd hΩ le_rfl hp)
    (hG.differentiableAt_snd hΩ le_rfl hp)

/-- `ContDiffOn` convenience form of `partialFst_div` on an open planar domain. -/
theorem ContDiffOn.partialFst_div {Ω : Set (ℝ × ℝ)} {F G : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F Ω) (hG : ContDiffOn ℝ 1 G Ω) (hΩ : IsOpen Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) (h0 : G p ≠ 0) :
    _root_.partialFst (fun q ↦ F q / G q) p =
      (_root_.partialFst F p * G p - F p * _root_.partialFst G p) / G p ^ 2 :=
  _root_.partialFst_div (hF.differentiableAt_fst hΩ le_rfl hp)
    (hG.differentiableAt_fst hΩ le_rfl hp) h0

/-- `ContDiffOn` convenience form of `partialSnd_div` on an open planar domain. -/
theorem ContDiffOn.partialSnd_div {Ω : Set (ℝ × ℝ)} {F G : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F Ω) (hG : ContDiffOn ℝ 1 G Ω) (hΩ : IsOpen Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) (h0 : G p ≠ 0) :
    _root_.partialSnd (fun q ↦ F q / G q) p =
      (_root_.partialSnd F p * G p - F p * _root_.partialSnd G p) / G p ^ 2 :=
  _root_.partialSnd_div (hF.differentiableAt_snd hΩ le_rfl hp)
    (hG.differentiableAt_snd hΩ le_rfl hp) h0

end AlgebraicRules

/-! ### 4. Schwarz–Clairaut Symmetry, Curve Chain Rules, and Constancy on Rectangles -/

section SchwarzChainConstancy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Schwarz–Clairaut theorem** on an open planar domain: for a `C²` map `F : ℝ × ℝ → E` on an
open set `Ω`, the mixed second partial derivatives coincide at every `p ∈ Ω`. -/
theorem partialFst_partialSnd_eq_partialSnd_partialFst {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {F : ℝ × ℝ → E} (hF : ContDiffOn ℝ 2 F Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialFst (partialSnd F) p = partialSnd (partialFst F) p := by
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hfp : ContDiffAt ℝ 2 F p := hF.contDiffAt (hΩ.mem_nhds hp)
  have hsymm : IsSymmSndFDerivAt ℝ F p := hfp.isSymmSndFDerivAt (by simp)
  have hdf : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) p) p := by
    have hcd : ContDiffOn ℝ 1 (fderiv ℝ F) Ω := hF.fderiv_of_isOpen hΩ (by norm_num)
    exact ((hcd.contDiffAt (hΩ.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
  have hSnd_eq : EqOn (partialSnd F) (fun q ↦ fderiv ℝ F q (0, 1)) Ω := fun q hq ↦
    hF.partialSnd_eq_fderiv hΩ h12 hq
  have hFst_eq : EqOn (partialFst F) (fun q ↦ fderiv ℝ F q (1, 0)) Ω := fun q hq ↦
    hF.partialFst_eq_fderiv hΩ h12 hq
  have hL_snd := hdf.clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) p)
  have hL_fst := hdf.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) p)
  rw [partialFst_congrOn hΩ hp hSnd_eq, partialSnd_congrOn hΩ hp hFst_eq,
    hL_snd.partialFst_eq, hL_fst.partialSnd_eq]
  simpa using hsymm.eq (1, 0) (0, 1)

/-- Chain rule along a planar curve `t ↦ (x t, y t)` for a `C¹` map `F : ℝ × ℝ → E` on an open
set `Ω`. -/
theorem hasDerivAt_comp_curve {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {F : ℝ × ℝ → E}
    (hF : ContDiffOn ℝ 1 F Ω) {x y : ℝ → ℝ} {x' y' t : ℝ}
    (hp : (x t, y t) ∈ Ω) (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s ↦ F (x s, y s))
      (x' • partialFst F (x t, y t) + y' • partialSnd F (x t, y t)) t := by
  simpa [Function.comp_def] using (hF.hasFDerivAt_of_partial hΩ hp).comp_hasDerivAt t (hx.prodMk hy)

/-- Chain rule along a graph `t ↦ (t, y t)` for a `C¹` map `F : ℝ × ℝ → E` on an open set `Ω`. -/
theorem hasDerivAt_comp_graph {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {F : ℝ × ℝ → E}
    (hF : ContDiffOn ℝ 1 F Ω) {y : ℝ → ℝ} {y' z : ℝ}
    (hp : (z, y z) ∈ Ω) (hy : HasDerivAt y y' z) :
    HasDerivAt (fun t ↦ F (t, y t))
      (partialFst F (z, y z) + y' • partialSnd F (z, y z)) z := by
  simpa using hasDerivAt_comp_curve hΩ hF hp (hasDerivAt_id z) hy

/-- Scalar chain rule along a graph `t ↦ (t, y t)` for a `C¹` function `F : ℝ × ℝ → ℝ` on an
open set `Ω`. -/
theorem hasDerivAt_comp_graph_real {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F Ω) {y : ℝ → ℝ} {y' z : ℝ}
    (hp : (z, y z) ∈ Ω) (hy : HasDerivAt y y' z) :
    HasDerivAt (fun t ↦ F (t, y t))
      (partialFst F (z, y z) + partialSnd F (z, y z) * y') z := by
  simpa [smul_eq_mul, mul_comm] using hasDerivAt_comp_graph hΩ hF hp hy

/-- A `C¹` map on an open rectangle `I ×ˢ J` with `I` convex whose first partial derivative
vanishes everywhere is independent of the first coordinate. -/
theorem eq_of_partialFst_eq_zero {I J : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    (hJ : IsOpen J) {F : ℝ × ℝ → E} (hF : ContDiffOn ℝ 1 F (I ×ˢ J))
    (hzero : ∀ p ∈ I ×ˢ J, partialFst F p = 0)
    {z₁ z₂ y : ℝ} (hz₁ : z₁ ∈ I) (hz₂ : z₂ ∈ I) (hy : y ∈ J) :
    F (z₁, y) = F (z₂, y) := by
  refine hI.is_const_of_deriv_eq_zero hIc.isPreconnected (f := fun x ↦ F (x, y)) ?_ ?_ hz₁ hz₂
  · intro x hx
    exact (hF.differentiableAt_fst (hI.prod hJ) le_rfl (p := (x, y))
      ⟨hx, hy⟩).differentiableWithinAt
  · intro x hx
    exact hzero (x, y) ⟨hx, hy⟩

/-- A `C¹` map on an open rectangle `I ×ˢ J` with `J` convex whose second partial derivative
vanishes everywhere is independent of the second coordinate. -/
theorem eq_of_partialSnd_eq_zero {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J)
    (hJc : Convex ℝ J) {F : ℝ × ℝ → E} (hF : ContDiffOn ℝ 1 F (I ×ˢ J))
    (hzero : ∀ p ∈ I ×ˢ J, partialSnd F p = 0)
    {z y₁ y₂ : ℝ} (hz : z ∈ I) (hy₁ : y₁ ∈ J) (hy₂ : y₂ ∈ J) :
    F (z, y₁) = F (z, y₂) := by
  refine hJ.is_const_of_deriv_eq_zero hJc.isPreconnected (f := fun y ↦ F (z, y)) ?_ ?_ hy₁ hy₂
  · intro y hy
    exact (hF.differentiableAt_snd (hI.prod hJ) le_rfl (p := (z, y))
      ⟨hz, hy⟩).differentiableWithinAt
  · intro y hy
    exact hzero (z, y) ⟨hz, hy⟩

/-- A `C¹` map on an open convex rectangle `I ×ˢ J` whose first and second partial derivatives
both vanish everywhere is constant on `I ×ˢ J`. -/
theorem eq_const_of_partialFst_partialSnd_eq_zero {I J : Set ℝ}
    (hI : IsOpen I) (hIc : Convex ℝ I) (hJ : IsOpen J) (hJc : Convex ℝ J)
    {F : ℝ × ℝ → E} (hF : ContDiffOn ℝ 1 F (I ×ˢ J))
    (hFst : ∀ p ∈ I ×ˢ J, partialFst F p = 0) (hSnd : ∀ p ∈ I ×ˢ J, partialSnd F p = 0)
    {p₁ p₂ : ℝ × ℝ} (hp₁ : p₁ ∈ I ×ˢ J) (hp₂ : p₂ ∈ I ×ˢ J) :
    F p₁ = F p₂ := by
  calc
    F p₁ = F (p₁.1, p₁.2) := rfl
    _ = F (p₂.1, p₁.2) := eq_of_partialFst_eq_zero hI hIc hJ hF hFst hp₁.1 hp₂.1 hp₁.2
    _ = F (p₂.1, p₂.2) := eq_of_partialSnd_eq_zero hI hJ hJc hF hSnd hp₂.1 hp₁.2 hp₂.2
    _ = F p₂ := rfl

end SchwarzChainConstancy

/-! ### 5. Poincaré Lemma on Open Rectangles -/

section PoincareRectangle

/-- Explicit rectangular path-integral potential of a planar 1-form `P dz + Q dy` anchored at
`(z₀, y₀)`: integrate `P` horizontally from `(z₀, y₀)` to `(p.1, y₀)` and then `Q` vertically from
`(p.1, y₀)` to `(p.1, p.2)`. -/
noncomputable def rectPotential (P Q : ℝ × ℝ → ℝ) (z₀ y₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (∫ s in z₀..p.1, P (s, y₀)) + ∫ t in y₀..p.2, Q (p.1, t)

/-- Definitional unfolding of `rectPotential`. -/
theorem rectPotential_def (P Q : ℝ × ℝ → ℝ) (z₀ y₀ : ℝ) (p : ℝ × ℝ) :
    rectPotential P Q z₀ y₀ p = (∫ s in z₀..p.1, P (s, y₀)) + ∫ t in y₀..p.2, Q (p.1, t) := rfl

/-- The rectangular potential vanishes at its anchor point `(z₀, y₀)`. -/
@[simp high]
theorem rectPotential_base (P Q : ℝ × ℝ → ℝ) (z₀ y₀ : ℝ) :
    rectPotential P Q z₀ y₀ (z₀, y₀) = 0 := by
  simp [rectPotential_def]

/-- Pointwise evaluation formula for `rectPotential` on a pair `(z, y)`. -/
@[simp, grind =]
theorem rectPotential_apply (P Q : ℝ × ℝ → ℝ) (z₀ y₀ z y : ℝ) :
    rectPotential P Q z₀ y₀ (z, y) = (∫ s in z₀..z, P (s, y₀)) + ∫ t in y₀..y, Q (z, t) := rfl

/-- Helper: differentiating `x ↦ ∫ s in a..x, f s` on an open convex set `I` containing `a`. -/
private lemma hasDerivAt_intervalIntegral_of_continuousOn {I : Set ℝ} (hI : IsOpen I)
    (hIc : Convex ℝ I) {a x : ℝ} (ha : a ∈ I) (hx : x ∈ I) {f : ℝ → ℝ} (hf : ContinuousOn f I) :
    HasDerivAt (fun t ↦ ∫ s in a..t, f s) (f x) x := by
  refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ (hf.continuousAt (hI.mem_nhds hx))
  · exact (hf.mono (hIc.ordConnected.uIcc_subset ha hx)).intervalIntegrable
  · exact hf.stronglyMeasurableAtFilter hI x hx

/-- Vertical slice derivative of `rectPotential P Q z₀ y₀`: for `Q` continuous on `I ×ˢ J` with
`J` open and convex and `y₀ ∈ J`, the vertical derivative at `(z, y) ∈ I ×ˢ J` equals `Q (z, y)`. -/
theorem hasDerivAt_rectPotential_snd {I J : Set ℝ} (hJ : IsOpen J) (hJc : Convex ℝ J)
    {z₀ y₀ : ℝ} (hy₀ : y₀ ∈ J) {P Q : ℝ × ℝ → ℝ} (hQ : ContinuousOn Q (I ×ˢ J))
    {z y : ℝ} (hz : z ∈ I) (hy : y ∈ J) :
    HasDerivAt (fun t ↦ rectPotential P Q z₀ y₀ (z, t)) (Q (z, y)) y := by
  have hQslice : ContinuousOn (fun t ↦ Q (z, t)) J :=
    hQ.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨hz, ht⟩
  have h2 := hasDerivAt_intervalIntegral_of_continuousOn hJ hJc hy₀ hy hQslice
  have hsum := (hasDerivAt_const y (∫ s in z₀..z, P (s, y₀))).add h2
  rw [zero_add] at hsum
  exact hsum

/-- Second partial derivative of `rectPotential P Q z₀ y₀` on `I ×ˢ J`. -/
theorem partialSnd_rectPotential {I J : Set ℝ} (hJ : IsOpen J) (hJc : Convex ℝ J)
    {z₀ y₀ : ℝ} (hy₀ : y₀ ∈ J) {P Q : ℝ × ℝ → ℝ} (hQ : ContinuousOn Q (I ×ˢ J))
    {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J) :
    partialSnd (rectPotential P Q z₀ y₀) p = Q p :=
  (hasDerivAt_rectPotential_snd (P := P) (z₀ := z₀) hJ hJc hy₀ hQ hp.1 hp.2).deriv

/-- Helper: horizontal derivative of the vertical integral `x ↦ ∫ t in y₀..y, Q (x, t)` under the
closedness condition `partialSnd P = partialFst Q`. -/
private lemma hasDerivAt_verticalIntegral_fst {I J : Set ℝ} (hI : IsOpen I)
    (hJ : IsOpen J) (hJc : Convex ℝ J) {y₀ : ℝ} (hy₀ : y₀ ∈ J)
    {P Q : ℝ × ℝ → ℝ} (hP : ContDiffOn ℝ 1 P (I ×ˢ J)) (hQ : ContDiffOn ℝ 1 Q (I ×ˢ J))
    (hclosed : ∀ p ∈ I ×ˢ J, partialSnd P p = partialFst Q p)
    {z y : ℝ} (hz : z ∈ I) (hy : y ∈ J) :
    HasDerivAt (fun x ↦ ∫ t in y₀..y, Q (x, t)) (P (z, y) - P (z, y₀)) z := by
  have hsub : {z} ×ˢ Set.uIcc y₀ y ⊆ I ×ˢ J := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    have hxz : x = z := Set.mem_singleton_iff.mp hx
    exact ⟨hxz ▸ hz, hJc.ordConnected.uIcc_subset hy₀ hy ht⟩
  have hdiff := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn (hI.prod hJ) hQ hsub).2
  have hint_eq :
      (∫ t in y₀..y, fderiv ℝ Q (z, t) (1, 0)) = P (z, y) - P (z, y₀) := by
    have hcongr : ∀ t ∈ Set.uIcc y₀ y,
        fderiv ℝ Q (z, t) (1, 0) = deriv (fun s ↦ P (z, s)) t := by
      intro t ht
      have hzt : (z, t) ∈ I ×ˢ J := ⟨hz, hJc.ordConnected.uIcc_subset hy₀ hy ht⟩
      rw [← hQ.partialFst_eq_fderiv (hI.prod hJ) le_rfl hzt, ← hclosed (z, t) hzt, partialSnd_def]
    rw [intervalIntegral.integral_congr hcongr]
    have hPslice : ContDiffOn ℝ 1 (fun t ↦ P (z, t)) (Set.uIcc y₀ y) :=
      hP.comp (contDiffOn_const.prodMk contDiffOn_id) fun t ht ↦
        ⟨hz, hJc.ordConnected.uIcc_subset hy₀ hy ht⟩
    exact intervalIntegral.integral_deriv_of_contDiffOn_uIcc hPslice
  rwa [hint_eq] at hdiff

/-- Horizontal slice derivative of `rectPotential P Q z₀ y₀` for a closed `C¹` 1-form `P dz + Q dy`
on an open convex rectangle `I ×ˢ J`. -/
theorem hasDerivAt_rectPotential_fst {I J : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    (hJ : IsOpen J) (hJc : Convex ℝ J) {z₀ y₀ : ℝ} (hz₀ : z₀ ∈ I) (hy₀ : y₀ ∈ J)
    {P Q : ℝ × ℝ → ℝ} (hP : ContDiffOn ℝ 1 P (I ×ˢ J)) (hQ : ContDiffOn ℝ 1 Q (I ×ˢ J))
    (hclosed : ∀ p ∈ I ×ˢ J, partialSnd P p = partialFst Q p)
    {z y : ℝ} (hz : z ∈ I) (hy : y ∈ J) :
    HasDerivAt (fun x ↦ rectPotential P Q z₀ y₀ (x, y)) (P (z, y)) z := by
  have hPslice : ContinuousOn (fun s ↦ P (s, y₀)) I :=
    hP.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs ↦ ⟨hs, hy₀⟩
  have h1 := hasDerivAt_intervalIntegral_of_continuousOn hI hIc hz₀ hz hPslice
  have h2 := hasDerivAt_verticalIntegral_fst hI hJ hJc hy₀ hP hQ hclosed hz hy
  have hsum := h1.add h2
  rw [add_sub_cancel] at hsum
  exact hsum

/-- First partial derivative of `rectPotential P Q z₀ y₀` for a closed `C¹` 1-form `P dz + Q dy` on
an open convex rectangle `I ×ˢ J`. -/
theorem partialFst_rectPotential {I J : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    (hJ : IsOpen J) (hJc : Convex ℝ J) {z₀ y₀ : ℝ} (hz₀ : z₀ ∈ I) (hy₀ : y₀ ∈ J)
    {P Q : ℝ × ℝ → ℝ} (hP : ContDiffOn ℝ 1 P (I ×ˢ J)) (hQ : ContDiffOn ℝ 1 Q (I ×ˢ J))
    (hclosed : ∀ p ∈ I ×ˢ J, partialSnd P p = partialFst Q p)
    {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J) :
    partialFst (rectPotential P Q z₀ y₀) p = P p :=
  (hasDerivAt_rectPotential_fst hI hIc hJ hJc hz₀ hy₀ hP hQ hclosed hp.1 hp.2).deriv

/-- Fréchet derivative of `rectPotential P Q z₀ y₀` at every point `p ∈ I ×ˢ J` for a closed `C¹`
1-form `P dz + Q dy` on an open convex rectangle `I ×ˢ J`. -/
theorem hasFDerivAt_rectPotential {I J : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    (hJ : IsOpen J) (hJc : Convex ℝ J) {z₀ y₀ : ℝ} (hz₀ : z₀ ∈ I) (hy₀ : y₀ ∈ J)
    {P Q : ℝ × ℝ → ℝ} (hP : ContDiffOn ℝ 1 P (I ×ˢ J)) (hQ : ContDiffOn ℝ 1 Q (I ×ˢ J))
    (hclosed : ∀ p ∈ I ×ˢ J, partialSnd P p = partialFst Q p)
    {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J) :
    HasFDerivAt (rectPotential P Q z₀ y₀)
      (P p • ContinuousLinearMap.fst ℝ ℝ ℝ + Q p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  rcases p with ⟨z, y⟩
  rcases hp with ⟨hz, hy⟩
  have hPslice : ContinuousOn (fun s ↦ P (s, y₀)) I :=
    hP.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs ↦ ⟨hs, hy₀⟩
  have h1d : HasDerivAt (fun x ↦ ∫ s in z₀..x, P (s, y₀)) (P (z, y₀)) z :=
    hasDerivAt_intervalIntegral_of_continuousOn hI hIc hz₀ hz hPslice
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ ∫ s in z₀..q.1, P (s, y₀))
      (P (z, y₀) • ContinuousLinearMap.fst ℝ ℝ ℝ) (z, y) := by
    have hL : ContinuousLinearMap.toSpanSingleton ℝ (P (z, y₀)) ∘L
        ContinuousLinearMap.fst ℝ ℝ ℝ = P (z, y₀) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
      ext <;> simp
    have hcomp := h1d.hasFDerivAt.comp (z, y) (hasFDerivAt_fst (𝕜 := ℝ))
    rw [hL] at hcomp
    exact hcomp
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ ∫ t in y₀..q.2, Q (q.1, t))
      ((P (z, y) - P (z, y₀)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        Q (z, y) • ContinuousLinearMap.snd ℝ ℝ ℝ) (z, y) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have h2fst : HasFDerivAt (fun q : ℝ × ℝ ↦ ∫ t in y₀..y, Q (q.1, t))
        ((P (z, y) - P (z, y₀)) • ContinuousLinearMap.fst ℝ ℝ ℝ) (z, y) := by
      have hL : ContinuousLinearMap.toSpanSingleton ℝ (P (z, y) - P (z, y₀)) ∘L
          ContinuousLinearMap.fst ℝ ℝ ℝ =
          (P (z, y) - P (z, y₀)) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
        ext <;> simp
      have hcomp := (hasDerivAt_verticalIntegral_fst hI hJ hJc hy₀ hP hQ hclosed hz
        hy).hasFDerivAt.comp (z, y) (hasFDerivAt_fst (𝕜 := ℝ))
      rw [hL] at hcomp
      exact hcomp
    have hR1 := hasFDerivAt_iff_isLittleO_nhds_zero.mp h2fst
    simp only [Prod.fst_add, smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul] at hR1
    have hR2 : (fun v : ℝ × ℝ ↦
        (∫ t in y..(y + v.2), Q (z + v.1, t)) - Q (z, y) * v.2) =o[𝓝 (0 : ℝ × ℝ)]
        (fun v : ℝ × ℝ ↦ v) := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      have hQcont : ContinuousAt Q (z, y) :=
        hQ.continuousOn.continuousAt ((hI.prod hJ).mem_nhds ⟨hz, hy⟩)
      obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.mp ((hI.prod hJ).mem_nhds ⟨hz, hy⟩)
      obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousAt_iff.mp hQcont c hc
      set δ := min δ₁ δ₂
      have hδ : 0 < δ := lt_min hδ₁ hδ₂
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hδ] with v hv
      have hv_norm : ‖v‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hv
      have hdist_sub : ∀ t ∈ Set.uIcc y (y + v.2), dist (z + v.1, t) (z, y) < δ := by
        intro t ht
        have h1lt : dist (z + v.1) z < δ := by
          simpa [Real.dist_eq] using (norm_fst_le v).trans_lt hv_norm
        have h2lt : dist t y < δ := by
          have hle : |t - y| ≤ |v.2| := by
            rcases le_total y (y + v.2) with hle | hle
            · rw [Set.uIcc_of_le hle] at ht
              have h0 : 0 ≤ v.2 := by linarith
              rw [abs_of_nonneg (by linarith [ht.1]), abs_of_nonneg h0]
              linarith [ht.2]
            · rw [Set.uIcc_of_ge hle] at ht
              have h0 : v.2 ≤ 0 := by linarith
              rw [abs_of_nonpos (by linarith [ht.2]), abs_of_nonpos h0]
              linarith [ht.1]
          exact (Real.dist_eq t y ▸ hle).trans_lt ((norm_snd_le v).trans_lt hv_norm)
        exact max_lt h1lt h2lt
      have hintQ : IntervalIntegrable (fun t ↦ Q (z + v.1, t)) volume y (y + v.2) := by
        refine (hQ.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          fun t ht ↦ hball₁ ((hdist_sub t ht).trans_le (min_le_left _ _))).intervalIntegrable
      have hconst : Q (z, y) * v.2 = ∫ _ in y..(y + v.2), Q (z, y) := by
        simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [hconst, ← intervalIntegral.integral_sub hintQ intervalIntegrable_const]
      have hbound : ∀ t ∈ Set.uIoc y (y + v.2), ‖Q (z + v.1, t) - Q (z, y)‖ ≤ c := fun t ht ↦ by
        have hlt := hball₂ ((hdist_sub t (Set.uIoc_subset_uIcc ht)).trans_le (min_le_right _ _))
        exact le_of_lt (by simpa [Real.dist_eq] using hlt)
      calc
        ‖∫ t in y..(y + v.2), (Q (z + v.1, t) - Q (z, y))‖
            ≤ c * |y + v.2 - y| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
        _ = c * |v.2| := by ring_nf
        _ ≤ c * ‖v‖ := mul_le_mul_of_nonneg_left (norm_snd_le v) hc.le
    have hsplit : (fun v : ℝ × ℝ ↦
        (∫ t in y₀..(y + v.2), Q (z + v.1, t)) - (∫ t in y₀..y, Q (z, t)) -
          ((P (z, y) - P (z, y₀)) * v.1 + Q (z, y) * v.2)) =ᶠ[𝓝 (0 : ℝ × ℝ)]
        (fun v : ℝ × ℝ ↦
          ((∫ t in y₀..y, Q (z + v.1, t)) - (∫ t in y₀..y, Q (z, t)) -
            (P (z, y) - P (z, y₀)) * v.1) +
          ((∫ t in y..(y + v.2), Q (z + v.1, t)) - Q (z, y) * v.2)) := by
      have hnhds : {v : ℝ × ℝ | (z + v.1, y + v.2) ∈ I ×ˢ J} ∈ 𝓝 (0 : ℝ × ℝ) := by
        have hcont : Continuous (fun v : ℝ × ℝ ↦ (z + v.1, y + v.2)) :=
          (continuous_const.add continuous_fst).prodMk (continuous_const.add continuous_snd)
        exact hcont.continuousAt.preimage_mem_nhds (by simpa using (hI.prod hJ).mem_nhds ⟨hz, hy⟩)
      filter_upwards [hnhds] with v hv
      have hQslice : ContinuousOn (fun t ↦ Q (z + v.1, t)) J :=
        hQ.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          fun t ht ↦ ⟨hv.1, ht⟩
      have hInt1 : IntervalIntegrable (fun t ↦ Q (z + v.1, t)) volume y₀ y :=
        (hQslice.mono (hJc.ordConnected.uIcc_subset hy₀ hy)).intervalIntegrable
      have hInt2 : IntervalIntegrable (fun t ↦ Q (z + v.1, t)) volume y (y + v.2) :=
        (hQslice.mono (hJc.ordConnected.uIcc_subset hy hv.2)).intervalIntegrable
      rw [← intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2]
      ring
    have hsum := (hR1.add hR2).congr' hsplit.symm EventuallyEq.rfl
    simpa [Prod.fst_add, Prod.snd_add, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul] using hsum
  have hL : P (z, y₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      ((P (z, y) - P (z, y₀)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        Q (z, y) • ContinuousLinearMap.snd ℝ ℝ ℝ) =
      P (z, y) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        Q (z, y) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    ext <;> simp
  exact hL ▸ h1.add h2

/-- Regularity upgrade in the rectangular Poincaré lemma: if `P` and `Q` are `C^n` (`1 ≤ n`,
`n : ℕ∞`) on an open convex rectangle `I ×ˢ J` and `partialSnd P = partialFst Q`, then
`rectPotential P Q z₀ y₀` is `C^(n + 1)` on `I ×ˢ J` (including `C^∞` when `n = ∞`). -/
theorem contDiffOn_rectPotential {n : ℕ∞} (hn : 1 ≤ n)
    {I J : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I) (hJ : IsOpen J) (hJc : Convex ℝ J)
    {z₀ y₀ : ℝ} (hz₀ : z₀ ∈ I) (hy₀ : y₀ ∈ J)
    {P Q : ℝ × ℝ → ℝ} (hP : ContDiffOn ℝ n P (I ×ˢ J)) (hQ : ContDiffOn ℝ n Q (I ×ˢ J))
    (hclosed : ∀ p ∈ I ×ˢ J, partialSnd P p = partialFst Q p) :
    ContDiffOn ℝ (n + 1 : ℕ∞) (rectPotential P Q z₀ y₀) (I ×ˢ J) := by
  have hn' : (1 : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast hn
  have hP1 : ContDiffOn ℝ 1 P (I ×ˢ J) := hP.of_le hn'
  have hQ1 : ContDiffOn ℝ 1 Q (I ×ˢ J) := hQ.of_le hn'
  have hfderiv : ∀ p ∈ I ×ˢ J, HasFDerivAt (rectPotential P Q z₀ y₀)
      (P p • ContinuousLinearMap.fst ℝ ℝ ℝ + Q p • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    fun p hp ↦ hasFDerivAt_rectPotential hI hIc hJ hJc hz₀ hy₀ hP1 hQ1 hclosed hp
  rw [WithTop.coe_add, WithTop.coe_one, contDiffOn_succ_iff_fderiv_of_isOpen (hI.prod hJ)]
  refine ⟨fun p hp ↦ (hfderiv p hp).differentiableAt.differentiableWithinAt,
    fun h ↦ absurd h WithTop.coe_ne_top, ?_⟩
  have hcd : ContDiffOn ℝ n
      (fun p : ℝ × ℝ ↦ P p • ContinuousLinearMap.fst ℝ ℝ ℝ +
        Q p • ContinuousLinearMap.snd ℝ ℝ ℝ) (I ×ˢ J) :=
    (hP.smul contDiffOn_const).add (hQ.smul contDiffOn_const)
  exact hcd.congr fun p hp ↦ (hfderiv p hp).fderiv

/-- **Poincaré lemma on open rectangles**: every closed `C^n` 1-form `P dz + Q dy` (`1 ≤ n`,
`n : ℕ∞`) on an open convex rectangle `I ×ˢ J` admits a `C^(n + 1)` potential `Φ` on `I ×ˢ J`
taking any prescribed value `c₀` at `(z₀, y₀) ∈ I ×ˢ J`. -/
theorem exists_potential_of_closed_rect {n : ℕ∞} (hn : 1 ≤ n)
    {I J : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I) (hJ : IsOpen J) (hJc : Convex ℝ J)
    {z₀ y₀ c₀ : ℝ} (hz₀ : z₀ ∈ I) (hy₀ : y₀ ∈ J)
    {P Q : ℝ × ℝ → ℝ} (hP : ContDiffOn ℝ n P (I ×ˢ J)) (hQ : ContDiffOn ℝ n Q (I ×ˢ J))
    (hclosed : ∀ p ∈ I ×ˢ J, partialSnd P p = partialFst Q p) :
    ∃ Φ : ℝ × ℝ → ℝ, ContDiffOn ℝ (n + 1 : ℕ∞) Φ (I ×ˢ J) ∧
      Φ (z₀, y₀) = c₀ ∧
      (∀ p ∈ I ×ˢ J, partialFst Φ p = P p) ∧
      (∀ p ∈ I ×ˢ J, partialSnd Φ p = Q p) := by
  have hn' : (1 : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast hn
  have hP1 : ContDiffOn ℝ 1 P (I ×ˢ J) := hP.of_le hn'
  have hQ1 : ContDiffOn ℝ 1 Q (I ×ˢ J) := hQ.of_le hn'
  have hcd : ContDiffOn ℝ (n + 1 : ℕ∞) (rectPotential P Q z₀ y₀) (I ×ˢ J) :=
    contDiffOn_rectPotential hn hI hIc hJ hJc hz₀ hy₀ hP hQ hclosed
  refine ⟨fun p ↦ rectPotential P Q z₀ y₀ p + c₀, hcd.add contDiffOn_const, by simp, ?_, ?_⟩
  · intro p hp
    have hdiff := (hasDerivAt_rectPotential_fst hI hIc hJ hJc hz₀ hy₀ hP1 hQ1 hclosed
      hp.1 hp.2).differentiableAt
    rw [partialFst_add hdiff (differentiableAt_const c₀), partialFst_const, add_zero]
    exact partialFst_rectPotential hI hIc hJ hJc hz₀ hy₀ hP1 hQ1 hclosed hp
  · intro p hp
    have hdiff := (hasDerivAt_rectPotential_snd (P := P) (z₀ := z₀) hJ hJc hy₀
      hQ1.continuousOn hp.1 hp.2).differentiableAt
    rw [partialSnd_add hdiff (differentiableAt_const c₀), partialSnd_const, add_zero]
    exact partialSnd_rectPotential hJ hJc hy₀ hQ1.continuousOn hp

end PoincareRectangle

/-! ### 6. Linear First-Order Planar System Solver (Integrating Factor) -/

section LinearPlanarSystem

/-- Helper: an indefinite integral `z ↦ ∫ s in z₀..z, c s` of a `C^n` scalar function on an open
convex set `I` containing `z₀` is `C^(n + 1)` on `I`. -/
private lemma contDiffOn_intervalIntegral_of_contDiffOn {n : ℕ∞}
    {I : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I) {z₀ : ℝ} (hz₀ : z₀ ∈ I)
    {c : ℝ → ℝ} (hc : ContDiffOn ℝ n c I) :
    ContDiffOn ℝ (n + 1 : ℕ∞) (fun z ↦ ∫ s in z₀..z, c s) I := by
  have hfderiv : ∀ z ∈ I, HasFDerivAt (fun x ↦ ∫ s in z₀..x, c s)
      (c z • ContinuousLinearMap.id ℝ ℝ) z := by
    intro z hz
    convert (hasDerivAt_intervalIntegral_of_continuousOn hI hIc hz₀ hz
      hc.continuousOn).hasFDerivAt using 1
    ext
    simp
  rw [WithTop.coe_add, WithTop.coe_one, contDiffOn_succ_iff_fderiv_of_isOpen hI]
  refine ⟨fun z hz ↦ (hfderiv z hz).differentiableAt.differentiableWithinAt,
    fun h ↦ absurd h WithTop.coe_ne_top, ?_⟩
  exact (hc.smul contDiffOn_const).congr fun z hz ↦ (hfderiv z hz).fderiv

/-- **Linear first-order planar system solver (integrating factor method)**: on an open convex
rectangle `I ×ˢ J` containing `(z₀, y₀)`, if `c : ℝ → ℝ` and `f, M : ℝ × ℝ → ℝ` are `C^n`
(`1 ≤ n`, `n : ℕ∞`) and satisfy the compatibility identity
`partialSnd M p = partialFst f p + c p.1 * f p` on `I ×ˢ J`, then for any initial value `a₀ : ℝ`
there exists a `C^(n + 1)` solution `A` on `I ×ˢ J` with `A (z₀, y₀) = a₀`, `partialSnd A = f`,
and `partialFst A p + c p.1 * A p = M p`. -/
theorem exists_solution_linear_planar_system {n : ℕ∞} (hn : 1 ≤ n)
    {I J : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I) (hJ : IsOpen J) (hJc : Convex ℝ J)
    {z₀ y₀ a₀ : ℝ} (hz₀ : z₀ ∈ I) (hy₀ : y₀ ∈ J)
    {c : ℝ → ℝ} {f M : ℝ × ℝ → ℝ}
    (hc : ContDiffOn ℝ n c I) (hf : ContDiffOn ℝ n f (I ×ˢ J))
    (hM : ContDiffOn ℝ n M (I ×ˢ J))
    (hcompat : ∀ p ∈ I ×ˢ J, partialSnd M p = partialFst f p + c p.1 * f p) :
    ∃ A : ℝ × ℝ → ℝ, ContDiffOn ℝ (n + 1 : ℕ∞) A (I ×ˢ J) ∧
      A (z₀, y₀) = a₀ ∧
      (∀ p ∈ I ×ˢ J, partialSnd A p = f p) ∧
      (∀ p ∈ I ×ˢ J, partialFst A p + c p.1 * A p = M p) := by
  have hn' : (1 : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast hn
  have hle : (n : WithTop ℕ∞) ≤ ((n + 1 : ℕ∞) : WithTop ℕ∞) := by
    exact_mod_cast le_self_add
  set C : ℝ → ℝ := fun z ↦ ∫ s in z₀..z, c s
  set μ : ℝ → ℝ := fun z ↦ Real.exp (C z)
  set μInv : ℝ → ℝ := fun z ↦ Real.exp (-C z)
  have hC : ContDiffOn ℝ (n + 1 : ℕ∞) C I :=
    contDiffOn_intervalIntegral_of_contDiffOn hI hIc hz₀ hc
  have hμ : ContDiffOn ℝ (n + 1 : ℕ∞) μ I := hC.exp
  have hμInv : ContDiffOn ℝ (n + 1 : ℕ∞) μInv I := hC.neg.exp
  have hC_deriv : ∀ z ∈ I, HasDerivAt C (c z) z := fun z hz ↦
    hasDerivAt_intervalIntegral_of_continuousOn hI hIc hz₀ hz hc.continuousOn
  have hμ_deriv : ∀ z ∈ I, HasDerivAt μ (c z * μ z) z := fun z hz ↦ by
    simpa [μ, mul_comm] using (hC_deriv z hz).exp
  have hμInv_deriv : ∀ z ∈ I, HasDerivAt μInv (-c z * μInv z) z := fun z hz ↦ by
    simpa [μInv, mul_comm] using (hC_deriv z hz).neg.exp
  set P : ℝ × ℝ → ℝ := fun p ↦ μ p.1 * M p
  set Q : ℝ × ℝ → ℝ := fun p ↦ μ p.1 * f p
  have hμ_rect : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ μ p.1) (I ×ˢ J) :=
    (hμ.of_le hle).comp contDiffOn_fst fun p hp ↦ hp.1
  have hP : ContDiffOn ℝ n P (I ×ˢ J) := hμ_rect.mul hM
  have hQ : ContDiffOn ℝ n Q (I ×ˢ J) := hμ_rect.mul hf
  have hclosed : ∀ p ∈ I ×ˢ J, partialSnd P p = partialFst Q p := by
    intro p hp
    have hP_snd : partialSnd P p = μ p.1 * partialSnd M p := by
      simpa [P, smul_eq_mul] using partialSnd_comp_fst_smul μ M p
    have hQ_fst : partialFst Q p = (c p.1 * μ p.1) * f p + μ p.1 * partialFst f p := by
      have h1 := partialFst_mul (F := fun q : ℝ × ℝ ↦ μ q.1) (G := f) (p := p)
        (hμ_deriv p.1 hp.1).differentiableAt (hf.differentiableAt_fst (hI.prod hJ) hn' hp)
      simpa [Q, partialFst_comp_fst, (hμ_deriv p.1 hp.1).deriv] using h1
    rw [hP_snd, hQ_fst, hcompat p hp]
    ring
  obtain ⟨Φ, hΦ_cd, hΦ_init, hΦ_fst, hΦ_snd⟩ :=
    exists_potential_of_closed_rect hn hI hIc hJ hJc hz₀ hy₀ (c₀ := a₀) hP hQ hclosed
  set A : ℝ × ℝ → ℝ := fun p ↦ μInv p.1 * Φ p
  have hA_cd : ContDiffOn ℝ (n + 1 : ℕ∞) A (I ×ˢ J) :=
    (hμInv.comp contDiffOn_fst fun (p : ℝ × ℝ) (hp : p ∈ I ×ˢ J) ↦ hp.1).mul hΦ_cd
  have hmul_inv : ∀ z : ℝ, μInv z * μ z = 1 := fun z ↦ by
    simp [μInv, μ, ← Real.exp_add]
  refine ⟨A, hA_cd, ?_, ?_, ?_⟩
  · simp [A, μInv, C, hΦ_init]
  · intro p hp
    have hA_snd : partialSnd A p = μInv p.1 * partialSnd Φ p := by
      simpa [A, smul_eq_mul] using partialSnd_comp_fst_smul μInv Φ p
    rw [hA_snd, hΦ_snd p hp]
    dsimp only [Q]
    rw [← mul_assoc, hmul_inv, one_mul]
  · intro p hp
    have h1 : (1 : WithTop ℕ∞) ≤ ((n + 1 : ℕ∞) : WithTop ℕ∞) := hn'.trans hle
    have hA_fst : partialFst A p = (-c p.1 * μInv p.1) * Φ p + μInv p.1 * partialFst Φ p := by
      have hprod := partialFst_mul (F := fun q : ℝ × ℝ ↦ μInv q.1) (G := Φ) (p := p)
        (hμInv_deriv p.1 hp.1).differentiableAt
        (hΦ_cd.differentiableAt_fst (hI.prod hJ) h1 hp)
      simpa [A, partialFst_comp_fst, (hμInv_deriv p.1 hp.1).deriv] using hprod
    rw [hA_fst, hΦ_fst p hp]
    dsimp only [A, P]
    have hcancel : μInv p.1 * (μ p.1 * M p) = M p := by
      rw [← mul_assoc, hmul_inv, one_mul]
    rw [hcancel]
    ring

end LinearPlanarSystem

/-! ### 7. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness for `rectPotential`: for the exact 1-form `2 z y dz + (z² + 3 y²) dy`, the
rectangular potential anchored at `(0, 0)` equals `z² y + y³`. -/
theorem rectPotential_poly_witness (z y : ℝ) :
    rectPotential (fun p ↦ 2 * p.1 * p.2) (fun p ↦ p.1 ^ 2 + 3 * p.2 ^ 2) 0 0 (z, y) =
      z ^ 2 * y + y ^ 3 := by
  rw [rectPotential_apply]
  have h1 : (∫ s in (0 : ℝ)..z, 2 * s * 0) = 0 := by simp
  have h2 : (∫ t in (0 : ℝ)..y, (z ^ 2 + 3 * t ^ 2)) = z ^ 2 * y + y ^ 3 := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) y,
        HasDerivAt (fun s : ℝ ↦ z ^ 2 * s + s ^ 3) (z ^ 2 + 3 * t ^ 2) t := by
      intro t _
      have ha : HasDerivAt (fun s : ℝ ↦ z ^ 2 * s) (z ^ 2) t := by
        simpa using (hasDerivAt_id t).const_mul (z ^ 2)
      have hb : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * t ^ 2) t := by
        simpa using (hasDerivAt_pow 3 t)
      exact ha.add hb
    have hint : IntervalIntegrable (fun t : ℝ ↦ z ^ 2 + 3 * t ^ 2) volume 0 y :=
      (continuous_const.add (continuous_const.mul (continuous_pow 2))).intervalIntegrable 0 y
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [h1, zero_add, h2]

/-- First partial derivative of the polynomial potential witness equals `2 z y`. -/
theorem partialFst_rectPotential_poly_witness (p : ℝ × ℝ) :
    partialFst (rectPotential (fun q ↦ 2 * q.1 * q.2) (fun q ↦ q.1 ^ 2 + 3 * q.2 ^ 2) 0 0) p =
      2 * p.1 * p.2 := by
  have heq : rectPotential (fun q ↦ 2 * q.1 * q.2) (fun q ↦ q.1 ^ 2 + 3 * q.2 ^ 2) 0 0 =
      fun q : ℝ × ℝ ↦ q.1 ^ 2 * q.2 + q.2 ^ 3 := by
    ext ⟨z, y⟩
    exact rectPotential_poly_witness z y
  rw [heq, partialFst_def]
  have hderiv : HasDerivAt (fun x : ℝ ↦ x ^ 2 * p.2 + p.2 ^ 3) (2 * p.1 * p.2) p.1 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 * p.2) (2 * p.1 * p.2) p.1 := by
      simpa [mul_assoc] using (hasDerivAt_pow 2 p.1).mul_const p.2
    have hsum := h1.add (hasDerivAt_const p.1 (p.2 ^ 3))
    rw [add_zero] at hsum
    exact hsum
  exact hderiv.deriv

/-- Second partial derivative of the polynomial potential witness equals `z² + 3 y²`. -/
theorem partialSnd_rectPotential_poly_witness (p : ℝ × ℝ) :
    partialSnd (rectPotential (fun q ↦ 2 * q.1 * q.2) (fun q ↦ q.1 ^ 2 + 3 * q.2 ^ 2) 0 0) p =
      p.1 ^ 2 + 3 * p.2 ^ 2 := by
  have heq : rectPotential (fun q ↦ 2 * q.1 * q.2) (fun q ↦ q.1 ^ 2 + 3 * q.2 ^ 2) 0 0 =
      fun q : ℝ × ℝ ↦ q.1 ^ 2 * q.2 + q.2 ^ 3 := by
    ext ⟨z, y⟩
    exact rectPotential_poly_witness z y
  rw [heq, partialSnd_def]
  have hderiv : HasDerivAt (fun y : ℝ ↦ p.1 ^ 2 * y + y ^ 3) (p.1 ^ 2 + 3 * p.2 ^ 2) p.2 := by
    have h1 : HasDerivAt (fun y : ℝ ↦ p.1 ^ 2 * y) (p.1 ^ 2) p.2 := by
      simpa using (hasDerivAt_id p.2).const_mul (p.1 ^ 2)
    have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 3) (3 * p.2 ^ 2) p.2 := by
      simpa using hasDerivAt_pow 3 p.2
    exact h1.add h2
  exact hderiv.deriv

/-- The non-closed 1-form `y dz + 0 dy` violates the Schwarz closedness condition at `(0, 0)`. -/
theorem partialSnd_ne_partialFst_witness :
    partialSnd (fun p : ℝ × ℝ ↦ p.2) (0, 0) ≠ partialFst (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (0, 0) := by
  simp [partialSnd_snd, partialFst_const]

/-- Sharpness witness for the Poincaré lemma: the non-closed 1-form `y dz + 0 dy` admits no `C²`
potential on any nonempty open set `Ω ⊆ ℝ × ℝ`. -/
theorem not_exists_potential_of_nonclosed {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ¬ ∃ Φ : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 Φ Ω ∧
      (∀ p ∈ Ω, partialFst Φ p = p.2) ∧ (∀ p ∈ Ω, partialSnd Φ p = 0) := by
  rintro ⟨Φ, hΦ, hFst, hSnd⟩
  obtain ⟨p, hp⟩ := hne
  have hsymm := partialFst_partialSnd_eq_partialSnd_partialFst hΩ hΦ hp
  rw [partialFst_congrOn hΩ hp hSnd, partialSnd_congrOn hΩ hp hFst] at hsymm
  simp at hsymm

end Witnesses
