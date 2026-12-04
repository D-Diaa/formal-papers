/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Holder.Anisotropic
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Higher-Order Hölder Smoothness and Taylor Regularity

Higher-order Hölder smoothness classes `C^{β, L}` on real normed spaces built on the strict-less
integer floor `Real.strictFloorNat` (from `PaperLib.Analysis.Holder.Anisotropic`), Fréchet
Taylor polynomials (`ContDiff.taylorPoly`), Taylor-remainder smoothness
(`ContDiff.IsHigherOrderTaylorSmooth`), the exact `β = 2` equivalence with coordinate-free
Lipschitz gradient smoothness (`TauCeti.HasLipschitzGrad`), the convex `β = 2` Taylor-to-gradient
converse on real Hilbert spaces, and quadratic sharpness witnesses.

## Main declarations

* `Real.strictFloorNat_two`, `Real.strictFloorNat_natCast`, `Real.le_strictFloorNat_add_one`,
  `Real.one_le_strictFloorNat`, `Real.two_le_strictFloorNat`, `Real.strictFloorNat_eq_of_lt_le`,
  `Real.strictFloorNat_sub_one`: supplementary arithmetic lemmas for `Real.strictFloorNat`.
* `ContDiff.IsHigherOrderSmooth`: global `C^{β, L}` Hölder smoothness requiring `0 < β`, `0 < L`,
  `ContDiff ℝ (Real.strictFloorNat β) f`, and global `(β - Real.strictFloorNat β)`-Hölder
  continuity of the `Real.strictFloorNat β`-th iterated Fréchet derivative with constant `L`, with
  monotonicity, algebraic closure (`isHigherOrderSmooth_const_add`, `isHigherOrderSmooth_neg`,
  `isHigherOrderSmooth_smul`, `isHigherOrderSmooth_add`, `isHigherOrderSmooth_comp_add_right`),
  and the `β = 2` equivalence `isHigherOrderSmooth_two_iff_hasLipschitzGrad`.
* `ContDiff.taylorPoly`, `ContDiff.IsHigherOrderTaylorSmooth`: the `ℓ`-th Fréchet Taylor
  polynomial and global `O(‖x - z‖ ^ β)` Taylor remainder smoothness, with `β = 2` forward bridge
  `isHigherOrderTaylorSmooth_two_of_isHigherOrderSmooth` and convex converse
  `isHigherOrderSmooth_two_of_convexOn_of_taylorSmooth` and
  `exists_isHigherOrderSmooth_two_iff_exists_taylorSmooth_of_convexOn`.
* `ContDiff.isHigherOrderSmooth_two_half_norm_sq`,
  `ContDiff.isHigherOrderSmooth_of_two_lt_half_norm_sq`,
  `ContDiff.not_isHigherOrderSmooth_two_half_norm_sq_of_lt`,
  `ContDiff.isHigherOrderTaylorSmooth_two_half_norm_sq`: non-degenerate quadratic witnesses and
  sharpness on real Hilbert spaces.
-/

public section

open scoped Gradient RealInnerProductSpace

/-! ### Supplementary arithmetic for `Real.strictFloorNat` -/

namespace Real

/-- The strict-less integer floor of `2` is `1`. -/
@[simp]
theorem strictFloorNat_two : strictFloorNat 2 = 1 := by
  rw [strictFloorNat_def]
  have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  rw [h2, Nat.ceil_natCast]

/-- For every natural number `n`, `Real.strictFloorNat (n : ℝ) = n - 1`. -/
theorem strictFloorNat_natCast (n : ℕ) : strictFloorNat (n : ℝ) = n - 1 := by
  rw [strictFloorNat_def, Nat.ceil_natCast]

/-- For `β > 0`, `β ≤ Real.strictFloorNat β + 1`. -/
theorem le_strictFloorNat_add_one {β : ℝ} (hβ : 0 < β) : β ≤ (strictFloorNat β : ℝ) + 1 := by
  linarith [sub_strictFloorNat_le_one hβ]

/-- If `1 < β`, then `1 ≤ Real.strictFloorNat β`. -/
theorem one_le_strictFloorNat {β : ℝ} (hβ : 1 < β) : 1 ≤ strictFloorNat β :=
  (le_strictFloorNat_iff (by linarith)).mpr (by simpa using hβ)

/-- If `2 < β`, then `2 ≤ Real.strictFloorNat β`. -/
theorem two_le_strictFloorNat {β : ℝ} (hβ : 2 < β) : 2 ≤ strictFloorNat β :=
  (le_strictFloorNat_iff (by linarith)).mpr (by simpa using hβ)

/-- Uniqueness characterization: if `n < β ≤ n + 1`, then `Real.strictFloorNat β = n`. -/
theorem strictFloorNat_eq_of_lt_le {β : ℝ} {n : ℕ} (h1 : (n : ℝ) < β) (h2 : β ≤ (n : ℝ) + 1) :
    strictFloorNat β = n := by
  rw [strictFloorNat_def]
  have hle : ⌈β⌉₊ ≤ n + 1 := Nat.ceil_le.mpr (by exact_mod_cast h2)
  have hgt : n < ⌈β⌉₊ := Nat.lt_ceil.mpr h1
  omega

/-- Shifting `β > 1` down by `1` lowers `Real.strictFloorNat β` by `1`. -/
theorem strictFloorNat_sub_one {β : ℝ} (hβ : 1 < β) :
    strictFloorNat (β - 1) = strictFloorNat β - 1 := by
  have hpos : 0 < β := by linarith
  have h1 : 1 ≤ strictFloorNat β := one_le_strictFloorNat hβ
  apply strictFloorNat_eq_of_lt_le
  · rw [Nat.cast_sub h1, Nat.cast_one]
    linarith [strictFloorNat_lt hpos]
  · rw [Nat.cast_sub h1, Nat.cast_one]
    linarith [le_strictFloorNat_add_one hpos]

end Real

namespace ContDiff

/-! ### Higher-order Hölder smoothness -/

section HigherOrderSmooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Higher-order Hölder smoothness `C^{β, L}` on a real normed space `E`: `0 < β`, `0 < L`,
`f` is `Real.strictFloorNat β`-times continuously Fréchet differentiable, and its
`Real.strictFloorNat β`-th iterated Fréchet derivative is globally
`(β - Real.strictFloorNat β)`-Hölder continuous with constant `L`. -/
def IsHigherOrderSmooth (β L : ℝ) (f : E → ℝ) : Prop :=
  0 < β ∧ 0 < L ∧ ContDiff ℝ (Real.strictFloorNat β) f ∧
    ∀ x z : E,
      ‖iteratedFDeriv ℝ (Real.strictFloorNat β) f x -
          iteratedFDeriv ℝ (Real.strictFloorNat β) f z‖ ≤
        L * ‖x - z‖ ^ (β - (Real.strictFloorNat β : ℝ))

/-- Definitional unfolding of `ContDiff.IsHigherOrderSmooth`. -/
theorem isHigherOrderSmooth_def (β L : ℝ) (f : E → ℝ) :
    IsHigherOrderSmooth β L f =
      (0 < β ∧ 0 < L ∧ ContDiff ℝ (Real.strictFloorNat β) f ∧
        ∀ x z : E,
          ‖iteratedFDeriv ℝ (Real.strictFloorNat β) f x -
              iteratedFDeriv ℝ (Real.strictFloorNat β) f z‖ ≤
            L * ‖x - z‖ ^ (β - (Real.strictFloorNat β : ℝ))) := by rfl

/-- Logical characterization of `ContDiff.IsHigherOrderSmooth`. -/
@[simp]
theorem isHigherOrderSmooth_iff {β L : ℝ} {f : E → ℝ} :
    IsHigherOrderSmooth β L f ↔
      0 < β ∧ 0 < L ∧ ContDiff ℝ (Real.strictFloorNat β) f ∧
        ∀ x z : E,
          ‖iteratedFDeriv ℝ (Real.strictFloorNat β) f x -
              iteratedFDeriv ℝ (Real.strictFloorNat β) f z‖ ≤
            L * ‖x - z‖ ^ (β - (Real.strictFloorNat β : ℝ)) := by rfl

namespace IsHigherOrderSmooth

/-- The smoothness order `β` is strictly positive. -/
theorem pos_beta {β L : ℝ} {f : E → ℝ} (h : IsHigherOrderSmooth β L f) : 0 < β := h.1

/-- The Hölder smoothness constant `L` is strictly positive. -/
theorem pos_L {β L : ℝ} {f : E → ℝ} (h : IsHigherOrderSmooth β L f) : 0 < L := h.2.1

/-- A `C^{β, L}` function belongs to `ContDiff ℝ (Real.strictFloorNat β)`. -/
theorem contDiff {β L : ℝ} {f : E → ℝ} (h : IsHigherOrderSmooth β L f) :
    ContDiff ℝ (Real.strictFloorNat β) f := h.2.2.1

/-- The `Real.strictFloorNat β`-th iterated Fréchet derivative satisfies the global Hölder
estimate. -/
theorem norm_iteratedFDeriv_sub_le {β L : ℝ} {f : E → ℝ} (h : IsHigherOrderSmooth β L f)
    (x z : E) :
    ‖iteratedFDeriv ℝ (Real.strictFloorNat β) f x -
        iteratedFDeriv ℝ (Real.strictFloorNat β) f z‖ ≤
      L * ‖x - z‖ ^ (β - (Real.strictFloorNat β : ℝ)) := h.2.2.2 x z

/-- Monotonicity of `IsHigherOrderSmooth` in the constant `L ≤ L'`. -/
theorem mono_L {β L L' : ℝ} {f : E → ℝ} (h : IsHigherOrderSmooth β L f) (hLL' : L ≤ L') :
    IsHigherOrderSmooth β L' f := by
  refine ⟨h.pos_beta, lt_of_lt_of_le h.pos_L hLL', h.contDiff, fun x z ↦ ?_⟩
  exact (h.norm_iteratedFDeriv_sub_le x z).trans
    (mul_le_mul_of_nonneg_right hLL' (Real.rpow_nonneg (norm_nonneg _) _))

end IsHigherOrderSmooth

private theorem iteratedFDeriv_const_add_sub {k : ℕ} {f : E → ℝ} (hf : ContDiff ℝ k f) (c : ℝ)
    (x z : E) :
    iteratedFDeriv ℝ k (fun y ↦ c + f y) x - iteratedFDeriv ℝ k (fun y ↦ c + f y) z =
      iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k f z := by
  have hadd : (fun y : E ↦ c + f y) = (fun _ : E ↦ c) + f := rfl
  rw [hadd, iteratedFDeriv_add (contDiff_const (c := c)) hf, Pi.add_apply, Pi.add_apply]
  cases k with
  | zero =>
    ext m
    simp [iteratedFDeriv_zero_apply]
  | succ n =>
    simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]

/-- Adding a constant preserves `IsHigherOrderSmooth β L`. -/
theorem isHigherOrderSmooth_const_add {β L : ℝ} {f : E → ℝ} (c : ℝ)
    (hf : IsHigherOrderSmooth β L f) :
    IsHigherOrderSmooth β L (fun x ↦ c + f x) := by
  refine ⟨hf.pos_beta, hf.pos_L, contDiff_const.add hf.contDiff, fun x z ↦ ?_⟩
  rw [iteratedFDeriv_const_add_sub hf.contDiff c x z]
  exact hf.norm_iteratedFDeriv_sub_le x z

/-- Negating a function preserves `IsHigherOrderSmooth β L`. -/
theorem isHigherOrderSmooth_neg {β L : ℝ} {f : E → ℝ} (hf : IsHigherOrderSmooth β L f) :
    IsHigherOrderSmooth β L (-f) := by
  refine ⟨hf.pos_beta, hf.pos_L, hf.contDiff.neg, fun x z ↦ ?_⟩
  rw [iteratedFDeriv_neg_apply, iteratedFDeriv_neg_apply, neg_sub_neg, norm_sub_rev]
  exact hf.norm_iteratedFDeriv_sub_le x z

/-- Scaling by a nonzero constant `c` multiplies the smoothness constant `L` by `|c|`. -/
theorem isHigherOrderSmooth_smul {β L : ℝ} {f : E → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hf : IsHigherOrderSmooth β L f) :
    IsHigherOrderSmooth β (|c| * L) (c • f) := by
  refine ⟨hf.pos_beta, mul_pos (abs_pos.mpr hc) hf.pos_L, hf.contDiff.const_smul c, fun x z ↦ ?_⟩
  rw [iteratedFDeriv_const_smul_apply hf.contDiff.contDiffAt,
    iteratedFDeriv_const_smul_apply hf.contDiff.contDiffAt, ← smul_sub, norm_smul, Real.norm_eq_abs,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.norm_iteratedFDeriv_sub_le x z) (abs_nonneg c)

/-- The sum of a `C^{β, L₁}` function and a `C^{β, L₂}` function is `C^{β, L₁ + L₂}`. -/
theorem isHigherOrderSmooth_add {β L₁ L₂ : ℝ} {f g : E → ℝ}
    (hf : IsHigherOrderSmooth β L₁ f) (hg : IsHigherOrderSmooth β L₂ g) :
    IsHigherOrderSmooth β (L₁ + L₂) (f + g) := by
  refine ⟨hf.pos_beta, add_pos hf.pos_L hg.pos_L, hf.contDiff.add hg.contDiff, fun x z ↦ ?_⟩
  rw [iteratedFDeriv_add hf.contDiff hg.contDiff, Pi.add_apply, Pi.add_apply]
  have hsub :
      iteratedFDeriv ℝ (Real.strictFloorNat β) f x +
          iteratedFDeriv ℝ (Real.strictFloorNat β) g x -
        (iteratedFDeriv ℝ (Real.strictFloorNat β) f z +
          iteratedFDeriv ℝ (Real.strictFloorNat β) g z) =
      (iteratedFDeriv ℝ (Real.strictFloorNat β) f x -
          iteratedFDeriv ℝ (Real.strictFloorNat β) f z) +
        (iteratedFDeriv ℝ (Real.strictFloorNat β) g x -
          iteratedFDeriv ℝ (Real.strictFloorNat β) g z) := by
    abel
  rw [hsub]
  calc
    ‖(iteratedFDeriv ℝ (Real.strictFloorNat β) f x -
          iteratedFDeriv ℝ (Real.strictFloorNat β) f z) +
        (iteratedFDeriv ℝ (Real.strictFloorNat β) g x -
          iteratedFDeriv ℝ (Real.strictFloorNat β) g z)‖
      ≤ ‖iteratedFDeriv ℝ (Real.strictFloorNat β) f x -
            iteratedFDeriv ℝ (Real.strictFloorNat β) f z‖ +
          ‖iteratedFDeriv ℝ (Real.strictFloorNat β) g x -
            iteratedFDeriv ℝ (Real.strictFloorNat β) g z‖ :=
        norm_add_le _ _
    _ ≤ L₁ * ‖x - z‖ ^ (β - (Real.strictFloorNat β : ℝ)) +
          L₂ * ‖x - z‖ ^ (β - (Real.strictFloorNat β : ℝ)) :=
        add_le_add (hf.norm_iteratedFDeriv_sub_le x z) (hg.norm_iteratedFDeriv_sub_le x z)
    _ = (L₁ + L₂) * ‖x - z‖ ^ (β - (Real.strictFloorNat β : ℝ)) := by ring

/-- Higher-order Hölder smoothness is invariant under right translation `x ↦ f (x + a)`. -/
theorem isHigherOrderSmooth_comp_add_right {β L : ℝ} {f : E → ℝ} (a : E)
    (hf : IsHigherOrderSmooth β L f) :
    IsHigherOrderSmooth β L (fun x ↦ f (x + a)) := by
  refine ⟨hf.pos_beta, hf.pos_L, hf.contDiff.comp (contDiff_id.add contDiff_const), fun x z ↦ ?_⟩
  rw [iteratedFDeriv_comp_add_right, iteratedFDeriv_comp_add_right]
  have hxz : (x + a) - (z + a) = x - z := by abel
  simpa [hxz] using hf.norm_iteratedFDeriv_sub_le (x + a) (z + a)

end HigherOrderSmooth

/-! ### Equivalence with Lipschitz gradient at `β = 2` -/

section BetaTwoEquiv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem norm_iteratedFDeriv_one_sub {f : E → ℝ} (x z : E) :
    ‖iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 f z‖ = ‖fderiv ℝ f x - fderiv ℝ f z‖ := by
  have hx :
      iteratedFDeriv ℝ 1 f x = (continuousMultilinearCurryFin1 ℝ E ℝ).symm (fderiv ℝ f x) := by
    ext m
    simp [iteratedFDeriv_one_apply]
  have hz :
      iteratedFDeriv ℝ 1 f z = (continuousMultilinearCurryFin1 ℝ E ℝ).symm (fderiv ℝ f z) := by
    ext m
    simp [iteratedFDeriv_one_apply]
  rw [hx, hz, ← map_sub, LinearIsometryEquiv.norm_map]

private theorem norm_gradient_sub_eq_norm_fderiv_sub {f : E → ℝ} (x z : E) :
    ‖∇ f x - ∇ f z‖ = ‖fderiv ℝ f x - fderiv ℝ f z‖ := by
  rw [gradient, gradient, ← map_sub, LinearIsometryEquiv.norm_map]

private theorem toDual_eq_innerSL (v : E) :
    InnerProductSpace.toDual ℝ E v = innerSL ℝ v := by
  ext w
  simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

/-- At smoothness order `β = 2` on a real Hilbert space, `IsHigherOrderSmooth 2 L f` is equivalent
to `0 < L` together with coordinate-free `L`-smoothness `TauCeti.HasLipschitzGrad L f (∇ f)`. -/
theorem isHigherOrderSmooth_two_iff_hasLipschitzGrad {L : ℝ} {f : E → ℝ} :
    IsHigherOrderSmooth 2 L f ↔ 0 < L ∧ TauCeti.HasLipschitzGrad L f (∇ f) := by
  constructor
  · intro h
    refine ⟨h.pos_L, ?_⟩
    rw [TauCeti.hasLipschitzGrad_iff]
    have hdiff : Differentiable ℝ f := h.contDiff.differentiable (by simp)
    refine ⟨h.pos_L.le, fun x ↦ ?_, fun x z ↦ ?_⟩
    · have hfg : HasGradientAt f (∇ f x) x := (hdiff x).hasGradientAt
      rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL] at hfg
      exact hfg
    · have hle := h.norm_iteratedFDeriv_sub_le x z
      rw [Real.strictFloorNat_two, Nat.cast_one] at hle
      have hexp : (2 : ℝ) - 1 = 1 := by norm_num
      rw [hexp, Real.rpow_one, norm_iteratedFDeriv_one_sub] at hle
      rwa [norm_gradient_sub_eq_norm_fderiv_sub]
  · rintro ⟨hL, hlip⟩
    have hfderiv : ∀ x : E, fderiv ℝ f x = innerSL ℝ (∇ f x) := fun x ↦
      (hlip.hasFDerivAt x).fderiv
    have hdiff : Differentiable ℝ f := fun x ↦ (hlip.hasFDerivAt x).differentiableAt
    have hcont_fderiv : Continuous (fderiv ℝ f) := by
      have heq : fderiv ℝ f = fun x ↦ innerSL ℝ (∇ f x) := funext hfderiv
      rw [heq]
      exact (InnerProductSpace.toDual ℝ E).continuous.comp hlip.continuous_grad
    have hcd1 : ContDiff ℝ (Real.strictFloorNat 2) f := by
      rw [Real.strictFloorNat_two, Nat.cast_one, contDiff_one_iff_fderiv]
      exact ⟨hdiff, hcont_fderiv⟩
    refine ⟨by norm_num, hL, hcd1, fun x z ↦ ?_⟩
    rw [Real.strictFloorNat_two, Nat.cast_one]
    have hexp : (2 : ℝ) - 1 = 1 := by norm_num
    rw [hexp, Real.rpow_one, norm_iteratedFDeriv_one_sub, ← norm_gradient_sub_eq_norm_fderiv_sub]
    exact hlip.lipschitz x z

end BetaTwoEquiv

/-! ### Taylor polynomial and Taylor smoothness -/

section TaylorSmooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `ℓ`-th Fréchet Taylor polynomial of `f : E → ℝ` around `z` evaluated at `x`. -/
noncomputable def taylorPoly (ℓ : ℕ) (f : E → ℝ) (z x : E) : ℝ :=
  ∑ k ∈ Finset.range (ℓ + 1),
    ((k.factorial : ℝ)⁻¹) * iteratedFDeriv ℝ k f z (fun _ ↦ x - z)

/-- Definitional unfolding of `ContDiff.taylorPoly`. -/
theorem taylorPoly_def (ℓ : ℕ) (f : E → ℝ) (z x : E) :
    taylorPoly ℓ f z x =
      ∑ k ∈ Finset.range (ℓ + 1),
        ((k.factorial : ℝ)⁻¹) * iteratedFDeriv ℝ k f z (fun _ ↦ x - z) := by rfl

/-- Evaluating any Fréchet Taylor polynomial at its expansion point recovers `f z`. -/
@[simp]
theorem taylorPoly_self (ℓ : ℕ) (f : E → ℝ) (z : E) : taylorPoly ℓ f z z = f z := by
  rw [taylorPoly_def, Finset.sum_eq_single 0]
  · simp [iteratedFDeriv_zero_apply]
  · intro k _ hk
    have hzero : iteratedFDeriv ℝ k f z (fun _ ↦ z - z) = 0 := by
      have hi : 0 < k := Nat.pos_of_ne_zero hk
      exact (iteratedFDeriv ℝ k f z).map_coord_zero ⟨0, hi⟩ (sub_self z)
    rw [hzero, mul_zero]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos ℓ)) h0

/-- The zeroth-order Taylor polynomial is the constant value `f z`. -/
theorem taylorPoly_zero (f : E → ℝ) (z x : E) : taylorPoly 0 f z x = f z := by
  simp [taylorPoly_def, iteratedFDeriv_zero_apply]

/-- The first-order Taylor polynomial is `f z + fderiv ℝ f z (x - z)`. -/
theorem taylorPoly_one (f : E → ℝ) (z x : E) :
    taylorPoly 1 f z x = f z + fderiv ℝ f z (x - z) := by
  rw [taylorPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp [iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply]

/-- Higher-order Taylor remainder smoothness on a real normed space `E`: `0 < β`, `0 < L`,
`ContDiff ℝ (Real.strictFloorNat β) f`, and global remainder bound
`|f x - taylorPoly (Real.strictFloorNat β) f z x| ≤ L * ‖x - z‖ ^ β`. -/
def IsHigherOrderTaylorSmooth (β L : ℝ) (f : E → ℝ) : Prop :=
  0 < β ∧ 0 < L ∧ ContDiff ℝ (Real.strictFloorNat β) f ∧
    ∀ x z : E, |f x - taylorPoly (Real.strictFloorNat β) f z x| ≤ L * ‖x - z‖ ^ β

/-- Definitional unfolding of `ContDiff.IsHigherOrderTaylorSmooth`. -/
theorem isHigherOrderTaylorSmooth_def (β L : ℝ) (f : E → ℝ) :
    IsHigherOrderTaylorSmooth β L f =
      (0 < β ∧ 0 < L ∧ ContDiff ℝ (Real.strictFloorNat β) f ∧
        ∀ x z : E, |f x - taylorPoly (Real.strictFloorNat β) f z x| ≤ L * ‖x - z‖ ^ β) := by rfl

/-- Logical characterization of `ContDiff.IsHigherOrderTaylorSmooth`. -/
@[simp]
theorem isHigherOrderTaylorSmooth_iff {β L : ℝ} {f : E → ℝ} :
    IsHigherOrderTaylorSmooth β L f ↔
      0 < β ∧ 0 < L ∧ ContDiff ℝ (Real.strictFloorNat β) f ∧
        ∀ x z : E, |f x - taylorPoly (Real.strictFloorNat β) f z x| ≤ L * ‖x - z‖ ^ β := by rfl

namespace IsHigherOrderTaylorSmooth

/-- The Taylor smoothness order `β` is strictly positive. -/
theorem pos_beta {β L : ℝ} {f : E → ℝ} (h : IsHigherOrderTaylorSmooth β L f) : 0 < β := h.1

/-- The Taylor smoothness constant `L` is strictly positive. -/
theorem pos_L {β L : ℝ} {f : E → ℝ} (h : IsHigherOrderTaylorSmooth β L f) : 0 < L := h.2.1

/-- A Taylor-smooth function of order `β` is `ContDiff ℝ (Real.strictFloorNat β)`. -/
theorem contDiff {β L : ℝ} {f : E → ℝ} (h : IsHigherOrderTaylorSmooth β L f) :
    ContDiff ℝ (Real.strictFloorNat β) f := h.2.2.1

/-- Global Taylor remainder estimate of order `β`. -/
theorem abs_sub_taylorPoly_le {β L : ℝ} {f : E → ℝ} (h : IsHigherOrderTaylorSmooth β L f)
    (x z : E) :
    |f x - taylorPoly (Real.strictFloorNat β) f z x| ≤ L * ‖x - z‖ ^ β := h.2.2.2 x z

/-- Monotonicity of `IsHigherOrderTaylorSmooth` in the constant `L ≤ L'`. -/
theorem mono_L {β L L' : ℝ} {f : E → ℝ} (h : IsHigherOrderTaylorSmooth β L f) (hLL' : L ≤ L') :
    IsHigherOrderTaylorSmooth β L' f := by
  refine ⟨h.pos_beta, lt_of_lt_of_le h.pos_L hLL', h.contDiff, fun x z ↦ ?_⟩
  exact (h.abs_sub_taylorPoly_le x z).trans
    (mul_le_mul_of_nonneg_right hLL' (Real.rpow_nonneg (norm_nonneg _) _))

end IsHigherOrderTaylorSmooth

end TaylorSmooth

/-! ### Quadratic Taylor bridge, convex converse, and non-degenerate witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- At order `β = 2` on a real Hilbert space, `IsHigherOrderSmooth 2 L f` implies quadratic Taylor
smoothness `IsHigherOrderTaylorSmooth 2 (L / 2) f`. -/
theorem isHigherOrderTaylorSmooth_two_of_isHigherOrderSmooth {L : ℝ} {f : E → ℝ}
    (hf : IsHigherOrderSmooth 2 L f) :
    IsHigherOrderTaylorSmooth 2 (L / 2) f := by
  have ⟨hL, hlip⟩ := isHigherOrderSmooth_two_iff_hasLipschitzGrad.mp hf
  refine ⟨by norm_num, half_pos hL, hf.contDiff, fun x z ↦ ?_⟩
  rw [Real.strictFloorNat_two, taylorPoly_one, (hlip.hasFDerivAt z).fderiv, innerSL_apply_apply]
  have hsq : ‖x - z‖ ^ (2 : ℝ) = ‖x - z‖ ^ 2 := by norm_cast
  rw [hsq]
  simpa [sub_sub] using hlip.abs_sub_sub_inner_le z x

/-- Converse quadratic Taylor-to-gradient smoothness for globally convex functions on a real
Hilbert space (Nesterov's co-coercivity characterization): if `f` is convex on `Set.univ` and
satisfies `IsHigherOrderTaylorSmooth 2 L f`, then `IsHigherOrderSmooth 2 (2 * L) f`. -/
theorem isHigherOrderSmooth_two_of_convexOn_of_taylorSmooth {L : ℝ} {f : E → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (ht : IsHigherOrderTaylorSmooth 2 L f) :
    IsHigherOrderSmooth 2 (2 * L) f := by
  have hL : 0 < L := ht.pos_L
  have hdiff : Differentiable ℝ f := ht.contDiff.differentiable (by simp)
  have hd : ∀ u : E, HasFDerivAt f (innerSL ℝ (∇ f u)) u := fun u ↦ by
    have hg : HasGradientAt f (∇ f u) u := (hdiff u).hasGradientAt
    rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL] at hg
    exact hg
  have hcoerc : ∀ x y : E,
      (1 / (4 * L)) * ‖∇ f y - ∇ f x‖ ^ 2 ≤ f y - f x - ⟪∇ f x, y - x⟫ := by
    intro x y
    set v : E := ∇ f y - ∇ f x
    set z : E := y - (1 / (2 * L)) • v
    have hlow : f x + ⟪∇ f x, z - x⟫ ≤ f z :=
      hconv.add_inner_le_of_hasFDerivAt (hd x) z
    have hup_abs := ht.abs_sub_taylorPoly_le z y
    rw [Real.strictFloorNat_two, taylorPoly_one, (hd y).fderiv, innerSL_apply_apply] at hup_abs
    have hsq : ‖z - y‖ ^ (2 : ℝ) = ‖z - y‖ ^ 2 := by norm_cast
    rw [hsq] at hup_abs
    have hup : f z ≤ f y + ⟪∇ f y, z - y⟫ + L * ‖z - y‖ ^ 2 := by
      linarith [(abs_le.mp hup_abs).2]
    have hzx : z - x = (y - x) + (z - y) := by abel
    have hzy : z - y = -((1 / (2 * L)) • v) := by
      simp only [z]
      abel
    have hinner : ⟪∇ f y, z - y⟫ - ⟪∇ f x, z - y⟫ = -(1 / (2 * L)) * ‖v‖ ^ 2 := by
      rw [← inner_sub_left, hzy, inner_neg_right, inner_smul_right,
        real_inner_self_eq_norm_sq]
      ring
    have hnorm : L * ‖z - y‖ ^ 2 = (1 / (4 * L)) * ‖v‖ ^ 2 := by
      rw [hzy, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos (one_div_pos.mpr (by linarith))]
      field_simp
      ring
    have hsplit : ⟪∇ f x, z - x⟫ = ⟪∇ f x, y - x⟫ + ⟪∇ f x, z - y⟫ := by
      rw [hzx, inner_add_right]
    have hcoef : (1 / (2 * L)) * ‖v‖ ^ 2 = 2 * ((1 / (4 * L)) * ‖v‖ ^ 2) := by ring
    linarith
  have hlip : ∀ x y : E, ‖∇ f x - ∇ f y‖ ≤ (2 * L) * ‖x - y‖ := by
    intro x y
    have h1 := hcoerc x y
    have h2 := hcoerc y x
    have hnorm_symm : ‖∇ f x - ∇ f y‖ = ‖∇ f y - ∇ f x‖ := norm_sub_rev _ _
    have hxy_symm : ‖x - y‖ = ‖y - x‖ := norm_sub_rev _ _
    have hinner_yx : ⟪∇ f y, x - y⟫ = -⟪∇ f y, y - x⟫ := by
      rw [← inner_neg_right, neg_sub]
    rw [hnorm_symm, hinner_yx] at h2
    have hinner_diff : ⟪∇ f y - ∇ f x, y - x⟫ ≤ ‖∇ f y - ∇ f x‖ * ‖y - x‖ :=
      real_inner_le_norm _ _
    have hadd : (1 / (2 * L)) * ‖∇ f y - ∇ f x‖ ^ 2 ≤ ⟪∇ f y - ∇ f x, y - x⟫ := by
      have hcoef :
          (1 / (2 * L)) * ‖∇ f y - ∇ f x‖ ^ 2 =
            2 * ((1 / (4 * L)) * ‖∇ f y - ∇ f x‖ ^ 2) := by ring
      rw [inner_sub_left]
      linarith
    have hsq_le : ‖∇ f y - ∇ f x‖ ^ 2 ≤ (2 * L) * ‖y - x‖ * ‖∇ f y - ∇ f x‖ := by
      have hmul := mul_le_mul_of_nonneg_left (hadd.trans hinner_diff) (by linarith : 0 ≤ 2 * L)
      have hcancel : (2 * L) * ((1 / (2 * L)) * ‖∇ f y - ∇ f x‖ ^ 2) = ‖∇ f y - ∇ f x‖ ^ 2 := by
        field_simp
      linarith
    rw [hnorm_symm, hxy_symm]
    by_cases hv : ‖∇ f y - ∇ f x‖ = 0
    · rw [hv]
      exact mul_nonneg (by linarith) (norm_nonneg _)
    · have hvpos : 0 < ‖∇ f y - ∇ f x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
      nlinarith
  rw [isHigherOrderSmooth_two_iff_hasLipschitzGrad, TauCeti.hasLipschitzGrad_iff]
  exact ⟨by linarith, by linarith, hd, hlip⟩

/-- On a real Hilbert space, a globally convex function belongs to `IsHigherOrderSmooth 2 L` for
some `L` if and only if it satisfies `IsHigherOrderTaylorSmooth 2 L` for some `L`. -/
theorem exists_isHigherOrderSmooth_two_iff_exists_taylorSmooth_of_convexOn {f : E → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) :
    (∃ L, IsHigherOrderSmooth 2 L f) ↔ (∃ L, IsHigherOrderTaylorSmooth 2 L f) :=
  ⟨fun ⟨L, h⟩ ↦ ⟨L / 2, isHigherOrderTaylorSmooth_two_of_isHigherOrderSmooth h⟩,
   fun ⟨L, h⟩ ↦ ⟨2 * L, isHigherOrderSmooth_two_of_convexOn_of_taylorSmooth hconv h⟩⟩

omit [CompleteSpace E] in
private theorem hasFDerivAt_half_norm_sq (x : E) :
    HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2 / 2) (innerSL ℝ x) x :=
  TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt x

omit [CompleteSpace E] in
private theorem fderiv_half_norm_sq :
    fderiv ℝ (fun y : E ↦ ‖y‖ ^ 2 / 2) = fun y ↦ innerSL ℝ y :=
  funext fun x ↦ (hasFDerivAt_half_norm_sq x).fderiv

omit [CompleteSpace E] in
private theorem contDiff_half_norm_sq (n : ℕ) :
    ContDiff ℝ n (fun y : E ↦ ‖y‖ ^ 2 / 2) := by
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun y : E ↦ ‖y‖ ^ 2 / 2) := by
    have hinner : ContDiff ℝ (⊤ : ℕ∞) (fun y : E ↦ ⟪y, y⟫) :=
      contDiff_id.inner ℝ contDiff_id
    have heq : (fun y : E ↦ ‖y‖ ^ 2 / 2) = fun y ↦ (1 / 2 : ℝ) * ⟪y, y⟫ := by
      ext y
      rw [real_inner_self_eq_norm_sq]
      ring
    rw [heq]
    exact contDiff_const.mul hinner
  exact h.of_le (by simp)

omit [CompleteSpace E] in
private theorem iteratedFDeriv_half_norm_sq_const_of_two_le {k : ℕ} (hk : 2 ≤ k) (x z : E) :
    iteratedFDeriv ℝ k (fun y : E ↦ ‖y‖ ^ 2 / 2) x =
      iteratedFDeriv ℝ k (fun y : E ↦ ‖y‖ ^ 2 / 2) z := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right]
  simp only [Function.comp_apply, fderiv_half_norm_sq]
  congr 1
  have hlin : (fun u : E ↦ innerSL ℝ u) = (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) := rfl
  rw [hlin]
  cases m with
  | zero =>
    have hf : ∀ y : E, fderiv ℝ (⇑(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)) y = innerSL ℝ := fun y ↦
      (ContinuousLinearMap.hasFDerivAt (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) (x := y)).fderiv
    have h1 : ∀ y : E,
        iteratedFDeriv ℝ 1 (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) y =
          (continuousMultilinearCurryFin1 ℝ E (E →L[ℝ] ℝ)).symm (innerSL ℝ) := fun y ↦ by
      ext v
      simp [iteratedFDeriv_one_apply, hf y]
    rw [h1 x, h1 z]
  | succ j =>
    rw [ContinuousLinearMap.iteratedFDeriv_add_two,
      ContinuousLinearMap.iteratedFDeriv_add_two]

private theorem gradient_half_norm_sq : ∇ (fun x : E ↦ ‖x‖ ^ 2 / 2) = id := by
  ext x
  have hg : HasGradientAt (fun y : E ↦ ‖y‖ ^ 2 / 2) x x := by
    rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]
    exact hasFDerivAt_half_norm_sq x
  exact hg.gradient

/-- The quadratic function `x ↦ ‖x‖ ^ 2 / 2` on any real Hilbert space satisfies
`IsHigherOrderSmooth 2 1`. -/
theorem isHigherOrderSmooth_two_half_norm_sq :
    IsHigherOrderSmooth 2 1 (fun x : E ↦ ‖x‖ ^ 2 / 2) := by
  rw [isHigherOrderSmooth_two_iff_hasLipschitzGrad, gradient_half_norm_sq]
  exact ⟨by norm_num, TauCeti.hasLipschitzGrad_half_norm_sq⟩

omit [CompleteSpace E] in
/-- For every smoothness order `β > 2` and every `L > 0`, the quadratic function `x ↦ ‖x‖ ^ 2 / 2`
satisfies `IsHigherOrderSmooth β L`, because its iterated derivatives of order `≥ 2` are constant
(and vanish for order `≥ 3`). -/
theorem isHigherOrderSmooth_of_two_lt_half_norm_sq {β L : ℝ} (hβ : 2 < β) (hL : 0 < L) :
    IsHigherOrderSmooth β L (fun x : E ↦ ‖x‖ ^ 2 / 2) := by
  refine ⟨by linarith, hL, contDiff_half_norm_sq (Real.strictFloorNat β), fun x z ↦ ?_⟩
  have h2 : 2 ≤ Real.strictFloorNat β := Real.two_le_strictFloorNat hβ
  rw [iteratedFDeriv_half_norm_sq_const_of_two_le h2 x z, sub_self, norm_zero]
  exact mul_nonneg hL.le (Real.rpow_nonneg (norm_nonneg _) _)

/-- Sharpness witness: on any nontrivial real Hilbert space, `x ↦ ‖x‖ ^ 2 / 2` fails
`IsHigherOrderSmooth 2 L` whenever `L < 1`. -/
theorem not_isHigherOrderSmooth_two_half_norm_sq_of_lt [Nontrivial E] {L : ℝ} (hL : L < 1) :
    ¬ IsHigherOrderSmooth 2 L (fun x : E ↦ ‖x‖ ^ 2 / 2) := by
  rw [isHigherOrderSmooth_two_iff_hasLipschitzGrad, gradient_half_norm_sq]
  rintro ⟨_, hlip⟩
  exact TauCeti.not_hasLipschitzGrad_half_norm_sq_of_lt hL hlip

/-- The quadratic function `x ↦ ‖x‖ ^ 2 / 2` satisfies `IsHigherOrderTaylorSmooth 2 (1 / 2)`. -/
theorem isHigherOrderTaylorSmooth_two_half_norm_sq :
    IsHigherOrderTaylorSmooth 2 (1 / 2) (fun x : E ↦ ‖x‖ ^ 2 / 2) :=
  isHigherOrderTaylorSmooth_two_of_isHigherOrderSmooth isHigherOrderSmooth_two_half_norm_sq

end Witnesses

end ContDiff
