module

public import PaperLib.Analysis.Complex.Schwarzian.ProjectiveConnection
public import PaperLib.Analysis.CoronaCauchyBeltrami.WirtingerCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Multivariable Coordinate Wirtinger Calculus, Kähler Potentials, and First Chern Forms

This module develops coordinate Wirtinger partial derivatives `∂_{w_k}` and `∂_{\bar w_k}` on
`Fin N → ℂ`, coordinate `(1, 0)`-forms and `(1, 1)`-forms, Dolbeault operators `∂`, `\bar ∂`,
`\bar ∂ ∂`, and `∂ \bar ∂`, local coordinate Kähler potentials, and the first Chern form
`c_1(L, h) = (i / (2π)) \bar ∂ ∂ \log h` of a Hermitian metric `h` on a trivialized holomorphic
line bundle, together with gauge invariance under holomorphic frame changes and non-vacuity
witnesses for the Fubini–Study metric on `ℂ^1` and the Gaussian exponential metric on `ℂ^2`.

## Main declarations

- `Complex.coordSlice`, `Complex.sliceWirtingerDeriv`, `Complex.sliceWirtingerDerivBar`: coordinate
  slice updates and coordinate Wirtinger partial derivatives on `Fin N → ℂ`.
- `Complex.sliceWirtingerDeriv_log_normSq`,
  `Complex.sliceWirtingerDerivBar_sliceWirtingerDeriv_log_normSq`:
  log-norm-squared Wirtinger formula `∂_{w_j} \log ‖f‖^2 = ∂_{w_j} f / f` and local
  pluriharmonicity `∂_{\bar w_k} ∂_{w_j} \log ‖f‖^2 = 0` for nonvanishing holomorphic `f`.
- `Complex.CoordOneZeroForm`, `Complex.CoordOneOneForm`, `Complex.dolbeaultDel`,
  `Complex.dolbeaultDelBar`, `Complex.delBarDel`, `Complex.delDelBar`, `Complex.kahlerTwoForm`,
  `Complex.IsCoordKahlerPotential`, `Complex.coordFirstChernForm`: coordinate forms, Kähler
  potentials, first Chern forms, multiplicativity, real-power homogeneity, exponential formula,
  and gauge invariance.
- `Complex.fubiniStudyMetric`, `Complex.expProdMetric`: non-vacuity witnesses on `ℂ^1` and `ℂ^2`.
-/

public section

noncomputable section

namespace Complex

open Set Filter
open scoped ComplexConjugate Topology

section CoordinateWirtinger

/-- Update the `k`-th complex coordinate of `w : Fin N → ℂ` to `z : ℂ`. -/
@[expose] def coordSlice {N : ℕ} (w : Fin N → ℂ) (k : Fin N) (z : ℂ) : Fin N → ℂ :=
  Function.update w k z

/-- Function-level unfolding of `Complex.coordSlice`. -/
theorem coordSlice_def {N : ℕ} (w : Fin N → ℂ) (k : Fin N) (z : ℂ) :
    coordSlice w k z = Function.update w k z := rfl

/-- Evaluating `coordSlice w k z` at the updated coordinate `k` yields `z`. -/
@[simp]
theorem coordSlice_apply_self {N : ℕ} (w : Fin N → ℂ) (k : Fin N) (z : ℂ) :
    coordSlice w k z k = z := by
  rw [coordSlice_def]
  exact Function.update_self k z w

/-- Evaluating `coordSlice w k z` at any coordinate `j ≠ k` yields `w j`. -/
@[simp]
theorem coordSlice_apply_ne {N : ℕ} (w : Fin N → ℂ) {k j : Fin N} (h : j ≠ k) (z : ℂ) :
    coordSlice w k z j = w j := by
  rw [coordSlice_def]
  exact Function.update_of_ne h z w

/-- Updating coordinate `k` of `w` with `w k` recovers `w`. -/
@[simp]
theorem coordSlice_update_self {N : ℕ} (w : Fin N → ℂ) (k : Fin N) :
    coordSlice w k (w k) = w :=
  Function.update_eq_self k w

private theorem contDiff_coordSlice {N : ℕ} (w : Fin N → ℂ) (k : Fin N) :
    ContDiff ℂ ⊤ (coordSlice w k) := by
  rw [contDiff_pi]
  intro j
  by_cases hj : j = k
  · subst hj
    have hfun : (fun z ↦ coordSlice w j z j) = id := funext fun z ↦ coordSlice_apply_self w j z
    rw [hfun]
    exact contDiff_id
  · have hfun : (fun z ↦ coordSlice w k z j) = fun _ ↦ w j :=
      funext fun z ↦ coordSlice_apply_ne w hj z
    rw [hfun]
    exact contDiff_const

private theorem differentiable_coordSlice {N : ℕ} (w : Fin N → ℂ) (k : Fin N) :
    Differentiable ℂ (coordSlice w k) :=
  (contDiff_coordSlice w k).differentiable (by simp)

private theorem differentiable_coordSlice_real {N : ℕ} (w : Fin N → ℂ) (k : Fin N) :
    Differentiable ℝ (coordSlice w k) :=
  (differentiable_coordSlice w k).restrictScalars ℝ

/-- The `k`-th holomorphic coordinate Wirtinger derivative `∂_{w_k} f(w)` of `f : (Fin N → ℂ) → ℂ`
at `w : Fin N → ℂ`. -/
@[expose] def sliceWirtingerDeriv {N : ℕ} (k : Fin N) (f : (Fin N → ℂ) → ℂ) (w : Fin N → ℂ) : ℂ :=
  planarWirtingerDeriv (fun z ↦ f (coordSlice w k z)) (w k)

/-- Function-level unfolding of `Complex.sliceWirtingerDeriv`. -/
theorem sliceWirtingerDeriv_def {N : ℕ} (k : Fin N) (f : (Fin N → ℂ) → ℂ) :
    sliceWirtingerDeriv k f =
      fun w ↦ planarWirtingerDeriv (fun z ↦ f (coordSlice w k z)) (w k) := rfl

/-- Pointwise unfolding of `Complex.sliceWirtingerDeriv`. -/
@[simp]
theorem sliceWirtingerDeriv_apply {N : ℕ} (k : Fin N) (f : (Fin N → ℂ) → ℂ) (w : Fin N → ℂ) :
    sliceWirtingerDeriv k f w =
      planarWirtingerDeriv (fun z ↦ f (coordSlice w k z)) (w k) := rfl

/-- The `k`-th antiholomorphic coordinate Wirtinger derivative `∂_{\bar w_k} f(w)` of
`f : (Fin N → ℂ) → ℂ` at `w : Fin N → ℂ`. -/
@[expose] def sliceWirtingerDerivBar {N : ℕ} (k : Fin N) (f : (Fin N → ℂ) → ℂ) (w : Fin N →
  ℂ) : ℂ :=
  planarWirtingerDerivBar (fun z ↦ f (coordSlice w k z)) (w k)

/-- Function-level unfolding of `Complex.sliceWirtingerDerivBar`. -/
theorem sliceWirtingerDerivBar_def {N : ℕ} (k : Fin N) (f : (Fin N → ℂ) → ℂ) :
    sliceWirtingerDerivBar k f =
      fun w ↦ planarWirtingerDerivBar (fun z ↦ f (coordSlice w k z)) (w k) := rfl

/-- Pointwise unfolding of `Complex.sliceWirtingerDerivBar`. -/
@[simp]
theorem sliceWirtingerDerivBar_apply {N : ℕ} (k : Fin N) (f : (Fin N → ℂ) → ℂ) (w : Fin N → ℂ) :
    sliceWirtingerDerivBar k f w =
      planarWirtingerDerivBar (fun z ↦ f (coordSlice w k z)) (w k) := rfl

/-- Germ invariance of `sliceWirtingerDeriv k f w` in `f` around `w`. -/
theorem sliceWirtingerDeriv_congr {N : ℕ} (k : Fin N) {f₁ f₂ : (Fin N → ℂ) → ℂ} {w : Fin N → ℂ}
    (h : f₁ =ᶠ[𝓝 w] f₂) : sliceWirtingerDeriv k f₁ w = sliceWirtingerDeriv k f₂ w := by
  have hc : ContinuousAt (coordSlice w k) (w k) :=
    (contDiff_coordSlice w k).continuous.continuousAt
  have h0 : coordSlice w k (w k) = w := coordSlice_update_self w k
  rw [← h0] at h
  exact (h.comp_tendsto hc).planarWirtingerDeriv

/-- Germ invariance of `sliceWirtingerDerivBar k f w` in `f` around `w`. -/
theorem sliceWirtingerDerivBar_congr {N : ℕ} (k : Fin N) {f₁ f₂ : (Fin N → ℂ) → ℂ} {w : Fin N → ℂ}
    (h : f₁ =ᶠ[𝓝 w] f₂) : sliceWirtingerDerivBar k f₁ w = sliceWirtingerDerivBar k f₂ w := by
  have hc : ContinuousAt (coordSlice w k) (w k) :=
    (contDiff_coordSlice w k).continuous.continuousAt
  have h0 : coordSlice w k (w k) = w := coordSlice_update_self w k
  rw [← h0] at h
  exact (h.comp_tendsto hc).planarWirtingerDerivBar

private theorem coordSlice_mem_nhds {N : ℕ} {U : Set (Fin N → ℂ)} (hU : IsOpen U)
    {w : Fin N → ℂ} (hw : w ∈ U) (k : Fin N) :
    ∀ᶠ z in 𝓝 (w k), coordSlice w k z ∈ U := by
  have hmem : coordSlice w k (w k) ∈ U := by
    rw [coordSlice_update_self]
    exact hw
  exact (contDiff_coordSlice w k).continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hmem)

private theorem hasDerivAt_coordSlice {N : ℕ} (u : Fin N → ℂ) (j : Fin N) :
    HasDerivAt (coordSlice u j) (Pi.single j 1) (u j) := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  ext i
  by_cases hi : i = j
  · subst hi; simp [ht]
  · simp [hi]

private theorem differentiableAt_finset_sum {ι : Type*} (s : Finset ι)
    (g : ι → ℂ → ℂ) (z₀ : ℂ) (hg : ∀ i ∈ s, DifferentiableAt ℝ (g i) z₀) :
    DifferentiableAt ℝ (fun z ↦ ∑ i ∈ s, g i z) z₀ := by
  have hsum_eq : (∑ i ∈ s, g i) = fun z ↦ ∑ i ∈ s, g i z :=
    funext fun z ↦ Finset.sum_apply z s g
  exact hsum_eq ▸ DifferentiableAt.sum hg

private theorem planarWirtingerDeriv_neg_fun (g : ℂ → ℂ) (z : ℂ) :
    planarWirtingerDeriv (fun w ↦ -g w) z = -planarWirtingerDeriv g z := by
  have hfd : fderiv ℝ (fun w ↦ -g w) z = -fderiv ℝ g z := fderiv_neg
  rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDeriv_eq_fderiv, hfd]
  simp only [neg_apply]; ring

private theorem planarWirtingerDerivBar_neg_fun (g : ℂ → ℂ) (z : ℂ) :
    planarWirtingerDerivBar (fun w ↦ -g w) z = -planarWirtingerDerivBar g z := by
  have hfd : fderiv ℝ (fun w ↦ -g w) z = -fderiv ℝ g z := fderiv_neg
  rw [planarWirtingerDerivBar_eq_fderiv, planarWirtingerDerivBar_eq_fderiv, hfd]
  simp only [neg_apply]; ring

private theorem planarWirtingerDeriv_const_mul_fun {g : ℂ → ℂ} {z : ℂ} (c : ℂ)
    (hg : DifferentiableAt ℝ g z) :
    planarWirtingerDeriv (fun w ↦ c * g w) z = c * planarWirtingerDeriv g z := by
  have hfd : fderiv ℝ (fun w ↦ c • g w) z = c • fderiv ℝ g z := fderiv_const_smul hg c
  have hfun : (fun w ↦ c * g w) = (fun w ↦ c • g w) := funext fun w ↦ (smul_eq_mul c (g w)).symm
  rw [hfun, planarWirtingerDeriv_eq_fderiv, planarWirtingerDeriv_eq_fderiv, hfd]
  simp only [smul_apply, smul_eq_mul]; ring

private theorem planarWirtingerDerivBar_const_mul_fun {g : ℂ → ℂ} {z : ℂ} (c : ℂ)
    (hg : DifferentiableAt ℝ g z) :
    planarWirtingerDerivBar (fun w ↦ c * g w) z = c * planarWirtingerDerivBar g z := by
  have hfd : fderiv ℝ (fun w ↦ c • g w) z = c • fderiv ℝ g z := fderiv_const_smul hg c
  have hfun : (fun w ↦ c * g w) = (fun w ↦ c • g w) := funext fun w ↦ (smul_eq_mul c (g w)).symm
  rw [hfun, planarWirtingerDerivBar_eq_fderiv, planarWirtingerDerivBar_eq_fderiv, hfd]
  simp only [smul_apply, smul_eq_mul]; ring

private theorem planarWirtingerDeriv_mul_fun {g₁ g₂ : ℂ → ℂ} {z : ℂ}
    (h₁ : DifferentiableAt ℝ g₁ z) (h₂ : DifferentiableAt ℝ g₂ z) :
    planarWirtingerDeriv (fun w ↦ g₁ w * g₂ w) z =
      planarWirtingerDeriv g₁ z * g₂ z + g₁ z * planarWirtingerDeriv g₂ z := by
  have hfd : fderiv ℝ (fun w ↦ g₁ w * g₂ w) z =
      g₁ z • fderiv ℝ g₂ z + g₂ z • fderiv ℝ g₁ z :=
    (h₁.hasFDerivAt.mul h₂.hasFDerivAt).fderiv
  rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDeriv_eq_fderiv,
    planarWirtingerDeriv_eq_fderiv, hfd]
  simp only [add_apply, smul_apply, smul_eq_mul]; ring

private theorem planarWirtingerDerivBar_mul_fun {g₁ g₂ : ℂ → ℂ} {z : ℂ}
    (h₁ : DifferentiableAt ℝ g₁ z) (h₂ : DifferentiableAt ℝ g₂ z) :
    planarWirtingerDerivBar (fun w ↦ g₁ w * g₂ w) z =
      planarWirtingerDerivBar g₁ z * g₂ z + g₁ z * planarWirtingerDerivBar g₂ z := by
  have hfd : fderiv ℝ (fun w ↦ g₁ w * g₂ w) z =
      g₁ z • fderiv ℝ g₂ z + g₂ z • fderiv ℝ g₁ z :=
    (h₁.hasFDerivAt.mul h₂.hasFDerivAt).fderiv
  rw [planarWirtingerDerivBar_eq_fderiv, planarWirtingerDerivBar_eq_fderiv,
    planarWirtingerDerivBar_eq_fderiv, hfd]
  simp only [add_apply, smul_apply, smul_eq_mul]; ring

/-- The `k`-th holomorphic coordinate Wirtinger derivative of a constant function vanishes. -/
theorem sliceWirtingerDeriv_const {N : ℕ} (k : Fin N) (c : ℂ) (w : Fin N → ℂ) :
    sliceWirtingerDeriv k (fun _ ↦ c) w = 0 := by
  rw [sliceWirtingerDeriv_apply, planarWirtingerDeriv_const]

/-- The `k`-th antiholomorphic coordinate Wirtinger derivative of a constant function vanishes. -/
theorem sliceWirtingerDerivBar_const {N : ℕ} (k : Fin N) (c : ℂ) (w : Fin N → ℂ) :
    sliceWirtingerDerivBar k (fun _ ↦ c) w = 0 := by
  rw [sliceWirtingerDerivBar_apply, planarWirtingerDerivBar_const]

/-- Additivity of `sliceWirtingerDeriv` for coordinate-wise `ℝ`-differentiable functions. -/
theorem sliceWirtingerDeriv_add {N : ℕ} (k : Fin N) {f₁ f₂ : (Fin N → ℂ) → ℂ} {w : Fin N → ℂ}
    (h₁ : DifferentiableAt ℝ (fun z ↦ f₁ (coordSlice w k z)) (w k))
    (h₂ : DifferentiableAt ℝ (fun z ↦ f₂ (coordSlice w k z)) (w k)) :
    sliceWirtingerDeriv k (fun u ↦ f₁ u + f₂ u) w =
      sliceWirtingerDeriv k f₁ w + sliceWirtingerDeriv k f₂ w := by
  rw [sliceWirtingerDeriv_apply, sliceWirtingerDeriv_apply, sliceWirtingerDeriv_apply]
  exact planarWirtingerDeriv_add h₁ h₂

/-- Additivity of `sliceWirtingerDerivBar` for coordinate-wise `ℝ`-differentiable functions. -/
theorem sliceWirtingerDerivBar_add {N : ℕ} (k : Fin N) {f₁ f₂ : (Fin N → ℂ) → ℂ} {w : Fin N → ℂ}
    (h₁ : DifferentiableAt ℝ (fun z ↦ f₁ (coordSlice w k z)) (w k))
    (h₂ : DifferentiableAt ℝ (fun z ↦ f₂ (coordSlice w k z)) (w k)) :
    sliceWirtingerDerivBar k (fun u ↦ f₁ u + f₂ u) w =
      sliceWirtingerDerivBar k f₁ w + sliceWirtingerDerivBar k f₂ w := by
  rw [sliceWirtingerDerivBar_apply, sliceWirtingerDerivBar_apply, sliceWirtingerDerivBar_apply]
  exact planarWirtingerDerivBar_add h₁ h₂

/-- Negation rule for `sliceWirtingerDeriv`. -/
theorem sliceWirtingerDeriv_neg {N : ℕ} (k : Fin N) (f : (Fin N → ℂ) → ℂ) (w : Fin N → ℂ) :
    sliceWirtingerDeriv k (fun u ↦ -f u) w = -sliceWirtingerDeriv k f w := by
  rw [sliceWirtingerDeriv_apply, sliceWirtingerDeriv_apply]
  exact planarWirtingerDeriv_neg_fun (fun z ↦ f (coordSlice w k z)) (w k)

/-- Negation rule for `sliceWirtingerDerivBar`. -/
theorem sliceWirtingerDerivBar_neg {N : ℕ} (k : Fin N) (f : (Fin N → ℂ) → ℂ) (w : Fin N → ℂ) :
    sliceWirtingerDerivBar k (fun u ↦ -f u) w = -sliceWirtingerDerivBar k f w := by
  rw [sliceWirtingerDerivBar_apply, sliceWirtingerDerivBar_apply]
  exact planarWirtingerDerivBar_neg_fun (fun z ↦ f (coordSlice w k z)) (w k)

/-- Subtraction rule for `sliceWirtingerDeriv`. -/
theorem sliceWirtingerDeriv_sub {N : ℕ} (k : Fin N) {f₁ f₂ : (Fin N → ℂ) → ℂ} {w : Fin N → ℂ}
    (h₁ : DifferentiableAt ℝ (fun z ↦ f₁ (coordSlice w k z)) (w k))
    (h₂ : DifferentiableAt ℝ (fun z ↦ f₂ (coordSlice w k z)) (w k)) :
    sliceWirtingerDeriv k (fun u ↦ f₁ u - f₂ u) w =
      sliceWirtingerDeriv k f₁ w - sliceWirtingerDeriv k f₂ w := by
  have hfun : (fun u ↦ f₁ u - f₂ u) = (fun u ↦ f₁ u + (-f₂ u)) :=
    funext fun u ↦ sub_eq_add_neg (f₁ u) (f₂ u)
  rw [hfun, sliceWirtingerDeriv_add k h₁ h₂.neg, sliceWirtingerDeriv_neg, ← sub_eq_add_neg]

/-- Subtraction rule for `sliceWirtingerDerivBar`. -/
theorem sliceWirtingerDerivBar_sub {N : ℕ} (k : Fin N) {f₁ f₂ : (Fin N → ℂ) → ℂ} {w : Fin N → ℂ}
    (h₁ : DifferentiableAt ℝ (fun z ↦ f₁ (coordSlice w k z)) (w k))
    (h₂ : DifferentiableAt ℝ (fun z ↦ f₂ (coordSlice w k z)) (w k)) :
    sliceWirtingerDerivBar k (fun u ↦ f₁ u - f₂ u) w =
      sliceWirtingerDerivBar k f₁ w - sliceWirtingerDerivBar k f₂ w := by
  have hfun : (fun u ↦ f₁ u - f₂ u) = (fun u ↦ f₁ u + (-f₂ u)) :=
    funext fun u ↦ sub_eq_add_neg (f₁ u) (f₂ u)
  rw [hfun, sliceWirtingerDerivBar_add k h₁ h₂.neg, sliceWirtingerDerivBar_neg, ← sub_eq_add_neg]

/-- Constant scalar multiplication rule for `sliceWirtingerDeriv`. -/
theorem sliceWirtingerDeriv_smul {N : ℕ} (k : Fin N) (c : ℂ) {f : (Fin N → ℂ) → ℂ} {w : Fin N → ℂ}
    (hf : DifferentiableAt ℝ (fun z ↦ f (coordSlice w k z)) (w k)) :
    sliceWirtingerDeriv k (fun u ↦ c • f u) w = c • sliceWirtingerDeriv k f w := by
  simp only [smul_eq_mul, sliceWirtingerDeriv_apply]
  exact planarWirtingerDeriv_const_mul_fun c hf

/-- Constant scalar multiplication rule for `sliceWirtingerDerivBar`. -/
theorem sliceWirtingerDerivBar_smul {N : ℕ} (k : Fin N) (c : ℂ) {f : (Fin N → ℂ) → ℂ} {w : Fin N →
    ℂ}
    (hf : DifferentiableAt ℝ (fun z ↦ f (coordSlice w k z)) (w k)) :
    sliceWirtingerDerivBar k (fun u ↦ c • f u) w = c • sliceWirtingerDerivBar k f w := by
  simp only [smul_eq_mul, sliceWirtingerDerivBar_apply]
  exact planarWirtingerDerivBar_const_mul_fun c hf

/-- Finite sum rule for `sliceWirtingerDeriv`. -/
theorem sliceWirtingerDeriv_sum {N : ℕ} {ι : Type*} (s : Finset ι) (k : Fin N)
    (f : ι → (Fin N → ℂ) → ℂ) {w : Fin N → ℂ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (fun z ↦ f i (coordSlice w k z)) (w k)) :
    sliceWirtingerDeriv k (fun u ↦ ∑ i ∈ s, f i u) w = ∑ i ∈ s, sliceWirtingerDeriv k (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    have ha_diff : DifferentiableAt ℝ (fun z ↦ f a (coordSlice w k z)) (w k) :=
      hf a (Finset.mem_insert_self a s)
    have hs_diff : ∀ i ∈ s, DifferentiableAt ℝ (fun z ↦ f i (coordSlice w k z)) (w k) :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_diff : DifferentiableAt ℝ (fun z ↦ ∑ i ∈ s, f i (coordSlice w k z)) (w k) := by
      have hsum_eq : (∑ i ∈ s, fun z ↦ f i (coordSlice w k z)) =
          fun z ↦ ∑ i ∈ s, f i (coordSlice w k z) :=
        funext fun z ↦ Finset.sum_apply z s _
      exact hsum_eq ▸ DifferentiableAt.sum hs_diff
    have hfun : (fun u ↦ ∑ i ∈ insert a s, f i u) =
        (fun u ↦ f a u + ∑ i ∈ s, f i u) :=
      funext fun u ↦ Finset.sum_insert ha
    rw [hfun, sliceWirtingerDeriv_add k ha_diff hsum_diff, Finset.sum_insert ha, ih hs_diff]

/-- Finite sum rule for `sliceWirtingerDerivBar`. -/
theorem sliceWirtingerDerivBar_sum {N : ℕ} {ι : Type*} (s : Finset ι) (k : Fin N)
    (f : ι → (Fin N → ℂ) → ℂ) {w : Fin N → ℂ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (fun z ↦ f i (coordSlice w k z)) (w k)) :
    sliceWirtingerDerivBar k (fun u ↦ ∑ i ∈ s, f i u) w =
      ∑ i ∈ s, sliceWirtingerDerivBar k (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    have ha_diff : DifferentiableAt ℝ (fun z ↦ f a (coordSlice w k z)) (w k) :=
      hf a (Finset.mem_insert_self a s)
    have hs_diff : ∀ i ∈ s, DifferentiableAt ℝ (fun z ↦ f i (coordSlice w k z)) (w k) :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_diff : DifferentiableAt ℝ (fun z ↦ ∑ i ∈ s, f i (coordSlice w k z)) (w k) := by
      have hsum_eq : (∑ i ∈ s, fun z ↦ f i (coordSlice w k z)) =
          fun z ↦ ∑ i ∈ s, f i (coordSlice w k z) :=
        funext fun z ↦ Finset.sum_apply z s _
      exact hsum_eq ▸ DifferentiableAt.sum hs_diff
    have hfun : (fun u ↦ ∑ i ∈ insert a s, f i u) =
        (fun u ↦ f a u + ∑ i ∈ s, f i u) :=
      funext fun u ↦ Finset.sum_insert ha
    rw [hfun, sliceWirtingerDerivBar_add k ha_diff hsum_diff, Finset.sum_insert ha, ih hs_diff]

/-- Leibniz product rule for `sliceWirtingerDeriv`. -/
theorem sliceWirtingerDeriv_mul {N : ℕ} (k : Fin N) {f₁ f₂ : (Fin N → ℂ) → ℂ} {w : Fin N → ℂ}
    (h₁ : DifferentiableAt ℝ (fun z ↦ f₁ (coordSlice w k z)) (w k))
    (h₂ : DifferentiableAt ℝ (fun z ↦ f₂ (coordSlice w k z)) (w k)) :
    sliceWirtingerDeriv k (fun u ↦ f₁ u * f₂ u) w =
      sliceWirtingerDeriv k f₁ w * f₂ w + f₁ w * sliceWirtingerDeriv k f₂ w := by
  rw [sliceWirtingerDeriv_apply, sliceWirtingerDeriv_apply, sliceWirtingerDeriv_apply,
    planarWirtingerDeriv_mul_fun h₁ h₂, coordSlice_update_self]

/-- Leibniz product rule for `sliceWirtingerDerivBar`. -/
theorem sliceWirtingerDerivBar_mul {N : ℕ} (k : Fin N) {f₁ f₂ : (Fin N → ℂ) → ℂ} {w : Fin N → ℂ}
    (h₁ : DifferentiableAt ℝ (fun z ↦ f₁ (coordSlice w k z)) (w k))
    (h₂ : DifferentiableAt ℝ (fun z ↦ f₂ (coordSlice w k z)) (w k)) :
    sliceWirtingerDerivBar k (fun u ↦ f₁ u * f₂ u) w =
      sliceWirtingerDerivBar k f₁ w * f₂ w + f₁ w * sliceWirtingerDerivBar k f₂ w := by
  rw [sliceWirtingerDerivBar_apply, sliceWirtingerDerivBar_apply, sliceWirtingerDerivBar_apply,
    planarWirtingerDerivBar_mul_fun h₁ h₂, coordSlice_update_self]

/-- Logarithmic derivative rule `∂_{w_k} (\log h(w)) = (h(w))⁻¹ * ∂_{w_k} h(w)` for a positive
coordinate-wise `ℝ`-differentiable real-valued function `h : (Fin N → ℂ) → ℝ`. -/
theorem sliceWirtingerDeriv_log_real {N : ℕ} (k : Fin N) {h : (Fin N → ℂ) → ℝ} {w : Fin N → ℂ}
    (hh : DifferentiableAt ℝ (fun z ↦ h (coordSlice w k z)) (w k)) (hhw : 0 < h w) :
    sliceWirtingerDeriv k (fun u ↦ (Real.log (h u) : ℂ)) w =
      ((h w : ℂ))⁻¹ * sliceWirtingerDeriv k (fun u ↦ (h u : ℂ)) w := by
  set g : ℂ → ℝ := fun z ↦ h (coordSlice w k z)
  have hgw : g (w k) = h w := by simp [g]
  have hlog : HasDerivAt Real.log (g (w k))⁻¹ (g (w k)) :=
    Real.hasDerivAt_log (hgw ▸ hhw.ne')
  have hcomp_real : HasFDerivAt (fun z ↦ Real.log (g z)) ((g (w k))⁻¹ • fderiv ℝ g (w k)) (w k) :=
    hlog.comp_hasFDerivAt (w k) hh.hasFDerivAt
  have hcomp_cplx : HasFDerivAt (fun z ↦ (Real.log (g z) : ℂ))
      (Complex.ofRealCLM.comp ((g (w k))⁻¹ • fderiv ℝ g (w k))) (w k) :=
    Complex.ofRealCLM.hasFDerivAt.comp (w k) hcomp_real
  have hlift : HasFDerivAt (fun z ↦ (g z : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ g (w k))) (w k) :=
    Complex.ofRealCLM.hasFDerivAt.comp (w k) hh.hasFDerivAt
  rw [sliceWirtingerDeriv_apply, sliceWirtingerDeriv_apply, planarWirtingerDeriv_eq_fderiv,
    planarWirtingerDeriv_eq_fderiv, hcomp_cplx.fderiv, hlift.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ofRealCLM_apply, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_inv, hgw]
  ring

/-- Antiholomorphic coordinate Wirtinger derivative vanishes for a coordinate-holomorphic map. -/
theorem sliceWirtingerDerivBar_of_differentiableAt {N : ℕ} (k : Fin N) {f : (Fin N → ℂ) → ℂ}
    {w : Fin N → ℂ} (hf : DifferentiableAt ℂ (fun z ↦ f (coordSlice w k z)) (w k)) :
    sliceWirtingerDerivBar k f w = 0 := by
  rw [sliceWirtingerDerivBar_apply]
  exact planarWirtingerDerivBar_of_differentiableAt hf

/-- Holomorphic coordinate Wirtinger derivative equals `deriv` along the `k`-th slice for a
coordinate-holomorphic map. -/
theorem sliceWirtingerDeriv_of_differentiableAt {N : ℕ} (k : Fin N) {f : (Fin N → ℂ) → ℂ}
    {w : Fin N → ℂ} (hf : DifferentiableAt ℂ (fun z ↦ f (coordSlice w k z)) (w k)) :
    sliceWirtingerDeriv k f w = deriv (fun z ↦ f (coordSlice w k z)) (w k) := by
  rw [sliceWirtingerDeriv_apply]
  exact planarWirtingerDeriv_of_differentiableAt hf

/-- Complex conjugation intertwines `sliceWirtingerDerivBar` and `sliceWirtingerDeriv`. -/
theorem sliceWirtingerDerivBar_conj {N : ℕ} (k : Fin N) (f : (Fin N → ℂ) → ℂ) (w : Fin N → ℂ) :
    sliceWirtingerDerivBar k (fun u ↦ star (f u)) w = star (sliceWirtingerDeriv k f w) := by
  have hcomp : (fun z ↦ star (f (coordSlice w k z))) =
      Complex.conjCLE ∘ (fun z ↦ f (coordSlice w k z)) := rfl
  have hfd : fderiv ℝ (fun z ↦ star (f (coordSlice w k z))) (w k) =
      Complex.conjCLE.toContinuousLinearMap.comp
        (fderiv ℝ (fun z ↦ f (coordSlice w k z)) (w k)) := by
    rw [hcomp]
    exact Complex.conjCLE.comp_fderiv (f := fun z ↦ f (coordSlice w k z)) (x := w k)
  rw [sliceWirtingerDerivBar_apply, sliceWirtingerDeriv_apply, planarWirtingerDerivBar_eq_fderiv,
    planarWirtingerDeriv_eq_fderiv, hfd]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply,
    map_mul, map_sub, map_inv₀, map_ofNat, Complex.star_def, Complex.conj_I, neg_mul,
    sub_neg_eq_add]

/-- For a real-valued function `φ : (Fin N → ℂ) → ℝ`, `∂_{\bar w_k} φ = \overline{∂_{w_k} φ}`. -/
theorem sliceWirtingerDerivBar_ofReal {N : ℕ} (k : Fin N) (φ : (Fin N → ℂ) → ℝ) (w : Fin N → ℂ) :
    sliceWirtingerDerivBar k (fun u ↦ (φ u : ℂ)) w =
      star (sliceWirtingerDeriv k (fun u ↦ (φ u : ℂ)) w) := by
  have hfun : (fun u ↦ star ((φ u : ℂ))) = fun u ↦ (φ u : ℂ) :=
    funext fun u ↦ Complex.conj_ofReal (φ u)
  have h := sliceWirtingerDerivBar_conj k (fun u ↦ (φ u : ℂ)) w
  rw [hfun] at h
  exact h

/-- Log-norm-squared Wirtinger derivative: if `z ↦ f (coordSlice w j z)` is analytic at `w j` and
`f w ≠ 0`, then `∂_{w_j} \log ‖f‖^2 (w) = ∂_{w_j} f(w) / f(w)`. -/
theorem sliceWirtingerDeriv_log_normSq {N : ℕ} (j : Fin N) {f : (Fin N → ℂ) → ℂ} {w : Fin N → ℂ}
    (hf : AnalyticAt ℂ (fun z ↦ f (coordSlice w j z)) (w j)) (hfw : f w ≠ 0) :
    sliceWirtingerDeriv j (fun u ↦ ((Real.log (‖f u‖ ^ 2) : ℝ) : ℂ)) w =
      deriv (fun z ↦ f (coordSlice w j z)) (w j) / f w := by
  have hfw' : f (coordSlice w j (w j)) ≠ 0 := by simpa using hfw
  rw [sliceWirtingerDeriv_apply, planarWirtingerDeriv_log_norm_sq hf hfw', coordSlice_update_self]

/-- Local pluriharmonicity of `\log ‖f‖^2`: if `f` is holomorphic on an open neighborhood `U` of `w`
and `f w ≠ 0`, then `∂_{\bar w_k} ∂_{w_j} (\log ‖f‖^2)(w) = 0`. -/
theorem sliceWirtingerDerivBar_sliceWirtingerDeriv_log_normSq {N : ℕ} (j k : Fin N)
    {f : (Fin N → ℂ) → ℂ} {U : Set (Fin N → ℂ)} (hU : IsOpen U) {w : Fin N → ℂ}
    (hw : w ∈ U) (hf : DifferentiableOn ℂ f U) (hfw : f w ≠ 0) :
    sliceWirtingerDerivBar k
      (fun u ↦ sliceWirtingerDeriv j (fun v ↦ ((Real.log (‖f v‖ ^ 2) : ℝ) : ℂ)) u) w = 0 := by
  have hfd_diff : DifferentiableOn ℂ (fderiv ℂ f) U :=
    ((hf.contDiffOn_of_finiteDimensional hU).fderiv_of_isOpen hU le_rfl).differentiableOn
      one_ne_zero
  have hderiv_eq : ∀ u ∈ U,
      deriv (fun ζ ↦ f (coordSlice u j ζ)) (u j) = fderiv ℂ f u (Pi.single j 1) := by
    intro u hu
    have h1 : HasFDerivAt f (fderiv ℂ f u) (coordSlice u j (u j)) := by
      rw [coordSlice_update_self]
      exact (hf.differentiableAt (hU.mem_nhds hu)).hasFDerivAt
    exact (h1.comp_hasDerivAt (u j) (hasDerivAt_coordSlice u j)).deriv
  have hnum_diff : DifferentiableAt ℂ (fun u ↦ deriv (fun ζ ↦ f (coordSlice u j ζ)) (u j)) w :=
    ((hfd_diff.differentiableAt (hU.mem_nhds hw)).clm_apply
      (differentiableAt_const _)).congr_of_eventuallyEq
      (by filter_upwards [hU.mem_nhds hw] with u hu; exact hderiv_eq u hu)
  have hnum_slice : DifferentiableAt ℂ
      (fun z ↦ deriv (fun ζ ↦ f (coordSlice (coordSlice w k z) j ζ)) (coordSlice w k z j))
      (w k) := by
    have h' : DifferentiableAt ℂ (fun u ↦ deriv (fun ζ ↦ f (coordSlice u j ζ)) (u j))
        (coordSlice w k (w k)) := by rw [coordSlice_update_self]; exact hnum_diff
    exact h'.comp (w k) (differentiable_coordSlice w k).differentiableAt
  have hden_slice : DifferentiableAt ℂ (fun z ↦ f (coordSlice w k z)) (w k) := by
    have hf' : DifferentiableAt ℂ f (coordSlice w k (w k)) := by
      rw [coordSlice_update_self]; exact hf.differentiableAt (hU.mem_nhds hw)
    exact hf'.comp (w k) (differentiable_coordSlice w k).differentiableAt
  have hslice_diff : DifferentiableAt ℂ
      (fun z ↦ deriv (fun ζ ↦ f (coordSlice (coordSlice w k z) j ζ)) (coordSlice w k z j) /
        f (coordSlice w k z)) (w k) :=
    hnum_slice.fun_div hden_slice (by simpa using hfw)
  have hne_nhds : ∀ᶠ u in 𝓝 w, f u ≠ 0 :=
    (hf.differentiableAt (hU.mem_nhds hw)).continuousAt.eventually_ne hfw
  have hev_z : (fun z ↦ sliceWirtingerDeriv j
        (fun v ↦ ((Real.log (‖f v‖ ^ 2) : ℝ) : ℂ)) (coordSlice w k z)) =ᶠ[𝓝 (w k)]
      (fun z ↦ deriv (fun ζ ↦ f (coordSlice (coordSlice w k z) j ζ)) (coordSlice w k z j) /
        f (coordSlice w k z)) := by
    have hc : ContinuousAt (coordSlice w k) (w k) :=
      (contDiff_coordSlice w k).continuous.continuousAt
    have hU_ev : ∀ᶠ u in 𝓝 w, u ∈ U := hU.mem_nhds hw
    have hnhds : ∀ᶠ u in 𝓝 (coordSlice w k (w k)), u ∈ U ∧ f u ≠ 0 := by
      rw [coordSlice_update_self]
      exact hU_ev.and hne_nhds
    filter_upwards [hc.eventually hnhds] with z ⟨hzU, hzf⟩
    have hopen : IsOpen ((coordSlice (coordSlice w k z) j) ⁻¹' U) :=
      hU.preimage (contDiff_coordSlice _ j).continuous
    have han_slice : AnalyticAt ℂ (fun ζ ↦ f (coordSlice (coordSlice w k z) j ζ))
        (coordSlice w k z j) :=
      (hf.comp (differentiable_coordSlice _ j).differentiableOn (fun _ hx ↦ hx)).analyticAt
        (hopen.mem_nhds (by simpa using hzU))
    exact sliceWirtingerDeriv_log_normSq j han_slice hzf
  rw [sliceWirtingerDerivBar_apply, hev_z.planarWirtingerDerivBar]
  exact planarWirtingerDerivBar_of_differentiableAt hslice_diff

end CoordinateWirtinger

section DolbeaultAndChernForms

/-- A coordinate `(1, 0)`-form on `Fin N → ℂ`, represented by its coefficient functions `ω_j(w)`
in `ω = ∑_j ω_j(w) dw_j`. -/
@[expose] def CoordOneZeroForm (N : ℕ) : Type :=
  (Fin N → ℂ) → Fin N → ℂ

/-- Function-type unfolding of `Complex.CoordOneZeroForm`. -/
theorem coordOneZeroForm_def (N : ℕ) :
    CoordOneZeroForm N = ((Fin N → ℂ) → Fin N → ℂ) := rfl

/-- A coordinate `(1, 1)`-form on `Fin N → ℂ`, represented by its coefficient matrix `Ω_{j k}(w)`
in `Ω = ∑_{j, k} Ω_{j k}(w) dw_j ∧ d\bar w_k`. -/
@[expose] def CoordOneOneForm (N : ℕ) : Type :=
  (Fin N → ℂ) → Matrix (Fin N) (Fin N) ℂ

/-- Function-type unfolding of `Complex.CoordOneOneForm`. -/
theorem coordOneOneForm_def (N : ℕ) :
    CoordOneOneForm N = ((Fin N → ℂ) → Matrix (Fin N) (Fin N) ℂ) := rfl

/-- The coordinate Dolbeault operator `∂ f = ∑_j (∂_{w_j} f) dw_j`. -/
@[expose] def dolbeaultDel {N : ℕ} (f : (Fin N → ℂ) → ℂ) : CoordOneZeroForm N :=
  fun w j ↦ sliceWirtingerDeriv j f w

/-- Function-level unfolding of `Complex.dolbeaultDel`. -/
theorem dolbeaultDel_def {N : ℕ} (f : (Fin N → ℂ) → ℂ) :
    dolbeaultDel f = fun w j ↦ sliceWirtingerDeriv j f w := rfl

/-- Pointwise evaluation of `Complex.dolbeaultDel`. -/
@[simp]
theorem dolbeaultDel_apply {N : ℕ} (f : (Fin N → ℂ) → ℂ) (w : Fin N → ℂ) (j : Fin N) :
    dolbeaultDel f w j = sliceWirtingerDeriv j f w := rfl

/-- The coordinate antiholomorphic Dolbeault operator
`\bar ∂ f = ∑_k (∂_{\bar w_k} f) d\bar w_k`. -/
@[expose] def dolbeaultDelBar {N : ℕ} (f : (Fin N → ℂ) → ℂ) : CoordOneZeroForm N :=
  fun w k ↦ sliceWirtingerDerivBar k f w

/-- Function-level unfolding of `Complex.dolbeaultDelBar`. -/
theorem dolbeaultDelBar_def {N : ℕ} (f : (Fin N → ℂ) → ℂ) :
    dolbeaultDelBar f = fun w k ↦ sliceWirtingerDerivBar k f w := rfl

/-- Pointwise evaluation of `Complex.dolbeaultDelBar`. -/
@[simp]
theorem dolbeaultDelBar_apply {N : ℕ} (f : (Fin N → ℂ) → ℂ) (w : Fin N → ℂ) (k : Fin N) :
    dolbeaultDelBar f w k = sliceWirtingerDerivBar k f w := rfl

/-- The second-order coordinate `(1, 1)`-operator `\bar ∂ ∂ f` with entries
`(\bar ∂ ∂ f)_{j k}(w) = -∂_{\bar w_k} ∂_{w_j} f(w)` in the basis `dw_j ∧ d\bar w_k`. -/
@[expose] def delBarDel {N : ℕ} (f : (Fin N → ℂ) → ℂ) : CoordOneOneForm N :=
  fun w j k ↦ -sliceWirtingerDerivBar k (fun u ↦ sliceWirtingerDeriv j f u) w

/-- Function-level unfolding of `Complex.delBarDel`. -/
theorem delBarDel_def {N : ℕ} (f : (Fin N → ℂ) → ℂ) :
    delBarDel f = fun w j k ↦ -sliceWirtingerDerivBar k (fun u ↦ sliceWirtingerDeriv j f u) w := rfl

/-- Pointwise evaluation of `Complex.delBarDel`. -/
@[simp]
theorem delBarDel_apply {N : ℕ} (f : (Fin N → ℂ) → ℂ) (w : Fin N → ℂ) (j k : Fin N) :
    delBarDel f w j k = -sliceWirtingerDerivBar k (fun u ↦ sliceWirtingerDeriv j f u) w := rfl

/-- The second-order coordinate `(1, 1)`-operator `∂ \bar ∂ f` with entries
`(∂ \bar ∂ f)_{j k}(w) = ∂_{w_j} ∂_{\bar w_k} f(w)` in the basis `dw_j ∧ d\bar w_k`. -/
@[expose] def delDelBar {N : ℕ} (f : (Fin N → ℂ) → ℂ) : CoordOneOneForm N :=
  fun w j k ↦ sliceWirtingerDeriv j (fun u ↦ sliceWirtingerDerivBar k f u) w

/-- Function-level unfolding of `Complex.delDelBar`. -/
theorem delDelBar_def {N : ℕ} (f : (Fin N → ℂ) → ℂ) :
    delDelBar f = fun w j k ↦ sliceWirtingerDeriv j (fun u ↦ sliceWirtingerDerivBar k f u) w := rfl

/-- Pointwise evaluation of `Complex.delDelBar`. -/
@[simp]
theorem delDelBar_apply {N : ℕ} (f : (Fin N → ℂ) → ℂ) (w : Fin N → ℂ) (j k : Fin N) :
    delDelBar f w j k = sliceWirtingerDeriv j (fun u ↦ sliceWirtingerDerivBar k f u) w := rfl

/-- Germ invariance of `delBarDel f w` in `f` around `w`. -/
theorem delBarDel_congr {N : ℕ} {f₁ f₂ : (Fin N → ℂ) → ℂ} {w : Fin N → ℂ}
    (h : f₁ =ᶠ[𝓝 w] f₂) : delBarDel f₁ w = delBarDel f₂ w := by
  refine funext fun j ↦ funext fun k ↦ ?_
  simp only [delBarDel_apply]
  congr 1
  apply sliceWirtingerDerivBar_congr
  filter_upwards [eventually_eventually_nhds.mpr h] with u hu
  exact sliceWirtingerDeriv_congr j hu

/-- Constant functions have zero `dolbeaultDel`. -/
theorem dolbeaultDel_const {N : ℕ} (c : ℂ) (w : Fin N → ℂ) :
    dolbeaultDel (fun _ ↦ c) w = 0 := by
  ext j
  exact sliceWirtingerDeriv_const j c w

/-- Additivity of `dolbeaultDel`. -/
theorem dolbeaultDel_add {N : ℕ} {f₁ f₂ : (Fin N → ℂ) → ℂ} {w : Fin N → ℂ}
    (h : ∀ j, DifferentiableAt ℝ (fun z ↦ f₁ (coordSlice w j z)) (w j) ∧
      DifferentiableAt ℝ (fun z ↦ f₂ (coordSlice w j z)) (w j)) :
    dolbeaultDel (fun u ↦ f₁ u + f₂ u) w = dolbeaultDel f₁ w + dolbeaultDel f₂ w := by
  ext j
  exact sliceWirtingerDeriv_add j (h j).1 (h j).2

/-- Negation rule for `dolbeaultDel`. -/
theorem dolbeaultDel_neg {N : ℕ} (f : (Fin N → ℂ) → ℂ) (w : Fin N → ℂ) :
    dolbeaultDel (fun u ↦ -f u) w = -dolbeaultDel f w := by
  ext j
  exact sliceWirtingerDeriv_neg j f w

/-- Subtraction rule for `dolbeaultDel`. -/
theorem dolbeaultDel_sub {N : ℕ} {f₁ f₂ : (Fin N → ℂ) → ℂ} {w : Fin N → ℂ}
    (h : ∀ j, DifferentiableAt ℝ (fun z ↦ f₁ (coordSlice w j z)) (w j) ∧
      DifferentiableAt ℝ (fun z ↦ f₂ (coordSlice w j z)) (w j)) :
    dolbeaultDel (fun u ↦ f₁ u - f₂ u) w = dolbeaultDel f₁ w - dolbeaultDel f₂ w := by
  ext j
  exact sliceWirtingerDeriv_sub j (h j).1 (h j).2

/-- Scalar multiplication rule for `dolbeaultDel`. -/
theorem dolbeaultDel_smul {N : ℕ} (c : ℂ) {f : (Fin N → ℂ) → ℂ} {w : Fin N → ℂ}
    (hf : ∀ j, DifferentiableAt ℝ (fun z ↦ f (coordSlice w j z)) (w j)) :
    dolbeaultDel (fun u ↦ c • f u) w = c • dolbeaultDel f w := by
  ext j
  exact sliceWirtingerDeriv_smul j c (hf j)

/-- Finite sum rule for `dolbeaultDel`. -/
theorem dolbeaultDel_sum {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin N → ℂ) → ℂ)
    {w : Fin N → ℂ}
    (hf : ∀ j, ∀ i ∈ s, DifferentiableAt ℝ (fun z ↦ f i (coordSlice w j z)) (w j)) :
    dolbeaultDel (fun u ↦ ∑ i ∈ s, f i u) w = ∑ i ∈ s, dolbeaultDel (f i) w := by
  ext j
  simp only [dolbeaultDel_apply, Finset.sum_apply]
  exact sliceWirtingerDeriv_sum s j f (hf j)

/-- Constant functions have zero `dolbeaultDelBar`. -/
theorem dolbeaultDelBar_const {N : ℕ} (c : ℂ) (w : Fin N → ℂ) :
    dolbeaultDelBar (fun _ ↦ c) w = 0 := by
  ext k
  exact sliceWirtingerDerivBar_const k c w

/-- Additivity of `dolbeaultDelBar`. -/
theorem dolbeaultDelBar_add {N : ℕ} {f₁ f₂ : (Fin N → ℂ) → ℂ} {w : Fin N → ℂ}
    (h : ∀ k, DifferentiableAt ℝ (fun z ↦ f₁ (coordSlice w k z)) (w k) ∧
      DifferentiableAt ℝ (fun z ↦ f₂ (coordSlice w k z)) (w k)) :
    dolbeaultDelBar (fun u ↦ f₁ u + f₂ u) w = dolbeaultDelBar f₁ w + dolbeaultDelBar f₂ w := by
  ext k
  exact sliceWirtingerDerivBar_add k (h k).1 (h k).2

/-- Negation rule for `dolbeaultDelBar`. -/
theorem dolbeaultDelBar_neg {N : ℕ} (f : (Fin N → ℂ) → ℂ) (w : Fin N → ℂ) :
    dolbeaultDelBar (fun u ↦ -f u) w = -dolbeaultDelBar f w := by
  ext k
  exact sliceWirtingerDerivBar_neg k f w

/-- Subtraction rule for `dolbeaultDelBar`. -/
theorem dolbeaultDelBar_sub {N : ℕ} {f₁ f₂ : (Fin N → ℂ) → ℂ} {w : Fin N → ℂ}
    (h : ∀ k, DifferentiableAt ℝ (fun z ↦ f₁ (coordSlice w k z)) (w k) ∧
      DifferentiableAt ℝ (fun z ↦ f₂ (coordSlice w k z)) (w k)) :
    dolbeaultDelBar (fun u ↦ f₁ u - f₂ u) w = dolbeaultDelBar f₁ w - dolbeaultDelBar f₂ w := by
  ext k
  exact sliceWirtingerDerivBar_sub k (h k).1 (h k).2

/-- Scalar multiplication rule for `dolbeaultDelBar`. -/
theorem dolbeaultDelBar_smul {N : ℕ} (c : ℂ) {f : (Fin N → ℂ) → ℂ} {w : Fin N → ℂ}
    (hf : ∀ k, DifferentiableAt ℝ (fun z ↦ f (coordSlice w k z)) (w k)) :
    dolbeaultDelBar (fun u ↦ c • f u) w = c • dolbeaultDelBar f w := by
  ext k
  exact sliceWirtingerDerivBar_smul k c (hf k)

/-- Finite sum rule for `dolbeaultDelBar`. -/
theorem dolbeaultDelBar_sum {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin N → ℂ) → ℂ)
    {w : Fin N → ℂ}
    (hf : ∀ k, ∀ i ∈ s, DifferentiableAt ℝ (fun z ↦ f i (coordSlice w k z)) (w k)) :
    dolbeaultDelBar (fun u ↦ ∑ i ∈ s, f i u) w = ∑ i ∈ s, dolbeaultDelBar (f i) w := by
  ext k
  simp only [dolbeaultDelBar_apply, Finset.sum_apply]
  exact sliceWirtingerDerivBar_sum s k f (hf k)

/-- Constant functions have zero `delBarDel`. -/
theorem delBarDel_const {N : ℕ} (c : ℂ) (w : Fin N → ℂ) :
    delBarDel (fun _ ↦ c) w = 0 := by
  refine funext fun j ↦ funext fun k ↦ ?_
  have hfun : (fun u ↦ sliceWirtingerDeriv j (fun _ ↦ c) u) = fun _ ↦ 0 :=
    funext fun u ↦ sliceWirtingerDeriv_const j c u
  simp only [delBarDel_apply, hfun, sliceWirtingerDerivBar_const, neg_zero, Matrix.zero_apply]

/-- Negation rule for `delBarDel`. -/
theorem delBarDel_neg {N : ℕ} (f : (Fin N → ℂ) → ℂ) (w : Fin N → ℂ) :
    delBarDel (fun u ↦ -f u) w = -delBarDel f w := by
  refine funext fun j ↦ funext fun k ↦ ?_
  have hfun : (fun u ↦ sliceWirtingerDeriv j (fun v ↦ -f v) u) =
      (fun u ↦ -sliceWirtingerDeriv j f u) :=
    funext fun u ↦ sliceWirtingerDeriv_neg j f u
  simp only [delBarDel_apply, hfun, sliceWirtingerDerivBar_neg, Matrix.neg_apply]

/-- Additivity of `delBarDel` on an open neighborhood where both functions are coordinate-wise
`ℝ`-differentiable and have `ℝ`-differentiable first Wirtinger derivatives. -/
theorem delBarDel_add {N : ℕ} {f₁ f₂ : (Fin N → ℂ) → ℂ} {U : Set (Fin N → ℂ)} (hU : IsOpen U)
    {w : Fin N → ℂ} (hw : w ∈ U)
    (h1 : ∀ u ∈ U, ∀ j, DifferentiableAt ℝ (fun z ↦ f₁ (coordSlice u j z)) (u j) ∧
      DifferentiableAt ℝ (fun z ↦ f₂ (coordSlice u j z)) (u j))
    (h2 : ∀ j k, DifferentiableAt ℝ (fun z ↦ sliceWirtingerDeriv j f₁ (coordSlice w k z)) (w k) ∧
      DifferentiableAt ℝ (fun z ↦ sliceWirtingerDeriv j f₂ (coordSlice w k z)) (w k)) :
    delBarDel (fun u ↦ f₁ u + f₂ u) w = delBarDel f₁ w + delBarDel f₂ w := by
  refine funext fun j ↦ funext fun k ↦ ?_
  simp only [delBarDel_apply, Matrix.add_apply]
  have hev : (fun z ↦ sliceWirtingerDeriv j (fun u ↦ f₁ u + f₂ u) (coordSlice w k z)) =ᶠ[𝓝 (w k)]
      (fun z ↦ sliceWirtingerDeriv j f₁ (coordSlice w k z) +
        sliceWirtingerDeriv j f₂ (coordSlice w k z)) := by
    filter_upwards [coordSlice_mem_nhds hU hw k] with z hz
    exact sliceWirtingerDeriv_add j (h1 _ hz j).1 (h1 _ hz j).2
  rw [sliceWirtingerDerivBar_apply, hev.planarWirtingerDerivBar,
    planarWirtingerDerivBar_add (h2 j k).1 (h2 j k).2]
  simp only [sliceWirtingerDerivBar_apply]; ring

/-- Subtraction rule for `delBarDel`. -/
theorem delBarDel_sub {N : ℕ} {f₁ f₂ : (Fin N → ℂ) → ℂ} {U : Set (Fin N → ℂ)} (hU : IsOpen U)
    {w : Fin N → ℂ} (hw : w ∈ U)
    (h1 : ∀ u ∈ U, ∀ j, DifferentiableAt ℝ (fun z ↦ f₁ (coordSlice u j z)) (u j) ∧
      DifferentiableAt ℝ (fun z ↦ f₂ (coordSlice u j z)) (u j))
    (h2 : ∀ j k, DifferentiableAt ℝ (fun z ↦ sliceWirtingerDeriv j f₁ (coordSlice w k z)) (w k) ∧
      DifferentiableAt ℝ (fun z ↦ sliceWirtingerDeriv j f₂ (coordSlice w k z)) (w k)) :
    delBarDel (fun u ↦ f₁ u - f₂ u) w = delBarDel f₁ w - delBarDel f₂ w := by
  have hfun : (fun u ↦ f₁ u - f₂ u) = (fun u ↦ f₁ u + (-f₂ u)) :=
    funext fun u ↦ sub_eq_add_neg (f₁ u) (f₂ u)
  have h2' : ∀ j k, DifferentiableAt ℝ (fun z ↦ sliceWirtingerDeriv j f₁ (coordSlice w k z)) (w k) ∧
      DifferentiableAt ℝ (fun z ↦ sliceWirtingerDeriv j (fun v ↦ -f₂ v) (coordSlice w k z)) (w k)
        := fun j k ↦ by
    have hneg : (fun z ↦ sliceWirtingerDeriv j (fun v ↦ -f₂ v) (coordSlice w k z)) =
        (fun z ↦ -sliceWirtingerDeriv j f₂ (coordSlice w k z)) :=
      funext fun z ↦ sliceWirtingerDeriv_neg j f₂ (coordSlice w k z)
    exact hneg ▸ ⟨(h2 j k).1, (h2 j k).2.neg⟩
  rw [hfun, delBarDel_add hU hw (fun u hu j ↦ ⟨(h1 u hu j).1, (h1 u hu j).2.neg⟩) h2',
    delBarDel_neg, ← sub_eq_add_neg]

/-- Constant scalar multiplication rule for `delBarDel`. -/
theorem delBarDel_smul {N : ℕ} (c : ℂ) {f : (Fin N → ℂ) → ℂ} {U : Set (Fin N → ℂ)}
    (hU : IsOpen U) {w : Fin N → ℂ} (hw : w ∈ U)
    (h1 : ∀ u ∈ U, ∀ j, DifferentiableAt ℝ (fun z ↦ f (coordSlice u j z)) (u j))
    (h2 : ∀ j k, DifferentiableAt ℝ (fun z ↦ sliceWirtingerDeriv j f (coordSlice w k z)) (w k)) :
    delBarDel (fun u ↦ c • f u) w = c • delBarDel f w := by
  refine funext fun j ↦ funext fun k ↦ ?_
  simp only [delBarDel_apply, Matrix.smul_apply, smul_eq_mul]
  have hev : (fun z ↦ sliceWirtingerDeriv j (fun u ↦ c * f u) (coordSlice w k z)) =ᶠ[𝓝 (w k)]
      (fun z ↦ c * sliceWirtingerDeriv j f (coordSlice w k z)) := by
    filter_upwards [coordSlice_mem_nhds hU hw k] with z hz
    simpa only [smul_eq_mul] using sliceWirtingerDeriv_smul j c (h1 _ hz j)
  rw [sliceWirtingerDerivBar_apply, hev.planarWirtingerDerivBar,
    planarWirtingerDerivBar_const_mul_fun c (h2 j k), sliceWirtingerDerivBar_apply]; ring

/-- Finite sum rule for `delBarDel`. -/
theorem delBarDel_sum {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin N → ℂ) → ℂ)
    {U : Set (Fin N → ℂ)} (hU : IsOpen U) {w : Fin N → ℂ} (hw : w ∈ U)
    (h1 : ∀ i ∈ s, ∀ u ∈ U, ∀ j, DifferentiableAt ℝ (fun z ↦ f i (coordSlice u j z)) (u j))
    (h2 : ∀ i ∈ s, ∀ j k,
      DifferentiableAt ℝ (fun z ↦ sliceWirtingerDeriv j (f i) (coordSlice w k z)) (w k)) :
    delBarDel (fun u ↦ ∑ i ∈ s, f i u) w = ∑ i ∈ s, delBarDel (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [delBarDel_const]
  | insert a s ha ih =>
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs1 := fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi)
    have ha2 := h2 a (Finset.mem_insert_self a s)
    have hs2 := fun i hi ↦ h2 i (Finset.mem_insert_of_mem hi)
    have hsum1 : ∀ u ∈ U, ∀ j,
        DifferentiableAt ℝ (fun z ↦ ∑ i ∈ s, f i (coordSlice u j z)) (u j) := fun u hu j ↦
      differentiableAt_finset_sum s (fun i z ↦ f i (coordSlice u j z)) (u j)
        fun i hi ↦ hs1 i hi u hu j
    have hsum2 : ∀ j k, DifferentiableAt ℝ
        (fun z ↦ sliceWirtingerDeriv j (fun v ↦ ∑ i ∈ s, f i v) (coordSlice w k z)) (w k) := by
      intro j k
      have hev : (fun z ↦ sliceWirtingerDeriv j (fun v ↦ ∑ i ∈ s,
            f i v) (coordSlice w k z)) =ᶠ[𝓝 (w k)]
          (fun z ↦ ∑ i ∈ s, sliceWirtingerDeriv j (f i) (coordSlice w k z)) := by
        filter_upwards [coordSlice_mem_nhds hU hw k] with z hz
        exact sliceWirtingerDeriv_sum s j f fun i hi ↦ hs1 i hi _ hz j
      exact (differentiableAt_finset_sum s
        (fun i z ↦ sliceWirtingerDeriv j (f i) (coordSlice w k z)) (w k)
        fun i hi ↦ hs2 i hi j k).congr_of_eventuallyEq hev
    have hfun : (fun u ↦ ∑ i ∈ insert a s, f i u) = (fun u ↦ f a u + ∑ i ∈ s, f i u) :=
      funext fun u ↦ Finset.sum_insert ha
    rw [hfun, delBarDel_add hU hw (fun u hu j ↦ ⟨ha1 u hu j, hsum1 u hu j⟩)
      (fun j k ↦ ⟨ha2 j k, hsum2 j k⟩), Finset.sum_insert ha, ih hs1 hs2]

/-- Constant functions have zero `delDelBar`. -/
theorem delDelBar_const {N : ℕ} (c : ℂ) (w : Fin N → ℂ) :
    delDelBar (fun _ ↦ c) w = 0 := by
  refine funext fun j ↦ funext fun k ↦ ?_
  have hfun : (fun u ↦ sliceWirtingerDerivBar k (fun _ ↦ c) u) = fun _ ↦ 0 :=
    funext fun u ↦ sliceWirtingerDerivBar_const k c u
  simp only [delDelBar_apply, hfun, sliceWirtingerDeriv_const, Matrix.zero_apply]

/-- Negation rule for `delDelBar`. -/
theorem delDelBar_neg {N : ℕ} (f : (Fin N → ℂ) → ℂ) (w : Fin N → ℂ) :
    delDelBar (fun u ↦ -f u) w = -delDelBar f w := by
  refine funext fun j ↦ funext fun k ↦ ?_
  have hfun : (fun u ↦ sliceWirtingerDerivBar k (fun v ↦ -f v) u) =
      (fun u ↦ -sliceWirtingerDerivBar k f u) :=
    funext fun u ↦ sliceWirtingerDerivBar_neg k f u
  simp only [delDelBar_apply, hfun, sliceWirtingerDeriv_neg, Matrix.neg_apply]

/-- Additivity of `delDelBar`. -/
theorem delDelBar_add {N : ℕ} {f₁ f₂ : (Fin N → ℂ) → ℂ} {U : Set (Fin N → ℂ)} (hU : IsOpen U)
    {w : Fin N → ℂ} (hw : w ∈ U)
    (h1 : ∀ u ∈ U, ∀ k, DifferentiableAt ℝ (fun z ↦ f₁ (coordSlice u k z)) (u k) ∧
      DifferentiableAt ℝ (fun z ↦ f₂ (coordSlice u k z)) (u k))
    (h2 : ∀ j k, DifferentiableAt ℝ (fun z ↦ sliceWirtingerDerivBar k f₁ (coordSlice w j z)) (w j) ∧
      DifferentiableAt ℝ (fun z ↦ sliceWirtingerDerivBar k f₂ (coordSlice w j z)) (w j)) :
    delDelBar (fun u ↦ f₁ u + f₂ u) w = delDelBar f₁ w + delDelBar f₂ w := by
  refine funext fun j ↦ funext fun k ↦ ?_
  simp only [delDelBar_apply, Matrix.add_apply]
  have hev : (fun z ↦ sliceWirtingerDerivBar k (fun u ↦ f₁ u + f₂ u) (coordSlice w j z)) =ᶠ[𝓝 (w j)]
      (fun z ↦ sliceWirtingerDerivBar k f₁ (coordSlice w j z) +
        sliceWirtingerDerivBar k f₂ (coordSlice w j z)) := by
    filter_upwards [coordSlice_mem_nhds hU hw j] with z hz
    exact sliceWirtingerDerivBar_add k (h1 _ hz k).1 (h1 _ hz k).2
  rw [sliceWirtingerDeriv_apply, hev.planarWirtingerDeriv,
    planarWirtingerDeriv_add (h2 j k).1 (h2 j k).2]
  simp only [sliceWirtingerDeriv_apply]

/-- Subtraction rule for `delDelBar`. -/
theorem delDelBar_sub {N : ℕ} {f₁ f₂ : (Fin N → ℂ) → ℂ} {U : Set (Fin N → ℂ)} (hU : IsOpen U)
    {w : Fin N → ℂ} (hw : w ∈ U)
    (h1 : ∀ u ∈ U, ∀ k, DifferentiableAt ℝ (fun z ↦ f₁ (coordSlice u k z)) (u k) ∧
      DifferentiableAt ℝ (fun z ↦ f₂ (coordSlice u k z)) (u k))
    (h2 : ∀ j k, DifferentiableAt ℝ (fun z ↦ sliceWirtingerDerivBar k f₁ (coordSlice w j z)) (w j) ∧
      DifferentiableAt ℝ (fun z ↦ sliceWirtingerDerivBar k f₂ (coordSlice w j z)) (w j)) :
    delDelBar (fun u ↦ f₁ u - f₂ u) w = delDelBar f₁ w - delDelBar f₂ w := by
  have hfun : (fun u ↦ f₁ u - f₂ u) = (fun u ↦ f₁ u + (-f₂ u)) :=
    funext fun u ↦ sub_eq_add_neg (f₁ u) (f₂ u)
  have h2' : ∀ j k,
      DifferentiableAt ℝ (fun z ↦ sliceWirtingerDerivBar k f₁ (coordSlice w j z)) (w j) ∧
      DifferentiableAt ℝ (fun z ↦ sliceWirtingerDerivBar k (fun v ↦ -f₂ v) (coordSlice w j z)) (w j)
        := fun j k ↦ by
    have hneg : (fun z ↦ sliceWirtingerDerivBar k (fun v ↦ -f₂ v) (coordSlice w j z)) =
        (fun z ↦ -sliceWirtingerDerivBar k f₂ (coordSlice w j z)) :=
      funext fun z ↦ sliceWirtingerDerivBar_neg k f₂ (coordSlice w j z)
    exact hneg ▸ ⟨(h2 j k).1, (h2 j k).2.neg⟩
  rw [hfun, delDelBar_add hU hw (fun u hu k ↦ ⟨(h1 u hu k).1, (h1 u hu k).2.neg⟩) h2',
    delDelBar_neg, ← sub_eq_add_neg]

/-- Constant scalar multiplication rule for `delDelBar`. -/
theorem delDelBar_smul {N : ℕ} (c : ℂ) {f : (Fin N → ℂ) → ℂ} {U : Set (Fin N → ℂ)}
    (hU : IsOpen U) {w : Fin N → ℂ} (hw : w ∈ U)
    (h1 : ∀ u ∈ U, ∀ k, DifferentiableAt ℝ (fun z ↦ f (coordSlice u k z)) (u k))
    (h2 : ∀ j k, DifferentiableAt ℝ (fun z ↦ sliceWirtingerDerivBar k f (coordSlice w j z)) (w j)) :
    delDelBar (fun u ↦ c • f u) w = c • delDelBar f w := by
  refine funext fun j ↦ funext fun k ↦ ?_
  simp only [delDelBar_apply, Matrix.smul_apply, smul_eq_mul]
  have hev : (fun z ↦ sliceWirtingerDerivBar k (fun u ↦ c * f u) (coordSlice w j z)) =ᶠ[𝓝 (w j)]
      (fun z ↦ c * sliceWirtingerDerivBar k f (coordSlice w j z)) := by
    filter_upwards [coordSlice_mem_nhds hU hw j] with z hz
    simpa only [smul_eq_mul] using sliceWirtingerDerivBar_smul k c (h1 _ hz k)
  rw [sliceWirtingerDeriv_apply, hev.planarWirtingerDeriv,
    planarWirtingerDeriv_const_mul_fun c (h2 j k), sliceWirtingerDeriv_apply]

/-- Finite sum rule for `delDelBar`. -/
theorem delDelBar_sum {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin N → ℂ) → ℂ)
    {U : Set (Fin N → ℂ)} (hU : IsOpen U) {w : Fin N → ℂ} (hw : w ∈ U)
    (h1 : ∀ i ∈ s, ∀ u ∈ U, ∀ k, DifferentiableAt ℝ (fun z ↦ f i (coordSlice u k z)) (u k))
    (h2 : ∀ i ∈ s, ∀ j k,
      DifferentiableAt ℝ (fun z ↦ sliceWirtingerDerivBar k (f i) (coordSlice w j z)) (w j)) :
    delDelBar (fun u ↦ ∑ i ∈ s, f i u) w = ∑ i ∈ s, delDelBar (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [delDelBar_const]
  | insert a s ha ih =>
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs1 := fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi)
    have ha2 := h2 a (Finset.mem_insert_self a s)
    have hs2 := fun i hi ↦ h2 i (Finset.mem_insert_of_mem hi)
    have hsum1 : ∀ u ∈ U, ∀ k,
        DifferentiableAt ℝ (fun z ↦ ∑ i ∈ s, f i (coordSlice u k z)) (u k) := fun u hu k ↦
      differentiableAt_finset_sum s (fun i z ↦ f i (coordSlice u k z)) (u k)
        fun i hi ↦ hs1 i hi u hu k
    have hsum2 : ∀ j k, DifferentiableAt ℝ
        (fun z ↦ sliceWirtingerDerivBar k (fun v ↦ ∑ i ∈ s, f i v) (coordSlice w j z)) (w j) := by
      intro j k
      have hev :
          (fun z ↦ sliceWirtingerDerivBar k (fun v ↦ ∑ i ∈ s, f i v) (coordSlice w j z)) =ᶠ[𝓝 (w j)]
            (fun z ↦ ∑ i ∈ s, sliceWirtingerDerivBar k (f i) (coordSlice w j z)) := by
        filter_upwards [coordSlice_mem_nhds hU hw j] with z hz
        exact sliceWirtingerDerivBar_sum s k f fun i hi ↦ hs1 i hi _ hz k
      exact (differentiableAt_finset_sum s
        (fun i z ↦ sliceWirtingerDerivBar k (f i) (coordSlice w j z)) (w j)
        fun i hi ↦ hs2 i hi j k).congr_of_eventuallyEq hev
    have hfun : (fun u ↦ ∑ i ∈ insert a s, f i u) = (fun u ↦ f a u + ∑ i ∈ s, f i u) :=
      funext fun u ↦ Finset.sum_insert ha
    rw [hfun, delDelBar_add hU hw (fun u hu k ↦ ⟨ha1 u hu k, hsum1 u hu k⟩)
      (fun j k ↦ ⟨ha2 j k, hsum2 j k⟩), Finset.sum_insert ha, ih hs1 hs2]

/-- Anticommutativity `\bar ∂ ∂ f = -∂ \bar ∂ f` whenever mixed coordinate Wirtinger partial
derivatives commute at `w`. -/
theorem delBarDel_eq_neg_delDelBar {N : ℕ} {f : (Fin N → ℂ) → ℂ} {w : Fin N → ℂ}
    (hcomm : ∀ j k, sliceWirtingerDerivBar k (fun u ↦ sliceWirtingerDeriv j f u) w =
      sliceWirtingerDeriv j (fun u ↦ sliceWirtingerDerivBar k f u) w) :
    delBarDel f w = -delDelBar f w := by
  refine funext fun j ↦ funext fun k ↦ ?_
  simp only [delBarDel_apply, delDelBar_apply, Matrix.neg_apply, hcomm j k]

/-- The fundamental Kähler `(1, 1)`-form `ω_g = (i / 2) g_{j k} dw_j ∧ d\bar w_k` associated with a
matrix-valued Hermitian metric `g : (Fin N → ℂ) → Matrix (Fin N) (Fin N) ℂ`. -/
@[expose] def kahlerTwoForm {N : ℕ} (g : (Fin N → ℂ) → Matrix (Fin N) (Fin N) ℂ) :
    CoordOneOneForm N :=
  fun w j k ↦ (Complex.I / 2) * g w j k

/-- Function-level unfolding of `Complex.kahlerTwoForm`. -/
theorem kahlerTwoForm_def {N : ℕ} (g : (Fin N → ℂ) → Matrix (Fin N) (Fin N) ℂ) :
    kahlerTwoForm g = fun w j k ↦ (Complex.I / 2) * g w j k := rfl

/-- Pointwise evaluation of `Complex.kahlerTwoForm`. -/
@[simp]
theorem kahlerTwoForm_apply {N : ℕ} (g : (Fin N → ℂ) → Matrix (Fin N) (Fin N) ℂ)
    (w : Fin N → ℂ) (j k : Fin N) :
    kahlerTwoForm g w j k = (Complex.I / 2) * g w j k := rfl

/-- Predicate stating that `Φ : (Fin N → ℂ) → ℝ` is a local coordinate Kähler potential for `g` on
`U`, i.e., `-∂_{\bar w_k} ∂_{w_j} Φ(w) = g_{j k}(w)` for all `w ∈ U`. -/
@[expose] def IsCoordKahlerPotential {N : ℕ} (Φ : (Fin N → ℂ) → ℝ)
    (g : (Fin N → ℂ) → Matrix (Fin N) (Fin N) ℂ) (U : Set (Fin N → ℂ)) : Prop :=
  ∀ w ∈ U, ∀ j k,
    -sliceWirtingerDerivBar k (fun u ↦ sliceWirtingerDeriv j (fun v ↦ (Φ v : ℂ)) u) w = g w j k

/-- Unfolding of `Complex.IsCoordKahlerPotential`. -/
theorem isCoordKahlerPotential_def {N : ℕ} (Φ : (Fin N → ℂ) → ℝ)
    (g : (Fin N → ℂ) → Matrix (Fin N) (Fin N) ℂ) (U : Set (Fin N → ℂ)) :
    IsCoordKahlerPotential Φ g U =
      (∀ w ∈ U, ∀ j k,
        -sliceWirtingerDerivBar k (fun u ↦ sliceWirtingerDeriv j (fun v ↦ (Φ v : ℂ)) u) w =
          g w j k) := rfl

/-- Characterization of `Complex.IsCoordKahlerPotential`. -/
@[simp]
theorem isCoordKahlerPotential_iff {N : ℕ} {Φ : (Fin N → ℂ) → ℝ}
    {g : (Fin N → ℂ) → Matrix (Fin N) (Fin N) ℂ} {U : Set (Fin N → ℂ)} :
    IsCoordKahlerPotential Φ g U ↔
      ∀ w ∈ U, ∀ j k,
        -sliceWirtingerDerivBar k (fun u ↦ sliceWirtingerDeriv j (fun v ↦ (Φ v : ℂ)) u) w =
          g w j k := Iff.rfl

private theorem neg_two_I_mul_I_div_two : (-2 * Complex.I) * (Complex.I / 2) = 1 := by
  calc (-2 * Complex.I) * (Complex.I / 2) = -(Complex.I * Complex.I) := by ring
    _ = 1 := by simp

/-- If `Φ` is a coordinate Kähler potential for `g` on `U`, then `\bar ∂ ∂ Φ = (-2 i) • ω_g` on
`U`. -/
theorem delBarDel_eq_of_isCoordKahlerPotential {N : ℕ} {Φ : (Fin N → ℂ) → ℝ}
    {g : (Fin N → ℂ) → Matrix (Fin N) (Fin N) ℂ} {U : Set (Fin N → ℂ)}
    (hΦ : IsCoordKahlerPotential Φ g U) {w : Fin N → ℂ} (hw : w ∈ U) :
    delBarDel (fun u ↦ (Φ u : ℂ)) w = (-2 * Complex.I) • kahlerTwoForm g w := by
  refine funext fun j ↦ funext fun k ↦ ?_
  simp only [delBarDel_apply, Matrix.smul_apply, smul_eq_mul, kahlerTwoForm_apply]
  rw [hΦ w hw j k]
  calc g w j k = ((-2 * Complex.I) * (Complex.I / 2)) * g w j k := by
        rw [neg_two_I_mul_I_div_two, one_mul]
    _ = (-2 * Complex.I) * ((Complex.I / 2) * g w j k) := by ring

/-- The coordinate first Chern `(1, 1)`-form `c_1(L, h) = (i / (2π)) \bar ∂ ∂ \log h` of a
Hermitian fiber metric `h : (Fin N → ℂ) → ℝ`. -/
@[expose] def coordFirstChernForm {N : ℕ} (h : (Fin N → ℂ) → ℝ) : CoordOneOneForm N :=
  fun w j k ↦ (Complex.I / (2 * (Real.pi : ℂ))) * delBarDel (fun u ↦ (Real.log (h u) : ℂ)) w j k

/-- Function-level unfolding of `Complex.coordFirstChernForm`. -/
theorem coordFirstChernForm_def {N : ℕ} (h : (Fin N → ℂ) → ℝ) :
    coordFirstChernForm h =
      fun w j k ↦
        (Complex.I / (2 * (Real.pi : ℂ))) * delBarDel (fun u ↦ (Real.log (h u) : ℂ)) w j k := rfl

/-- Pointwise evaluation of `Complex.coordFirstChernForm`. -/
@[simp]
theorem coordFirstChernForm_apply {N : ℕ} (h : (Fin N → ℂ) → ℝ) (w : Fin N → ℂ) (j k : Fin N) :
    coordFirstChernForm h w j k =
      (Complex.I / (2 * (Real.pi : ℂ))) * delBarDel (fun u ↦ (Real.log (h u) : ℂ)) w j k := rfl

/-- If `\log h` is a coordinate Kähler potential for `g` on `U`, then
`c_1(L, h)(w) = (1 / π) • ω_g(w)` for all `w ∈ U`. -/
theorem coordFirstChernForm_eq_of_isCoordKahlerPotential {N : ℕ} {h : (Fin N → ℂ) → ℝ}
    {g : (Fin N → ℂ) → Matrix (Fin N) (Fin N) ℂ} {U : Set (Fin N → ℂ)}
    (hΦ : IsCoordKahlerPotential (fun w ↦ Real.log (h w)) g U)
    {w : Fin N → ℂ} (hw : w ∈ U) :
    coordFirstChernForm h w = (1 / (Real.pi : ℂ)) • kahlerTwoForm g w := by
  refine funext fun j ↦ funext fun k ↦ ?_
  simp only [coordFirstChernForm_apply, Matrix.smul_apply, smul_eq_mul, kahlerTwoForm_apply]
  have hdel : delBarDel (fun u ↦ (Real.log (h u) : ℂ)) w j k = g w j k := by
    rw [delBarDel_apply, hΦ w hw j k]
  rw [hdel]; ring

/-- If `-\log h` is a coordinate Kähler potential for `g` on `U`, then
`c_1(L, h)(w) = -(1 / π) • ω_g(w)` for all `w ∈ U`. -/
theorem coordFirstChernForm_eq_of_isCoordKahlerPotential_neg {N : ℕ} {h : (Fin N → ℂ) → ℝ}
    {g : (Fin N → ℂ) → Matrix (Fin N) (Fin N) ℂ} {U : Set (Fin N → ℂ)}
    (hΦ : IsCoordKahlerPotential (fun w ↦ -Real.log (h w)) g U)
    {w : Fin N → ℂ} (hw : w ∈ U) :
    coordFirstChernForm h w = -(1 / (Real.pi : ℂ)) • kahlerTwoForm g w := by
  refine funext fun j ↦ funext fun k ↦ ?_
  simp only [coordFirstChernForm_apply, Matrix.smul_apply, smul_eq_mul, kahlerTwoForm_apply]
  have hneg_fun : (fun u ↦ ((-Real.log (h u) : ℝ) : ℂ)) =
      (fun u ↦ -(Real.log (h u) : ℂ)) := funext fun u ↦ Complex.ofReal_neg (Real.log (h u))
  have hdel : delBarDel (fun u ↦ (Real.log (h u) : ℂ)) w j k = -g w j k := by
    have h0 := congr_fun (congr_fun (delBarDel_eq_of_isCoordKahlerPotential hΦ hw) j) k
    rw [hneg_fun, delBarDel_neg] at h0
    simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, kahlerTwoForm_apply] at h0
    refine neg_eq_iff_eq_neg.mp ?_
    calc -delBarDel (fun u ↦ (Real.log (h u) : ℂ)) w j k =
          (-2 * Complex.I) * ((Complex.I / 2) * g w j k) := h0
      _ = ((-2 * Complex.I) * (Complex.I / 2)) * g w j k := by ring
      _ = g w j k := by rw [neg_two_I_mul_I_div_two, one_mul]
  rw [hdel]; ring

private theorem contDiffOn_two_wirtinger_differentiableAt {N : ℕ} {f : (Fin N → ℂ) → ℂ}
    {U : Set (Fin N → ℂ)} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) :
    (∀ u ∈ U, ∀ j, DifferentiableAt ℝ (fun z ↦ f (coordSlice u j z)) (u j)) ∧
      (∀ u ∈ U, ∀ j k,
        DifferentiableAt ℝ (fun z ↦ sliceWirtingerDeriv j f (coordSlice u k z)) (u k)) := by
  have hfd_diff : DifferentiableOn ℝ (fderiv ℝ f) U :=
    (hf.fderiv_of_isOpen hU le_rfl).differentiableOn one_ne_zero
  have hfirst : ∀ u ∈ U, ∀ j, DifferentiableAt ℝ (fun z ↦ f (coordSlice u j z)) (u j) := by
    intro u hu j
    have hfu := (hf.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hu)
    exact ((coordSlice_update_self u j).symm ▸ hfu).comp (u j)
      (differentiable_coordSlice_real u j).differentiableAt
  have hformula : ∀ u ∈ U, ∀ j,
      sliceWirtingerDeriv j f u =
        (2 : ℂ)⁻¹ * (fderiv ℝ f u (Pi.single j 1) - I * fderiv ℝ f u (Pi.single j I)) := by
    intro u hu j
    have hfu := (hf.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hu)
    have h0 : coordSlice u j (u j) = u := coordSlice_update_self u j
    have hcomp : fderiv ℝ (fun z ↦ f (coordSlice u j z)) (u j) =
        (fderiv ℝ f u).comp (fderiv ℝ (coordSlice u j) (u j)) := by
      have hfu' : DifferentiableAt ℝ f (coordSlice u j (u j)) := by rw [h0]; exact hfu
      change fderiv ℝ (f ∘ coordSlice u j) (u j) = _
      rw [fderiv_comp (u j) hfu' (differentiable_coordSlice_real u j).differentiableAt, h0]
    have hslice_dir : ∀ v : ℂ, fderiv ℝ (coordSlice u j) (u j) v = Pi.single j v := by
      intro v
      have hfderiv1 : fderiv ℂ (coordSlice u j) (u j) 1 = Pi.single j 1 :=
        (fderiv_apply_one_eq_deriv).trans (hasDerivAt_coordSlice u j).deriv
      have hres : (fderiv ℂ (coordSlice u j) (u j)).restrictScalars ℝ =
          fderiv ℝ (coordSlice u j) (u j) :=
        ((differentiable_coordSlice u j).differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv.symm
      rw [← hres, ContinuousLinearMap.coe_restrictScalars']
      conv_lhs => rw [← mul_one v, ← smul_eq_mul, map_smul, hfderiv1]
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [sliceWirtingerDeriv_apply, planarWirtingerDeriv_eq_fderiv, hcomp]
    simp only [ContinuousLinearMap.comp_apply, hslice_dir]
  refine ⟨hfirst, fun u hu j k ↦ ?_⟩
  have hev : (fun z ↦ sliceWirtingerDeriv j f (coordSlice u k z)) =ᶠ[𝓝 (u k)]
      (fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f (coordSlice u k z) (Pi.single j 1) -
        I * fderiv ℝ f (coordSlice u k z) (Pi.single j I))) := by
    filter_upwards [coordSlice_mem_nhds hU hu k] with z hz
    exact hformula _ hz j
  have hfu_fd : DifferentiableAt ℝ (fderiv ℝ f) (coordSlice u k (u k)) := by
    rw [coordSlice_update_self]
    exact hfd_diff.differentiableAt (hU.mem_nhds hu)
  have h1 := (hfu_fd.comp (u k) (differentiable_coordSlice_real u k).differentiableAt).clm_apply
    (differentiableAt_const (Pi.single j (1 : ℂ)))
  have h2 := (hfu_fd.comp (u k) (differentiable_coordSlice_real u k).differentiableAt).clm_apply
    (differentiableAt_const (Pi.single j I))
  exact ((differentiableAt_const _).mul
    (h1.sub ((differentiableAt_const _).mul h2))).congr_of_eventuallyEq hev

/-- Additivity of the first Chern form under tensor product of Hermitian metrics
`c_1(L_1 ⊗ L_2, h_1 h_2) = c_1(L_1, h_1) + c_1(L_2, h_2)`. -/
theorem coordFirstChernForm_mul {N : ℕ} {h₁ h₂ : (Fin N → ℂ) → ℝ} {U : Set (Fin N → ℂ)}
    (hU : IsOpen U) {w : Fin N → ℂ} (hw : w ∈ U)
    (hh₁ : ContDiffOn ℝ 2 h₁ U) (hh₂ : ContDiffOn ℝ 2 h₂ U)
    (hpos₁ : ∀ u ∈ U, 0 < h₁ u) (hpos₂ : ∀ u ∈ U, 0 < h₂ u) :
    coordFirstChernForm (fun u ↦ h₁ u * h₂ u) w =
      coordFirstChernForm h₁ w + coordFirstChernForm h₂ w := by
  have hlog₁ : ContDiffOn ℝ 2 (fun u ↦ (Real.log (h₁ u) : ℂ)) U :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hh₁.log fun u hu ↦ (hpos₁ u hu).ne')
  have hlog₂ : ContDiffOn ℝ 2 (fun u ↦ (Real.log (h₂ u) : ℂ)) U :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hh₂.log fun u hu ↦ (hpos₂ u hu).ne')
  have hd₁ := contDiffOn_two_wirtinger_differentiableAt hU hlog₁
  have hd₂ := contDiffOn_two_wirtinger_differentiableAt hU hlog₂
  have hev : (fun u ↦ (Real.log (h₁ u * h₂ u) : ℂ)) =ᶠ[𝓝 w]
      (fun u ↦ (Real.log (h₁ u) : ℂ) + (Real.log (h₂ u) : ℂ)) := by
    filter_upwards [hU.mem_nhds hw] with u hu
    rw [Real.log_mul (hpos₁ u hu).ne' (hpos₂ u hu).ne', Complex.ofReal_add]
  refine funext fun j ↦ funext fun k ↦ ?_
  simp only [coordFirstChernForm_apply, Matrix.add_apply]
  rw [delBarDel_congr hev,
    delBarDel_add hU hw (fun u hu i ↦ ⟨hd₁.1 u hu i, hd₂.1 u hu i⟩)
      (fun i l ↦ ⟨hd₁.2 w hw i l, hd₂.2 w hw i l⟩)]
  simp only [Matrix.add_apply]
  ring

/-- Real-power homogeneity `c_1(L^r, h^r) = r • c_1(L, h)` for a positive `C^2` Hermitian metric `h`
and real exponent `r`. -/
theorem coordFirstChernForm_rpow {N : ℕ} {h : (Fin N → ℂ) → ℝ} {U : Set (Fin N → ℂ)}
    (hU : IsOpen U) {w : Fin N → ℂ} (hw : w ∈ U) (hh : ContDiffOn ℝ 2 h U)
    (hpos : ∀ u ∈ U, 0 < h u) (r : ℝ) :
    coordFirstChernForm (fun u ↦ (h u) ^ r) w = (r : ℂ) • coordFirstChernForm h w := by
  have hlog : ContDiffOn ℝ 2 (fun u ↦ (Real.log (h u) : ℂ)) U :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hh.log fun u hu ↦ (hpos u hu).ne')
  have hd := contDiffOn_two_wirtinger_differentiableAt hU hlog
  have hev : (fun u ↦ (Real.log ((h u) ^ r) : ℂ)) =ᶠ[𝓝 w]
      (fun u ↦ (r : ℂ) • (Real.log (h u) : ℂ)) := by
    filter_upwards [hU.mem_nhds hw] with u hu
    rw [Real.log_rpow (hpos u hu), Complex.ofReal_mul, smul_eq_mul]
  refine funext fun j ↦ funext fun k ↦ ?_
  simp only [coordFirstChernForm_apply, Matrix.smul_apply, smul_eq_mul]
  rw [delBarDel_congr hev, delBarDel_smul (r : ℂ) hU hw (hd.1) (hd.2 w hw)]
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

/-- First Chern form of an exponential metric `h = \exp(S)`:
`c_1(L, \exp(S)) = (i / (2π)) • \bar ∂ ∂ S`. -/
theorem coordFirstChernForm_exp {N : ℕ} (S : (Fin N → ℂ) → ℝ) (w : Fin N → ℂ) :
    coordFirstChernForm (fun u ↦ Real.exp (S u)) w =
      (Complex.I / (2 * (Real.pi : ℂ))) • delBarDel (fun u ↦ (S u : ℂ)) w := by
  refine funext fun j ↦ funext fun k ↦ ?_
  simp [coordFirstChernForm_apply, Real.log_exp]

private lemma real_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]

private lemma hasFDerivAt_norm_sq (z : ℂ) :
    HasFDerivAt (fun ζ : ℂ ↦ ‖ζ‖ ^ 2)
      ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM) z := by
  rw [show (fun ζ : ℂ ↦ ‖ζ‖ ^ 2) = fun ζ : ℂ ↦ ζ.re ^ 2 + ζ.im ^ 2 from
    funext real_norm_sq_eq]
  have hre : HasFDerivAt (fun ζ : ℂ ↦ ζ.re ^ 2) ((2 * z.re) • Complex.reCLM) z := by
    simpa using Complex.reCLM.hasFDerivAt.pow 2
  have him : HasFDerivAt (fun ζ : ℂ ↦ ζ.im ^ 2) ((2 * z.im) • Complex.imCLM) z := by
    simpa using Complex.imCLM.hasFDerivAt.pow 2
  exact hre.add him

/-- Gauge invariance of the first Chern form under a local holomorphic change of frame
`h ↦ ‖f‖^2 * h` for a nowhere-vanishing holomorphic function `f` near `w`. -/
theorem coordFirstChernForm_gauge_invariant {N : ℕ} {h : (Fin N → ℂ) → ℝ}
    {f : (Fin N → ℂ) → ℂ} {U : Set (Fin N → ℂ)} (hU : IsOpen U) {w : Fin N → ℂ} (hw : w ∈ U)
    (hh : ContDiffOn ℝ 2 h U) (hpos : ∀ u ∈ U, 0 < h u)
    (hf : DifferentiableOn ℂ f U) (hf_ne : ∀ u ∈ U, f u ≠ 0) :
    coordFirstChernForm (fun u ↦ ‖f u‖ ^ 2 * h u) w = coordFirstChernForm h w := by
  have hfc : ContDiffOn ℝ 2 f U :=
    (hf.contDiffOn_of_finiteDimensional hU (n := 2)).restrict_scalars ℝ
  have hnorm_cd : ContDiffOn ℝ 2 (fun u ↦ ‖f u‖ ^ 2) U := by
    rw [show (fun u ↦ ‖f u‖ ^ 2) = fun u ↦ (f u).re ^ 2 + (f u).im ^ 2 from
      funext fun u ↦ real_norm_sq_eq (f u)]
    exact ((Complex.reCLM.contDiff.comp_contDiffOn hfc).pow 2).add
      ((Complex.imCLM.contDiff.comp_contDiffOn hfc).pow 2)
  have hnorm_pos : ∀ u ∈ U, 0 < ‖f u‖ ^ 2 :=
    fun u hu ↦ sq_pos_of_pos (norm_pos_iff.mpr (hf_ne u hu))
  rw [coordFirstChernForm_mul hU hw hnorm_cd hh hnorm_pos hpos]
  have hzero : coordFirstChernForm (fun u ↦ ‖f u‖ ^ 2) w = 0 := by
    refine funext fun j ↦ funext fun k ↦ ?_
    simp only [coordFirstChernForm_apply, delBarDel_apply, Matrix.zero_apply]
    rw [sliceWirtingerDerivBar_sliceWirtingerDeriv_log_normSq j k hU hw hf (hf_ne w hw)]
    simp
  rw [hzero, zero_add]

end DolbeaultAndChernForms

section Witnesses

/-- The Fubini–Study Hermitian fiber metric `h_{\mathrm{FS}}(w) = (1 + ‖w_0‖^2)^{-1}` on the
affine chart `Fin 1 → ℂ` of `ℂℙ^1`. -/
@[expose] def fubiniStudyMetric (w : Fin 1 → ℂ) : ℝ :=
  (1 + ‖w 0‖ ^ 2)⁻¹

/-- Function-level unfolding of `Complex.fubiniStudyMetric`. -/
theorem fubiniStudyMetric_def :
    fubiniStudyMetric = fun w : Fin 1 → ℂ ↦ (1 + ‖w 0‖ ^ 2)⁻¹ := rfl

/-- Pointwise evaluation of `Complex.fubiniStudyMetric`. -/
@[simp]
theorem fubiniStudyMetric_apply (w : Fin 1 → ℂ) :
    fubiniStudyMetric w = (1 + ‖w 0‖ ^ 2)⁻¹ := rfl

private theorem planarWirtingerDeriv_neg_log_one_add_normSq (z : ℂ) :
    planarWirtingerDeriv (fun ζ ↦ ((-Real.log (1 + ‖ζ‖ ^ 2) : ℝ) : ℂ)) z =
      -star z / (1 + ‖z‖ ^ 2) := by
  have hpos : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have hfd_norm : HasFDerivAt (fun ζ : ℂ ↦ 1 + ‖ζ‖ ^ 2)
      ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM) z :=
    ((hasFDerivAt_const (1 : ℝ) z).add (hasFDerivAt_norm_sq z)).congr_fderiv (zero_add _)
  have hfd_log : HasFDerivAt (fun ζ : ℂ ↦ -Real.log (1 + ‖ζ‖ ^ 2))
      ((-(1 + ‖z‖ ^ 2)⁻¹) • ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM)) z := by
    have h1 := ((Real.hasDerivAt_log hpos.ne').comp_hasFDerivAt z hfd_norm).neg
    exact h1.congr_fderiv (neg_smul _ _).symm
  have hfd_cplx : HasFDerivAt (fun ζ ↦ ((-Real.log (1 + ‖ζ‖ ^ 2) : ℝ) : ℂ))
      (Complex.ofRealCLM.comp
        ((-(1 + ‖z‖ ^ 2)⁻¹) • ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM))) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hfd_log
  rw [planarWirtingerDeriv_eq_fderiv, hfd_cplx.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, add_apply, reCLM_apply, imCLM_apply,
    one_re, one_im, I_re, I_im, ofRealCLM_apply, smul_eq_mul, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_ofNat]
  rw [div_eq_mul_inv, show (1 + (‖z‖ : ℂ) ^ 2)⁻¹ = (((1 + ‖z‖ ^ 2)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
  apply Complex.ext <;> simp <;> ring

/-- Non-vacuity witness 1a: at `w = 0`, the Fubini–Study first Chern form on `ℂ^1` evaluates to
`(i / (2π)) • 1 ≠ 0`. -/
theorem coordFirstChernForm_fubiniStudyMetric_zero :
    coordFirstChernForm fubiniStudyMetric 0 =
      (Complex.I / (2 * (Real.pi : ℂ))) • (1 : Matrix (Fin 1) (Fin 1) ℂ) ∧
      coordFirstChernForm fubiniStudyMetric 0 ≠ 0 := by
  have hval : coordFirstChernForm fubiniStudyMetric 0 =
      (Complex.I / (2 * (Real.pi : ℂ))) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    refine funext fun j ↦ funext fun k ↦ ?_
    fin_cases j; fin_cases k
    change coordFirstChernForm fubiniStudyMetric 0 0 0 =
      ((Complex.I / (2 * (Real.pi : ℂ))) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0
    rw [coordFirstChernForm_apply, delBarDel_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
    have hinner : (fun u : Fin 1 → ℂ ↦
        sliceWirtingerDeriv 0 (fun v ↦ (Real.log (fubiniStudyMetric v) : ℂ)) u) =
        fun u ↦ -star (u 0) / (1 + (‖u 0‖ : ℂ) ^ 2) := by
      ext u
      have hslice : (fun ζ ↦ (Real.log (fubiniStudyMetric (coordSlice u 0 ζ)) : ℂ)) =
          fun ζ ↦ ((-Real.log (1 + ‖ζ‖ ^ 2) : ℝ) : ℂ) := by
        ext ζ; simp [fubiniStudyMetric_apply, Real.log_inv]
      rw [sliceWirtingerDeriv_apply, hslice, planarWirtingerDeriv_neg_log_one_add_normSq]
    rw [hinner, sliceWirtingerDerivBar_apply]
    have hslice0 : (fun ζ : ℂ ↦ -star (coordSlice (0 : Fin 1 → ℂ) 0 ζ 0) /
        (1 + (‖coordSlice (0 : Fin 1 → ℂ) 0 ζ 0‖ : ℂ) ^ 2)) =
        fun ζ ↦ -star ζ / (1 + (‖ζ‖ : ℂ) ^ 2) := by ext ζ; simp
    rw [hslice0]
    have hden_fd : HasFDerivAt (𝕜 := ℝ) (fun ζ : ℂ ↦ 1 + (‖ζ‖ : ℂ) ^ 2) 0 0 := by
      have hreal0 : HasFDerivAt (𝕜 := ℝ) (fun ζ : ℂ ↦ (1 + ‖ζ‖ ^ 2 : ℝ)) 0 0 :=
        ((hasFDerivAt_const (1 : ℝ) 0).add (hasFDerivAt_norm_sq 0)).congr_fderiv (by simp)
      exact (by ext ζ; push_cast; rfl :
        (fun ζ : ℂ ↦ ((1 + ‖ζ‖ ^ 2 : ℝ) : ℂ)) = fun ζ : ℂ ↦ 1 + (‖ζ‖ : ℂ) ^ 2) ▸
          (Complex.ofRealCLM.hasFDerivAt.comp 0 hreal0).congr_fderiv (by simp)
    have hinv_fd : HasFDerivAt (𝕜 := ℝ) (fun ζ : ℂ ↦ (1 + (‖ζ‖ : ℂ) ^ 2)⁻¹) 0 0 := by
      have hinv0 : HasFDerivAt (𝕜 := ℝ) (fun y : ℂ ↦ y⁻¹) _ (1 + (‖(0 : ℂ)‖ : ℂ) ^ 2) :=
        (hasDerivAt_inv (by simp : (1 + (‖(0 : ℂ)‖ : ℂ) ^ 2) ≠ 0)).restrictScalars ℝ
      exact (hinv0.comp (0 : ℂ) hden_fd).congr_fderiv (by simp)
    have hquo_fd : HasFDerivAt (𝕜 := ℝ) (fun ζ : ℂ ↦ -star ζ / (1 + (‖ζ‖ : ℂ) ^ 2))
        (-Complex.conjCLE.toContinuousLinearMap) 0 :=
      (by ext ζ; rw [div_eq_mul_inv] :
        (fun ζ : ℂ ↦ -star ζ * (1 + (‖ζ‖ : ℂ) ^ 2)⁻¹) =
          fun ζ : ℂ ↦ -star ζ / (1 + (‖ζ‖ : ℂ) ^ 2)) ▸
        ((Complex.conjCLE.hasFDerivAt (x := 0)).neg.mul hinv_fd).congr_fderiv (by simp)
    have hbar : planarWirtingerDerivBar (fun ζ : ℂ ↦ -star ζ / (1 + (‖ζ‖ : ℂ) ^ 2)) 0 = -1 := by
      rw [planarWirtingerDerivBar_eq_fderiv, hquo_fd.fderiv]
      simp only [neg_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply,
        map_one, conj_I, I_mul_I, neg_neg]
      norm_num
    rw [show (0 : Fin 1 → ℂ) 0 = 0 from rfl, hbar]; ring
  refine ⟨hval, ?_⟩
  rw [hval]
  intro hzero
  have h00 := congr_fun (congr_fun hzero 0) 0
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one, Matrix.zero_apply,
    div_eq_zero_iff, Complex.I_ne_zero, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
    Real.pi_ne_zero, or_self] at h00

/-- Non-vacuity witness 1b: gauge invariance of the Fubini–Study first Chern form at `w = 0` under
rescaling `h_{\mathrm{FS}}(w) \mapsto ‖1 + w_0‖^2 h_{\mathrm{FS}}(w)` on `{w | ‖w_0‖ < 1}`. -/
theorem coordFirstChernForm_fubiniStudyMetric_gauge_zero :
    coordFirstChernForm (fun w : Fin 1 → ℂ ↦ ‖1 + w 0‖ ^ 2 * fubiniStudyMetric w) 0 =
      coordFirstChernForm fubiniStudyMetric 0 := by
  let U : Set (Fin 1 → ℂ) := {w | ‖w 0‖ < 1}
  have hU : IsOpen U := isOpen_lt (continuous_norm.comp (continuous_apply 0)) continuous_const
  have hw : (0 : Fin 1 → ℂ) ∈ U := by simp [U]
  have hden_cd : ContDiffOn ℝ 2 (fun w : Fin 1 → ℂ ↦ 1 + ‖w 0‖ ^ 2) U := by
    rw [show (fun w : Fin 1 → ℂ ↦ 1 + ‖w 0‖ ^ 2) =
      fun w : Fin 1 → ℂ ↦ 1 + ((w 0).re ^ 2 + (w 0).im ^ 2) from
      funext fun w ↦ by rw [real_norm_sq_eq]]
    have h0 : ContDiff ℝ 2 (fun w : Fin 1 → ℂ ↦ w 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℂ) 0).contDiff
    exact (contDiff_const.add (((Complex.reCLM.contDiff.comp h0).pow 2).add
      ((Complex.imCLM.contDiff.comp h0).pow 2))).contDiffOn
  have hh : ContDiffOn ℝ 2 fubiniStudyMetric U := hden_cd.inv fun w _ ↦ by positivity
  have hpos : ∀ w ∈ U, 0 < fubiniStudyMetric w := fun w _ ↦ by
    rw [fubiniStudyMetric_apply]; positivity
  have hf : DifferentiableOn ℂ (fun w : Fin 1 → ℂ ↦ 1 + w 0) U :=
    ((differentiable_const (1 : ℂ)).add
      (ContinuousLinearMap.proj (R := ℂ) (φ :=
        fun _ : Fin 1 ↦ ℂ) 0).differentiable).differentiableOn
  have hf_ne : ∀ w ∈ U, (1 + w 0 : ℂ) ≠ 0 := by
    intro w hwU hzero
    have hw0 : w 0 = -1 := eq_neg_of_add_eq_zero_right hzero
    have hlt : ‖w 0‖ < 1 := hwU
    rw [hw0, norm_neg, norm_one] at hlt
    exact lt_irrefl 1 hlt
  exact coordFirstChernForm_gauge_invariant hU hw hh hpos hf hf_ne

/-- The Gaussian exponential Hermitian metric `h(w) = \exp(-‖w_0‖^2 - ‖w_1‖^2)` on `ℂ^2`. -/
@[expose] def expProdMetric (w : Fin 2 → ℂ) : ℝ :=
  Real.exp (-‖w 0‖ ^ 2 - ‖w 1‖ ^ 2)

/-- Function-level unfolding of `Complex.expProdMetric`. -/
theorem expProdMetric_def :
    expProdMetric = fun w : Fin 2 → ℂ ↦ Real.exp (-‖w 0‖ ^ 2 - ‖w 1‖ ^ 2) := rfl

/-- Pointwise evaluation of `Complex.expProdMetric`. -/
@[simp]
theorem expProdMetric_apply (w : Fin 2 → ℂ) :
    expProdMetric w = Real.exp (-‖w 0‖ ^ 2 - ‖w 1‖ ^ 2) := rfl

private theorem differentiable_neg_ofReal_normSq :
    Differentiable ℝ (fun ζ : ℂ ↦ -((‖ζ‖ ^ 2 : ℝ) : ℂ)) := by
  rw [show (fun ζ : ℂ ↦ -((‖ζ‖ ^ 2 : ℝ) : ℂ)) =
    fun ζ : ℂ ↦ -((ζ.re ^ 2 + ζ.im ^ 2 : ℝ) : ℂ) from
    funext fun ζ ↦ by rw [real_norm_sq_eq]]
  exact (Complex.ofRealCLM.differentiable.comp
    ((Complex.reCLM.differentiable.pow 2).add (Complex.imCLM.differentiable.pow 2))).neg

private theorem planarWirtingerDeriv_normSq (z : ℂ) :
    planarWirtingerDeriv (fun ζ ↦ ((‖ζ‖ ^ 2 : ℝ) : ℂ)) z = star z := by
  have hfd_cplx : HasFDerivAt (fun ζ ↦ ((‖ζ‖ ^ 2 : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z (hasFDerivAt_norm_sq z)
  rw [planarWirtingerDeriv_eq_fderiv, hfd_cplx.fderiv]
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, reCLM_apply, imCLM_apply,
    one_re, one_im, I_re, I_im, ofRealCLM_apply, Complex.star_def]
  apply Complex.ext <;> simp

/-- Non-vacuity witness 2: `\log h(w) = -‖w_0‖^2 - ‖w_1‖^2` is a global coordinate Kähler
potential on `ℂ^2` for the Euclidean identity metric `g = I_2`, and
`c_1(L, h)(w) = (1 / π) • ω_{I_2}(w)` everywhere on `ℂ^2`. -/
theorem expProdMetric_kahlerPotential_and_chernForm :
    IsCoordKahlerPotential (fun w ↦ Real.log (expProdMetric w))
      (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) Set.univ ∧
      ∀ w : Fin 2 → ℂ,
        coordFirstChernForm expProdMetric w =
          (1 / (Real.pi : ℂ)) • kahlerTwoForm (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) w := by
  have hpot : IsCoordKahlerPotential (fun w ↦ Real.log (expProdMetric w))
      (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) Set.univ := by
    intro w _ j k
    have hfirst : ∀ u : Fin 2 → ℂ,
        sliceWirtingerDeriv j (fun v ↦ (Real.log (expProdMetric v) : ℂ)) u = -star (u j) := by
      intro u
      rw [sliceWirtingerDeriv_apply]
      fin_cases j
      · change planarWirtingerDeriv
          (fun ζ ↦ (Real.log (expProdMetric (coordSlice u 0 ζ)) : ℂ)) (u 0) = -star (u 0)
        have hslice : (fun ζ ↦ (Real.log (expProdMetric (coordSlice u 0 ζ)) : ℂ)) =
            fun ζ ↦ -((‖ζ‖ ^ 2 : ℝ) : ℂ) + (-((‖u 1‖ ^ 2 : ℝ) : ℂ)) := by
          ext ζ
          simp [expProdMetric_apply, Real.log_exp, sub_eq_add_neg]
        rw [hslice, planarWirtingerDeriv_add
          (differentiable_neg_ofReal_normSq (u 0)) (differentiableAt_const _)]
        rw [planarWirtingerDeriv_neg_fun, planarWirtingerDeriv_normSq, planarWirtingerDeriv_const,
          add_zero]
      · change planarWirtingerDeriv
          (fun ζ ↦ (Real.log (expProdMetric (coordSlice u 1 ζ)) : ℂ)) (u 1) = -star (u 1)
        have hslice : (fun ζ ↦ (Real.log (expProdMetric (coordSlice u 1 ζ)) : ℂ)) =
            fun ζ ↦ (-((‖u 0‖ ^ 2 : ℝ) : ℂ)) + (-((‖ζ‖ ^ 2 : ℝ) : ℂ)) := by
          ext ζ
          simp [expProdMetric_apply, Real.log_exp, sub_eq_add_neg]
        rw [hslice, planarWirtingerDeriv_add
          (differentiableAt_const _) (differentiable_neg_ofReal_normSq (u 1))]
        rw [planarWirtingerDeriv_const, zero_add, planarWirtingerDeriv_neg_fun,
          planarWirtingerDeriv_normSq]
    have hinner : (fun u ↦ sliceWirtingerDeriv j (fun v ↦ (Real.log (expProdMetric v) : ℂ)) u) =
        fun u ↦ -star (u j) := funext hfirst
    rw [hinner, sliceWirtingerDerivBar_apply]
    by_cases hjk : j = k
    · subst hjk
      have hslice : (fun ζ : ℂ ↦ -star (coordSlice w j ζ j)) = fun ζ ↦ -conj ζ := by
        ext ζ
        simp
      rw [hslice, planarWirtingerDerivBar_neg_fun, planarWirtingerDerivBar_conj]
      simp
    · have hslice : (fun ζ : ℂ ↦ -star (coordSlice w k ζ j)) = fun _ ↦ -star (w j) := by
        ext ζ
        rw [coordSlice_apply_ne w hjk]
      rw [hslice, planarWirtingerDerivBar_const]
      simp [Matrix.one_apply_ne hjk]
  exact ⟨hpot, fun w ↦ coordFirstChernForm_eq_of_isCoordKahlerPotential hpot (Set.mem_univ w)⟩

end Witnesses

end Complex

end
