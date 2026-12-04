/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_1P4.RemovableSingularity
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Order-`m` Differentiability and Grothendieck–Schwartz Weak-to-Strong Differentiability

This module develops higher-order (`C^m`) vector-valued differentiability and local Lipschitz
regularity for functions `f : (Fin d → 𝕜) → E` valued in a Hausdorff locally convex topological
`ℂ`-vector space `E` (with `𝕜 ∈ {ℝ, ℂ}`), together with the Grothendieck–Schwartz
weak-to-strong differentiability theorem in quasi-complete locally convex spaces:

* **Order-`0` differentiability (`IsLocallyLipschitzLCSOn`)**: for every compact `K ⊆ Ω` there
  exists a von Neumann bounded subset `A ⊆ E` over `ℂ` such that `f x - f y ∈ ‖x - y‖ • A` for all
  `x, y ∈ K`.
* **Partial derivatives (`HasLCSPartialDerivAt`, `lcsPartialDeriv`)**: coordinate-direction
  limits `h⁻¹ • (f (x + h • e_j) - f x) → ∂_j f(x)` along `𝓝[≠] 0`.
* **Order-`m` differentiability (`IsLCSContDiffOn`)**: recursive `C^m` regularity on an open set
  `Ω ⊆ (Fin d → 𝕜)`: `m = 0` is local Lipschitz continuity into bounded sets; `m + 1` requires
  every partial derivative `∂_j f` to exist on `Ω` and be `IsLCSContDiffOn 𝕜 m`.
* **Weak order-`m` differentiability (`IsWeaklyContDiffOnPi`)**: `φ ∘ f` is `ContDiffOn 𝕜 m` on
  `Ω` for every `φ : StrongDual ℂ E`.
* **Grothendieck–Schwartz theorems**:
  - `grothendieck_schwartz_dim_one`: weakly `C²` into quasi-complete `E` implies strong
    differentiability with continuous weakly `C¹` derivative.
  - `grothendieck_schwartz_holomorphic`: weakly `ℂ`-differentiable into quasi-complete `E` implies
    strong `ℂ`-differentiability with weakly holomorphic derivative.
  - `grothendieck_schwartz_weak_to_strong`: weakly `C^(m+1)` on an open `Ω ⊆ (Fin d → 𝕜)` into
    quasi-complete `E` implies `IsLCSContDiffOn 𝕜 m`.
  - `grothendieck_schwartz_smooth`: weakly `C^∞` into quasi-complete `E` implies strongly `C^∞`.

## Main declarations

* `LocallyConvex.IsLocallyLipschitzLCSOn`, `LocallyConvex.IsLocallyLipschitzLCSOn.continuousOn`,
  `LocallyConvex.isLocallyLipschitzLCSOn_of_weaklyContDiffOn`
* `LocallyConvex.stdBasisVec`, `LocallyConvex.HasLCSPartialDerivAt`,
  `LocallyConvex.lcsPartialDeriv`
* `LocallyConvex.IsLCSContDiffOn`, `LocallyConvex.IsLCSContDiffOn.continuousOn`,
  `LocallyConvex.IsWeaklyContDiffOnPi`
* `LocallyConvex.grothendieck_schwartz_dim_one`, `LocallyConvex.grothendieck_schwartz_holomorphic`
* `LocallyConvex.grothendieck_schwartz_partialDeriv`,
  `LocallyConvex.grothendieck_schwartz_weak_to_strong`,
  `LocallyConvex.grothendieck_schwartz_smooth`,
  `LocallyConvex.grothendieck_schwartz_smooth_witness_fin2`

## Source correspondence

Corresponds to Definition C.5.1.23 (order-`m` differentiability) and the Grothendieck–Schwartz
weak-to-strong differentiability criterion in Section C.5.1.
-/

@[expose] public section

open Filter MeasureTheory Set Topology Bornology
open scoped ComplexOrder Pointwise Topology ContDiff

namespace LocallyConvex

/-! ### Higher-dimensional weak regularity and local Lipschitz continuity -/

/-- `IsLocallyLipschitzLCSOn 𝕜 f Ω` (order-`0` differentiability in Definition C.5.1.23):
for every compact subset `K ⊆ Ω`, there is a von Neumann bounded subset `A ⊆ E` over `ℂ` such that
`f x - f y ∈ ‖x - y‖ • A` for all `x, y ∈ K`. -/
def IsLocallyLipschitzLCSOn (𝕜 : Type*) {E : Type*} {d : ℕ} [RCLike 𝕜]
    [AddCommGroup E] [Module ℂ E] [Module ℝ E] [TopologicalSpace E]
    (f : (Fin d → 𝕜) → E) (Ω : Set (Fin d → 𝕜)) : Prop :=
  ∀ K : Set (Fin d → 𝕜), IsCompact K → K ⊆ Ω →
    ∃ A : Set E, IsVonNBounded ℂ A ∧ ∀ x ∈ K, ∀ y ∈ K, f x - f y ∈ ‖x - y‖ • A

/-- The `j`-th standard basis vector `e_j : Fin d → 𝕜` (equal to `1` at `j` and `0` elsewhere). -/
def stdBasisVec (𝕜 : Type*) {d : ℕ} [Semiring 𝕜] (j : Fin d) : Fin d → 𝕜 :=
  Pi.single j (1 : 𝕜)

section MultiDimDefs

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

/-- Definitional unfolding of `IsLocallyLipschitzLCSOn`. -/
theorem isLocallyLipschitzLCSOn_def {d : ℕ} [Module ℝ E]
    (f : (Fin d → 𝕜) → E) (Ω : Set (Fin d → 𝕜)) :
    IsLocallyLipschitzLCSOn 𝕜 f Ω =
      (∀ K : Set (Fin d → 𝕜), IsCompact K → K ⊆ Ω →
        ∃ A : Set E, IsVonNBounded ℂ A ∧ ∀ x ∈ K, ∀ y ∈ K, f x - f y ∈ ‖x - y‖ • A) := rfl

/-- Characterization of `IsLocallyLipschitzLCSOn`. -/
@[simp, grind =] theorem isLocallyLipschitzLCSOn_iff {d : ℕ} [Module ℝ E]
    {f : (Fin d → 𝕜) → E} {Ω : Set (Fin d → 𝕜)} :
    IsLocallyLipschitzLCSOn 𝕜 f Ω ↔
      ∀ K : Set (Fin d → 𝕜), IsCompact K → K ⊆ Ω →
        ∃ A : Set E, IsVonNBounded ℂ A ∧ ∀ x ∈ K, ∀ y ∈ K, f x - f y ∈ ‖x - y‖ • A := Iff.rfl

/-- Every locally Lipschitz map into a locally convex space is continuous on an open set `Ω`. -/
theorem IsLocallyLipschitzLCSOn.continuousOn {d : ℕ} [Module ℝ E] [IsScalarTower ℝ ℂ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    {f : (Fin d → 𝕜) → E} {Ω : Set (Fin d → 𝕜)} (hΩ : IsOpen Ω)
    (hf : IsLocallyLipschitzLCSOn 𝕜 f Ω) : ContinuousOn f Ω := by
  intro x₀ hx₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  have hcb : Metric.closedBall x₀ (r / 2) ⊆ Ω :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  obtain ⟨A, hA_bdd, hA_lip⟩ := hf (Metric.closedBall x₀ (r / 2)) (isCompact_closedBall _ _) hcb
  have hA_bddR : IsVonNBounded ℝ (insert (0 : E) A) :=
    (hA_bdd.insert 0).restrict_scalars ℝ
  have hcontAt : ContinuousAt f x₀ := by
    rw [ContinuousAt]
    have hsub : Tendsto (fun x ↦ f x - f x₀) (𝓝 x₀) (𝓝 (0 : E)) := by
      have h0 : Tendsto (fun x ↦ ‖x - x₀‖) (𝓝 x₀) (𝓝 (0 : ℝ)) := by
        simpa [sub_self] using (continuous_sub_right x₀).norm.tendsto x₀
      classical
      let b : (Fin d → 𝕜) → E := fun x ↦
        if h : x ∈ Metric.closedBall x₀ (r / 2) then
          Classical.choose (hA_lip x h x₀ (Metric.mem_closedBall_self (half_pos hr).le))
        else 0
      have hb_mem : ∀ x, b x ∈ insert (0 : E) A := fun x ↦ by
        by_cases h : x ∈ Metric.closedBall x₀ (r / 2)
        · simp only [b, dite_eq_left h]
          exact mem_insert_of_mem 0
            (Classical.choose_spec
              (hA_lip x h x₀ (Metric.mem_closedBall_self (half_pos hr).le))).1
        · simp only [b, dite_eq_right h]; exact mem_insert 0 A
      have hsmul := hA_bddR.smul_tendsto_zero (Eventually.of_forall hb_mem) h0
      refine hsmul.congr' ?_
      filter_upwards [Metric.closedBall_mem_nhds x₀ (half_pos hr)] with x hx
      change ‖x - x₀‖ • b x = f x - f x₀
      simp only [b, dite_eq_left hx]
      exact (Classical.choose_spec
        (hA_lip x hx x₀ (Metric.mem_closedBall_self (half_pos hr).le))).2
    simpa [sub_add_cancel] using hsub.add (tendsto_const_nhds (x := f x₀))
  exact hcontAt.continuousWithinAt

/-- Evaluation of `stdBasisVec`. -/
@[simp, grind =] theorem stdBasisVec_apply {d : ℕ} (j i : Fin d) :
    stdBasisVec 𝕜 j i = if i = j then 1 else 0 := by
  simp [stdBasisVec, Pi.single_apply]

end MultiDimDefs

/-- `HasLCSPartialDerivAt 𝕜 j f v x` asserts that the `j`-th coordinate partial derivative of
`f : (Fin d → 𝕜) → E` at `x` exists in `E` and equals `v`. -/
def HasLCSPartialDerivAt (𝕜 : Type*) {E : Type*} {d : ℕ} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    (j : Fin d) (f : (Fin d → 𝕜) → E) (v : E) (x : Fin d → 𝕜) : Prop :=
  HasLCSDerivAt 𝕜 (fun t : 𝕜 ↦ f (x + t • stdBasisVec 𝕜 j)) v 0

/-- The `j`-th partial derivative `lcsPartialDeriv 𝕜 j f x`, defined via classical limit selection
(returning `0` when the limit does not exist). -/
noncomputable def lcsPartialDeriv (𝕜 : Type*) {E : Type*} {d : ℕ} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    (j : Fin d) (f : (Fin d → 𝕜) → E) (x : Fin d → 𝕜) : E :=
  by
    classical
    exact if h : ∃ v : E, HasLCSPartialDerivAt 𝕜 j f v x then Classical.choose h else 0

/-- Order-`m` differentiability `IsLCSContDiffOn 𝕜 m f Ω` (Definition C.5.1.23):
- For `m = 0`: `f` is locally Lipschitz into von Neumann bounded sets (`IsLocallyLipschitzLCSOn`).
- For `m + 1`: `f` is locally Lipschitz, every partial derivative `∂_j f` exists at every point of
  `Ω`, and each `lcsPartialDeriv 𝕜 j f` is `IsLCSContDiffOn 𝕜 m` on `Ω`. -/
def IsLCSContDiffOn (𝕜 : Type*) {E : Type*} {d : ℕ} [RCLike 𝕜]
    [AddCommGroup E] [Module ℂ E] [Module ℝ E] [Module 𝕜 E] [TopologicalSpace E] :
    ℕ → ((Fin d → 𝕜) → E) → Set (Fin d → 𝕜) → Prop
  | 0, f, Ω => IsLocallyLipschitzLCSOn 𝕜 f Ω
  | m + 1, f, Ω =>
      IsLocallyLipschitzLCSOn 𝕜 f Ω ∧
      ∀ j : Fin d,
        (∀ x ∈ Ω, ∃ v : E, HasLCSPartialDerivAt 𝕜 j f v x) ∧
        IsLCSContDiffOn 𝕜 m (lcsPartialDeriv 𝕜 j f) Ω

section MultiDimPartial

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- Definitional unfolding of `HasLCSPartialDerivAt`. -/
theorem hasLCSPartialDerivAt_def {d : ℕ} (j : Fin d) (f : (Fin d → 𝕜) → E)
    (v : E) (x : Fin d → 𝕜) :
    HasLCSPartialDerivAt 𝕜 j f v x =
      HasLCSDerivAt 𝕜 (fun t : 𝕜 ↦ f (x + t • stdBasisVec 𝕜 j)) v 0 := rfl

/-- Characterization of `HasLCSPartialDerivAt`. -/
@[simp, grind =] theorem hasLCSPartialDerivAt_iff {d : ℕ} {j : Fin d} {f : (Fin d → 𝕜) → E}
    {v : E} {x : Fin d → 𝕜} :
    HasLCSPartialDerivAt 𝕜 j f v x ↔
      Tendsto (fun h : 𝕜 ↦ h⁻¹ • (f (x + h • stdBasisVec 𝕜 j) - f x)) (𝓝[≠] 0) (𝓝 v) := by
  simp [HasLCSPartialDerivAt, hasLCSDerivAt_iff]

/-- Uniqueness of the `j`-th partial derivative in a Hausdorff space. -/
theorem HasLCSPartialDerivAt.unique [T2Space E] {d : ℕ} {j : Fin d} {f : (Fin d → 𝕜) → E}
    {v₁ v₂ : E} {x : Fin d → 𝕜}
    (h₁ : HasLCSPartialDerivAt 𝕜 j f v₁ x) (h₂ : HasLCSPartialDerivAt 𝕜 j f v₂ x) :
    v₁ = v₂ :=
  HasLCSDerivAt.unique h₁ h₂

/-- Specification of `lcsPartialDeriv`: whenever `HasLCSPartialDerivAt 𝕜 j f v x` holds in a
Hausdorff space, `lcsPartialDeriv 𝕜 j f x = v`. -/
theorem HasLCSPartialDerivAt.lcsPartialDeriv_eq [T2Space E] {d : ℕ} {j : Fin d}
    {f : (Fin d → 𝕜) → E} {v : E} {x : Fin d → 𝕜} (h : HasLCSPartialDerivAt 𝕜 j f v x) :
    lcsPartialDeriv 𝕜 j f x = v := by
  classical
  have hex : ∃ w : E, HasLCSPartialDerivAt 𝕜 j f w x := ⟨v, h⟩
  simp only [lcsPartialDeriv, dite_eq_left hex]
  exact (Classical.choose_spec hex).unique h

/-- Order-`0` unfolding of `IsLCSContDiffOn`. -/
@[simp] theorem isLCSContDiffOn_zero {d : ℕ} [Module ℂ E] [Module ℝ E]
    (f : (Fin d → 𝕜) → E) (Ω : Set (Fin d → 𝕜)) :
    IsLCSContDiffOn 𝕜 0 f Ω ↔ IsLocallyLipschitzLCSOn 𝕜 f Ω := Iff.rfl

/-- Successor unfolding of `IsLCSContDiffOn`. -/
@[simp] theorem isLCSContDiffOn_succ {d : ℕ} [Module ℂ E] [Module ℝ E]
    (m : ℕ) (f : (Fin d → 𝕜) → E) (Ω : Set (Fin d → 𝕜)) :
    IsLCSContDiffOn 𝕜 (m + 1) f Ω ↔
      IsLocallyLipschitzLCSOn 𝕜 f Ω ∧
      ∀ j : Fin d,
        (∀ x ∈ Ω, ∃ v : E, HasLCSPartialDerivAt 𝕜 j f v x) ∧
        IsLCSContDiffOn 𝕜 m (lcsPartialDeriv 𝕜 j f) Ω := Iff.rfl

/-- Every `IsLCSContDiffOn 𝕜 m` function is locally Lipschitz. -/
theorem IsLCSContDiffOn.isLocallyLipschitzLCSOn {d : ℕ} [Module ℂ E] [Module ℝ E]
    {m : ℕ} {f : (Fin d → 𝕜) → E} {Ω : Set (Fin d → 𝕜)}
    (hf : IsLCSContDiffOn 𝕜 m f Ω) : IsLocallyLipschitzLCSOn 𝕜 f Ω := by
  cases m with
  | zero => exact hf
  | succ _ => exact hf.1

/-- Every `IsLCSContDiffOn 𝕜 m` function on an open set `Ω` is continuous on `Ω`. -/
theorem IsLCSContDiffOn.continuousOn {d : ℕ} [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    {m : ℕ} {f : (Fin d → 𝕜) → E} {Ω : Set (Fin d → 𝕜)} (hΩ : IsOpen Ω)
    (hf : IsLCSContDiffOn 𝕜 m f Ω) : ContinuousOn f Ω :=
  hf.isLocallyLipschitzLCSOn.continuousOn hΩ

end MultiDimPartial

/-- Weak `C^n` regularity for functions of `d` variables `f : (Fin d → 𝕜) → E`. -/
def IsWeaklyContDiffOnPi (𝕜 : Type*) {E : Type*} {d : ℕ} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (n : WithTop ℕ∞) (f : (Fin d → 𝕜) → E) (Ω : Set (Fin d → 𝕜)) : Prop :=
  ∀ φ : StrongDual ℂ E, ContDiffOn 𝕜 n (fun x ↦ φ (f x)) Ω

section WeakMultiDim

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ] [AddCommGroup E] [Module ℂ E]
  [TopologicalSpace E]

/-- Characterization of `IsWeaklyContDiffOnPi`. -/
@[simp, grind =] theorem isWeaklyContDiffOnPi_iff {d : ℕ} {n : WithTop ℕ∞}
    {f : (Fin d → 𝕜) → E} {Ω : Set (Fin d → 𝕜)} :
    IsWeaklyContDiffOnPi 𝕜 n f Ω ↔
      ∀ φ : StrongDual ℂ E, ContDiffOn 𝕜 n (fun x ↦ φ (f x)) Ω := Iff.rfl

end WeakMultiDim

/-! ### Scalar difference-quotient regularity helper -/

section ScalarDiffQuot

variable {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]

omit [NormedAlgebra 𝕜 ℂ] in
private theorem hasDerivAt_ofReal_rclike (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s : 𝕜)) (1 : 𝕜) t := by
  simpa using (RCLike.ofRealCLM (K := 𝕜)).hasDerivAt (x := t)

private theorem algebraMap_ofReal_eq (t : ℝ) :
    algebraMap 𝕜 ℂ (t : 𝕜) = (t : ℂ) := by
  have h : (t : 𝕜) = algebraMap ℝ 𝕜 t := rfl
  rw [h, ← IsScalarTower.algebraMap_apply ℝ 𝕜 ℂ]
  rfl

/-- Scalar key lemma for the Grothendieck–Schwartz proof:
if `g : 𝕜 → ℂ` is `C²` on an open set `Ω` containing `ξ₀`, then the difference-quotient function
`q(ξ) = (algebraMap 𝕜 ℂ (ξ - ξ₀))⁻¹ * (g ξ - g ξ₀)` (defined on `Ω \ {ξ₀}`) extends to a `C¹`
function on `Ω` with value `deriv g ξ₀` at `ξ₀`. -/
private theorem contDiffOn_one_diffQuot_extension {g : 𝕜 → ℂ} {Ω : Set 𝕜} {ξ₀ : 𝕜}
    (hΩ : IsOpen Ω) (hξ₀ : ξ₀ ∈ Ω) (hg : ContDiffOn 𝕜 2 g Ω) :
    ∃ q : 𝕜 → ℂ, ContDiffOn 𝕜 1 q Ω ∧
      q ξ₀ = deriv g ξ₀ ∧
      EqOn (fun ξ ↦ (algebraMap 𝕜 ℂ (ξ - ξ₀))⁻¹ * (g ξ - g ξ₀)) q (Ω \ {ξ₀}) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ ξ₀ hξ₀
  let q : 𝕜 → ℂ := fun ξ ↦
    if ξ = ξ₀ then deriv g ξ₀ else (algebraMap 𝕜 ℂ (ξ - ξ₀))⁻¹ * (g ξ - g ξ₀)
  have hq0 : q ξ₀ = deriv g ξ₀ := ite_eq_left rfl
  have hq_off : EqOn (fun ξ ↦ (algebraMap 𝕜 ℂ (ξ - ξ₀))⁻¹ * (g ξ - g ξ₀)) q (Ω \ {ξ₀}) :=
    fun _ hξ ↦ (ite_eq_right hξ.2).symm
  have hq_away : ContDiffOn 𝕜 1 q (Ω \ {ξ₀}) := by
    have hinv : ContDiffOn 𝕜 1 (fun ξ : 𝕜 ↦ (algebraMap 𝕜 ℂ (ξ - ξ₀))⁻¹) (Ω \ {ξ₀}) := by
      have hmap : ContDiff 𝕜 1 (fun ξ : 𝕜 ↦ algebraMap 𝕜 ℂ (ξ - ξ₀)) :=
        (Algebra.linearMap 𝕜 ℂ).toContinuousLinearMap.contDiff.comp
          (contDiff_id.sub contDiff_const)
      exact hmap.contDiffOn.inv fun ξ hξ h0 ↦
        sub_ne_zero.mpr hξ.2 ((algebraMap 𝕜 ℂ).injective (by simpa using h0))
    have hsub : ContDiffOn 𝕜 1 (fun ξ : 𝕜 ↦ g ξ - g ξ₀) (Ω \ {ξ₀}) :=
      ((hg.mono sdiff_subset).of_le (by norm_num)).sub contDiffOn_const
    exact (hinv.mul hsub).congr fun _ hξ ↦ ite_eq_right hξ.2
  have hq_at : ContDiffAt 𝕜 1 q ξ₀ := by
    have hg1 : ContDiffOn 𝕜 1 (deriv g) Ω := by
      have hfd := hg.fderivWithin hΩ.uniqueDiffOn (m := 1) (by norm_num)
      have heq : EqOn (deriv g) (fun x ↦ fderivWithin 𝕜 g Ω x 1) Ω := fun x hx ↦ by
        dsimp only; rw [fderivWithin_of_isOpen hΩ hx]; rfl
      exact ((ContinuousLinearMap.apply 𝕜 ℂ (1 : 𝕜)).contDiff.comp_contDiffOn hfd).congr heq
    have hcont_g1 : ContinuousOn (deriv g) Ω := hg1.continuousOn
    have hcont_g2 : ContinuousOn (deriv (deriv g)) Ω := by
      have hfd := hg1.continuousOn_fderivWithin hΩ.uniqueDiffOn le_rfl
      have heq : EqOn (deriv (deriv g)) (fun x ↦ fderivWithin 𝕜 (deriv g) Ω x 1) Ω :=
        fun x hx ↦ by dsimp only; rw [fderivWithin_of_isOpen hΩ hx]; rfl
      exact ((ContinuousLinearMap.apply 𝕜 ℂ (1 : 𝕜)).continuous.comp_continuousOn hfd).congr heq
    let dq : 𝕜 → ℂ := fun ξ ↦
      ∫ t in (0 : ℝ)..1, (t : ℂ) * deriv (deriv g) (ξ₀ + (t : 𝕜) * (ξ - ξ₀))
    have hseg_ball : ∀ {ξ : 𝕜}, ξ ∈ Metric.ball ξ₀ r → ∀ t ∈ Icc (0 : ℝ) 1,
        ξ₀ + (t : 𝕜) * (ξ - ξ₀) ∈ Metric.ball ξ₀ r := fun {ξ} hξ t ht ↦ by
      have hcomb : ξ₀ + (t : 𝕜) * (ξ - ξ₀) = (1 - t) • ξ₀ + t • ξ := by
        simp only [RCLike.real_smul_eq_coe_mul]; push_cast; ring
      rw [hcomb]
      exact (convex_ball ξ₀ r) (Metric.mem_ball_self hr) hξ (by linarith [ht.2]) ht.1 (by ring)
    have hq_int : ∀ ξ ∈ Metric.ball ξ₀ r,
        q ξ = ∫ t in (0 : ℝ)..1, deriv g (ξ₀ + (t : 𝕜) * (ξ - ξ₀)) := by
      intro ξ hξ
      by_cases hne : ξ = ξ₀
      · subst hne; simp [q]
      · rw [show q ξ = (algebraMap 𝕜 ℂ (ξ - ξ₀))⁻¹ * (g ξ - g ξ₀) from ite_eq_right hne]
        let γ : ℝ → 𝕜 := fun t ↦ ξ₀ + (t : 𝕜) * (ξ - ξ₀)
        have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (ξ - ξ₀) t := fun t ↦ by
          simpa [γ] using ((hasDerivAt_ofReal_rclike t).mul_const (ξ - ξ₀)).const_add ξ₀
        have hcomp : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (g ∘ γ) (algebraMap 𝕜 ℂ (ξ - ξ₀) * deriv g (γ t)) t := by
          intro t ht
          rw [Set.uIcc_of_le zero_le_one] at ht
          have hmem : γ t ∈ Ω := hball (hseg_ball hξ t ht)
          have hdiff : DifferentiableAt 𝕜 g (γ t) :=
            ((hg (γ t) hmem).differentiableWithinAt (by norm_num)).differentiableAt
              (hΩ.mem_nhds hmem)
          simpa [Algebra.smul_def] using HasDerivAt.scomp t hdiff.hasDerivAt (hγ_deriv t)
        have hcont_int : ContinuousOn (fun t : ℝ ↦ algebraMap 𝕜 ℂ (ξ - ξ₀) * deriv g (γ t))
            (Set.uIcc 0 1) := by
          rw [Set.uIcc_of_le zero_le_one]
          refine continuousOn_const.mul (hcont_g1.comp ?_ fun t ht ↦ hball (hseg_ball hξ t ht))
          exact (continuous_const.add (RCLike.continuous_ofReal.mul continuous_const)).continuousOn
        have hftc :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp hcont_int.intervalIntegrable
        simp only [Function.comp_apply, γ, RCLike.ofReal_zero, zero_mul, add_zero,
          RCLike.ofReal_one, one_mul, add_sub_cancel] at hftc
        rw [intervalIntegral.integral_const_mul] at hftc
        have hneC : algebraMap 𝕜 ℂ (ξ - ξ₀) ≠ 0 := by
          intro h0; exact sub_ne_zero.mpr hne ((algebraMap 𝕜 ℂ).injective (by simpa using h0))
        rw [← hftc, inv_mul_cancel_left₀ hneC]
    have hq_hasDeriv : ∀ ξ ∈ Metric.ball ξ₀ (r / 2), HasDerivAt q (dq ξ) ξ := by
      intro ξ hξ
      have hξ_ball : ξ ∈ Metric.ball ξ₀ r :=
        Metric.ball_subset_ball (half_lt_self hr).le hξ
      rw [hasDerivAt_iff_tendsto_slope]
      have hε : 0 < r / 4 := by linarith
      have hcb34 : Metric.closedBall ξ₀ (3 * r / 4) ⊆ Ω :=
        (Metric.closedBall_subset_ball (by linarith)).trans hball
      have huc : UniformContinuousOn (deriv (deriv g)) (Metric.closedBall ξ₀ (3 * r / 4)) :=
        (isCompact_closedBall ξ₀ (3 * r / 4)).uniformContinuousOn_of_continuous
          (hcont_g2.mono hcb34)
      rw [Metric.tendsto_nhds]
      intro δ hδ
      obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.uniformContinuousOn_iff.mp huc δ hδ
      have hrad : 0 < min (r / 4) η₀ := lt_min hε hη₀_pos
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds ξ hrad), self_mem_nhdsWithin] with
        η hη_ball hη_ne
      have hη_dist_r4 : dist η ξ < r / 4 :=
        lt_of_lt_of_le (Metric.mem_ball.mp hη_ball) (min_le_left _ _)
      have hη_dist_η0 : dist η ξ < η₀ :=
        lt_of_lt_of_le (Metric.mem_ball.mp hη_ball) (min_le_right _ _)
      have hη_in_ball : η ∈ Metric.ball ξ₀ r := by
        rw [Metric.mem_ball] at hξ ⊢
        calc dist η ξ₀ ≤ dist η ξ + dist ξ ξ₀ := dist_triangle η ξ ξ₀
          _ < r / 4 + r / 2 := add_lt_add hη_dist_r4 hξ
          _ < r := by linarith
      have hint_g1 : ∀ ζ ∈ Metric.ball ξ₀ r,
          IntervalIntegrable (fun t : ℝ ↦ deriv g (ξ₀ + (t : 𝕜) * (ζ - ξ₀))) volume 0 1 := by
        intro ζ hζ
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le zero_le_one]
        refine hcont_g1.comp
          (continuous_const.add (RCLike.continuous_ofReal.mul continuous_const)).continuousOn
          fun t ht ↦ hball (hseg_ball hζ t ht)
      have hslope_eq : slope q ξ η =
          ∫ t in (0 : ℝ)..1,
            (algebraMap 𝕜 ℂ (η - ξ))⁻¹ *
              (deriv g (ξ₀ + (t : 𝕜) * (η - ξ₀)) - deriv g (ξ₀ + (t : 𝕜) * (ξ - ξ₀))) := by
        rw [slope_def_module, hq_int η hη_in_ball, hq_int ξ hξ_ball,
          ← intervalIntegral.integral_sub (hint_g1 η hη_in_ball) (hint_g1 ξ hξ_ball),
          ← intervalIntegral.integral_smul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [Algebra.smul_def, map_inv₀]
      have hintA : IntervalIntegrable
          (fun t : ℝ ↦ (algebraMap 𝕜 ℂ (η - ξ))⁻¹ *
            (deriv g (ξ₀ + (t : 𝕜) * (η - ξ₀)) - deriv g (ξ₀ + (t : 𝕜) * (ξ - ξ₀))))
          volume 0 1 :=
        ((hint_g1 η hη_in_ball).sub (hint_g1 ξ hξ_ball)).const_mul _
      have hintB : IntervalIntegrable
          (fun t : ℝ ↦ (t : ℂ) * deriv (deriv g) (ξ₀ + (t : 𝕜) * (ξ - ξ₀))) volume 0 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le zero_le_one]
        exact Complex.continuous_ofReal.continuousOn.mul
          (hcont_g2.comp
            (continuous_const.add (RCLike.continuous_ofReal.mul continuous_const)).continuousOn
            fun t ht ↦ hball (hseg_ball hξ_ball t ht))
      have hdiff_eq : slope q ξ η - dq ξ =
          ∫ t in (0 : ℝ)..1,
            ((algebraMap 𝕜 ℂ (η - ξ))⁻¹ *
                (deriv g (ξ₀ + (t : 𝕜) * (η - ξ₀)) - deriv g (ξ₀ + (t : 𝕜) * (ξ - ξ₀))) -
              (t : ℂ) * deriv (deriv g) (ξ₀ + (t : 𝕜) * (ξ - ξ₀))) := by
        rw [hslope_eq]
        exact (intervalIntegral.integral_sub hintA hintB).symm
      rw [dist_eq_norm, hdiff_eq]
      have hpoint : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
          ‖(algebraMap 𝕜 ℂ (η - ξ))⁻¹ *
              (deriv g (ξ₀ + (t : 𝕜) * (η - ξ₀)) - deriv g (ξ₀ + (t : 𝕜) * (ξ - ξ₀))) -
            (t : ℂ) * deriv (deriv g) (ξ₀ + (t : 𝕜) * (ξ - ξ₀))‖ ≤ δ * t := by
        intro t ht
        have ht0 : 0 ≤ t := ht.1.le
        have ht1 : t ≤ 1 := ht.2
        let p₀ : 𝕜 := ξ₀ + (t : 𝕜) * (ξ - ξ₀)
        let p₁ : 𝕜 := ξ₀ + (t : 𝕜) * (η - ξ₀)
        have hp_diff : p₁ - p₀ = (t : 𝕜) * (η - ξ) := by simp only [p₀, p₁]; ring
        have hseg_cb : ∀ s ∈ Icc (0 : ℝ) 1,
            p₀ + (s : 𝕜) * (p₁ - p₀) ∈ Metric.closedBall ξ₀ (3 * r / 4) := by
          intro s hs
          rw [Metric.mem_closedBall, dist_eq_norm]
          have hrew : p₀ + (s : 𝕜) * (p₁ - p₀) - ξ₀ =
              (t : 𝕜) * ((ξ - ξ₀) + (s : 𝕜) * (η - ξ)) := by
            simp only [p₀, hp_diff]; ring
          rw [hrew, norm_mul, RCLike.norm_ofReal, abs_of_nonneg ht0]
          have hnorm_in : ‖(ξ - ξ₀) + (s : 𝕜) * (η - ξ)‖ ≤ 3 * r / 4 := by
            calc ‖(ξ - ξ₀) + (s : 𝕜) * (η - ξ)‖
                ≤ ‖ξ - ξ₀‖ + ‖(s : 𝕜) * (η - ξ)‖ := norm_add_le _ _
              _ = dist ξ ξ₀ + s * dist η ξ := by
                  rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg hs.1,
                    dist_eq_norm, dist_eq_norm]
              _ ≤ r / 2 + 1 * (r / 4) := by
                  have h1 : dist ξ ξ₀ ≤ r / 2 := (Metric.mem_ball.mp hξ).le
                  have h2 : s * dist η ξ ≤ 1 * (r / 4) :=
                    mul_le_mul hs.2 hη_dist_r4.le dist_nonneg zero_le_one
                  linarith
              _ = 3 * r / 4 := by ring
          calc t * ‖(ξ - ξ₀) + (s : 𝕜) * (η - ξ)‖ ≤ 1 * (3 * r / 4) :=
                mul_le_mul ht1 hnorm_in (norm_nonneg _) zero_le_one
            _ = 3 * r / 4 := one_mul _
        have hftc2 : deriv g p₁ - deriv g p₀ =
            algebraMap 𝕜 ℂ (p₁ - p₀) *
              ∫ s in (0 : ℝ)..1, deriv (deriv g) (p₀ + (s : 𝕜) * (p₁ - p₀)) := by
          let σ : ℝ → 𝕜 := fun s ↦ p₀ + (s : 𝕜) * (p₁ - p₀)
          have hσ_deriv : ∀ s : ℝ, HasDerivAt σ (p₁ - p₀) s := fun s ↦ by
            simpa [σ] using ((hasDerivAt_ofReal_rclike s).mul_const (p₁ - p₀)).const_add p₀
          have hcomp2 : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
              HasDerivAt (deriv g ∘ σ)
                (algebraMap 𝕜 ℂ (p₁ - p₀) * deriv (deriv g) (σ s)) s := by
            intro s hs
            rw [Set.uIcc_of_le zero_le_one] at hs
            have hmem : σ s ∈ Ω := hcb34 (hseg_cb s hs)
            have hdiff2 : DifferentiableAt 𝕜 (deriv g) (σ s) :=
              ((hg1 (σ s) hmem).differentiableWithinAt one_ne_zero).differentiableAt
                (hΩ.mem_nhds hmem)
            simpa [Algebra.smul_def] using HasDerivAt.scomp s hdiff2.hasDerivAt (hσ_deriv s)
          have hcont2 :
              ContinuousOn (fun s : ℝ ↦ algebraMap 𝕜 ℂ (p₁ - p₀) * deriv (deriv g) (σ s))
                (Set.uIcc 0 1) := by
            rw [Set.uIcc_of_le zero_le_one]
            refine continuousOn_const.mul (hcont_g2.comp ?_ fun s hs ↦ hcb34 (hseg_cb s hs))
            exact (continuous_const.add
              (RCLike.continuous_ofReal.mul continuous_const)).continuousOn
          have hres :=
            intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp2 hcont2.intervalIntegrable
          simp only [Function.comp_apply, σ, RCLike.ofReal_zero, zero_mul, add_zero,
            RCLike.ofReal_one, one_mul, add_sub_cancel] at hres
          rw [intervalIntegral.integral_const_mul] at hres
          exact hres.symm
        have hneC : algebraMap 𝕜 ℂ (η - ξ) ≠ 0 := by
          intro h0; exact sub_ne_zero.mpr hη_ne ((algebraMap 𝕜 ℂ).injective (by simpa using h0))
        have halg_t : algebraMap 𝕜 ℂ (p₁ - p₀) = (t : ℂ) * algebraMap 𝕜 ℂ (η - ξ) := by
          rw [hp_diff, map_mul, algebraMap_ofReal_eq]
        have hsimp : (algebraMap 𝕜 ℂ (η - ξ))⁻¹ * (deriv g p₁ - deriv g p₀) -
            (t : ℂ) * deriv (deriv g) p₀ =
            (t : ℂ) * ∫ s in (0 : ℝ)..1,
              (deriv (deriv g) (p₀ + (s : 𝕜) * (p₁ - p₀)) - deriv (deriv g) p₀) := by
          rw [hftc2, halg_t]
          set Ival := ∫ s in (0 : ℝ)..1, deriv (deriv g) (p₀ + (s : 𝕜) * (p₁ - p₀))
          have hmul : (algebraMap 𝕜 ℂ (η - ξ))⁻¹ *
              ((t : ℂ) * algebraMap 𝕜 ℂ (η - ξ) * Ival) = (t : ℂ) * Ival := by
            calc (algebraMap 𝕜 ℂ (η - ξ))⁻¹ * ((t : ℂ) * algebraMap 𝕜 ℂ (η - ξ) * Ival)
                = ((algebraMap 𝕜 ℂ (η - ξ))⁻¹ * algebraMap 𝕜 ℂ (η - ξ)) * ((t : ℂ) * Ival) := by
                  ring
              _ = (t : ℂ) * Ival := by rw [inv_mul_cancel₀ hneC, one_mul]
          rw [hmul, ← mul_sub]
          congr 1
          have hint_s : IntervalIntegrable
              (fun s : ℝ ↦ deriv (deriv g) (p₀ + (s : 𝕜) * (p₁ - p₀))) volume 0 1 := by
            refine ContinuousOn.intervalIntegrable ?_
            rw [Set.uIcc_of_le zero_le_one]
            refine hcont_g2.comp ?_ fun s hs ↦ hcb34 (hseg_cb s hs)
            exact (continuous_const.add
              (RCLike.continuous_ofReal.mul continuous_const)).continuousOn
          rw [intervalIntegral.integral_sub hint_s intervalIntegrable_const]
          simp [Ival]
        change ‖(algebraMap 𝕜 ℂ (η - ξ))⁻¹ * (deriv g p₁ - deriv g p₀) -
            (t : ℂ) * deriv (deriv g) p₀‖ ≤ δ * t
        rw [hsimp, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
        have hs_bound : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
            ‖deriv (deriv g) (p₀ + (s : 𝕜) * (p₁ - p₀)) - deriv (deriv g) p₀‖ ≤ δ := by
          intro s hs
          rw [Set.uIoc_of_le zero_le_one] at hs
          have hdist_s : dist (p₀ + (s : 𝕜) * (p₁ - p₀)) p₀ < η₀ := by
            rw [dist_eq_norm, add_sub_cancel_left, hp_diff, norm_mul, norm_mul,
              RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_nonneg hs.1.le, abs_of_nonneg ht0]
            calc s * (t * ‖η - ξ‖) ≤ 1 * (1 * ‖η - ξ‖) := by
                  have h1 : t * ‖η - ξ‖ ≤ 1 * ‖η - ξ‖ :=
                    mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
                  exact mul_le_mul hs.2 h1 (by positivity) zero_le_one
              _ = dist η ξ := by rw [one_mul, one_mul, dist_eq_norm]
              _ < η₀ := hη_dist_η0
          have h1 := hη₀ (p₀ + (s : 𝕜) * (p₁ - p₀)) (hseg_cb s ⟨hs.1.le, hs.2⟩)
            p₀ (by simpa using hseg_cb 0 ⟨le_rfl, zero_le_one⟩) hdist_s
          rw [dist_eq_norm] at h1
          exact h1.le
        have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const hs_bound
        simp only [sub_zero, abs_one, mul_one] at hint_norm
        have hmul_le := mul_le_mul_of_nonneg_left hint_norm ht0
        linarith
      have hIntNorm :
          ‖∫ t in (0 : ℝ)..1,
            ((algebraMap 𝕜 ℂ (η - ξ))⁻¹ *
                (deriv g (ξ₀ + (t : 𝕜) * (η - ξ₀)) - deriv g (ξ₀ + (t : 𝕜) * (ξ - ξ₀))) -
              (t : ℂ) * deriv (deriv g) (ξ₀ + (t : 𝕜) * (ξ - ξ₀)))‖ ≤
            ∫ t in (0 : ℝ)..1, δ * t :=
        intervalIntegral.norm_integral_le_of_norm_le zero_le_one
          (ae_of_all _ hpoint)
          (continuous_const.mul continuous_id).continuousOn.intervalIntegrable
      have hval : ∫ t in (0 : ℝ)..1, δ * t = δ / 2 := by
        rw [intervalIntegral.integral_const_mul, integral_id]
        ring
      rw [hval] at hIntNorm
      linarith
    have hdq_cont : ContinuousOn dq (Metric.ball ξ₀ (r / 2)) := by
      have hcb12 : Metric.closedBall ξ₀ (r / 2) ⊆ Ω :=
        (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
      have huc : UniformContinuousOn (deriv (deriv g)) (Metric.closedBall ξ₀ (r / 2)) :=
        (isCompact_closedBall ξ₀ (r / 2)).uniformContinuousOn_of_continuous (hcont_g2.mono hcb12)
      intro ξ hξ
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
      refine ⟨δ, hδ_pos, fun η hη hdist ↦ ?_⟩
      rw [dist_eq_norm]
      have hsub_int : dq η - dq ξ =
          ∫ t in (0 : ℝ)..1,
            (t : ℂ) * (deriv (deriv g) (ξ₀ + (t : 𝕜) * (η - ξ₀)) -
              deriv (deriv g) (ξ₀ + (t : 𝕜) * (ξ - ξ₀))) := by
        have hint : ∀ ζ ∈ Metric.ball ξ₀ (r / 2),
            IntervalIntegrable
              (fun t : ℝ ↦ (t : ℂ) * deriv (deriv g) (ξ₀ + (t : 𝕜) * (ζ - ξ₀)))
              volume 0 1 := fun ζ hζ ↦ by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le zero_le_one]
          refine Complex.continuous_ofReal.continuousOn.mul (hcont_g2.comp ?_ ?_)
          · exact (continuous_const.add
              (RCLike.continuous_ofReal.mul continuous_const)).continuousOn
          · intro t ht
            exact hball (hseg_ball (Metric.ball_subset_ball (half_lt_self hr).le hζ) t ht)
        rw [← intervalIntegral.integral_sub (hint η hη) (hint ξ hξ)]
        exact intervalIntegral.integral_congr fun t _ ↦ by ring
      rw [hsub_int]
      have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
          ‖(t : ℂ) * (deriv (deriv g) (ξ₀ + (t : 𝕜) * (η - ξ₀)) -
            deriv (deriv g) (ξ₀ + (t : 𝕜) * (ξ - ξ₀)))‖ ≤ ε * t := by
        intro t ht
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
        have hmem1 : ξ₀ + (t : 𝕜) * (η - ξ₀) ∈ Metric.closedBall ξ₀ (r / 2) := by
          have hcomb : ξ₀ + (t : 𝕜) * (η - ξ₀) = (1 - t) • ξ₀ + t • η := by
            simp only [RCLike.real_smul_eq_coe_mul]; push_cast; ring
          exact Metric.ball_subset_closedBall
            (hcomb ▸ (convex_ball ξ₀ (r / 2)) (Metric.mem_ball_self (half_pos hr)) hη
              (by linarith [ht.2]) ht.1.le (by ring))
        have hmem2 : ξ₀ + (t : 𝕜) * (ξ - ξ₀) ∈ Metric.closedBall ξ₀ (r / 2) := by
          have hcomb : ξ₀ + (t : 𝕜) * (ξ - ξ₀) = (1 - t) • ξ₀ + t • ξ := by
            simp only [RCLike.real_smul_eq_coe_mul]; push_cast; ring
          exact Metric.ball_subset_closedBall
            (hcomb ▸ (convex_ball ξ₀ (r / 2)) (Metric.mem_ball_self (half_pos hr)) hξ
              (by linarith [ht.2]) ht.1.le (by ring))
        have hd_t : dist (ξ₀ + (t : 𝕜) * (η - ξ₀)) (ξ₀ + (t : 𝕜) * (ξ - ξ₀)) < δ := by
          rw [dist_eq_norm]
          have hrew : ξ₀ + (t : 𝕜) * (η - ξ₀) - (ξ₀ + (t : 𝕜) * (ξ - ξ₀)) =
              (t : 𝕜) * (η - ξ) := by ring
          rw [hrew, norm_mul, RCLike.norm_ofReal, abs_of_nonneg ht.1.le]
          calc t * ‖η - ξ‖ ≤ 1 * ‖η - ξ‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
            _ = dist η ξ := by rw [one_mul, dist_eq_norm]
            _ < δ := hdist
        have hle := (hδ _ hmem1 _ hmem2 hd_t).le
        rw [dist_eq_norm] at hle
        nlinarith [ht.1]
      have hIntNorm :
          ‖∫ t in (0 : ℝ)..1,
            (t : ℂ) * (deriv (deriv g) (ξ₀ + (t : 𝕜) * (η - ξ₀)) -
              deriv (deriv g) (ξ₀ + (t : 𝕜) * (ξ - ξ₀)))‖ ≤
            ∫ t in (0 : ℝ)..1, ε * t :=
        intervalIntegral.norm_integral_le_of_norm_le zero_le_one
          (ae_of_all _ hbound)
          (continuous_const.mul continuous_id).continuousOn.intervalIntegrable
      have hval : ∫ t in (0 : ℝ)..1, ε * t = ε / 2 := by
        rw [intervalIntegral.integral_const_mul, integral_id]
        ring
      rw [hval] at hIntNorm
      linarith
    have hq_cd : ContDiffOn 𝕜 1 q (Metric.ball ξ₀ (r / 2)) := by
      rw [contDiffOn_one_iff_derivWithin Metric.isOpen_ball.uniqueDiffOn]
      refine ⟨fun ξ hξ ↦ (hq_hasDeriv ξ hξ).differentiableAt.differentiableWithinAt, ?_⟩
      refine hdq_cont.congr fun ξ hξ ↦ ?_
      rw [derivWithin_of_isOpen Metric.isOpen_ball hξ]
      exact (hq_hasDeriv ξ hξ).deriv
    exact hq_cd.contDiffAt (Metric.ball_mem_nhds ξ₀ (half_pos hr))
  refine ⟨q, fun ξ hξ ↦ ?_, hq0, hq_off⟩
  by_cases hne : ξ = ξ₀
  · subst hne; exact hq_at.contDiffWithinAt
  · exact ((hq_away ξ ⟨hξ, hne⟩).contDiffAt
      ((hΩ.sdiff isClosed_singleton).mem_nhds ⟨hξ, hne⟩)).contDiffWithinAt

end ScalarDiffQuot

/-! ### Grothendieck–Schwartz theorem in dimension `d = 1` -/

section GrothendieckSchwartzDimOne

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ] [AddCommGroup E] [Module ℂ E] [Module ℝ E]
  [IsScalarTower ℝ ℂ E] [Module 𝕜 E] [IsScalarTower 𝕜 ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E]
  [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T2Space E]

/-- **Grothendieck–Schwartz weak-to-strong differentiability theorem in dimension `d = 1`**:
Let `E` be a Hausdorff quasi-complete locally convex `ℂ`-vector space, `𝕜 ∈ {ℝ, ℂ}`, `Ω ⊆ 𝕜`
open, and `f : 𝕜 → E` weakly `C²` on `Ω` (`IsWeaklyContDiffOn 𝕜 2 f Ω`). Then:
1. At every `ξ₀ ∈ Ω`, `f` has a strong derivative `f' ξ₀ ∈ E` (`HasLCSDerivAt 𝕜 f (f' ξ₀) ξ₀`);
2. For every `φ ∈ E'`, `φ (f' ξ₀) = deriv (fun ξ ↦ φ (f ξ)) ξ₀` on `Ω`;
3. `f'` is continuous on `Ω` and weakly `C¹` on `Ω`. -/
theorem grothendieck_schwartz_dim_one [QuasiCompleteSpace ℂ E]
    {Ω : Set 𝕜} (hΩ : IsOpen Ω) {f : 𝕜 → E} (hf : IsWeaklyContDiffOn 𝕜 2 f Ω) :
    ∃ f' : 𝕜 → E,
      (∀ ξ ∈ Ω, HasLCSDerivAt 𝕜 f (f' ξ) ξ) ∧
      (∀ φ : StrongDual ℂ E, ∀ ξ ∈ Ω, φ (f' ξ) = deriv (fun η ↦ φ (f η)) ξ) ∧
      ContinuousOn f' Ω ∧
      IsWeaklyContDiffOn 𝕜 1 f' Ω := by
  have hex : ∀ ξ₀ ∈ Ω, ∃ v : E,
      HasLCSDerivAt 𝕜 f v ξ₀ ∧ ∀ φ : StrongDual ℂ E, φ v = deriv (fun η ↦ φ (f η)) ξ₀ := by
    intro ξ₀ hξ₀
    have hweak_q : ∀ φ : StrongDual ℂ E, ∃ q : 𝕜 → ℂ,
        ContDiffOn 𝕜 1 q Ω ∧
        EqOn (fun ξ ↦ φ (diffQuot 𝕜 f ξ ξ₀)) q (Ω \ {ξ₀}) := fun φ ↦ by
      obtain ⟨q, hq_cd, _, hq_off⟩ := contDiffOn_one_diffQuot_extension hΩ hξ₀ (hf φ)
      refine ⟨q, hq_cd, fun ξ hξ ↦ ?_⟩
      dsimp only [diffQuot_apply]
      rw [← algebraMap_smul ℂ (ξ - ξ₀)⁻¹, map_smul, map_sub φ, smul_eq_mul, map_inv₀]
      exact hq_off hξ
    obtain ⟨Q, hQ_eq, hQ_cont, _, _⟩ :=
      removable_singularity_dim_one hΩ hξ₀ (fun ξ ↦ diffQuot 𝕜 f ξ ξ₀) hweak_q
    have hL : HasLCSDerivAt 𝕜 f (Q ξ₀) ξ₀ := by
      rw [hasLCSDerivAt_iff]
      have hQAt : ContinuousAt Q ξ₀ := (hQ_cont ξ₀ hξ₀).continuousAt (hΩ.mem_nhds hξ₀)
      refine (hQAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [nhdsWithin_le_nhds (hΩ.mem_nhds hξ₀), self_mem_nhdsWithin] with
        ξ hξΩ hξne
      exact hQ_eq ⟨hξΩ, hξne⟩
    exact ⟨Q ξ₀, hL, fun φ ↦ (hL.comp_strongDual φ).deriv.symm⟩
  classical
  let f' : 𝕜 → E := fun ξ ↦ if h : ξ ∈ Ω then Classical.choose (hex ξ h) else 0
  have hf'_deriv : ∀ ξ ∈ Ω, HasLCSDerivAt 𝕜 f (f' ξ) ξ := fun ξ hξ ↦ by
    simp only [f', dite_eq_left hξ]; exact (Classical.choose_spec (hex ξ hξ)).1
  have hf'_dual : ∀ φ : StrongDual ℂ E, ∀ ξ ∈ Ω, φ (f' ξ) = deriv (fun η ↦ φ (f η)) ξ :=
    fun φ ξ hξ ↦ by simp only [f', dite_eq_left hξ]; exact (Classical.choose_spec (hex ξ hξ)).2 φ
  have hf'_weak : IsWeaklyContDiffOn 𝕜 1 f' Ω := fun φ ↦ by
    have hfd := (hf φ).fderivWithin hΩ.uniqueDiffOn (m := 1) (by norm_num)
    have hcd_deriv : ContDiffOn 𝕜 1 (deriv (fun η ↦ φ (f η))) Ω :=
      ((ContinuousLinearMap.apply 𝕜 ℂ (1 : 𝕜)).contDiff.comp_contDiffOn hfd).congr fun x hx ↦ by
        simp only [Function.comp_apply, ContinuousLinearMap.apply_apply,
          fderivWithin_of_isOpen hΩ hx]
        rfl
    exact hcd_deriv.congr fun ξ hξ ↦ hf'_dual φ ξ hξ
  exact ⟨f', hf'_deriv, hf'_dual, hf'_weak.continuousOn hΩ, hf'_weak⟩

end GrothendieckSchwartzDimOne

section GrothendieckHolomorphic

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E]
  [LocallyConvexSpace ℝ E] [T2Space E]

/-- **Weakly holomorphic implies strongly holomorphic** (Grothendieck–Dunford–Pettis in
quasi-complete locally convex spaces): if `E` is a Hausdorff quasi-complete locally convex
`ℂ`-vector space, `Ω ⊆ ℂ` is open, and `f : ℂ → E` is weakly `ℂ`-differentiable on `Ω`, then `f`
is strongly `ℂ`-differentiable at every `ξ ∈ Ω` with weakly holomorphic derivative `f'`. -/
theorem grothendieck_schwartz_holomorphic [QuasiCompleteSpace ℂ E]
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {f : ℂ → E} (hf : IsWeaklyDiffOn ℂ f Ω) :
    ∃ f' : ℂ → E,
      (∀ ξ ∈ Ω, HasLCSDerivAt ℂ f (f' ξ) ξ) ∧
      (∀ φ : StrongDual ℂ E, ∀ ξ ∈ Ω, φ (f' ξ) = deriv (fun η ↦ φ (f η)) ξ) ∧
      ContinuousOn f' Ω ∧
      IsWeaklyDiffOn ℂ f' Ω := by
  have hf2 : IsWeaklyContDiffOn ℂ 2 f Ω := fun φ ↦
    (hf φ).contDiffOn hΩ (n := 2)
  obtain ⟨f', hderiv, hdual, hcont, hweak1⟩ := grothendieck_schwartz_dim_one hΩ hf2
  exact ⟨f', hderiv, hdual, hcont, hweak1.isWeaklyDiffOn⟩

end GrothendieckHolomorphic

/-! ### Higher-dimensional Grothendieck–Schwartz theorem (`C^(m+1)` weak → `C^m` strong) -/

section WeaklyC1Lipschitz

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ] [AddCommGroup E] [Module ℂ E] [Module ℝ E]
  [IsScalarTower ℝ ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
  [LocallyConvexSpace ℝ E]

/-- A weakly `C¹` function `f : (Fin d → 𝕜) → E` on an open set `Ω ⊆ (Fin d → 𝕜)` is locally
Lipschitz (`IsLocallyLipschitzLCSOn 𝕜 f Ω`). -/
theorem isLocallyLipschitzLCSOn_of_weaklyContDiffOn {d : ℕ}
    {Ω : Set (Fin d → 𝕜)} (hΩ : IsOpen Ω) {f : (Fin d → 𝕜) → E}
    (hf : IsWeaklyContDiffOnPi 𝕜 1 f Ω) : IsLocallyLipschitzLCSOn 𝕜 f Ω := by
  classical
  intro K hK_comp hK_sub
  let S : Set E := (fun p : (Fin d → 𝕜) × (Fin d → 𝕜) ↦
    (‖p.1 - p.2‖ : ℝ)⁻¹ • (f p.1 - f p.2)) ''
    {p : (Fin d → 𝕜) × (Fin d → 𝕜) | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2}
  have hS_bdd : IsVonNBounded ℂ S := by
    rw [Bornology.isVonNBounded_iff_forall_strongDual_isBounded]
    intro φ
    have hg_lip : ∀ x ∈ K, ∃ C : NNReal, ∃ s ∈ 𝓝 x, LipschitzOnWith C (fun z ↦ φ (f z)) s := by
      intro x hx
      have hcdAt : ContDiffAt 𝕜 1 (fun z ↦ φ (f z)) x :=
        (hf φ x (hK_sub hx)).contDiffAt (hΩ.mem_nhds (hK_sub hx))
      exact hcdAt.exists_lipschitzOnWith
    have hg_cont : ContinuousOn (fun z ↦ φ (f z)) K := (hf φ).continuousOn.mono hK_sub
    have hK_lip : ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ K, ∀ y ∈ K, ‖φ (f x) - φ (f y)‖ ≤ L * ‖x - y‖ := by
      have hcov : ∀ x ∈ K, ∃ δ > 0, ∃ C : NNReal,
          LipschitzOnWith C (fun z ↦ φ (f z)) (Metric.ball x δ) := by
        intro x hx
        obtain ⟨C, s, hs, hlip⟩ := hg_lip x hx
        obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hs
        exact ⟨δ, hδ, C, hlip.mono hsub⟩
      choose δ hδ_pos C hC_lip using hcov
      have hopen : ∀ x : K, IsOpen (Metric.ball x.1 (δ x.1 x.2 / 2)) :=
        fun _ ↦ Metric.isOpen_ball
      have hcover : K ⊆ ⋃ x : K, Metric.ball x.1 (δ x.1 x.2 / 2) := fun x hx ↦
        mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hδ_pos x hx))⟩
      obtain ⟨F, hF⟩ := hK_comp.elim_finite_subcover (fun x : K ↦ Metric.ball x.1 (δ x.1 x.2 / 2))
        hopen hcover
      obtain ⟨M, hM⟩ := (hK_comp.image_of_continuousOn hg_cont).isBounded.exists_norm_le
      by_cases hFne : F.Nonempty
      · let δfun : K → ℝ := fun x ↦ δ x.1 x.2 / 2
        let Cfun : K → ℝ := fun x ↦ (C x.1 x.2 : ℝ)
        let δmin : ℝ := (F.image δfun).min' (hFne.image δfun)
        have hδmin_pos : 0 < δmin := by
          obtain ⟨x, _, hx_eq⟩ :=
            Finset.mem_image.mp (Finset.min'_mem (F.image δfun) (hFne.image _))
          change 0 < (F.image δfun).min' (hFne.image δfun)
          rw [← hx_eq]
          exact half_pos (hδ_pos x.1 x.2)
        let Cmax : ℝ := (F.image Cfun).max' (hFne.image Cfun)
        let L : ℝ := max (max Cmax 0) (2 * max M 0 / δmin)
        refine ⟨L, le_trans (le_max_right Cmax 0) (le_max_left _ _), fun x hx y hy ↦ ?_⟩
        by_cases hclose : ‖x - y‖ < δmin
        · obtain ⟨z, hzF, hxz⟩ := mem_iUnion₂.mp (hF hx)
          have hδz_le : δmin ≤ δ z.1 z.2 / 2 :=
            Finset.min'_le (F.image δfun) (δfun z) (Finset.mem_image_of_mem δfun hzF)
          have hx_in : x ∈ Metric.ball z.1 (δ z.1 z.2) :=
            Metric.ball_subset_ball (half_lt_self (hδ_pos z.1 z.2)).le hxz
          have hy_in : y ∈ Metric.ball z.1 (δ z.1 z.2) := by
            rw [Metric.mem_ball] at hxz ⊢
            calc dist y z.1 ≤ dist y x + dist x z.1 := dist_triangle y x z.1
              _ < δmin + δ z.1 z.2 / 2 := by
                  rw [dist_comm, dist_eq_norm]; exact add_lt_add hclose hxz
              _ ≤ δ z.1 z.2 / 2 + δ z.1 z.2 / 2 := by linarith
              _ = δ z.1 z.2 := add_halves _
          have hlip_xy := (hC_lip z.1 z.2).dist_le_mul x hx_in y hy_in
          rw [dist_eq_norm, dist_eq_norm] at hlip_xy
          have hCz_le : (C z.1 z.2 : ℝ) ≤ L := by
            have h1 : Cfun z ≤ Cmax :=
              Finset.le_max' (F.image Cfun) (Cfun z) (Finset.mem_image_of_mem Cfun hzF)
            exact h1.trans ((le_max_left Cmax 0).trans (le_max_left _ _))
          exact hlip_xy.trans (mul_le_mul_of_nonneg_right hCz_le (norm_nonneg _))
        · push Not at hclose
          have hM' : ‖φ (f x) - φ (f y)‖ ≤ 2 * max M 0 := by
            calc ‖φ (f x) - φ (f y)‖ ≤ ‖φ (f x)‖ + ‖φ (f y)‖ := norm_sub_le _ _
              _ ≤ max M 0 + max M 0 :=
                  add_le_add ((hM _ ⟨x, hx, rfl⟩).trans (le_max_left M 0))
                    ((hM _ ⟨y, hy, rfl⟩).trans (le_max_left M 0))
              _ = 2 * max M 0 := by ring
          have hL_ge : 2 * max M 0 / δmin ≤ L := le_max_right _ _
          calc ‖φ (f x) - φ (f y)‖ ≤ 2 * max M 0 := hM'
            _ = (2 * max M 0 / δmin) * δmin := (div_mul_cancel₀ _ hδmin_pos.ne').symm
            _ ≤ L * ‖x - y‖ :=
                mul_le_mul hL_ge hclose hδmin_pos.le
                  (le_trans (le_max_right Cmax 0) (le_max_left _ _))
      · rw [Finset.not_nonempty_iff_eq_empty] at hFne
        subst hFne
        refine ⟨0, le_rfl, fun x hx ↦ ?_⟩
        exfalso; simpa using hF hx
    obtain ⟨L, _, hLip⟩ := hK_lip
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨L, ?_⟩
    rintro _ ⟨_, ⟨⟨x, y⟩, ⟨hx, hy, hne⟩, rfl⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hmap : φ ((‖x - y‖ : ℝ)⁻¹ • (f x - f y)) =
        ((‖x - y‖ : ℝ)⁻¹ : ℝ) • (φ (f x) - φ (f y)) := by
      rw [← algebraMap_smul ℂ (‖x - y‖ : ℝ)⁻¹, map_smul, map_sub φ, algebraMap_smul]
    rw [hmap, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_le_iff₀ hpos]
    simpa [mul_comm] using hLip x hx y hy
  refine ⟨insert (0 : E) S, hS_bdd.insert 0, fun x hx y hy ↦ ?_⟩
  by_cases hne : x = y
  · subst hne; simp only [sub_self, norm_zero]
    exact ⟨0, mem_insert 0 S, smul_zero 0⟩
  · have hpos : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
    refine ⟨(‖x - y‖ : ℝ)⁻¹ • (f x - f y),
      mem_insert_of_mem 0 ⟨(x, y), ⟨hx, hy, hne⟩, rfl⟩, ?_⟩
    dsimp only
    rw [smul_inv_smul₀ hpos]

end WeaklyC1Lipschitz

section GrothendieckSchwartzMultiDim

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ] [AddCommGroup E] [Module ℂ E] [Module ℝ E]
  [IsScalarTower ℝ ℂ E] [Module 𝕜 E] [IsScalarTower 𝕜 ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E]
  [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T2Space E]

/-- **Existence of strong partial derivatives for weakly `C^(m+1)` functions** (for `m ≥ 1`):
if `f : (Fin d → 𝕜) → E` is weakly `C^(m+1)` on an open set `Ω` with `m ≥ 1`, and `E` is
quasi-complete, then for every `j : Fin d`:
1. The strong partial derivative `∂_j f` exists at every `x ∈ Ω`;
2. `φ (lcsPartialDeriv 𝕜 j f x) = fderiv 𝕜 (fun y ↦ φ (f y)) x (stdBasisVec 𝕜 j)` for all `φ ∈ E'`;
3. `lcsPartialDeriv 𝕜 j f` is weakly `C^m` on `Ω`. -/
theorem grothendieck_schwartz_partialDeriv [QuasiCompleteSpace ℂ E] {d : ℕ}
    {Ω : Set (Fin d → 𝕜)} (hΩ : IsOpen Ω) {m : ℕ} (hm : 1 ≤ m)
    {f : (Fin d → 𝕜) → E} (hf : IsWeaklyContDiffOnPi 𝕜 (m + 1 : ℕ) f Ω) (j : Fin d) :
    (∀ x ∈ Ω, ∃ v : E, HasLCSPartialDerivAt 𝕜 j f v x) ∧
    (∀ φ : StrongDual ℂ E, ∀ x ∈ Ω,
      φ (lcsPartialDeriv 𝕜 j f x) = fderiv 𝕜 (fun y ↦ φ (f y)) x (stdBasisVec 𝕜 j)) ∧
    IsWeaklyContDiffOnPi 𝕜 (m : ℕ) (lcsPartialDeriv 𝕜 j f) Ω := by
  have hpart : ∀ x ∈ Ω, ∃ v : E, HasLCSPartialDerivAt 𝕜 j f v x ∧
      ∀ φ : StrongDual ℂ E, φ v = fderiv 𝕜 (fun y ↦ φ (f y)) x (stdBasisVec 𝕜 j) := by
    intro x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ x hx
    let γ : 𝕜 → (Fin d → 𝕜) := fun t ↦ x + t • stdBasisVec 𝕜 j
    have hγ_maps : ∀ t ∈ Metric.ball (0 : 𝕜) r, γ t ∈ Ω := fun t ht ↦ by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      rw [Metric.mem_ball, dist_zero_right] at ht
      have hej : ‖stdBasisVec 𝕜 j‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i; rw [stdBasisVec_apply]; split_ifs <;> simp
      calc ‖t • stdBasisVec 𝕜 j‖ = ‖t‖ * ‖stdBasisVec 𝕜 j‖ := norm_smul t _
        _ ≤ ‖t‖ * 1 := mul_le_mul_of_nonneg_left hej (norm_nonneg t)
        _ < r := by linarith
    have hγ_cd : ContDiff 𝕜 (2 : ℕ) γ :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    have hslice_weak : IsWeaklyContDiffOn 𝕜 2 (f ∘ γ) (Metric.ball (0 : 𝕜) r) := by
      intro φ
      have hle : (2 : WithTop ℕ∞) ≤ ((m + 1 : ℕ) : WithTop ℕ∞) := by
        exact_mod_cast (by omega : 2 ≤ m + 1)
      exact ((hf φ).of_le hle).comp hγ_cd.contDiffOn hγ_maps
    obtain ⟨g', hg'_deriv, hg'_dual, _, _⟩ :=
      grothendieck_schwartz_dim_one Metric.isOpen_ball hslice_weak
    refine ⟨g' 0, hg'_deriv 0 (Metric.mem_ball_self hr), fun φ ↦ ?_⟩
    rw [hg'_dual φ 0 (Metric.mem_ball_self hr)]
    have hdiff_f : DifferentiableAt 𝕜 (fun y ↦ φ (f y)) x :=
      ((hf φ x hx).differentiableWithinAt
        (by exact_mod_cast (by omega : m + 1 ≠ 0))).differentiableAt (hΩ.mem_nhds hx)
    have hγ0 : HasDerivAt γ (stdBasisVec 𝕜 j) 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : 𝕜)).smul_const (stdBasisVec 𝕜 j)).const_add x
    have hγ_zero : γ 0 = x := by simp [γ]
    have hfd_γ0 : HasFDerivAt (fun y ↦ φ (f y)) (fderiv 𝕜 (fun y ↦ φ (f y)) x) (γ 0) :=
      hγ_zero.symm ▸ hdiff_f.hasFDerivAt
    exact (hfd_γ0.comp_hasDerivAt 0 hγ0).deriv
  have hex : ∀ x ∈ Ω, ∃ v : E, HasLCSPartialDerivAt 𝕜 j f v x :=
    fun x hx ↦ let ⟨v, hv, _⟩ := hpart x hx; ⟨v, hv⟩
  have hdual : ∀ φ : StrongDual ℂ E, ∀ x ∈ Ω,
      φ (lcsPartialDeriv 𝕜 j f x) = fderiv 𝕜 (fun y ↦ φ (f y)) x (stdBasisVec 𝕜 j) := by
    intro φ x hx
    obtain ⟨v, hv, hφv⟩ := hpart x hx
    rw [hv.lcsPartialDeriv_eq, hφv φ]
  have hweak_m : IsWeaklyContDiffOnPi 𝕜 (m : ℕ) (lcsPartialDeriv 𝕜 j f) Ω := by
    intro φ
    have hfd := (hf φ).fderivWithin hΩ.uniqueDiffOn (m := (m : ℕ)) (by norm_cast)
    have hcd : ContDiffOn 𝕜 (m : ℕ)
        (fun x ↦ fderiv 𝕜 (fun y ↦ φ (f y)) x (stdBasisVec 𝕜 j)) Ω :=
      ((ContinuousLinearMap.apply 𝕜 ℂ (stdBasisVec 𝕜 j)).contDiff.comp_contDiffOn hfd).congr
        fun x hx ↦ by
          simp only [Function.comp_apply, ContinuousLinearMap.apply_apply,
            fderivWithin_of_isOpen hΩ hx]
    exact hcd.congr fun x hx ↦ hdual φ x hx
  exact ⟨hex, hdual, hweak_m⟩

/-- **Grothendieck–Schwartz weak-to-strong differentiability theorem (arbitrary dimension `d` and
order `m`)**:
If `E` is a Hausdorff quasi-complete locally convex `ℂ`-vector space, `𝕜 ∈ {ℝ, ℂ}`,
`Ω ⊆ (Fin d → 𝕜)` is open, and `f : (Fin d → 𝕜) → E` is weakly `C^(m + 1)` on `Ω`, then `f` is
strongly order-`m` differentiable (`IsLCSContDiffOn 𝕜 m f Ω`). -/
theorem grothendieck_schwartz_weak_to_strong [QuasiCompleteSpace ℂ E] {d : ℕ}
    {Ω : Set (Fin d → 𝕜)} (hΩ : IsOpen Ω) :
    ∀ m : ℕ, ∀ f : (Fin d → 𝕜) → E,
      IsWeaklyContDiffOnPi 𝕜 (m + 1 : ℕ) f Ω → IsLCSContDiffOn 𝕜 m f Ω := by
  intro m
  induction m with
  | zero =>
    intro f hf
    rw [isLCSContDiffOn_zero]
    exact isLocallyLipschitzLCSOn_of_weaklyContDiffOn hΩ (by simpa using hf)
  | succ k ih =>
    intro f hf
    rw [isLCSContDiffOn_succ]
    refine ⟨isLocallyLipschitzLCSOn_of_weaklyContDiffOn hΩ fun φ ↦
      (hf φ).of_le (by exact_mod_cast (by omega : 1 ≤ k + 1 + 1)), fun j ↦ ?_⟩
    obtain ⟨hex, _, hweak_k1⟩ :=
      grothendieck_schwartz_partialDeriv hΩ (m := k + 1) (by omega) hf j
    exact ⟨hex, ih (lcsPartialDeriv 𝕜 j f) hweak_k1⟩

/-- **Grothendieck–Schwartz theorem for smooth functions**:
A weakly `C^∞` map `f : (Fin d → 𝕜) → E` on an open set `Ω ⊆ (Fin d → 𝕜)` valued in a Hausdorff
quasi-complete locally convex `ℂ`-vector space `E` is strongly `C^∞` (i.e., `IsLCSContDiffOn 𝕜 m`
for every `m : ℕ`). -/
theorem grothendieck_schwartz_smooth [QuasiCompleteSpace ℂ E] {d : ℕ}
    {Ω : Set (Fin d → 𝕜)} (hΩ : IsOpen Ω) {f : (Fin d → 𝕜) → E}
    (hf : IsWeaklyContDiffOnPi 𝕜 ∞ f Ω) (m : ℕ) :
    IsLCSContDiffOn 𝕜 m f Ω :=
  grothendieck_schwartz_weak_to_strong hΩ m f fun φ ↦ (hf φ).of_le (by simp)

end GrothendieckSchwartzMultiDim

/-! ### Non-vacuity witness -/

section Witnesses

/-- Concrete non-vacuity witness for `grothendieck_schwartz_smooth`:
the map `x ↦ (x 0, x 1 ^ 2)` from `(Fin 2 → ℂ)` to `ℂ × ℂ` is weakly `C^∞` and hence satisfies
`IsLCSContDiffOn ℂ m` for every `m : ℕ`. -/
theorem grothendieck_schwartz_smooth_witness_fin2 (m : ℕ) :
    IsLCSContDiffOn ℂ m (fun x : Fin 2 → ℂ ↦ (x 0, x 1 ^ 2)) Set.univ := by
  refine grothendieck_schwartz_smooth isOpen_univ (fun φ ↦ ?_) m
  have h0 : ContDiff ℂ ∞ (fun x : Fin 2 → ℂ ↦ x 0) :=
    contDiff_apply ℂ (fun _ : Fin 2 ↦ ℂ) (0 : Fin 2)
  have h1 : ContDiff ℂ ∞ (fun x : Fin 2 → ℂ ↦ x 1) :=
    contDiff_apply ℂ (fun _ : Fin 2 ↦ ℂ) (1 : Fin 2)
  exact (φ.contDiff.comp (h0.prodMk (h1.pow 2))).contDiffOn

end Witnesses

end LocallyConvex
