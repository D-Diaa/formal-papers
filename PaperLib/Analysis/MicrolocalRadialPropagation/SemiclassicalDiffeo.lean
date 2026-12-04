module

public import PaperLib.Analysis.MicrolocalRadialPropagation.SemiclassicalSobolev

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Convex.Topology

/-!
# Global $C_b^\infty$ Diffeomorphisms and Multiplier Sobolev Bounds

This module develops global $C_b^\infty$-diffeomorphisms on $\mathbb{R}^d$, their construction
from small $C_b^\infty$ perturbations of invertible affine maps, Sobolev duality transfer from
$H^r$ to $H^{-r}$, and uniform-in-$h \in (0, 1]$ boundedness of smooth multipliers on the
semiclassical Sobolev spaces $H_h^s(\mathbb{R}^d)$ for every $s \in \mathbb{R}$.

## Main declarations

- `Microlocal.SemiclassicalAnalysis.IsCbSmooth`, `isCbSmooth_const`, `not_isCbSmooth_coordZero`:
  smooth functions with uniformly bounded derivatives of every order, together with positive and
  negative witnesses.
- `Microlocal.SemiclassicalAnalysis.GlobalCbDiff`, `GlobalCbDiff.id`, `nontrivial_globalCbDiff`:
  global $C_b^\infty$-diffeomorphisms on `TauCeti.CoordinateSpace d` with uniform bounds on all
  positive-order derivatives of both the map and its inverse.
- `Microlocal.SemiclassicalAnalysis.GlobalCbDiff.ofAffinePerturbation`: constructs a global
  $C_b^\infty$-diffeomorphism from a small $C_b^\infty$ perturbation of an invertible affine map.
- `Microlocal.SemiclassicalAnalysis.norm_sobolevLp_neg_le_of_adjoint`: Sobolev duality transfer
  from $H^r$ to $H^{-r}$ ($r \in \mathbb{N}$).
- `Microlocal.SemiclassicalAnalysis.norm_sobolevLp_nat_mul_le`,
  `Microlocal.SemiclassicalAnalysis.exists_semiclassicalSobolevLp_mul_bound`: quantitative $H^r$
  and uniform $H_h^s$ boundedness of smooth bounded multipliers on $(0, 1]$.
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform Finset ContinuousLinearMap Metric Set Filter
open scoped SchwartzMap RealInnerProductSpace ENNReal NNReal ContDiff Topology

namespace Microlocal

namespace SemiclassicalAnalysis

/-! ### Section 1: Global $C_b^\infty$ Diffeomorphisms and Perturbation Construction -/

section GlobalDiff

variable {d : ℕ}

/-- A smooth function `g : ℝᵈ → F` with all derivatives of every order uniformly bounded. -/
@[expose] def IsCbSmooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : TauCeti.CoordinateSpace d → F) : Prop :=
  ContDiff ℝ ∞ g ∧ ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ k g x‖ ≤ C

/-- Every $C_b^\infty$ function on $\mathbb{R}^d$ has temperate growth. -/
lemma IsCbSmooth.hasTemperateGrowth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : TauCeti.CoordinateSpace d → F} (hg : IsCbSmooth g) : g.HasTemperateGrowth := by
  refine ⟨hg.1, fun k ↦ ?_⟩
  obtain ⟨C, hC, hbd⟩ := hg.2 k
  exact ⟨0, C, fun x ↦ by simpa using hbd x⟩

/-- Every constant function on $\mathbb{R}^d$ is $C_b^\infty$. -/
lemma isCbSmooth_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (c : F) :
    IsCbSmooth (fun _ : TauCeti.CoordinateSpace d ↦ c) := by
  refine ⟨contDiff_const, fun k ↦ ?_⟩
  rcases k with _ | k
  · exact ⟨‖c‖, norm_nonneg c, fun _ ↦ by rw [norm_iteratedFDeriv_zero]⟩
  · exact ⟨0, le_rfl, fun _ ↦ by simp [iteratedFDeriv_const_of_ne]⟩

/-- In positive dimension, the coordinate projection `x ↦ x 0` is not $C_b^\infty$, as it is
unbounded at order `0`. -/
lemma not_isCbSmooth_coordZero [NeZero d] :
    ¬ IsCbSmooth (fun x : TauCeti.CoordinateSpace d ↦ x 0) := by
  intro h
  obtain ⟨C, hC, hbd⟩ := h.2 0
  have h0 := hbd (EuclideanSpace.single (0 : Fin d) (C + 1))
  simp only [norm_iteratedFDeriv_zero, EuclideanSpace.single, PiLp.ofLp_single,
    Pi.single_eq_same, Real.norm_of_nonneg (by linarith : 0 ≤ C + 1)] at h0
  linarith

/-- Global $C_b^\infty$-diffeomorphism on `ℝᵈ`: a smooth bijection whose positive-order
derivatives (and those of its inverse) are uniformly bounded on `ℝᵈ`. -/
structure GlobalCbDiff (d : ℕ) where
  /-- Forward smooth map of the diffeomorphism. -/
  toFun : TauCeti.CoordinateSpace d → TauCeti.CoordinateSpace d
  /-- Inverse smooth map of the diffeomorphism. -/
  invFun : TauCeti.CoordinateSpace d → TauCeti.CoordinateSpace d
  /-- Left inverse identity `invFun (toFun x) = x`. -/
  left_inv : Function.LeftInverse invFun toFun
  /-- Right inverse identity `toFun (invFun y) = y`. -/
  right_inv : Function.RightInverse invFun toFun
  /-- Smoothness ($C^\infty$) of the forward map. -/
  contDiff_toFun : ContDiff ℝ ∞ toFun
  /-- Smoothness ($C^\infty$) of the inverse map. -/
  contDiff_invFun : ContDiff ℝ ∞ invFun
  /-- Uniform bounds on all positive-order derivatives of the forward map. -/
  bound_toFun : ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 ≤ C ∧
    ∀ x, ‖iteratedFDeriv ℝ k toFun x‖ ≤ C
  /-- Uniform bounds on all positive-order derivatives of the inverse map. -/
  bound_invFun : ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 ≤ C ∧
    ∀ y, ‖iteratedFDeriv ℝ k invFun y‖ ≤ C

namespace GlobalCbDiff

/-- Inverse of a global $C_b^\infty$-diffeomorphism. -/
@[expose] def symm (Φ : GlobalCbDiff d) : GlobalCbDiff d where
  toFun := Φ.invFun
  invFun := Φ.toFun
  left_inv := Φ.right_inv
  right_inv := Φ.left_inv
  contDiff_toFun := Φ.contDiff_invFun
  contDiff_invFun := Φ.contDiff_toFun
  bound_toFun := Φ.bound_invFun
  bound_invFun := Φ.bound_toFun

@[simp] lemma symm_toFun (Φ : GlobalCbDiff d) : Φ.symm.toFun = Φ.invFun := rfl

@[simp] lemma symm_invFun (Φ : GlobalCbDiff d) : Φ.symm.invFun = Φ.toFun := rfl

@[simp] lemma symm_symm (Φ : GlobalCbDiff d) : Φ.symm.symm = Φ := rfl

/-- Semiclassical rescaling `x ↦ h⁻¹ • Φ (h • x)` of a global $C_b^\infty$-diffeomorphism. -/
@[expose] def scale (Φ : GlobalCbDiff d) (h : ℝ) (hh : 0 < h) : GlobalCbDiff d where
  toFun x := h⁻¹ • Φ.toFun (h • x)
  invFun y := h⁻¹ • Φ.invFun (h • y)
  left_inv x := by
    simp only [smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
    rw [Φ.left_inv, smul_smul, inv_mul_cancel₀ hh.ne', one_smul]
  right_inv y := by
    simp only [smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
    rw [Φ.right_inv, smul_smul, inv_mul_cancel₀ hh.ne', one_smul]
  contDiff_toFun :=
    (Φ.contDiff_toFun.comp (contDiff_const_smul h)).const_smul h⁻¹
  contDiff_invFun :=
    (Φ.contDiff_invFun.comp (contDiff_const_smul h)).const_smul h⁻¹
  bound_toFun k hk := by
    obtain ⟨C, hC, hbd⟩ := Φ.bound_toFun k hk
    refine ⟨h⁻¹ * h ^ k * C, by positivity, fun x ↦ ?_⟩
    have hsm : (fun z : TauCeti.CoordinateSpace d ↦ h⁻¹ • Φ.toFun (h • z)) =
        (h⁻¹ • ContinuousLinearMap.id ℝ (TauCeti.CoordinateSpace d)) ∘
          (fun z ↦ Φ.toFun (h • z)) := rfl
    rw [hsm]
    have hcd : ContDiff ℝ ∞ (fun z : TauCeti.CoordinateSpace d ↦ Φ.toFun (h • z)) :=
      Φ.contDiff_toFun.comp (contDiff_const_smul h)
    have h1 :=
      (h⁻¹ • ContinuousLinearMap.id ℝ (TauCeti.CoordinateSpace d)).norm_iteratedFDeriv_comp_left
        (hcd.contDiffAt (x := x)) (by exact_mod_cast le_top) (n := k)
    have h2 : ‖h⁻¹ • ContinuousLinearMap.id ℝ (TauCeti.CoordinateSpace d)‖ ≤ h⁻¹ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
      exact mul_le_of_le_one_right (inv_nonneg.mpr hh.le) (ContinuousLinearMap.norm_id_le)
    have h3 : ‖iteratedFDeriv ℝ k (fun z ↦ Φ.toFun (h • z)) x‖ =
        h ^ k * ‖iteratedFDeriv ℝ k Φ.toFun (h • x)‖ := by
      rw [congrFun (iteratedFDeriv_comp_const_smul h (Φ.contDiff_toFun.of_le
        (by exact_mod_cast le_top))) x, norm_smul, norm_pow, Real.norm_of_nonneg hh.le]
    calc ‖iteratedFDeriv ℝ k
            ((h⁻¹ • ContinuousLinearMap.id ℝ (TauCeti.CoordinateSpace d)) ∘
              fun z ↦ Φ.toFun (h • z)) x‖
        ≤ ‖h⁻¹ • ContinuousLinearMap.id ℝ (TauCeti.CoordinateSpace d)‖ *
            ‖iteratedFDeriv ℝ k (fun z ↦ Φ.toFun (h • z)) x‖ := h1
      _ ≤ h⁻¹ * (h ^ k * ‖iteratedFDeriv ℝ k Φ.toFun (h • x)‖) := by
          rw [h3]; gcongr
      _ ≤ h⁻¹ * (h ^ k * C) := by gcongr; exact hbd (h • x)
      _ = h⁻¹ * h ^ k * C := by ring
  bound_invFun k hk := by
    obtain ⟨C, hC, hbd⟩ := Φ.bound_invFun k hk
    refine ⟨h⁻¹ * h ^ k * C, by positivity, fun y ↦ ?_⟩
    have hsm : (fun z : TauCeti.CoordinateSpace d ↦ h⁻¹ • Φ.invFun (h • z)) =
        (h⁻¹ • ContinuousLinearMap.id ℝ (TauCeti.CoordinateSpace d)) ∘
          (fun z ↦ Φ.invFun (h • z)) := rfl
    rw [hsm]
    have hcd : ContDiff ℝ ∞ (fun z : TauCeti.CoordinateSpace d ↦ Φ.invFun (h • z)) :=
      Φ.contDiff_invFun.comp (contDiff_const_smul h)
    have h1 :=
      (h⁻¹ • ContinuousLinearMap.id ℝ (TauCeti.CoordinateSpace d)).norm_iteratedFDeriv_comp_left
        (hcd.contDiffAt (x := y)) (by exact_mod_cast le_top) (n := k)
    have h2 : ‖h⁻¹ • ContinuousLinearMap.id ℝ (TauCeti.CoordinateSpace d)‖ ≤ h⁻¹ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
      exact mul_le_of_le_one_right (inv_nonneg.mpr hh.le) (ContinuousLinearMap.norm_id_le)
    have h3 : ‖iteratedFDeriv ℝ k (fun z ↦ Φ.invFun (h • z)) y‖ =
        h ^ k * ‖iteratedFDeriv ℝ k Φ.invFun (h • y)‖ := by
      rw [congrFun (iteratedFDeriv_comp_const_smul h (Φ.contDiff_invFun.of_le
        (by exact_mod_cast le_top))) y, norm_smul, norm_pow, Real.norm_of_nonneg hh.le]
    calc ‖iteratedFDeriv ℝ k
            ((h⁻¹ • ContinuousLinearMap.id ℝ (TauCeti.CoordinateSpace d)) ∘
              fun z ↦ Φ.invFun (h • z)) y‖
        ≤ ‖h⁻¹ • ContinuousLinearMap.id ℝ (TauCeti.CoordinateSpace d)‖ *
            ‖iteratedFDeriv ℝ k (fun z ↦ Φ.invFun (h • z)) y‖ := h1
      _ ≤ h⁻¹ * (h ^ k * ‖iteratedFDeriv ℝ k Φ.invFun (h • y)‖) := by
          rw [h3]; gcongr
      _ ≤ h⁻¹ * (h ^ k * C) := by gcongr; exact hbd (h • y)
      _ = h⁻¹ * h ^ k * C := by ring

@[simp] lemma scale_toFun (Φ : GlobalCbDiff d) (h : ℝ) (hh : 0 < h)
    (x : TauCeti.CoordinateSpace d) :
    (Φ.scale h hh).toFun x = h⁻¹ • Φ.toFun (h • x) := rfl

@[simp] lemma scale_invFun (Φ : GlobalCbDiff d) (h : ℝ) (hh : 0 < h)
    (y : TauCeti.CoordinateSpace d) :
    (Φ.scale h hh).invFun y = h⁻¹ • Φ.invFun (h • y) := rfl

/-- For `h ∈ (0, 1]`, rescaling does not increase positive-order derivative norms of `toFun`. -/
lemma norm_iteratedFDeriv_scale_toFun_le (Φ : GlobalCbDiff d) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) (x : TauCeti.CoordinateSpace d) :
    ‖iteratedFDeriv ℝ k (Φ.scale h hh).toFun x‖ ≤
      ‖iteratedFDeriv ℝ k Φ.toFun (h • x)‖ := by
  have hsm : (Φ.scale h hh).toFun =
      (h⁻¹ • ContinuousLinearMap.id ℝ (TauCeti.CoordinateSpace d)) ∘
        (fun z ↦ Φ.toFun (h • z)) := rfl
  rw [hsm]
  have hcd : ContDiff ℝ ∞ (fun z : TauCeti.CoordinateSpace d ↦ Φ.toFun (h • z)) :=
    Φ.contDiff_toFun.comp (contDiff_const_smul h)
  have h1 :=
    (h⁻¹ • ContinuousLinearMap.id ℝ (TauCeti.CoordinateSpace d)).norm_iteratedFDeriv_comp_left
      (hcd.contDiffAt (x := x)) (by exact_mod_cast le_top) (n := k)
  have h2 : ‖h⁻¹ • ContinuousLinearMap.id ℝ (TauCeti.CoordinateSpace d)‖ ≤ h⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hh.le) ContinuousLinearMap.norm_id_le
  have h3 : ‖iteratedFDeriv ℝ k (fun z ↦ Φ.toFun (h • z)) x‖ =
      h ^ k * ‖iteratedFDeriv ℝ k Φ.toFun (h • x)‖ := by
    rw [congrFun (iteratedFDeriv_comp_const_smul h (Φ.contDiff_toFun.of_le
      (by exact_mod_cast le_top))) x, norm_smul, norm_pow, Real.norm_of_nonneg hh.le]
  have hpow : h⁻¹ * h ^ k ≤ 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul]
    exact pow_le_one₀ hh.le hh1
  calc ‖iteratedFDeriv ℝ k
          ((h⁻¹ • ContinuousLinearMap.id ℝ (TauCeti.CoordinateSpace d)) ∘
            fun z ↦ Φ.toFun (h • z)) x‖
      ≤ ‖h⁻¹ • ContinuousLinearMap.id ℝ (TauCeti.CoordinateSpace d)‖ *
          ‖iteratedFDeriv ℝ k (fun z ↦ Φ.toFun (h • z)) x‖ := h1
    _ ≤ h⁻¹ * (h ^ k * ‖iteratedFDeriv ℝ k Φ.toFun (h • x)‖) := by rw [h3]; gcongr
    _ = (h⁻¹ * h ^ k) * ‖iteratedFDeriv ℝ k Φ.toFun (h • x)‖ := by ring
    _ ≤ 1 * ‖iteratedFDeriv ℝ k Φ.toFun (h • x)‖ :=
        mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ k Φ.toFun (h • x)‖ := one_mul _

/-- For `h ∈ (0, 1]`, rescaling does not increase positive-order derivative norms of `invFun`. -/
lemma norm_iteratedFDeriv_scale_invFun_le (Φ : GlobalCbDiff d) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) (y : TauCeti.CoordinateSpace d) :
    ‖iteratedFDeriv ℝ k (Φ.scale h hh).invFun y‖ ≤
      ‖iteratedFDeriv ℝ k Φ.invFun (h • y)‖ :=
  Φ.symm.norm_iteratedFDeriv_scale_toFun_le hh hh1 hk y

/-- Derivative bounds for the composition of two global $C_b^\infty$-diffeomorphisms. -/
lemma bound_comp_toFun (Φ Ψ : GlobalCbDiff d) :
    ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 ≤ C ∧
      ∀ x, ‖iteratedFDeriv ℝ k (Φ.toFun ∘ Ψ.toFun) x‖ ≤ C := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hΦ' : ∀ i : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ z, ‖iteratedFDeriv ℝ i (fderiv ℝ Φ.toFun) z‖ ≤ C := fun i ↦ by
    obtain ⟨C, hC, hbd⟩ := Φ.bound_toFun (i + 1) (Nat.succ_pos i)
    exact ⟨C, hC, fun z ↦ by simpa [norm_iteratedFDeriv_fderiv] using hbd z⟩
  have hΨ' : ∀ i : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x, ‖iteratedFDeriv ℝ (i + 1) Ψ.toFun x‖ ≤ C :=
    fun i ↦ Ψ.bound_toFun (i + 1) (Nat.succ_pos i)
  choose CΦ hCΦ_nn hCΦ using hΦ'
  choose CΨ hCΨ_nn hCΨ using hΨ'
  let MΦ : ℝ := ∑ i ∈ Finset.range (m + 1), CΦ i
  let MΨ : ℝ := 1 + ∑ i ∈ Finset.range (m + 1), CΨ i
  have hMΦ : 0 ≤ MΦ := Finset.sum_nonneg fun i _ ↦ hCΦ_nn i
  have hMΨ : 1 ≤ MΨ := by
    have : 0 ≤ ∑ i ∈ Finset.range (m + 1), CΨ i := Finset.sum_nonneg fun i _ ↦ hCΨ_nn i
    linarith
  have hcomp_deriv : ∀ x, fderiv ℝ (Φ.toFun ∘ Ψ.toFun) x =
      (fderiv ℝ Φ.toFun (Ψ.toFun x)).comp (fderiv ℝ Ψ.toFun x) := fun x ↦
    fderiv_comp x (Φ.contDiff_toFun.differentiable (by simp) _)
      (Ψ.contDiff_toFun.differentiable (by simp) _)
  let compB := ContinuousLinearMap.compL ℝ (TauCeti.CoordinateSpace d)
    (TauCeti.CoordinateSpace d) (TauCeti.CoordinateSpace d)
  have hA_bd : ∀ j ≤ m, ∀ x,
      ‖iteratedFDeriv ℝ j (fun x ↦ compB (fderiv ℝ Φ.toFun (Ψ.toFun x))) x‖ ≤
        ‖compB‖ * ((Nat.factorial j : ℝ) * MΦ * MΨ ^ j) := by
    intro j hj x
    have hcomp_cd : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ Φ.toFun (Ψ.toFun x)) :=
      (Φ.contDiff_toFun.fderiv_right (m := ∞) (by simp)).comp Ψ.contDiff_toFun
    have h1 := compB.norm_iteratedFDeriv_comp_left (hcomp_cd.contDiffAt (x := x))
      (by exact_mod_cast le_top) (n := j)
    have h2 := norm_iteratedFDeriv_comp_le
      (Φ.contDiff_toFun.fderiv_right (m := ∞) (by simp))
      Ψ.contDiff_toFun (by exact_mod_cast le_top) x (n := j) (C := MΦ) (D := MΨ)
      (fun i hi ↦ (hCΦ i _).trans
        (Finset.single_le_sum (fun r _ ↦ hCΦ_nn r) (Finset.mem_range.mpr (by omega))))
      (fun i hi1 hij ↦ by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        have hle : CΨ r ≤ MΨ := by
          have hs : CΨ r ≤ ∑ s ∈ Finset.range (m + 1), CΨ s :=
            Finset.single_le_sum (fun s _ ↦ hCΨ_nn s) (Finset.mem_range.mpr (by omega))
          linarith
        exact (hCΨ r x).trans (hle.trans (le_self_pow₀ hMΨ (by omega))))
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
  refine ⟨∑ j ∈ Finset.range (m + 1),
      (m.choose j : ℝ) * (‖compB‖ * ((Nat.factorial j : ℝ) * MΦ * MΨ ^ j)) * MΨ,
    Finset.sum_nonneg fun j _ ↦ by positivity, fun x ↦ ?_⟩
  rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (Φ.toFun ∘ Ψ.toFun) =
      fun x ↦ compB (fderiv ℝ Φ.toFun (Ψ.toFun x)) (fderiv ℝ Ψ.toFun x) from funext hcomp_deriv]
  have hclm := norm_iteratedFDeriv_clm_apply
    (f := fun x ↦ compB (fderiv ℝ Φ.toFun (Ψ.toFun x))) (g := fderiv ℝ Ψ.toFun)
    (compB.contDiff.comp ((Φ.contDiff_toFun.fderiv_right (m := ∞) (by simp)).comp
      Ψ.contDiff_toFun))
    (Ψ.contDiff_toFun.fderiv_right (m := ∞) (by simp)) x (n := m) (by exact_mod_cast le_top)
  refine hclm.trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hB : ‖iteratedFDeriv ℝ (m - j) (fderiv ℝ Ψ.toFun) x‖ ≤ MΨ := by
    rw [norm_iteratedFDeriv_fderiv]
    have hs := hCΨ (m - j) x
    have hle : CΨ (m - j) ≤ ∑ r ∈ Finset.range (m + 1), CΨ r :=
      Finset.single_le_sum (fun r _ ↦ hCΨ_nn r) (Finset.mem_range.mpr (by omega))
    linarith
  have hA := hA_bd j hjm x
  gcongr

/-- Composition of two global $C_b^\infty$-diffeomorphisms. -/
@[expose] def comp (Φ Ψ : GlobalCbDiff d) : GlobalCbDiff d where
  toFun := Φ.toFun ∘ Ψ.toFun
  invFun := Ψ.invFun ∘ Φ.invFun
  left_inv x := by simp only [Function.comp_apply]; rw [Φ.left_inv, Ψ.left_inv]
  right_inv y := by simp only [Function.comp_apply]; rw [Ψ.right_inv, Φ.right_inv]
  contDiff_toFun := Φ.contDiff_toFun.comp Ψ.contDiff_toFun
  contDiff_invFun := Ψ.contDiff_invFun.comp Φ.contDiff_invFun
  bound_toFun := bound_comp_toFun Φ Ψ
  bound_invFun := bound_comp_toFun Ψ.symm Φ.symm

@[simp] lemma comp_toFun (Φ Ψ : GlobalCbDiff d) (x : TauCeti.CoordinateSpace d) :
    (Φ.comp Ψ).toFun x = Φ.toFun (Ψ.toFun x) := rfl

@[simp] lemma comp_invFun (Φ Ψ : GlobalCbDiff d) (y : TauCeti.CoordinateSpace d) :
    (Φ.comp Ψ).invFun y = Ψ.invFun (Φ.invFun y) := rfl

/-- Invertible affine map `x ↦ c + A x` as a global $C_b^\infty$-diffeomorphism. -/
@[expose] def ofAffine (c : TauCeti.CoordinateSpace d)
    (A : TauCeti.CoordinateSpace d ≃L[ℝ] TauCeti.CoordinateSpace d) : GlobalCbDiff d where
  toFun x := c + A x
  invFun y := A.symm (y - c)
  left_inv x := by simp
  right_inv y := by simp
  contDiff_toFun := contDiff_const.add A.contDiff
  contDiff_invFun := A.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  bound_toFun k hk := by
    have hf_at : ∀ z, fderiv ℝ (fun w ↦ c + A w) z =
        (A : TauCeti.CoordinateSpace d →L[ℝ] TauCeti.CoordinateSpace d) := fun z ↦ by
      have h := ((hasFDerivAt_const c z).add (A.hasFDerivAt (x := z))).fderiv
      rw [show (fun w : TauCeti.CoordinateSpace d ↦ c + A w) = (fun _ ↦ c) + ⇑A from
        funext fun _ ↦ rfl]
      simpa only [zero_add] using h
    by_cases hk1 : k = 1
    · subst hk1
      refine ⟨‖(A : TauCeti.CoordinateSpace d →L[ℝ] TauCeti.CoordinateSpace d)‖, norm_nonneg _,
        fun x ↦ ?_⟩
      rw [norm_iteratedFDeriv_one, hf_at x]
    · refine ⟨0, le_rfl, fun x ↦ ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (fun z ↦ c + A z) =
        fun _ ↦ (A : TauCeti.CoordinateSpace d →L[ℝ] TauCeti.CoordinateSpace d) from funext hf_at,
        iteratedFDeriv_const_of_ne (by omega)]
      simp
  bound_invFun k hk := by
    have hf_at : ∀ z, fderiv ℝ (fun w ↦ A.symm (w - c)) z =
        (A.symm : TauCeti.CoordinateSpace d →L[ℝ] TauCeti.CoordinateSpace d) := fun z ↦ by
      have h1 : HasFDerivAt (fun w : TauCeti.CoordinateSpace d ↦ w - c)
          (ContinuousLinearMap.id ℝ (TauCeti.CoordinateSpace d)) z := by
        rw [show (fun w : TauCeti.CoordinateSpace d ↦ w - c) = id - fun _ ↦ c from
          funext fun _ ↦ rfl]
        simpa only [sub_zero] using (hasFDerivAt_id z).sub (hasFDerivAt_const c z)
      have h2 := (A.symm.hasFDerivAt.comp z h1).fderiv
      rw [show (fun w : TauCeti.CoordinateSpace d ↦ A.symm (w - c)) =
          ⇑A.symm ∘ fun w ↦ w - c from rfl]
      simpa only [ContinuousLinearMap.comp_id] using h2
    by_cases hk1 : k = 1
    · subst hk1
      refine ⟨‖(A.symm : TauCeti.CoordinateSpace d →L[ℝ] TauCeti.CoordinateSpace d)‖, norm_nonneg _,
        fun y ↦ ?_⟩
      rw [norm_iteratedFDeriv_one, hf_at y]
    · refine ⟨0, le_rfl, fun y ↦ ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (fun z ↦ A.symm (z - c)) =
        fun _ ↦ (A.symm : TauCeti.CoordinateSpace d →L[ℝ] TauCeti.CoordinateSpace d) from
          funext hf_at,
        iteratedFDeriv_const_of_ne (by omega)]
      simp

@[simp] lemma ofAffine_toFun (c : TauCeti.CoordinateSpace d)
    (A : TauCeti.CoordinateSpace d ≃L[ℝ] TauCeti.CoordinateSpace d)
    (x : TauCeti.CoordinateSpace d) :
    (ofAffine c A).toFun x = c + A x := rfl

@[simp] lemma ofAffine_invFun (c : TauCeti.CoordinateSpace d)
    (A : TauCeti.CoordinateSpace d ≃L[ℝ] TauCeti.CoordinateSpace d)
    (y : TauCeti.CoordinateSpace d) :
    (ofAffine c A).invFun y = A.symm (y - c) := rfl

private lemma norm_iteratedFDeriv_neg_fun {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ) (f : E → F) (x : E) :
    ‖iteratedFDeriv ℝ n (fun y ↦ -f y) x‖ = ‖iteratedFDeriv ℝ n f x‖ := by
  change ‖iteratedFDeriv ℝ n (-f) x‖ = _
  rw [iteratedFDeriv_neg, Pi.neg_apply, norm_neg]

private lemma exists_bound_clm_apply {E F₁ F₂ F₃ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    (L : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {f : E → F₁} {g : E → F₂}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {n : ℕ}
    (hf_bd : ∀ j ≤ n, ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖iteratedFDeriv ℝ j f y‖ ≤ C)
    (hg_bd : ∀ j ≤ n, ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖iteratedFDeriv ℝ j g y‖ ≤ C) :
    ∀ j ≤ n, ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖iteratedFDeriv ℝ j (fun z ↦ L (f z) (g z)) y‖ ≤ C := by
  choose Cf hCf_nn hCf using hf_bd
  choose Cg hCg_nn hCg using hg_bd
  intro j hj
  refine ⟨∑ i ∈ (Finset.range (j + 1)).attach,
        (j.choose i.1 : ℝ) *
          (‖L‖ * Cf i.1 ((Nat.lt_succ_iff.mp (Finset.mem_range.mp i.2)).trans hj)) *
          Cg (j - i.1) ((Nat.sub_le j i.1).trans hj),
    Finset.sum_nonneg fun i _ ↦ by
      have := hCf_nn i.1 ((Nat.lt_succ_iff.mp (Finset.mem_range.mp i.2)).trans hj)
      have := hCg_nn (j - i.1) ((Nat.sub_le j i.1).trans hj)
      positivity, fun y ↦ ?_⟩
  have h := norm_iteratedFDeriv_clm_apply (f := fun z ↦ L (f z)) (g := g)
    (L.contDiff.comp hf) hg y (n := j) (by exact_mod_cast le_top)
  refine h.trans ?_
  rw [← Finset.sum_attach (Finset.range (j + 1))]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hij : i.1 ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp i.2)
  have hL : ‖iteratedFDeriv ℝ i.1 (fun z ↦ L (f z)) y‖ ≤
      ‖L‖ * Cf i.1 (hij.trans hj) :=
    (L.norm_iteratedFDeriv_comp_left (hf.contDiffAt (x := y))
      (by exact_mod_cast le_top) (n := i.1)).trans
      (mul_le_mul_of_nonneg_left (hCf i.1 (hij.trans hj) y) (norm_nonneg _))
  have hR := hCg (j - i.1) ((Nat.sub_le j i.1).trans hj) y
  have := hCf_nn i.1 (hij.trans hj)
  gcongr

private lemma fderiv_fderiv_inv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F FInv : E → E}
    (hF : ContDiff ℝ ∞ F) (hFInv : ContDiff ℝ ∞ FInv)
    (hright : Function.RightInverse FInv F) :
    let B : E → E →L[ℝ] E := fderiv ℝ FInv
    let M : E → E →L[ℝ] E →L[ℝ] E := fun y ↦ fderiv ℝ (fderiv ℝ F) (FInv y)
    let c1 := ContinuousLinearMap.compL ℝ E E (E →L[ℝ] E)
    let postB : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E →L[ℝ] E) :=
      (ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) (E →L[ℝ] E)).comp
        (ContinuousLinearMap.compL ℝ E E E).flip
    let preB : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E →L[ℝ] E) :=
      (ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) (E →L[ℝ] E)).comp
        (ContinuousLinearMap.compL ℝ E E E)
    fderiv ℝ B = fun y ↦ -(preB (B y) (postB (B y) (c1 (M y) (B y)))) := by
  intro B M c1 postB preB
  have hB_cd : ContDiff ℝ ∞ B := hFInv.fderiv_right (m := ∞) (by simp)
  have hcomp_id : ∀ z, (fderiv ℝ F (FInv z)).comp (B z) = ContinuousLinearMap.id ℝ E := by
    intro z
    have h1 : HasFDerivAt (F ∘ FInv) ((fderiv ℝ F (FInv z)).comp (B z)) z :=
      (hF.differentiable (by simp) _).hasFDerivAt.comp z
        (hFInv.differentiable (by simp) _).hasFDerivAt
    rw [show F ∘ FInv = id from funext hright] at h1
    exact h1.unique (hasFDerivAt_id z)
  funext y; apply ContinuousLinearMap.ext; intro v; apply ContinuousLinearMap.ext; intro w
  have hA_diff : HasFDerivAt (fun z ↦ fderiv ℝ F (FInv z)) (c1 (M y) (B y)) y :=
    ((hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (FInv y)).hasFDerivAt.comp y
      (hFInv.differentiable (by simp) y).hasFDerivAt
  have hB_diff : HasFDerivAt B (fderiv ℝ B y) y := (hB_cd.differentiable (by simp) y).hasFDerivAt
  have hprod := hA_diff.clm_comp hB_diff
  have hconst : HasFDerivAt (fun z ↦ (fderiv ℝ F (FInv z)).comp (B z)) 0 y :=
    (hasFDerivAt_const (𝕜 := ℝ) (ContinuousLinearMap.id ℝ E) y).congr_of_eventuallyEq
      (.of_forall fun z ↦ hcomp_id z)
  have heq := hprod.unique hconst
  have hev := congrArg (fun L ↦ L v) heq
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply, zero_apply] at hev
  have hBA : (B y).comp (fderiv ℝ F (FInv y)) = ContinuousLinearMap.id ℝ E := by
    have h1 := hcomp_id y
    have hinj : Function.Injective (fderiv ℝ F (FInv y)) := by
      have hsurj : Function.Surjective (fderiv ℝ F (FInv y)) := fun z ↦
        ⟨B y z, by simpa using congrArg (fun L ↦ L z) h1⟩
      exact LinearMap.injective_iff_surjective.mpr hsurj
    apply ContinuousLinearMap.ext; intro u
    apply hinj
    simpa using congrArg (fun L ↦ L (fderiv ℝ F (FInv y) u)) h1
  have hstep : fderiv ℝ B y v = -((B y).comp ((c1 (M y) (B y) v).comp (B y))) := by
    have hmul := congrArg (fun L ↦ (B y).comp L) hev
    simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_zero] at hmul
    rw [← ContinuousLinearMap.comp_assoc (B y) (fderiv ℝ F (FInv y)) (fderiv ℝ B y v),
      hBA, ContinuousLinearMap.id_comp] at hmul
    exact eq_neg_of_add_eq_zero_left hmul
  have hstepw := congrArg (fun L ↦ L w) hstep
  simpa [preB, postB] using hstepw

private lemma inv_bound_of_identityPerturbation
    {F FInv : TauCeti.CoordinateSpace d → TauCeti.CoordinateSpace d}
    (hF : ContDiff ℝ ∞ F) (hFInv : ContDiff ℝ ∞ FInv)
    (hright : Function.RightInverse FInv F)
    (hF_bd : ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ k F x‖ ≤ C)
    (hB0 : ∀ y, ‖fderiv ℝ FInv y‖ ≤ 2) :
    ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖iteratedFDeriv ℝ k FInv y‖ ≤ C := by
  have hall : ∀ n : ℕ, ∀ k ≤ n, ∃ C : ℝ, 0 ≤ C ∧
      ∀ y, ‖iteratedFDeriv ℝ (k + 1) FInv y‖ ≤ C := by
    intro n
    induction n with
    | zero =>
      intro k hk
      obtain rfl : k = 0 := Nat.le_zero.mp hk
      exact ⟨2, by norm_num, fun y ↦ by simpa [norm_iteratedFDeriv_one] using hB0 y⟩
    | succ n ih =>
      intro k hk
      rcases Nat.lt_or_eq_of_le hk with hlt | rfl
      · exact ih k (Nat.lt_succ_iff.mp hlt)
      · choose Cinv hCinv_nn hCinv using ih
        have hF2 : ∀ i : ℕ, ∃ C : ℝ, 0 ≤ C ∧
            ∀ x, ‖iteratedFDeriv ℝ i (fderiv ℝ (fderiv ℝ F)) x‖ ≤ C := fun i ↦ by
          obtain ⟨C, hC, hbd⟩ := hF_bd (i + 2) (by omega)
          refine ⟨C, hC, fun x ↦ ?_⟩
          rw [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
          exact hbd x
        choose CF2 hCF2_nn hCF2 using hF2
        let MF : ℝ := ∑ i ∈ Finset.range (n + 1), CF2 i
        let MB : ℝ := 1 + ∑ i ∈ (Finset.range (n + 1)).attach,
          Cinv i.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp i.2))
        have hMF : 0 ≤ MF := Finset.sum_nonneg fun i _ ↦ hCF2_nn i
        have hMB : 1 ≤ MB := by
          have : 0 ≤ ∑ i ∈ (Finset.range (n + 1)).attach,
              Cinv i.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp i.2)) :=
            Finset.sum_nonneg fun i _ ↦ hCinv_nn i.1 _
          linarith
        have hCinv_le_MB : ∀ j (hj : j ≤ n), Cinv j hj ≤ MB := fun j hj ↦ by
          have hmem : (⟨j, Finset.mem_range.mpr (by omega)⟩ : {i // i ∈ Finset.range (n + 1)}) ∈
              (Finset.range (n + 1)).attach := Finset.mem_attach _ _
          have hs := Finset.single_le_sum (f := fun i : {i // i ∈ Finset.range (n + 1)} ↦
            Cinv i.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp i.2)))
            (fun i _ ↦ hCinv_nn i.1 _) hmem
          linarith
        let B : TauCeti.CoordinateSpace d →
            (TauCeti.CoordinateSpace d →L[ℝ] TauCeti.CoordinateSpace d) := fderiv ℝ FInv
        have hB_cd : ContDiff ℝ ∞ B := hFInv.fderiv_right (m := ∞) (by simp)
        have hB_bd : ∀ j ≤ n, ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖iteratedFDeriv ℝ j B y‖ ≤ C :=
          fun j hj ↦ ⟨MB, by linarith, fun y ↦ by
            rw [norm_iteratedFDeriv_fderiv]
            exact (hCinv j hj y).trans (hCinv_le_MB j hj)⟩
        let M : TauCeti.CoordinateSpace d →
            (TauCeti.CoordinateSpace d →L[ℝ]
              TauCeti.CoordinateSpace d →L[ℝ] TauCeti.CoordinateSpace d) :=
          fun y ↦ fderiv ℝ (fderiv ℝ F) (FInv y)
        have hF2_cd : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ F)) :=
          (hF.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
        have hM_cd : ContDiff ℝ ∞ M := hF2_cd.comp hFInv
        have hM_bd : ∀ j ≤ n, ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖iteratedFDeriv ℝ j M y‖ ≤ C :=
          fun j hj ↦ ⟨(Nat.factorial j : ℝ) * MF * MB ^ j, by positivity, fun y ↦
            norm_iteratedFDeriv_comp_le hF2_cd hFInv
              (by exact_mod_cast le_top) y (n := j) (C := MF) (D := MB)
              (fun i hi ↦ (hCF2 i _).trans
                (Finset.single_le_sum (fun r _ ↦ hCF2_nn r) (Finset.mem_range.mpr (by omega))))
              (fun i hi1 hij ↦ by
                obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
                have hr : r ≤ n := by omega
                exact (hCinv r hr y).trans
                  ((hCinv_le_MB r hr).trans (le_self_pow₀ hMB (by omega))))⟩
        let c1 := ContinuousLinearMap.compL ℝ (TauCeti.CoordinateSpace d)
          (TauCeti.CoordinateSpace d) (TauCeti.CoordinateSpace d →L[ℝ] TauCeti.CoordinateSpace d)
        let G1 := fun y ↦ c1 (M y) (B y)
        have hG1_cd : ContDiff ℝ ∞ G1 := (c1.contDiff.comp hM_cd).clm_apply hB_cd
        have hG1_bd := exists_bound_clm_apply c1 hM_cd hB_cd hM_bd hB_bd
        let postB :=
          (ContinuousLinearMap.compL ℝ (TauCeti.CoordinateSpace d)
            (TauCeti.CoordinateSpace d →L[ℝ] TauCeti.CoordinateSpace d)
            (TauCeti.CoordinateSpace d →L[ℝ] TauCeti.CoordinateSpace d)).comp
            (ContinuousLinearMap.compL ℝ (TauCeti.CoordinateSpace d)
              (TauCeti.CoordinateSpace d) (TauCeti.CoordinateSpace d)).flip
        let G2 := fun y ↦ postB (B y) (G1 y)
        have hG2_cd : ContDiff ℝ ∞ G2 := (postB.contDiff.comp hB_cd).clm_apply hG1_cd
        have hG2_bd := exists_bound_clm_apply postB hB_cd hG1_cd hB_bd hG1_bd
        let preB :=
          (ContinuousLinearMap.compL ℝ (TauCeti.CoordinateSpace d)
            (TauCeti.CoordinateSpace d →L[ℝ] TauCeti.CoordinateSpace d)
            (TauCeti.CoordinateSpace d →L[ℝ] TauCeti.CoordinateSpace d)).comp
            (ContinuousLinearMap.compL ℝ (TauCeti.CoordinateSpace d)
              (TauCeti.CoordinateSpace d) (TauCeti.CoordinateSpace d))
        have hG3_bd := exists_bound_clm_apply preB hB_cd hG2_cd hB_bd hG2_bd
        have hfderivB : fderiv ℝ B = fun y ↦ -(preB (B y) (G2 y)) :=
          fderiv_fderiv_inv_eq hF hFInv hright
        obtain ⟨C3, hC3_nn, hC3⟩ := hG3_bd n le_rfl
        refine ⟨C3, hC3_nn, fun y ↦ ?_⟩
        rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv, hfderivB,
          norm_iteratedFDeriv_neg_fun]
        exact hC3 y
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact hall m m le_rfl

private lemma exists_inv_of_identityPerturbation
    (G : TauCeti.CoordinateSpace d → TauCeti.CoordinateSpace d)
    (hG : ContDiff ℝ ∞ G)
    (hG_bd : ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ k G x‖ ≤ C)
    (hG1 : ∀ x, ‖fderiv ℝ G x‖ ≤ 1 / 2) :
    ∃ FInv : TauCeti.CoordinateSpace d → TauCeti.CoordinateSpace d,
      Function.LeftInverse FInv (fun x ↦ x + G x) ∧
      Function.RightInverse FInv (fun x ↦ x + G x) ∧
      ContDiff ℝ ∞ FInv ∧
      (∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖iteratedFDeriv ℝ k FInv y‖ ≤ C) := by
  let F : TauCeti.CoordinateSpace d → TauCeti.CoordinateSpace d := fun x ↦ x + G x
  have hF_cd : ContDiff ℝ ∞ F := contDiff_id.add hG
  have hG_lip : LipschitzWith (1 / 2 : ℝ≥0) G :=
    lipschitzWith_of_nnNorm_fderiv_le (hG.differentiable (by simp)) fun x ↦ by
      exact_mod_cast hG1 x
  have hcontr : ∀ y : TauCeti.CoordinateSpace d,
      ContractingWith (1 / 2 : ℝ≥0) (fun x ↦ y - G x) := fun y ↦
    ⟨by norm_num, fun x₁ x₂ ↦ by
      have h := hG_lip x₁ x₂
      simp only [eDist_eq_eNorm_sub, sub_sub_sub_cancel_left] at h ⊢
      rwa [← eNorm_neg, neg_sub]⟩
  let FInv : TauCeti.CoordinateSpace d → TauCeti.CoordinateSpace d :=
    fun y ↦ (hcontr y).fixedPoint (fun x ↦ y - G x)
  have hright : Function.RightInverse FInv F := fun y ↦ by
    have hfix : y - G (FInv y) = FInv y := (hcontr y).fixedPoint_isFixedPt
    change FInv y + G (FInv y) = y
    calc FInv y + G (FInv y) = (y - G (FInv y)) + G (FInv y) := by rw [hfix]
      _ = y := sub_add_cancel _ _
  have hleft : Function.LeftInverse FInv F := fun x ↦ by
    have hx : Function.IsFixedPt (fun z ↦ F x - G z) x := by
      change (x + G x) - G x = x; exact add_sub_cancel_right x (G x)
    exact ((hcontr (F x)).fixedPoint_unique hx).symm
  have hF_deriv_eq : ∀ x, fderiv ℝ F x =
      ContinuousLinearMap.id ℝ (TauCeti.CoordinateSpace d) + fderiv ℝ G x := fun x ↦
    ((hasFDerivAt_id x).add (hG.differentiable (by simp) x).hasFDerivAt).fderiv
  have hF_equiv : ∀ x, ∃ e : TauCeti.CoordinateSpace d ≃L[ℝ] TauCeti.CoordinateSpace d,
      (e : TauCeti.CoordinateSpace d →L[ℝ] TauCeti.CoordinateSpace d) = fderiv ℝ F x ∧
      ‖(e.symm : TauCeti.CoordinateSpace d →L[ℝ] TauCeti.CoordinateSpace d)‖ ≤ 2 := by
    intro x
    have hlow : ∀ v, (1 / 2 : ℝ) * ‖v‖ ≤ ‖fderiv ℝ F x v‖ := fun v ↦ by
      rw [hF_deriv_eq x, add_apply, ContinuousLinearMap.id_apply]
      have h1 : ‖fderiv ℝ G x v‖ ≤ (1 / 2) * ‖v‖ :=
        ((fderiv ℝ G x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hG1 x) (norm_nonneg v))
      have h2 := norm_sub_norm_le v (-(fderiv ℝ G x v))
      rw [sub_neg_eq_add, norm_neg] at h2
      linarith
    have hinj : Function.Injective (fderiv ℝ F x).toLinearMap := fun v₁ v₂ hv ↦ by
      have hsub : fderiv ℝ F x (v₁ - v₂) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hv
      have h0 : (1 / 2 : ℝ) * ‖v₁ - v₂‖ ≤ 0 := by simpa [hsub] using hlow (v₁ - v₂)
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))
    let eLin : TauCeti.CoordinateSpace d ≃ₗ[ℝ] TauCeti.CoordinateSpace d :=
      LinearEquiv.ofBijective (fderiv ℝ F x).toLinearMap
        ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let e : TauCeti.CoordinateSpace d ≃L[ℝ] TauCeti.CoordinateSpace d :=
      eLin.toContinuousLinearEquiv
    refine ⟨e, rfl, ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w ↦ ?_⟩
    have h := hlow (e.symm w)
    have hew : fderiv ℝ F x (e.symm w) = w := e.apply_symm_apply w
    rw [hew] at h
    change ‖e.symm w‖ ≤ 2 * ‖w‖
    linarith
  have hFInv_cd : ContDiff ℝ ∞ FInv := by
    rw [contDiff_iff_contDiffAt]
    intro y
    obtain ⟨e, he, _⟩ := hF_equiv (FInv y)
    have hhas : HasFDerivAt F (e : TauCeti.CoordinateSpace d →L[ℝ] TauCeti.CoordinateSpace d)
        (FInv y) := by
      rw [he]; exact (hF_cd.differentiable (by simp) _).hasFDerivAt
    have hloc := hF_cd.contDiffAt.to_localInverse hhas (by simp)
    have hev : FInv =ᶠ[𝓝 y] (hF_cd.contDiffAt.localInverse hhas (by simp)) := by
      let φ := hF_cd.contDiffAt.toOpenPartialHomeomorph F hhas (by simp)
      have hmem : y ∈ φ.target := by
        have h1 : φ (FInv y) ∈ φ.target :=
          φ.map_source (hF_cd.contDiffAt.mem_toOpenPartialHomeomorph_source hhas (by simp))
        have h2 : φ (FInv y) = y := hright y
        rwa [h2] at h1
      filter_upwards [φ.open_target.mem_nhds hmem] with z hz
      have hrt : F (hF_cd.contDiffAt.localInverse hhas (by simp) z) = z := φ.right_inv hz
      calc FInv z = FInv (F (hF_cd.contDiffAt.localInverse hhas (by simp) z)) :=
            congrArg FInv hrt.symm
        _ = hF_cd.contDiffAt.localInverse hhas (by simp) z := hleft _
    rw [hright y] at hloc
    exact hloc.congr_of_eventuallyEq hev
  have hB0 : ∀ y, ‖fderiv ℝ FInv y‖ ≤ 2 := fun y ↦ by
    obtain ⟨e, he, hebd⟩ := hF_equiv (FInv y)
    have hcomp : fderiv ℝ F (FInv y) ∘L fderiv ℝ FInv y =
        ContinuousLinearMap.id ℝ (TauCeti.CoordinateSpace d) := by
      have h1 : HasFDerivAt (F ∘ FInv) ((fderiv ℝ F (FInv y)).comp (fderiv ℝ FInv y)) y :=
        (hF_cd.differentiable (by simp) _).hasFDerivAt.comp y
          (hFInv_cd.differentiable (by simp) _).hasFDerivAt
      rw [show F ∘ FInv = id from funext hright] at h1
      exact h1.unique (hasFDerivAt_id y)
    have hf : fderiv ℝ FInv y = e.symm := by
      apply ContinuousLinearMap.ext; intro w
      apply e.injective
      have h1 : fderiv ℝ F (FInv y) (fderiv ℝ FInv y w) = w := by
        simpa using congrArg (fun L ↦ L w) hcomp
      change (e : TauCeti.CoordinateSpace d →L[ℝ] _) (fderiv ℝ FInv y w) = e (e.symm w)
      rw [he, h1, e.apply_symm_apply]
    rw [hf]
    exact hebd
  have hF_bd : ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ k F x‖ ≤ C := by
    intro k hk
    obtain ⟨C, hC, hbd⟩ := hG_bd k hk
    refine ⟨1 + C, by linarith, fun x ↦ ?_⟩
    have hid_bd : ‖iteratedFDeriv ℝ k (id : TauCeti.CoordinateSpace d → _) x‖ ≤ 1 := by
      by_cases hk1 : k = 1
      · subst hk1
        rw [norm_iteratedFDeriv_one, fderiv_id]
        exact ContinuousLinearMap.norm_id_le
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [← norm_iteratedFDeriv_fderiv,
          show fderiv ℝ (id : TauCeti.CoordinateSpace d → _) =
            fun _ ↦ ContinuousLinearMap.id ℝ (TauCeti.CoordinateSpace d) from
              funext fun _ ↦ fderiv_id,
          iteratedFDeriv_const_of_ne (by omega)]
        simp
    have hadd : iteratedFDeriv ℝ k F x =
        iteratedFDeriv ℝ k (id : TauCeti.CoordinateSpace d → _) x +
          iteratedFDeriv ℝ k G x :=
      congrFun (iteratedFDeriv_add (contDiff_id.of_le (by exact_mod_cast le_top))
        (hG.of_le (by exact_mod_cast le_top))) x
    rw [hadd]
    exact (norm_add_le _ _).trans (add_le_add hid_bd (hbd x))
  exact ⟨FInv, hleft, hright, hFInv_cd,
    inv_bound_of_identityPerturbation hF_cd hFInv_cd hright hF_bd hB0⟩

/-- Perturbing the identity by a smooth map `G` with `‖DG‖ ≤ 1/2` and bounded positive-order
derivatives produces a global $C_b^\infty$-diffeomorphism. -/
noncomputable def ofIdentityPerturbation
    (G : TauCeti.CoordinateSpace d → TauCeti.CoordinateSpace d)
    (hG : ContDiff ℝ ∞ G)
    (hG_bd : ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ k G x‖ ≤ C)
    (hG1 : ∀ x, ‖fderiv ℝ G x‖ ≤ 1 / 2) : GlobalCbDiff d where
  toFun x := x + G x
  invFun := (exists_inv_of_identityPerturbation G hG hG_bd hG1).choose
  left_inv := (exists_inv_of_identityPerturbation G hG hG_bd hG1).choose_spec.1
  right_inv := (exists_inv_of_identityPerturbation G hG hG_bd hG1).choose_spec.2.1
  contDiff_toFun := contDiff_id.add hG
  contDiff_invFun := (exists_inv_of_identityPerturbation G hG hG_bd hG1).choose_spec.2.2.1
  bound_toFun k hk := by
    obtain ⟨C, hC, hbd⟩ := hG_bd k hk
    refine ⟨1 + C, by linarith, fun x ↦ ?_⟩
    have hid_bd : ‖iteratedFDeriv ℝ k (id : TauCeti.CoordinateSpace d → _) x‖ ≤ 1 := by
      by_cases hk1 : k = 1
      · subst hk1
        rw [norm_iteratedFDeriv_one, fderiv_id]
        exact ContinuousLinearMap.norm_id_le
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [← norm_iteratedFDeriv_fderiv,
          show fderiv ℝ (id : TauCeti.CoordinateSpace d → _) =
            fun _ ↦ ContinuousLinearMap.id ℝ (TauCeti.CoordinateSpace d) from
              funext fun _ ↦ fderiv_id,
          iteratedFDeriv_const_of_ne (by omega)]
        simp
    have hadd : iteratedFDeriv ℝ k (fun z ↦ z + G z) x =
        iteratedFDeriv ℝ k (id : TauCeti.CoordinateSpace d → _) x +
          iteratedFDeriv ℝ k G x :=
      congrFun (iteratedFDeriv_add (contDiff_id.of_le (by exact_mod_cast le_top))
        (hG.of_le (by exact_mod_cast le_top))) x
    rw [hadd]
    exact (norm_add_le _ _).trans (add_le_add hid_bd (hbd x))
  bound_invFun := (exists_inv_of_identityPerturbation G hG hG_bd hG1).choose_spec.2.2.2

@[simp] lemma ofIdentityPerturbation_toFun
    (G : TauCeti.CoordinateSpace d → TauCeti.CoordinateSpace d)
    (hG : ContDiff ℝ ∞ G)
    (hG_bd : ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ k G x‖ ≤ C)
    (hG1 : ∀ x, ‖fderiv ℝ G x‖ ≤ 1 / 2) (x : TauCeti.CoordinateSpace d) :
    (ofIdentityPerturbation G hG hG_bd hG1).toFun x = x + G x := by
  have h : (ofIdentityPerturbation G hG hG_bd hG1).toFun = fun z ↦ z + G z := rfl
  exact congrFun h x

private lemma comp_symm_perturbation_bounds
    (A : TauCeti.CoordinateSpace d ≃L[ℝ] TauCeti.CoordinateSpace d)
    (R : TauCeti.CoordinateSpace d → TauCeti.CoordinateSpace d)
    (hR : ContDiff ℝ ∞ R)
    (hR_bd : ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ k R x‖ ≤ C)
    (hR1 : ∀ x, ‖(A.symm : TauCeti.CoordinateSpace d →L[ℝ] TauCeti.CoordinateSpace d)‖ *
      ‖fderiv ℝ R x‖ ≤ 1 / 2) :
    ContDiff ℝ ∞ (fun x ↦ A.symm (R x)) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ k (fun z ↦ A.symm (R z)) x‖ ≤ C) ∧
    (∀ x, ‖fderiv ℝ (fun z ↦ A.symm (R z)) x‖ ≤ 1 / 2) := by
  let L : TauCeti.CoordinateSpace d →L[ℝ] TauCeti.CoordinateSpace d := A.symm.toContinuousLinearMap
  refine ⟨L.contDiff.comp hR, fun k hk ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨C, hC, hbd⟩ := hR_bd k hk
    refine ⟨‖L‖ * C, by positivity, fun x ↦ ?_⟩
    have hcomp : (fun z ↦ A.symm (R z)) = L ∘ R := rfl
    rw [hcomp]
    exact (L.norm_iteratedFDeriv_comp_left hR.contDiffAt (by exact_mod_cast le_top) (n := k)).trans
      (mul_le_mul_of_nonneg_left (hbd x) (norm_nonneg _))
  · have hf : fderiv ℝ (fun z ↦ A.symm (R z)) x = L.comp (fderiv ℝ R x) :=
      (L.hasFDerivAt.comp x (hR.differentiable (by simp) x).hasFDerivAt).fderiv
    rw [hf]
    exact (ContinuousLinearMap.opNorm_comp_le L (fderiv ℝ R x)).trans (hR1 x)

/-- Small $C_b^\infty$ perturbation of an invertible affine map `x ↦ c + A x + R x`. -/
noncomputable def ofAffinePerturbation (c : TauCeti.CoordinateSpace d)
    (A : TauCeti.CoordinateSpace d ≃L[ℝ] TauCeti.CoordinateSpace d)
    (R : TauCeti.CoordinateSpace d → TauCeti.CoordinateSpace d)
    (hR : ContDiff ℝ ∞ R)
    (hR_bd : ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ k R x‖ ≤ C)
    (hR1 : ∀ x, ‖(A.symm : TauCeti.CoordinateSpace d →L[ℝ] TauCeti.CoordinateSpace d)‖ *
      ‖fderiv ℝ R x‖ ≤ 1 / 2) : GlobalCbDiff d :=
  (ofAffine c A).comp (ofIdentityPerturbation (fun x ↦ A.symm (R x))
    (comp_symm_perturbation_bounds A R hR hR_bd hR1).1
    (comp_symm_perturbation_bounds A R hR hR_bd hR1).2.1
    (comp_symm_perturbation_bounds A R hR hR_bd hR1).2.2)

@[simp] lemma ofAffinePerturbation_apply (c : TauCeti.CoordinateSpace d)
    (A : TauCeti.CoordinateSpace d ≃L[ℝ] TauCeti.CoordinateSpace d)
    (R : TauCeti.CoordinateSpace d → TauCeti.CoordinateSpace d)
    (hR : ContDiff ℝ ∞ R)
    (hR_bd : ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ k R x‖ ≤ C)
    (hR1 : ∀ x, ‖(A.symm : TauCeti.CoordinateSpace d →L[ℝ] TauCeti.CoordinateSpace d)‖ *
      ‖fderiv ℝ R x‖ ≤ 1 / 2)
    (x : TauCeti.CoordinateSpace d) :
    (ofAffinePerturbation c A R hR hR_bd hR1).toFun x = c + A x + R x := by
  simp only [ofAffinePerturbation, comp_toFun, ofAffine_toFun, ofIdentityPerturbation_toFun]
  rw [map_add, A.apply_symm_apply, add_assoc]

/-- Identity global $C_b^\infty$-diffeomorphism on $\mathbb{R}^d$. -/
@[expose] def id : GlobalCbDiff d :=
  ofAffine 0 (ContinuousLinearEquiv.refl ℝ (TauCeti.CoordinateSpace d))

@[simp] lemma id_toFun (x : TauCeti.CoordinateSpace d) :
    (GlobalCbDiff.id (d := d)).toFun x = x := by
  simp [GlobalCbDiff.id]

@[simp] lemma id_invFun (y : TauCeti.CoordinateSpace d) :
    (GlobalCbDiff.id (d := d)).invFun y = y := by
  simp [GlobalCbDiff.id]

end GlobalCbDiff

/-- In positive dimension, `GlobalCbDiff d` is nontrivial: the identity differs from unit
translation along the first coordinate. -/
theorem nontrivial_globalCbDiff [NeZero d] : Nontrivial (GlobalCbDiff d) := by
  refine ⟨⟨GlobalCbDiff.id,
    GlobalCbDiff.ofAffine (EuclideanSpace.single (0 : Fin d) (1 : ℝ))
      (ContinuousLinearEquiv.refl ℝ (TauCeti.CoordinateSpace d)), ?_⟩⟩
  intro h
  have h0 := congrArg (fun Φ : GlobalCbDiff d ↦ Φ.toFun 0 0) h
  simp at h0

end GlobalDiff

/-! ### Section 2: Sobolev Duality and Quantitative Multiplier / Pullback Bounds -/

section SobolevBounds

variable {d : ℕ}

private lemma integral_fourier_mul_eq_integral_mul_fourier
    (f g : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    ∫ ζ, 𝓕 f ζ * g ζ = ∫ x, f x * 𝓕 g x := by
  have hint : Integrable (fun p : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d ↦
      ((𝐞 (-⟪p.1, p.2⟫) : Circle) : ℂ) * f p.1 * g p.2) (volume.prod volume) := by
    have hprod : Integrable (fun p : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d ↦
        ‖f p.1‖ * ‖g p.2‖) (volume.prod volume) :=
      f.integrable.norm.mul_prod g.integrable.norm
    have hmeas : AEStronglyMeasurable
        (fun p : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d ↦
          ((𝐞 (-⟪p.1, p.2⟫) : Circle) : ℂ) * f p.1 * g p.2) (volume.prod volume) := by
      refine (((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        continuous_inner.neg)).mul (f.continuous.comp continuous_fst)).mul
        (g.continuous.comp continuous_snd)).aestronglyMeasurable
    refine hprod.mono' hmeas (.of_forall fun p ↦ ?_)
    rw [norm_mul, norm_mul, Circle.norm_coe, one_mul]
  have hL : ∫ ζ, 𝓕 f ζ * g ζ =
      ∫ ζ, ∫ x, ((𝐞 (-⟪x, ζ⟫) : Circle) : ℂ) * f x * g ζ := by
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
    dsimp only
    rw [SchwartzMap.fourier_coe, Real.fourier_eq, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [Circle.smul_def]
  have hR : ∫ x, f x * 𝓕 g x =
      ∫ x, ∫ ζ, ((𝐞 (-⟪x, ζ⟫) : Circle) : ℂ) * f x * g ζ := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [SchwartzMap.fourier_coe, Real.fourier_eq, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
    dsimp only
    rw [real_inner_comm]
    simp only [Circle.smul_def, smul_eq_mul]
    ring
  rw [hL, hR]
  exact MeasureTheory.integral_integral_swap
    (f := fun ζ x : TauCeti.CoordinateSpace d ↦
      ((𝐞 (-⟪x, ζ⟫) : Circle) : ℂ) * f x * g ζ) hint.swap

/-- Sobolev duality transfer: if `T` has formal bilinear transpose `S` on Schwartz space and
`S` is bounded on `H^r` (`r : ℕ`) with constant `M`, then `T` is bounded on `H^{-r}` with the
exact same constant `M`. -/
theorem norm_sobolevLp_neg_le_of_adjoint
    (T S : 𝓢(TauCeti.CoordinateSpace d, ℂ) →ₗ[ℂ] 𝓢(TauCeti.CoordinateSpace d, ℂ))
    (r : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hadj : ∀ u v : 𝓢(TauCeti.CoordinateSpace d, ℂ), ∫ x, T u x * v x = ∫ x, u x * S v x)
    (hS : ∀ v : 𝓢(TauCeti.CoordinateSpace d, ℂ),
      ‖sobolevLp (r : ℝ) (S v)‖ ≤ M * ‖sobolevLp (r : ℝ) v‖)
    (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    ‖sobolevLp (-(r : ℝ)) (T u)‖ ≤ M * ‖sobolevLp (-(r : ℝ)) u‖ := by
  let f : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)) := sobolevLp (-(r : ℝ)) (T u)
  have hpair : ∀ w : 𝓢(TauCeti.CoordinateSpace d, ℂ),
      ‖∫ ζ, (f : TauCeti.CoordinateSpace d → ℂ) ζ * w ζ‖ ≤
        M * ‖sobolevLp (-(r : ℝ)) u‖ * ‖w.toLp 2 volume‖ := by
    intro w
    let v : 𝓢(TauCeti.CoordinateSpace d, ℂ) := 𝓕 (SchwartzMap.smulLeftCLM ℂ (jWeight 1 (-r)) w)
    have hLHS : ∫ ζ, (f : TauCeti.CoordinateSpace d → ℂ) ζ * w ζ = ∫ x, T u x * v x := by
      have h1 : ∫ ζ, (f : TauCeti.CoordinateSpace d → ℂ) ζ * w ζ =
          ∫ ζ, 𝓕 (T u) ζ * (SchwartzMap.smulLeftCLM ℂ (jWeight 1 (-r)) w) ζ := by
        refine integral_congr_ae ?_
        filter_upwards [sobolevLp_coeFn (-(r : ℝ)) (T u)] with ζ hζ
        rw [hζ, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_jWeight 1 (-r)),
          jWeight_def]
        simp only [one_smul, smul_eq_mul]
        ring
      rw [h1, integral_fourier_mul_eq_integral_mul_fourier]
    have hRHS : ∫ x, u x * S v x =
        ∫ ζ, (sobolevLp (-(r : ℝ)) u : TauCeti.CoordinateSpace d → ℂ) ζ *
          ((((1 + ‖ζ‖ ^ 2) ^ ((r : ℝ) / 2) : ℝ) : ℂ) * 𝓕⁻ (S v) ζ) := by
      have h1 : ∫ x, u x * S v x = ∫ ζ, 𝓕 u ζ * 𝓕⁻ (S v) ζ := by
        have h := integral_fourier_mul_eq_integral_mul_fourier u (𝓕⁻ (S v))
        rw [FourierTransform.fourier_fourierInv_eq] at h
        exact h.symm
      rw [h1]
      refine integral_congr_ae ?_
      filter_upwards [sobolevLp_coeFn (-(r : ℝ)) u] with ζ hζ
      rw [hζ]
      have hcancel : (((1 + ‖ζ‖ ^ 2) ^ (-(r : ℝ) / 2) : ℝ) : ℂ) *
          (((1 + ‖ζ‖ ^ 2) ^ ((r : ℝ) / 2) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity),
          show -(r : ℝ) / 2 + (r : ℝ) / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one]
      calc 𝓕 u ζ * 𝓕⁻ (S v) ζ = 1 * (𝓕 u ζ * 𝓕⁻ (S v) ζ) := (one_mul _).symm
        _ = ((((1 + ‖ζ‖ ^ 2) ^ (-(r : ℝ) / 2) : ℝ) : ℂ) * 𝓕 u ζ) *
              ((((1 + ‖ζ‖ ^ 2) ^ ((r : ℝ) / 2) : ℝ) : ℂ) * 𝓕⁻ (S v) ζ) := by
            rw [← hcancel]; ring
    rw [hLHS, hadj u v, hRHS]
    let gSch : 𝓢(TauCeti.CoordinateSpace d, ℂ) :=
      SchwartzMap.smulLeftCLM ℂ (jWeight 1 r) (𝓕⁻ (S v))
    have hg_norm : ‖gSch.toLp 2 volume‖ = ‖sobolevLp (r : ℝ) (S v)‖ := by
      have hsq : ‖gSch.toLp 2 volume‖ ^ 2 = ‖sobolevLp (r : ℝ) (S v)‖ ^ 2 := by
        rw [l2_norm_sq_eq_integral_norm_sq, l2_norm_sq_eq_integral_norm_sq]
        have hneg := (Measure.measurePreserving_neg
          (volume : Measure (TauCeti.CoordinateSpace d))).integral_comp
          (Homeomorph.neg (TauCeti.CoordinateSpace d)).measurableEmbedding
          (fun ζ : TauCeti.CoordinateSpace d ↦
            ‖(sobolevLp (r : ℝ) (S v) : TauCeti.CoordinateSpace d → ℂ) ζ‖ ^ 2)
        rw [← hneg]
        refine integral_congr_ae ?_
        filter_upwards [gSch.coeFn_toLp 2 volume,
          (Measure.measurePreserving_neg
            (volume : Measure (TauCeti.CoordinateSpace d))).quasiMeasurePreserving.ae_eq_comp
            (sobolevLp_coeFn (r : ℝ) (S v))] with ζ h1 h2
        simp only [Function.comp_apply] at h2
        rw [h1, h2]
        have hfinv : (𝓕⁻ (S v)) ζ = (𝓕 (S v)) (-ζ) := by
          rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, SchwartzMap.fourier_coe]
        dsimp only [gSch]
        rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_jWeight 1 r), jWeight_def,
          hfinv]
        simp only [one_smul, smul_eq_mul, norm_neg]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hv_norm : ‖sobolevLp (r : ℝ) v‖ = ‖w.toLp 2 volume‖ := by
      have hsq : ‖sobolevLp (r : ℝ) v‖ ^ 2 = ‖w.toLp 2 volume‖ ^ 2 := by
        rw [l2_norm_sq_eq_integral_norm_sq, l2_norm_sq_eq_integral_norm_sq]
        have hneg := (Measure.measurePreserving_neg
          (volume : Measure (TauCeti.CoordinateSpace d))).integral_comp
          (Homeomorph.neg (TauCeti.CoordinateSpace d)).measurableEmbedding
          (fun ζ : TauCeti.CoordinateSpace d ↦
            ‖(w.toLp 2 volume : TauCeti.CoordinateSpace d → ℂ) ζ‖ ^ 2)
        rw [← hneg]
        refine integral_congr_ae ?_
        filter_upwards [sobolevLp_coeFn (r : ℝ) v,
          (Measure.measurePreserving_neg
            (volume : Measure (TauCeti.CoordinateSpace d))).quasiMeasurePreserving.ae_eq_comp
            (w.coeFn_toLp 2 volume)] with ζ h1 h2
        simp only [Function.comp_apply] at h2
        rw [h1, h2]
        have hfv : 𝓕 v ζ = jWeight 1 (-r) (-ζ) * w (-ζ) := by
          have hff : (𝓕 (𝓕 (SchwartzMap.smulLeftCLM ℂ (jWeight 1 (-r)) w))) ζ =
              (𝓕⁻ (𝓕 (SchwartzMap.smulLeftCLM ℂ (jWeight 1 (-r)) w))) (-ζ) := by
            rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, neg_neg,
              SchwartzMap.fourier_coe]
          change (𝓕 (𝓕 (SchwartzMap.smulLeftCLM ℂ (jWeight 1 (-r)) w))) ζ = _
          rw [hff, FourierTransform.fourierInv_fourier_eq,
            SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_jWeight 1 (-r))]
          rfl
        rw [hfv, ← mul_assoc]
        have hcancel : (((1 + ‖ζ‖ ^ 2) ^ ((r : ℝ) / 2) : ℝ) : ℂ) * jWeight 1 (-r) (-ζ) = 1 := by
          rw [jWeight_def]
          simp only [one_smul, norm_neg]
          rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity),
            show (r : ℝ) / 2 + -(r : ℝ) / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one]
        rw [hcancel, one_mul]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hcs : ‖∫ ζ, (sobolevLp (-(r : ℝ)) u : TauCeti.CoordinateSpace d → ℂ) ζ *
        ((((1 + ‖ζ‖ ^ 2) ^ ((r : ℝ) / 2) : ℝ) : ℂ) * 𝓕⁻ (S v) ζ)‖ ≤
        ‖sobolevLp (-(r : ℝ)) u‖ * ‖gSch.toLp 2 volume‖ := by
      have heq : ∫ ζ, (sobolevLp (-(r : ℝ)) u : TauCeti.CoordinateSpace d → ℂ) ζ *
          ((((1 + ‖ζ‖ ^ 2) ^ ((r : ℝ) / 2) : ℝ) : ℂ) * 𝓕⁻ (S v) ζ) =
          ∫ ζ, (sobolevLp (-(r : ℝ)) u : TauCeti.CoordinateSpace d → ℂ) ζ *
            (gSch.toLp 2 volume : TauCeti.CoordinateSpace d → ℂ) ζ := by
        refine integral_congr_ae ?_
        filter_upwards [gSch.coeFn_toLp 2 volume] with ζ hζ
        rw [hζ]
        dsimp only [gSch]
        rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_jWeight 1 r), jWeight_def]
        simp only [one_smul, smul_eq_mul]
      rw [heq]
      have h1 : ‖∫ ζ : TauCeti.CoordinateSpace d,
            (sobolevLp (-(r : ℝ)) u : TauCeti.CoordinateSpace d → ℂ) ζ *
              (gSch.toLp 2 volume : TauCeti.CoordinateSpace d → ℂ) ζ‖ ≤
          ∫ ζ : TauCeti.CoordinateSpace d,
            ‖(sobolevLp (-(r : ℝ)) u : TauCeti.CoordinateSpace d → ℂ) ζ‖ *
              ‖(gSch.toLp 2 volume : TauCeti.CoordinateSpace d → ℂ) ζ‖ :=
        (norm_integral_le_integral_norm _).trans_eq
          (integral_congr_ae (.of_forall fun _ ↦ norm_mul _ _))
      have h2 := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
        (by simpa using Lp.memLp (sobolevLp (-(r : ℝ)) u))
        (by simpa using Lp.memLp (gSch.toLp 2 volume))
      have hnorm : ∀ z : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)),
          (∫ x : TauCeti.CoordinateSpace d,
            ‖(z : TauCeti.CoordinateSpace d → ℂ) x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = ‖z‖ := fun z ↦ by
        rw [show (fun x ↦ ‖(z : TauCeti.CoordinateSpace d → ℂ) x‖ ^ (2 : ℝ)) =
              (fun x ↦ ‖(z : TauCeti.CoordinateSpace d → ℂ) x‖ ^ 2) from
              funext fun _ ↦ Real.rpow_two _,
          ← l2_norm_sq_eq_integral_norm_sq, ← Real.rpow_natCast ‖z‖ 2,
          ← Real.rpow_mul (norm_nonneg _)]
        norm_num
      exact h1.trans (by simpa only [hnorm] using h2)
    calc ‖∫ ζ, (sobolevLp (-(r : ℝ)) u : TauCeti.CoordinateSpace d → ℂ) ζ *
            ((((1 + ‖ζ‖ ^ 2) ^ ((r : ℝ) / 2) : ℝ) : ℂ) * 𝓕⁻ (S v) ζ)‖
        ≤ ‖sobolevLp (-(r : ℝ)) u‖ * ‖sobolevLp (r : ℝ) (S v)‖ := by rwa [hg_norm] at hcs
      _ ≤ ‖sobolevLp (-(r : ℝ)) u‖ * (M * ‖sobolevLp (r : ℝ) v‖) :=
          mul_le_mul_of_nonneg_left (hS v) (norm_nonneg _)
      _ = M * ‖sobolevLp (-(r : ℝ)) u‖ * ‖w.toLp 2 volume‖ := by rw [hv_norm]; ring
  let φ : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ ∫ ζ, (f : TauCeti.CoordinateSpace d → ℂ) ζ * g ζ
        map_add' := fun g₁ g₂ ↦ by
          have h1 : Integrable (fun ζ ↦ (f : TauCeti.CoordinateSpace d → ℂ) ζ * g₁ ζ) volume :=
            (Lp.memLp f).integrable_mul (Lp.memLp g₁)
          have h2 : Integrable (fun ζ ↦ (f : TauCeti.CoordinateSpace d → ℂ) ζ * g₂ ζ) volume :=
            (Lp.memLp f).integrable_mul (Lp.memLp g₂)
          rw [← integral_add h1 h2]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add g₁ g₂] with ζ hζ
          rw [hζ, Pi.add_apply, mul_add]
        map_smul' := fun c g ↦ by
          simp only [RingHom.id_apply, smul_eq_mul]
          rw [← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul c g] with ζ hζ
          rw [hζ, Pi.smul_apply, smul_eq_mul, mul_left_comm] }
      ‖f‖ (fun g ↦ by
        have h1 : ‖∫ ζ : TauCeti.CoordinateSpace d,
              (f : TauCeti.CoordinateSpace d → ℂ) ζ * g ζ‖ ≤
            ∫ ζ : TauCeti.CoordinateSpace d,
              ‖(f : TauCeti.CoordinateSpace d → ℂ) ζ‖ * ‖(g : TauCeti.CoordinateSpace d → ℂ) ζ‖ :=
          (norm_integral_le_integral_norm _).trans_eq
            (integral_congr_ae (.of_forall fun _ ↦ norm_mul _ _))
        have h2 := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
          (by simpa using Lp.memLp f) (by simpa using Lp.memLp g)
        have hnorm : ∀ z : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)),
            (∫ x : TauCeti.CoordinateSpace d,
              ‖(z : TauCeti.CoordinateSpace d → ℂ) x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = ‖z‖ := fun z ↦ by
          rw [show (fun x ↦ ‖(z : TauCeti.CoordinateSpace d → ℂ) x‖ ^ (2 : ℝ)) =
                (fun x ↦ ‖(z : TauCeti.CoordinateSpace d → ℂ) x‖ ^ 2) from
                funext fun _ ↦ Real.rpow_two _,
            ← l2_norm_sq_eq_integral_norm_sq, ← Real.rpow_natCast ‖z‖ 2,
            ← Real.rpow_mul (norm_nonneg _)]
          norm_num
        exact h1.trans (by simpa only [hnorm] using h2))
  have hφ_bd : ∀ g : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)),
      ‖φ g‖ ≤ M * ‖sobolevLp (-(r : ℝ)) u‖ * ‖g‖ := by
    have hclosed : IsClosed {g : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)) |
        ‖φ g‖ ≤ M * ‖sobolevLp (-(r : ℝ)) u‖ * ‖g‖} :=
      isClosed_le φ.continuous.norm (continuous_const.mul continuous_norm)
    have hdense : DenseRange (SchwartzMap.toLpCLM ℝ (E := TauCeti.CoordinateSpace d) ℂ 2 volume) :=
      SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
    have hsub : Set.range (SchwartzMap.toLpCLM ℝ (E := TauCeti.CoordinateSpace d) ℂ 2 volume) ⊆
        {g | ‖φ g‖ ≤ M * ‖sobolevLp (-(r : ℝ)) u‖ * ‖g‖} := by
      rintro _ ⟨w, rfl⟩
      change ‖∫ ζ, (f : TauCeti.CoordinateSpace d → ℂ) ζ * (w.toLp 2 volume : _ → ℂ) ζ‖ ≤ _
      have heq : ∫ ζ, (f : TauCeti.CoordinateSpace d → ℂ) ζ * (w.toLp 2 volume : _ → ℂ) ζ =
          ∫ ζ, (f : TauCeti.CoordinateSpace d → ℂ) ζ * w ζ := by
        refine integral_congr_ae ?_
        filter_upwards [w.coeFn_toLp 2 volume] with ζ hζ; rw [hζ]
      rw [heq]
      exact hpair w
    intro g
    have hall : (Set.univ : Set _) ⊆ {g | ‖φ g‖ ≤ M * ‖sobolevLp (-(r : ℝ)) u‖ * ‖g‖} := by
      rw [← hdense.closure_eq]; exact closure_minimal hsub hclosed
    exact hall (Set.mem_univ g)
  let gMem : MemLp (fun ζ ↦ starRingEnd ℂ ((f : TauCeti.CoordinateSpace d → ℂ) ζ)) 2 volume :=
    (Lp.memLp f).continuousLinearMap_comp Complex.conjCLE.toContinuousLinearMap
  let g := gMem.toLp (fun ζ ↦ starRingEnd ℂ ((f : TauCeti.CoordinateSpace d → ℂ) ζ))
  have hg_norm : ‖g‖ = ‖f‖ := by
    have h1 : ‖g‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [l2_norm_sq_eq_integral_norm_sq, l2_norm_sq_eq_integral_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [gMem.coeFn_toLp] with ζ hζ; rw [hζ]; simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1
  have hφg : φ g = ((‖f‖ ^ 2 : ℝ) : ℂ) := by
    have hof : (∫ ζ : TauCeti.CoordinateSpace d,
          ((‖(f : TauCeti.CoordinateSpace d → ℂ) ζ‖ ^ 2 : ℝ) : ℂ)) =
        ((∫ ζ : TauCeti.CoordinateSpace d,
          ‖(f : TauCeti.CoordinateSpace d → ℂ) ζ‖ ^ 2 : ℝ) : ℂ) := integral_ofReal
    change ∫ ζ, (f : TauCeti.CoordinateSpace d → ℂ) ζ * g ζ = _
    rw [l2_norm_sq_eq_integral_norm_sq, ← hof]
    refine integral_congr_ae ?_
    filter_upwards [gMem.coeFn_toLp] with ζ hζ
    rw [hζ, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hfin := hφ_bd g
  rw [hφg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), hg_norm] at hfin
  rcases eq_or_lt_of_le (norm_nonneg f) with hf0 | hfpos
  · rw [← hf0]; positivity
  · nlinarith

/-- Quantitative `H^r` (`r : ℕ`) bound for multiplication by a smooth function with derivatives
up to order `r` uniformly bounded by `M`. -/
theorem norm_sobolevLp_nat_mul_le (r : ℕ) (g : TauCeti.CoordinateSpace d → ℂ)
    (hg : g.HasTemperateGrowth) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ k ≤ r, ∀ x, ‖iteratedFDeriv ℝ k g x‖ ≤ M)
    (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    ‖sobolevLp (r : ℝ) (SchwartzMap.smulLeftCLM ℂ g u)‖ ≤
      ((d + 1 : ℝ) ^ r * (1 + ∑ k ∈ Finset.Icc 1 r, (d : ℝ) ^ k * 2 ^ k *
        ∑ i ∈ Finset.range (k + 1), (d : ℝ) ^ (k - i) * (2 * π) ^ (k - i))) * M *
        ‖sobolevLp (r : ℝ) u‖ := by
  let v := SchwartzMap.smulLeftCLM ℂ g u
  have hv_eq : (v : TauCeti.CoordinateSpace d → ℂ) = fun x ↦ g x * u x := by
    ext x; exact SchwartzMap.smulLeftCLM_apply_apply hg u x
  have hv0 : ‖v.toLp 2 volume‖ ≤ M * ‖sobolevLp (r : ℝ) u‖ := by
    have h1 : ‖v.toLp 2 volume‖ ≤ M * ‖u.toLp 2 volume‖ := by
      refine Lp.norm_le_mul_norm_of_ae_le_mul (c := M) ?_
      filter_upwards [v.coeFn_toLp 2 volume, u.coeFn_toLp 2 volume] with x h1 h2
      rw [h1, h2, SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right
        (by simpa [norm_iteratedFDeriv_zero] using hbd 0 (Nat.zero_le r) x) (norm_nonneg _)
    calc ‖v.toLp 2 volume‖ ≤ M * ‖u.toLp 2 volume‖ := h1
      _ = M * ‖sobolevLp 0 u‖ := by rw [norm_sobolevLp_zero]
      _ ≤ M * ‖sobolevLp (r : ℝ) u‖ :=
          mul_le_mul_of_nonneg_left (norm_sobolevLp_mono (Nat.cast_nonneg r) u) hM
  have hderiv : ∀ (k : ℕ) (hk : k ≤ r) (f : Fin k → Fin d),
      ‖(listCoordDerivOp (List.ofFn f) v).toLp 2 volume‖ ≤
        (2 ^ k * ∑ i ∈ Finset.range (k + 1), (d : ℝ) ^ (k - i) * (2 * π) ^ (k - i)) * M *
          ‖sobolevLp (r : ℝ) u‖ := by
    intro k hk f
    have hpt : ∀ x : TauCeti.CoordinateSpace d,
        ‖listCoordDerivOp (List.ofFn f) v x‖ ≤
          M * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
            ∑ β : Fin (k - i) → Fin d, ‖listCoordDerivOp (List.ofFn β) u x‖ := fun x ↦ by
      rw [listCoordDerivOp_apply, hv_eq]
      have h1_raw := TauCeti.norm_coordinateDeriv_le (List.ofFn f)
        ((hg.1.mul (u.smooth ⊤)).of_le (by exact_mod_cast le_top)) x
      have hlen_eq : ∀ m : ℕ, (List.ofFn f).length = m →
          ‖iteratedFDeriv ℝ (List.ofFn f).length (fun x ↦ g x * u x) x‖ =
            ‖iteratedFDeriv ℝ m (fun x ↦ g x * u x) x‖ := fun m hm ↦ by subst hm; rfl
      have h1 : ‖TauCeti.coordinateDeriv (List.ofFn f) (fun x ↦ g x * u x) x‖ ≤
          ‖iteratedFDeriv ℝ k (fun x ↦ g x * u x) x‖ :=
        h1_raw.trans_eq (hlen_eq k List.length_ofFn)
      have h2 := norm_iteratedFDeriv_mul_le hg.1 (u.smooth ⊤) x (n := k) (by exact_mod_cast le_top)
      refine (h1.trans h2).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hg_i : ‖iteratedFDeriv ℝ i g x‖ ≤ M := hbd i (hik.trans hk) x
      have hu_i : ‖iteratedFDeriv ℝ (k - i) (u : TauCeti.CoordinateSpace d → ℂ) x‖ ≤
          ∑ β : Fin (k - i) → Fin d, ‖listCoordDerivOp (List.ofFn β) u x‖ := by
        simpa only [listCoordDerivOp_apply] using
          TauCeti.norm_iteratedFDeriv_le_sum_coordinateDeriv
            (u.smooth (k - i)) x (k := k - i)
      calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i g x‖ *
              ‖iteratedFDeriv ℝ (k - i) (u : TauCeti.CoordinateSpace d → ℂ) x‖
          ≤ (k.choose i : ℝ) * M *
              ∑ β : Fin (k - i) → Fin d, ‖listCoordDerivOp (List.ofFn β) u x‖ := by gcongr
        _ = M * ((k.choose i : ℝ) *
              ∑ β : Fin (k - i) → Fin d, ‖listCoordDerivOp (List.ofFn β) u x‖) := by ring
    have hnorm_le : ‖(listCoordDerivOp (List.ofFn f) v).toLp 2 volume‖ ≤
        M * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
          ∑ β : Fin (k - i) → Fin d, ‖(listCoordDerivOp (List.ofFn β) u).toLp 2 volume‖ := by
      let termLp (i : ℕ) : Lp ℝ 2 (volume : Measure (TauCeti.CoordinateSpace d)) :=
        (k.choose i : ℝ) • ∑ β : Fin (k - i) → Fin d,
          (((listCoordDerivOp (List.ofFn β) u).memLp 2 volume).norm).toLp
            (fun x ↦ ‖listCoordDerivOp (List.ofFn β) u x‖)
      let rhsLp : Lp ℝ 2 (volume : Measure (TauCeti.CoordinateSpace d)) :=
        M • ∑ i ∈ Finset.range (k + 1), termLp i
      have hterm_ae : ∀ i : ℕ, (termLp i : TauCeti.CoordinateSpace d → ℝ) =ᵐ[volume]
          fun x ↦ (k.choose i : ℝ) *
            ∑ β : Fin (k - i) → Fin d, ‖listCoordDerivOp (List.ofFn β) u x‖ := fun i ↦ by
        have hsum_ae := Lp.coeFn_fun_finsetSum (Finset.univ : Finset (Fin (k - i) → Fin d))
          (fun β ↦ (((listCoordDerivOp (List.ofFn β) u).memLp 2 volume).norm).toLp
            (fun x ↦ ‖listCoordDerivOp (List.ofFn β) u x‖))
        have hall : ∀ᵐ x ∂volume, ∀ β : Fin (k - i) → Fin d,
            ((((listCoordDerivOp (List.ofFn β) u).memLp 2 volume).norm).toLp
              (fun z ↦ ‖listCoordDerivOp (List.ofFn β) u z‖) : _ → ℝ) x =
              ‖listCoordDerivOp (List.ofFn β) u x‖ :=
          ae_all_iff.mpr fun β ↦ MemLp.coeFn_toLp _
        let sumLp : Lp ℝ 2 (volume : Measure (TauCeti.CoordinateSpace d)) :=
          ∑ β : Fin (k - i) → Fin d,
            (((listCoordDerivOp (List.ofFn β) u).memLp 2 volume).norm).toLp
              (fun x ↦ ‖listCoordDerivOp (List.ofFn β) u x‖)
        filter_upwards [Lp.coeFn_smul (k.choose i : ℝ) sumLp, hsum_ae, hall] with x h1 h2 h3
        rw [h1, Pi.smul_apply, smul_eq_mul, h2]
        congr 1
        exact Finset.sum_congr rfl fun β _ ↦ h3 β
      have hrhs_ae : (rhsLp : TauCeti.CoordinateSpace d → ℝ) =ᵐ[volume]
          fun x ↦ M * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
            ∑ β : Fin (k - i) → Fin d, ‖listCoordDerivOp (List.ofFn β) u x‖ := by
        have hsum_ae := Lp.coeFn_fun_finsetSum (Finset.range (k + 1)) termLp
        have hall : ∀ᵐ x ∂volume, ∀ i : ℕ,
            (termLp i : TauCeti.CoordinateSpace d → ℝ) x =
              (k.choose i : ℝ) *
                ∑ β : Fin (k - i) → Fin d, ‖listCoordDerivOp (List.ofFn β) u x‖ :=
          ae_all_iff.mpr hterm_ae
        let sumTerms : Lp ℝ 2 (volume : Measure (TauCeti.CoordinateSpace d)) :=
          ∑ i ∈ Finset.range (k + 1), termLp i
        filter_upwards [Lp.coeFn_smul M sumTerms, hsum_ae, hall] with x h1 h2 h3
        rw [h1, Pi.smul_apply, smul_eq_mul, h2]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ h3 i
      have hle_lp : ‖(listCoordDerivOp (List.ofFn f) v).toLp 2 volume‖ ≤ ‖rhsLp‖ := by
        refine Lp.norm_le_norm_of_ae_le ?_
        filter_upwards [(listCoordDerivOp (List.ofFn f) v).coeFn_toLp 2 volume, hrhs_ae]
          with x h1 h2
        rw [h1, h2, Real.norm_of_nonneg (mul_nonneg hM (Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)))]
        exact hpt x
      refine hle_lp.trans ?_
      rw [show ‖rhsLp‖ = M * ‖∑ i ∈ Finset.range (k + 1), termLp i‖ by
        simp only [rhsLp, norm_smul, Real.norm_of_nonneg hM]]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)) hM
      rw [show ‖termLp i‖ = (k.choose i : ℝ) *
          ‖∑ β : Fin (k - i) → Fin d,
            (((listCoordDerivOp (List.ofFn β) u).memLp 2 volume).norm).toLp
              (fun x ↦ ‖listCoordDerivOp (List.ofFn β) u x‖)‖ by
        simp only [termLp, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]]
      refine mul_le_mul_of_nonneg_left
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ ↦ le_of_eq ?_)) (Nat.cast_nonneg _)
      have hsq : ‖(((listCoordDerivOp (List.ofFn β) u).memLp 2 volume).norm).toLp
            (fun x ↦ ‖listCoordDerivOp (List.ofFn β) u x‖)‖ ^ 2 =
          ‖(listCoordDerivOp (List.ofFn β) u).toLp 2 volume‖ ^ 2 := by
        rw [Lp.norm_def, Lp.norm_def,
          eLpNorm_congr_ae (MemLp.coeFn_toLp _),
          eLpNorm_congr_ae ((listCoordDerivOp (List.ofFn β) u).coeFn_toLp 2 volume),
          eLpNorm_norm _ (listCoordDerivOp (List.ofFn β) u).continuous.aestronglyMeasurable]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    refine hnorm_le.trans ?_
    have hβ_bd : ∀ i ∈ Finset.range (k + 1),
        ∑ β : Fin (k - i) → Fin d, ‖(listCoordDerivOp (List.ofFn β) u).toLp 2 volume‖ ≤
          (d : ℝ) ^ (k - i) * (2 * π) ^ (k - i) * ‖sobolevLp (r : ℝ) u‖ := by
      intro i _
      calc ∑ β : Fin (k - i) → Fin d, ‖(listCoordDerivOp (List.ofFn β) u).toLp 2 volume‖
          ≤ ∑ _β : Fin (k - i) → Fin d, (2 * π) ^ (k - i) * ‖sobolevLp (r : ℝ) u‖ := by
            refine Finset.sum_le_sum fun β _ ↦ ?_
            have h1 := norm_listCoordDerivOp_L2_le (List.ofFn β) u
            simp only [List.length_ofFn] at h1
            have h2 : ‖sobolevLp ((k - i : ℕ) : ℝ) u‖ ≤ ‖sobolevLp (r : ℝ) u‖ :=
              norm_sobolevLp_mono (by exact_mod_cast (Nat.sub_le k i).trans hk) u
            exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = (d : ℝ) ^ (k - i) * (2 * π) ^ (k - i) * ‖sobolevLp (r : ℝ) u‖ := by
            simp [Finset.sum_const, Fintype.card_fin, mul_assoc]
    have hch : ∀ i ∈ Finset.range (k + 1), (k.choose i : ℝ) ≤ 2 ^ k := fun i _ ↦ by
      exact_mod_cast Nat.choose_le_two_pow k i
    calc M * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
            ∑ β : Fin (k - i) → Fin d, ‖(listCoordDerivOp (List.ofFn β) u).toLp 2 volume‖
        ≤ M * ∑ i ∈ Finset.range (k + 1), (2 : ℝ) ^ k *
            ((d : ℝ) ^ (k - i) * (2 * π) ^ (k - i) * ‖sobolevLp (r : ℝ) u‖) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) hM
          exact mul_le_mul (hch i hi) (hβ_bd i hi)
            (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
      _ = (2 ^ k * ∑ i ∈ Finset.range (k + 1), (d : ℝ) ^ (k - i) * (2 * π) ^ (k - i)) * M *
            ‖sobolevLp (r : ℝ) u‖ := by
          rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
  calc ‖sobolevLp (r : ℝ) v‖
      ≤ ((d + 1 : ℝ) ^ r) * (‖v.toLp 2 volume‖ +
          ∑ k ∈ Finset.Icc 1 r, ∑ f : Fin k → Fin d,
            ‖(listCoordDerivOp (List.ofFn f) v).toLp 2 volume‖) := norm_sobolevLp_nat_le r v
    _ ≤ ((d + 1 : ℝ) ^ r) * (M * ‖sobolevLp (r : ℝ) u‖ +
          ∑ k ∈ Finset.Icc 1 r, ∑ _f : Fin k → Fin d,
            (2 ^ k * ∑ i ∈ Finset.range (k + 1), (d : ℝ) ^ (k - i) * (2 * π) ^ (k - i)) * M *
              ‖sobolevLp (r : ℝ) u‖) := by
        refine mul_le_mul_of_nonneg_left (add_le_add hv0 (Finset.sum_le_sum fun k hk ↦
          Finset.sum_le_sum fun f _ ↦ hderiv k (Finset.mem_Icc.mp hk).2 f)) (by positivity)
    _ = ((d + 1 : ℝ) ^ r * (1 + ∑ k ∈ Finset.Icc 1 r, (d : ℝ) ^ k * 2 ^ k *
          ∑ i ∈ Finset.range (k + 1), (d : ℝ) ^ (k - i) * (2 * π) ^ (k - i))) * M *
          ‖sobolevLp (r : ℝ) u‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow]
        have hsum : ∑ k ∈ Finset.Icc 1 r,
              (d : ℝ) ^ k *
                ((2 ^ k * ∑ i ∈ Finset.range (k + 1), (d : ℝ) ^ (k - i) * (2 * π) ^ (k - i)) *
                  M * ‖sobolevLp (r : ℝ) u‖) =
            (∑ k ∈ Finset.Icc 1 r, (d : ℝ) ^ k * 2 ^ k *
              ∑ i ∈ Finset.range (k + 1), (d : ℝ) ^ (k - i) * (2 * π) ^ (k - i)) *
                M * ‖sobolevLp (r : ℝ) u‖ := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hsum]; ring

/-- Uniform-in-`h ∈ (0, 1]` semiclassical `H_h^s` bound for any smooth bounded multiplier `g`. -/
theorem exists_semiclassicalSobolevLp_mul_bound (g : TauCeti.CoordinateSpace d → ℂ)
    (hg : IsCbSmooth g) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ) (_ : 0 < h), h ≤ 1 →
      ∀ u : 𝓢(TauCeti.CoordinateSpace d, ℂ),
        ‖semiclassicalSobolevLp h s (SchwartzMap.smulLeftCLM ℂ g u)‖ ≤
          C * ‖semiclassicalSobolevLp h s u‖ := by
  let k : ℤ := ⌊s⌋
  let R : ℕ := max k.natAbs (k + 1).natAbs
  have hM_ex : ∃ M : ℝ, 0 ≤ M ∧ ∀ j ≤ R, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ M := by
    choose Cg hCg_nn hCg using hg.2
    refine ⟨∑ j ∈ Finset.range (R + 1), Cg j, Finset.sum_nonneg fun j _ ↦ hCg_nn j,
      fun j hj x ↦ (hCg j x).trans
        (Finset.single_le_sum (fun r _ ↦ hCg_nn r) (Finset.mem_range.mpr (by omega)))⟩
  obtain ⟨M, hM, hMg⟩ := hM_ex
  let K (r : ℕ) : ℝ :=
    ((d + 1 : ℝ) ^ r * (1 + ∑ j ∈ Finset.Icc 1 r, (d : ℝ) ^ j * 2 ^ j *
      ∑ i ∈ Finset.range (j + 1), (d : ℝ) ^ (j - i) * (2 * π) ^ (j - i))) * M
  have hK_nn : ∀ r, 0 ≤ K r := fun r ↦ by
    refine mul_nonneg (mul_nonneg (by positivity) (add_nonneg zero_le_one
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ ↦ by positivity)))) hM
  let Ctot : ℝ := max (K k.natAbs) (K (k + 1).natAbs)
  have hCtot_nn : 0 ≤ Ctot := le_trans (hK_nn k.natAbs) (le_max_left _ _)
  refine ⟨Ctot, hCtot_nn, fun h hh hh1 u ↦ ?_⟩
  let gh : TauCeti.CoordinateSpace d → ℂ := fun z ↦ g (h • z)
  have hgh_cb : IsCbSmooth gh := by
    refine ⟨hg.1.comp (contDiff_const_smul h), fun j ↦ ?_⟩
    obtain ⟨Cj, hCj, hbd⟩ := hg.2 j
    refine ⟨h ^ j * Cj, by positivity, fun z ↦ ?_⟩
    have heq : ‖iteratedFDeriv ℝ j gh z‖ = h ^ j * ‖iteratedFDeriv ℝ j g (h • z)‖ := by
      rw [congrFun (iteratedFDeriv_comp_const_smul h (hg.1.of_le (by exact_mod_cast le_top))) z,
        norm_smul, norm_pow, Real.norm_of_nonneg hh.le]
    rw [heq]; gcongr; exact hbd (h • z)
  have hgh_bd : ∀ j ≤ R, ∀ z, ‖iteratedFDeriv ℝ j gh z‖ ≤ M := fun j hj z ↦ by
    have heq : ‖iteratedFDeriv ℝ j gh z‖ = h ^ j * ‖iteratedFDeriv ℝ j g (h • z)‖ := by
      rw [congrFun (iteratedFDeriv_comp_const_smul h (hg.1.of_le (by exact_mod_cast le_top))) z,
        norm_smul, norm_pow, Real.norm_of_nonneg hh.le]
    rw [heq]
    calc h ^ j * ‖iteratedFDeriv ℝ j g (h • z)‖
        ≤ 1 * M := mul_le_mul (pow_le_one₀ hh.le hh1) (hMg j hj (h • z)) (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  have hint_bd : ∀ m : ℤ, m.natAbs ≤ R → ∀ v : 𝓢(TauCeti.CoordinateSpace d, ℂ),
      ‖sobolevLp (m : ℝ) (SchwartzMap.smulLeftCLM ℂ gh v)‖ ≤
        K m.natAbs * ‖sobolevLp (m : ℝ) v‖ := by
    intro m hm v
    rcases Int.natAbs_eq m with hpos | hneg
    · have hm_eq : (m : ℝ) = (m.natAbs : ℝ) := by
        simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℝ) hpos
      rw [hm_eq]
      exact norm_sobolevLp_nat_mul_le m.natAbs gh hgh_cb.hasTemperateGrowth hM
        (fun j hj z ↦ hgh_bd j (hj.trans hm) z) v
    · have hm_eq : (m : ℝ) = -(m.natAbs : ℝ) := by
        simpa only [Int.cast_neg, Int.cast_natCast] using congrArg (Int.cast : ℤ → ℝ) hneg
      rw [hm_eq]
      refine norm_sobolevLp_neg_le_of_adjoint
        (SchwartzMap.smulLeftCLM ℂ gh).toLinearMap (SchwartzMap.smulLeftCLM ℂ gh).toLinearMap
        m.natAbs (hK_nn _) (fun w₁ w₂ ↦ ?_) (fun w ↦
          norm_sobolevLp_nat_mul_le m.natAbs gh hgh_cb.hasTemperateGrowth hM
            (fun j hj z ↦ hgh_bd j (hj.trans hm) z) w) v
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [ContinuousLinearMap.coe_coe,
        SchwartzMap.smulLeftCLM_apply_apply hgh_cb.hasTemperateGrowth, smul_eq_mul]
      ring
  let T : 𝓢(TauCeti.CoordinateSpace d, ℂ) →ₗ[ℂ] (TauCeti.CoordinateSpace d → ℂ) :=
    { toFun := fun v ζ ↦ (𝓕 (SchwartzMap.smulLeftCLM ℂ gh v)) ζ
      map_add' := fun v₁ v₂ ↦ by
        funext ζ
        change (𝓕 (SchwartzMap.smulLeftCLM ℂ gh (v₁ + v₂))) ζ =
          (𝓕 (SchwartzMap.smulLeftCLM ℂ gh v₁)) ζ + (𝓕 (SchwartzMap.smulLeftCLM ℂ gh v₂)) ζ
        rw [map_add, FourierTransform.fourier_add, add_apply]
      map_smul' := fun c v ↦ by
        funext ζ
        change (𝓕 (SchwartzMap.smulLeftCLM ℂ gh (c • v))) ζ =
          c * (𝓕 (SchwartzMap.smulLeftCLM ℂ gh v)) ζ
        rw [map_smul, FourierTransform.fourier_smul, smul_apply, smul_eq_mul] }
  have hT_int : ∀ m : ℤ, m.natAbs ≤ R → ∀ v : 𝓢(TauCeti.CoordinateSpace d, ℂ),
      ∃ f : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)),
        (f : TauCeti.CoordinateSpace d → ℂ) =ᵐ[volume]
          (fun ζ ↦ (((1 + ‖ζ‖ ^ 2) ^ (((m : ℝ) - 0) / 2) : ℝ) : ℂ) * T v ζ) ∧
        ‖f‖ ≤ K m.natAbs * ‖sobolevLp (m : ℝ) v‖ := fun m hm v ↦
    ⟨sobolevLp (m : ℝ) (SchwartzMap.smulLeftCLM ℂ gh v),
      by
        filter_upwards [sobolevLp_coeFn (m : ℝ) (SchwartzMap.smulLeftCLM ℂ gh v)] with ζ hζ
        change _ = (((1 + ‖ζ‖ ^ 2) ^ (((m : ℝ) - 0) / 2) : ℝ) : ℂ) *
          (𝓕 (SchwartzMap.smulLeftCLM ℂ gh v)) ζ
        simpa only [sub_zero] using hζ,
      hint_bd m hm v⟩
  have hinterp := sobolev_interpolation_of_int T k 0 (hK_nn k.natAbs) (hK_nn (k + 1).natAbs)
    (fun v ↦ (𝓕 (SchwartzMap.smulLeftCLM ℂ gh v)).continuous.aestronglyMeasurable)
    (hT_int k (le_max_left _ _))
    (by simpa [Int.cast_add, Int.cast_one] using hT_int (k + 1) (le_max_right _ _))
    (Int.floor_le s) (Int.lt_floor_add_one s).le (dilateSchwartz h hh u)
  obtain ⟨f, hfae, hfnorm⟩ := hinterp
  have hdil_eq : dilateSchwartz h hh (SchwartzMap.smulLeftCLM ℂ g u) =
      SchwartzMap.smulLeftCLM ℂ gh (dilateSchwartz h hh u) := by
    ext z
    simp only [dilateSchwartz_apply,
      SchwartzMap.smulLeftCLM_apply_apply hg.hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply hgh_cb.hasTemperateGrowth, gh, smul_eq_mul]
    ring
  have hf_eq : f = sobolevLp s (dilateSchwartz h hh (SchwartzMap.smulLeftCLM ℂ g u)) := by
    apply Lp.ext
    rw [hdil_eq]
    filter_upwards [hfae, sobolevLp_coeFn s (SchwartzMap.smulLeftCLM ℂ gh (dilateSchwartz h hh u))]
      with ζ h1 h2
    simp only [sub_zero] at h1
    exact h1.trans h2.symm
  rw [norm_semiclassicalSobolevLp_eq_dilate h hh s, norm_semiclassicalSobolevLp_eq_dilate h hh s,
    ← hf_eq]
  refine hfnorm.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hθ0 : 0 ≤ s - (k : ℝ) := sub_nonneg.mpr (Int.floor_le s)
  have hθ1 : 0 ≤ (k : ℝ) + 1 - s := sub_nonneg.mpr (Int.lt_floor_add_one s).le
  calc (K k.natAbs) ^ ((k : ℝ) + 1 - s) * (K (k + 1).natAbs) ^ (s - (k : ℝ))
      ≤ Ctot ^ ((k : ℝ) + 1 - s) * Ctot ^ (s - (k : ℝ)) := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = Ctot := by
        rcases eq_or_lt_of_le hCtot_nn with h0 | hpos
        · rw [← h0]
          by_cases hs0 : s = (k : ℝ)
          · rw [hs0]; simp
          · rw [Real.zero_rpow (sub_ne_zero.mpr hs0), mul_zero]
        · rw [← Real.rpow_add hpos, show (k : ℝ) + 1 - s + (s - (k : ℝ)) = 1 by ring,
            Real.rpow_one]


end SobolevBounds

end SemiclassicalAnalysis

end Microlocal
