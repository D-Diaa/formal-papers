/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.ComplexSphereScale.BallBridge
public import PaperLib.Analysis.Sobolev.ComplexSphereScale.SphereRegularity

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Calculus.ContDiff.Cutoff
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Smooth Collar Extensions and Quantitative $W^{k,2}(B)$ Multipliers

Develops globally bounded $C^m$ multipliers (`PaperLib.SphereSobolev.IsBoundedContDiff`,
`PaperLib.SphereSobolev.wkpBoundedSMulL`) and closed-graph weak-derivative reassembly on
$W^{m,2}(\Omega)$ (`PaperLib.SphereSobolev.isClosed_hasWeakLineDerivOn_lp`,
`PaperLib.SphereSobolev.exists_wkp_reassemble_bound`), constructs smooth compactly supported radial
collar extensions `PaperLib.SphereSobolev.collarExtendReal` and
`PaperLib.SphereSobolev.collarExtendComplex` on `ℝ^{d+1}`, proves quantitative $W^{m,2}(\Omega)$
multiplier estimates (`PaperLib.SphereSobolev.exists_norm_wkpBoundedSMulL_le`), and lifts them to
`PaperLib.SphereSobolev.complexBallCollarSMulL` and
`PaperLib.SphereSobolev.exists_norm_complexBallCollarSMulL_le`.

## References

* J.-L. Lions and E. Magenes, *Non-Homogeneous Boundary Value Problems and Applications*,
  Vol. I, Springer, 1972.
* P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, SIAM, 2011.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society, 2010.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Springer, 2011.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal InnerProductSpace

namespace PaperLib.SphereSobolev

/-! ### Section 1: Bounded $C^m$ Multipliers and Weak-Derivative Reassembly -/

section BoundedContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A scalar function `ψ : F → ℝ` is `C^m` with globally bounded derivatives of all orders `≤ m`,
defined recursively by directional differentiation. -/
def IsBoundedContDiff : ℕ → (F → ℝ) → Prop
  | 0, ψ => Continuous ψ ∧ ∃ M : ℝ, ∀ x : F, |ψ x| ≤ M
  | m + 1, ψ => ContDiff ℝ (m + 1) ψ ∧ (∃ M : ℝ, ∀ x : F, |ψ x| ≤ M) ∧
      ∀ v : F, IsBoundedContDiff m (fun x ↦ fderiv ℝ ψ x v)

theorem IsBoundedContDiff.continuous {m : ℕ} {ψ : F → ℝ} (h : IsBoundedContDiff m ψ) :
    Continuous ψ := by
  cases m with
  | zero => exact h.1
  | succ m => exact h.1.continuous

theorem IsBoundedContDiff.bounded {m : ℕ} {ψ : F → ℝ} (h : IsBoundedContDiff m ψ) :
    ∃ M : ℝ, ∀ x : F, |ψ x| ≤ M := by
  cases m with
  | zero => exact h.2
  | succ m => exact h.2.1

theorem IsBoundedContDiff.contDiff {m : ℕ} {ψ : F → ℝ} (h : IsBoundedContDiff m ψ) :
    ContDiff ℝ m ψ := by
  cases m with
  | zero => exact contDiff_zero.2 h.1
  | succ m => exact h.1

theorem IsBoundedContDiff.deriv {m : ℕ} {ψ : F → ℝ} (h : IsBoundedContDiff (m + 1) ψ) (v : F) :
    IsBoundedContDiff m (fun x ↦ fderiv ℝ ψ x v) :=
  h.2.2 v

theorem IsBoundedContDiff.of_le {m n : ℕ} (hmn : m ≤ n) {ψ : F → ℝ} (h : IsBoundedContDiff n ψ) :
    IsBoundedContDiff m ψ := by
  induction m generalizing n ψ with
  | zero => exact ⟨h.continuous, h.bounded⟩
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      exact ⟨h.1.of_le (by exact_mod_cast hmn), h.2.1,
        fun v ↦ ih (Nat.le_of_succ_le_succ hmn) (h.2.2 v)⟩

@[simp]
theorem IsBoundedContDiff.const (m : ℕ) (c : ℝ) : IsBoundedContDiff m (fun _ : F ↦ c) := by
  induction m generalizing c with
  | zero => exact ⟨continuous_const, |c|, fun _ ↦ le_rfl⟩
  | succ m ih =>
    refine ⟨contDiff_const, ⟨|c|, fun _ ↦ le_rfl⟩, fun _ ↦ ?_⟩
    simpa [fderiv_const] using ih 0

theorem IsBoundedContDiff.neg {m : ℕ} {ψ : F → ℝ} (h : IsBoundedContDiff m ψ) :
    IsBoundedContDiff m (fun x ↦ -ψ x) := by
  induction m generalizing ψ with
  | zero =>
    obtain ⟨M, hM⟩ := h.2
    exact ⟨h.1.neg, M, fun x ↦ by simpa [abs_neg] using hM x⟩
  | succ m ih =>
    obtain ⟨M, hM⟩ := h.2.1
    refine ⟨h.1.neg, ⟨M, fun x ↦ by simpa [abs_neg] using hM x⟩, fun v ↦ ?_⟩
    have hEq : (fun x ↦ fderiv ℝ (fun y ↦ -ψ y) x v) = fun x ↦ -fderiv ℝ ψ x v := by
      ext x
      rw [fderiv_fun_neg]
      rfl
    rw [hEq]
    exact ih (h.2.2 v)

theorem IsBoundedContDiff.add {m : ℕ} {ψ φ : F → ℝ}
    (hψ : IsBoundedContDiff m ψ) (hφ : IsBoundedContDiff m φ) :
    IsBoundedContDiff m (fun x ↦ ψ x + φ x) := by
  induction m generalizing ψ φ with
  | zero =>
    obtain ⟨M₁, hM₁⟩ := hψ.2
    obtain ⟨M₂, hM₂⟩ := hφ.2
    exact ⟨hψ.1.add hφ.1, M₁ + M₂, fun x ↦
      (abs_add_le _ _).trans (add_le_add (hM₁ x) (hM₂ x))⟩
  | succ m ih =>
    obtain ⟨M₁, hM₁⟩ := hψ.2.1
    obtain ⟨M₂, hM₂⟩ := hφ.2.1
    refine ⟨hψ.1.add hφ.1,
      ⟨M₁ + M₂, fun x ↦ (abs_add_le _ _).trans (add_le_add (hM₁ x) (hM₂ x))⟩, fun v ↦ ?_⟩
    have hEq : (fun x ↦ fderiv ℝ (fun y ↦ ψ y + φ y) x v) =
        fun x ↦ fderiv ℝ ψ x v + fderiv ℝ φ x v := by
      ext x
      have hd₁ : DifferentiableAt ℝ ψ x :=
        (hψ.1.differentiable (by simp)).differentiableAt
      have hd₂ : DifferentiableAt ℝ φ x :=
        (hφ.1.differentiable (by simp)).differentiableAt
      rw [fderiv_fun_add hd₁ hd₂, add_apply]
    rw [hEq]
    exact ih (hψ.2.2 v) (hφ.2.2 v)

theorem IsBoundedContDiff.sub {m : ℕ} {ψ φ : F → ℝ}
    (hψ : IsBoundedContDiff m ψ) (hφ : IsBoundedContDiff m φ) :
    IsBoundedContDiff m (fun x ↦ ψ x - φ x) := by
  simpa [sub_eq_add_neg] using hψ.add hφ.neg

theorem IsBoundedContDiff.mul {m : ℕ} {ψ φ : F → ℝ}
    (hψ : IsBoundedContDiff m ψ) (hφ : IsBoundedContDiff m φ) :
    IsBoundedContDiff m (fun x ↦ ψ x * φ x) := by
  induction m generalizing ψ φ with
  | zero =>
    obtain ⟨M₁, hM₁⟩ := hψ.2
    obtain ⟨M₂, hM₂⟩ := hφ.2
    refine ⟨hψ.1.mul hφ.1, max M₁ 0 * max M₂ 0, fun x ↦ ?_⟩
    rw [abs_mul]
    exact mul_le_mul ((hM₁ x).trans (le_max_left _ _)) ((hM₂ x).trans (le_max_left _ _))
      (abs_nonneg _) (le_max_right _ _)
  | succ m ih =>
    obtain ⟨M₁, hM₁⟩ := hψ.2.1
    obtain ⟨M₂, hM₂⟩ := hφ.2.1
    refine ⟨hψ.1.mul hφ.1, ⟨max M₁ 0 * max M₂ 0, fun x ↦ ?_⟩, fun v ↦ ?_⟩
    · rw [abs_mul]
      exact mul_le_mul ((hM₁ x).trans (le_max_left _ _)) ((hM₂ x).trans (le_max_left _ _))
        (abs_nonneg _) (le_max_right _ _)
    · have hEq : (fun x ↦ fderiv ℝ (fun y ↦ ψ y * φ y) x v) =
          fun x ↦ fderiv ℝ ψ x v * φ x + ψ x * fderiv ℝ φ x v := by
        ext x
        have hd₁ : DifferentiableAt ℝ ψ x :=
          (hψ.1.differentiable (by simp)).differentiableAt
        have hd₂ : DifferentiableAt ℝ φ x :=
          (hφ.1.differentiable (by simp)).differentiableAt
        rw [fderiv_fun_mul hd₁ hd₂]
        simp only [add_apply, smul_apply, smul_eq_mul]
        ring
      rw [hEq]
      exact (ih (hψ.2.2 v) (hφ.of_le (Nat.le_succ m))).add
        (ih (hψ.of_le (Nat.le_succ m)) (hφ.2.2 v))

theorem IsBoundedContDiff.smul {m : ℕ} (c : ℝ) {ψ : F → ℝ} (hψ : IsBoundedContDiff m ψ) :
    IsBoundedContDiff m (fun x ↦ c * ψ x) :=
  (IsBoundedContDiff.const m c).mul hψ

theorem IsBoundedContDiff.inv_of_pos {m : ℕ} {ψ : F → ℝ} {c : ℝ} (hc : 0 < c)
    (hψ : IsBoundedContDiff m ψ) (hge : ∀ x, c ≤ ψ x) :
    IsBoundedContDiff m (fun x ↦ (ψ x)⁻¹) := by
  induction m generalizing ψ with
  | zero =>
    refine ⟨hψ.1.inv₀ fun x ↦ (hc.trans_le (hge x)).ne', c⁻¹, fun x ↦ ?_⟩
    have hpos : 0 < ψ x := hc.trans_le (hge x)
    rw [abs_of_pos (inv_pos.2 hpos)]
    exact inv_anti₀ hc (hge x)
  | succ m ih =>
    refine ⟨hψ.1.inv fun x ↦ (hc.trans_le (hge x)).ne', ⟨c⁻¹, fun x ↦ ?_⟩, fun v ↦ ?_⟩
    · have hpos : 0 < ψ x := hc.trans_le (hge x)
      rw [abs_of_pos (inv_pos.2 hpos)]
      exact inv_anti₀ hc (hge x)
    · have hEq : (fun x ↦ fderiv ℝ (fun y ↦ (ψ y)⁻¹) x v) =
          fun x ↦ -(((ψ x)⁻¹ * (ψ x)⁻¹) * fderiv ℝ ψ x v) := by
        ext x
        have hd : DifferentiableAt ℝ ψ x :=
          (hψ.1.differentiable (by simp)).differentiableAt
        have hne : ψ x ≠ 0 := (hc.trans_le (hge x)).ne'
        have h1 : HasFDerivAt (fun y ↦ (ψ y)⁻¹) ((-(ψ x ^ 2)⁻¹) • fderiv ℝ ψ x) x :=
          (hasDerivAt_inv hne).comp_hasFDerivAt x hd.hasFDerivAt
        rw [h1.fderiv]
        simp only [smul_apply, smul_eq_mul, sq, mul_inv]
        ring
      rw [hEq]
      have hinv := ih (hψ.of_le (Nat.le_succ m)) hge
      exact ((hinv.mul hinv).mul (hψ.2.2 v)).neg

theorem IsBoundedContDiff.sqrt_of_pos {m : ℕ} {ψ : F → ℝ} {c : ℝ} (hc : 0 < c)
    (hψ : IsBoundedContDiff m ψ) (hge : ∀ x, c ≤ ψ x) :
    IsBoundedContDiff m (fun x ↦ Real.sqrt (ψ x)) := by
  induction m generalizing ψ with
  | zero =>
    obtain ⟨M, hM⟩ := hψ.2
    refine ⟨hψ.1.sqrt, Real.sqrt (max M 0), fun x ↦ ?_⟩
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((le_abs_self _).trans ((hM x).trans (le_max_left _ _)))
  | succ m ih =>
    obtain ⟨M, hM⟩ := hψ.2.1
    refine ⟨hψ.1.sqrt fun x ↦ (hc.trans_le (hge x)).ne', ⟨Real.sqrt (max M 0), fun x ↦ ?_⟩,
      fun v ↦ ?_⟩
    · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt ((le_abs_self _).trans ((hM x).trans (le_max_left _ _)))
    · have hEq : (fun x ↦ fderiv ℝ (fun y ↦ Real.sqrt (ψ y)) x v) =
          fun x ↦ (2⁻¹ : ℝ) * ((Real.sqrt (ψ x))⁻¹ * fderiv ℝ ψ x v) := by
        ext x
        have hd : DifferentiableAt ℝ ψ x :=
          (hψ.1.differentiable (by simp)).differentiableAt
        have hne : ψ x ≠ 0 := (hc.trans_le (hge x)).ne'
        have h1 : HasFDerivAt (fun y ↦ Real.sqrt (ψ y))
            ((1 / (2 * Real.sqrt (ψ x))) • fderiv ℝ ψ x) x :=
          (Real.hasDerivAt_sqrt hne).comp_hasFDerivAt x hd.hasFDerivAt
        rw [h1.fderiv]
        simp only [smul_apply, smul_eq_mul, one_div, mul_inv]
        ring
      rw [hEq]
      have hsq : IsBoundedContDiff m (fun x ↦ Real.sqrt (ψ x)) :=
        ih (hψ.of_le (Nat.le_succ m)) hge
      have hsq_inv : IsBoundedContDiff m (fun x ↦ (Real.sqrt (ψ x))⁻¹) :=
        hsq.inv_of_pos (Real.sqrt_pos.2 hc) fun x ↦ Real.sqrt_le_sqrt (hge x)
      exact (hsq_inv.mul (hψ.2.2 v)).smul (2⁻¹ : ℝ)

theorem IsBoundedContDiff.of_hasCompactSupport {m : ℕ} {ψ : F → ℝ}
    (hψ : ContDiff ℝ m ψ) (hcpt : HasCompactSupport ψ) :
    IsBoundedContDiff m ψ := by
  induction m generalizing ψ with
  | zero =>
    have hcont : Continuous ψ := contDiff_zero.1 hψ
    obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuous hcont
    exact ⟨hcont, M, fun x ↦ by simpa [Real.norm_eq_abs] using hM x⟩
  | succ m ih =>
    have hcont : Continuous ψ := hψ.continuous
    obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuous hcont
    refine ⟨hψ, ⟨M, fun x ↦ by simpa [Real.norm_eq_abs] using hM x⟩, fun v ↦ ?_⟩
    have hdf : ContDiff ℝ m (fun x ↦ fderiv ℝ ψ x v) :=
      (hψ.fderiv_right (m := m) (by simp)).clm_apply contDiff_const
    exact ih hdf (hcpt.fderiv_apply (𝕜 := ℝ) v)

theorem IsBoundedContDiff.comp_clm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {m : ℕ} {ψ : F → ℝ} (L : G →L[ℝ] F) (hψ : IsBoundedContDiff m ψ) :
    IsBoundedContDiff m (fun x : G ↦ ψ (L x)) := by
  induction m generalizing ψ with
  | zero =>
    obtain ⟨M, hM⟩ := hψ.2
    exact ⟨hψ.1.comp L.continuous, M, fun x ↦ hM (L x)⟩
  | succ m ih =>
    obtain ⟨M, hM⟩ := hψ.2.1
    refine ⟨hψ.1.comp L.contDiff, ⟨M, fun x ↦ hM (L x)⟩, fun v ↦ ?_⟩
    have hEq : (fun x : G ↦ fderiv ℝ (fun y ↦ ψ (L y)) x v) =
        fun x : G ↦ fderiv ℝ ψ (L x) (L v) := by
      ext x
      have hd : DifferentiableAt ℝ ψ (L x) :=
        (hψ.1.differentiable (by simp)).differentiableAt
      have h1 : HasFDerivAt (fun y : G ↦ ψ (L y)) ((fderiv ℝ ψ (L x)).comp L) x :=
        (hd.hasFDerivAt).comp x L.hasFDerivAt
      rw [h1.fderiv, ContinuousLinearMap.comp_apply]
    rw [hEq]
    exact ih (hψ.2.2 (L v))

end BoundedContDiff

section WkpOperators

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {Ω : Opens F}

/-- The weak line derivative `HasWeakLineDerivOn` is a closed relation on `L²(Ω) × L²(Ω)`. -/
theorem isClosed_hasWeakLineDerivOn_lp (v : F) :
    IsClosed {p : Lp ℝ 2 (volume.restrict (Ω : Set F)) × Lp ℝ 2 (volume.restrict (Ω : Set F)) |
      HasWeakLineDerivOn volume Ω (p.1 : F → ℝ) (p.2 : F → ℝ) v} := by
  have hchar :
      {p : Lp ℝ 2 (volume.restrict (Ω : Set F)) × Lp ℝ 2 (volume.restrict (Ω : Set F)) |
        HasWeakLineDerivOn volume Ω (p.1 : F → ℝ) (p.2 : F → ℝ) v} =
      ⋂ φ : 𝓓(Ω, ℝ),
        {p : Lp ℝ 2 (volume.restrict (Ω : Set F)) × Lp ℝ 2 (volume.restrict (Ω : Set F)) |
          ∫ x, lineDeriv ℝ (φ : F → ℝ) x v * p.1 x = -∫ x, (φ : F → ℝ) x * p.2 x} := by
    ext ⟨u, g⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, hasWeakLineDerivOn_iff_testFunction, smul_eq_mul]
    exact ⟨fun h φ ↦ h.2.2.2 φ, fun h ↦
      ⟨inferInstance, Lp.locallyIntegrableOn u Fact.out, Lp.locallyIntegrableOn g Fact.out, h⟩⟩
  rw [hchar]
  refine isClosed_iInter fun φ ↦ ?_
  have hφ_ld :
      (fun x ↦ lineDeriv ℝ (φ : F → ℝ) x v) = fun x ↦ fderiv ℝ (φ : F → ℝ) x v := by
    ext x
    exact ((φ.contDiff.differentiable (by simp)).differentiableAt).lineDeriv_eq_fderiv
  have hφ_mem : MemLp (φ : F → ℝ) 2 (volume.restrict (Ω : Set F)) :=
    (φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).restrict _
  have hdφ_mem :
      MemLp (fun x ↦ lineDeriv ℝ (φ : F → ℝ) x v) 2 (volume.restrict (Ω : Set F)) := by
    rw [hφ_ld]
    exact (((φ.contDiff.continuous_fderiv (by simp)).clm_apply
      continuous_const).memLp_of_hasCompactSupport
      (φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) v)).restrict _
  let L₁ : Lp ℝ 2 (volume.restrict (Ω : Set F)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume.restrict (Ω : Set F)) 2 2 (hdφ_mem.toLp _)
  let L₂ : Lp ℝ 2 (volume.restrict (Ω : Set F)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume.restrict (Ω : Set F)) 2 2 (hφ_mem.toLp _)
  have hL₁ : ∀ u : Lp ℝ 2 (volume.restrict (Ω : Set F)),
      ∫ x, lineDeriv ℝ (φ : F → ℝ) x v * u x = L₁ u := fun u ↦ by
    have hsupp : ∀ x, x ∉ (Ω : Set F) → lineDeriv ℝ (φ : F → ℝ) x v * u x = 0 := fun x hx ↦ by
      have h0 : fderiv ℝ (φ : F → ℝ) x v = 0 := by
        have hnot : x ∉ tsupport (fun y ↦ fderiv ℝ (φ : F → ℝ) y v) :=
          fun hm ↦ hx (φ.tsupport_subset (tsupport_fderiv_apply_subset ℝ v hm))
        exact image_eq_zero_of_notMem_tsupport (f := fun y ↦ fderiv ℝ (φ : F → ℝ) y v) hnot
      rw [congrFun hφ_ld x, h0, zero_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
    simp only [L₁, ContinuousLinearMap.lpPairing_eq_integral, ContinuousLinearMap.mul_apply']
    refine integral_congr_ae ?_
    filter_upwards [hdφ_mem.coeFn_toLp] with x hx
    rw [hx]
  have hL₂ : ∀ g : Lp ℝ 2 (volume.restrict (Ω : Set F)),
      ∫ x, (φ : F → ℝ) x * g x = L₂ g := fun g ↦ by
    have hsupp : ∀ x, x ∉ (Ω : Set F) → (φ : F → ℝ) x * g x = 0 := fun x hx ↦ by
      have h0 : (φ : F → ℝ) x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (φ.tsupport_subset hm))
      rw [h0, zero_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
    simp only [L₂, ContinuousLinearMap.lpPairing_eq_integral, ContinuousLinearMap.mul_apply']
    refine integral_congr_ae ?_
    filter_upwards [hφ_mem.coeFn_toLp] with x hx
    rw [hx]
  simp_rw [hL₁, hL₂]
  exact isClosed_eq (L₁.continuous.comp continuous_fst) (L₂.continuous.comp continuous_snd).neg

/-- Norm-controlled basis reassembly: if `u ∈ L²(Ω)` has weak derivatives along an orthonormal
basis `b` in `W^{k,2}(Ω)`, then `u` lifts to `W^{k+1,2}(Ω)` with norm controlled uniformly by
`‖u‖ + ∑ i, ‖d i‖`. -/
theorem exists_wkp_reassemble_bound {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ F) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : Lp ℝ 2 (volume.restrict (Ω : Set F))) (d : ι → Wkp volume Ω 2 k),
        (∀ i, HasWeakLineDerivOn volume Ω (u : F → ℝ) (Wkp.value k (d i) : F → ℝ) (b i)) →
        ∃ w : Wkp volume Ω 2 (k + 1),
          Wkp.value (k + 1) w = u ∧ ‖w‖ ≤ C * (‖u‖ + ∑ i, ‖d i‖) := by
  let S : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set F)) × (ι → Wkp volume Ω 2 k)) :=
    { carrier := {p | ∀ i, HasWeakLineDerivOn volume Ω (p.1 : F → ℝ)
        (Wkp.value k (p.2 i) : F → ℝ) (b i)}
      add_mem' := fun {p q} hp hq i ↦ by
        refine ((hp i).add (hq i)).congr_ae (Lp.coeFn_add p.1 q.1).symm |>.congr_ae_deriv ?_
        have hEq : Wkp.value k ((p + q).2 i) = Wkp.value k (p.2 i) + Wkp.value k (q.2 i) :=
          Wkp.value_add k (p.2 i) (q.2 i)
        rw [hEq]
        exact (Lp.coeFn_add _ _).symm
      zero_mem' := fun i ↦ by
        refine ((hasWeakLineDerivOn_const (μ := volume) (Ω := Ω) (v := b i) (0 : ℝ)).congr_ae
          (Lp.coeFn_zero ℝ 2 _).symm).congr_ae_deriv ?_
        have hEq : Wkp.value k ((0 : Lp ℝ 2 (volume.restrict (Ω : Set F)) ×
            (ι → Wkp volume Ω 2 k)).2 i) = 0 := by
          rw [← Wkp.valueL_apply]
          exact map_zero (Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) k)
        rw [hEq]
        exact (Lp.coeFn_zero ℝ 2 _).symm
      smul_mem' := fun c {p} hp i ↦ by
        refine ((hp i).const_smul c).congr_ae (Lp.coeFn_smul c p.1).symm |>.congr_ae_deriv ?_
        have hEq : Wkp.value k ((c • p).2 i) = c • Wkp.value k (p.2 i) :=
          Wkp.value_smul k c (p.2 i)
        rw [hEq]
        exact (Lp.coeFn_smul c _).symm }
  have hS_closed : IsClosed (S.carrier) := by
    have hEq : S.carrier = ⋂ i : ι,
        (fun p : Lp ℝ 2 (volume.restrict (Ω : Set F)) × (ι → Wkp volume Ω 2 k) ↦
          (p.1, Wkp.value k (p.2 i))) ⁻¹'
        {q : Lp ℝ 2 (volume.restrict (Ω : Set F)) × Lp ℝ 2 (volume.restrict (Ω : Set F)) |
          HasWeakLineDerivOn volume Ω (q.1 : F → ℝ) (q.2 : F → ℝ) (b i)} := by
      ext p; simp [S]
    rw [hEq]
    refine isClosed_iInter fun i ↦ (isClosed_hasWeakLineDerivOn_lp (Ω := Ω) (b i)).preimage ?_
    have hc : Continuous fun p : Lp ℝ 2 (volume.restrict (Ω : Set F)) × (ι → Wkp volume Ω 2 k) ↦
        Wkp.value k (p.2 i) := by
      simp_rw [← Wkp.valueL_apply]
      exact (Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) k).continuous.comp
        ((continuous_apply i).comp continuous_snd)
    exact continuous_fst.prodMk hc
  let _ : CompleteSpace S := hS_closed.completeSpace_coe
  let raw : S → Wkp volume Ω 2 (k + 1) := fun p ↦
    (Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn b p.1.1 k
      fun i ↦ ⟨p.1.2 i, p.2 i⟩).choose
  have hraw : ∀ p : S, Wkp.value (k + 1) (raw p) = p.1.1 := fun p ↦
    (Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn b p.1.1 k
      fun i ↦ ⟨p.1.2 i, p.2 i⟩).choose_spec
  let lin : S →ₗ[ℝ] Wkp volume Ω 2 (k + 1) :=
    { toFun := raw
      map_add' := fun p q ↦ Wkp.ext (k + 1) (by rw [Wkp.value_add, hraw, hraw, hraw]; rfl)
      map_smul' := fun c p ↦ Wkp.ext (k + 1) (by rw [Wkp.value_smul, hraw, hraw]; rfl) }
  let T : S →L[ℝ] Wkp volume Ω 2 (k + 1) :=
    ContinuousLinearMap.ofSeqClosedGraph (g := lin) fun u x y hu hy ↦ by
      have h1 : Tendsto (fun n ↦ Wkp.value (k + 1) (lin (u n))) atTop
          (𝓝 (Wkp.value (k + 1) y)) := by
        simp_rw [← Wkp.valueL_apply]
        exact ((Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) (k + 1)).continuous.tendsto y).comp
          hy
      have h2 : Tendsto (fun n ↦ (u n).1.1) atTop (𝓝 x.1.1) :=
        (continuous_fst.comp continuous_subtype_val).continuousAt.tendsto.comp hu
      have hEq : (fun n ↦ Wkp.value (k + 1) (lin (u n))) = fun n ↦ (u n).1.1 :=
        funext fun n ↦ hraw (u n)
      rw [hEq] at h1
      exact Wkp.ext (k + 1) ((tendsto_nhds_unique h1 h2).trans (hraw x).symm)
  refine ⟨‖T‖ + 1, by positivity, fun u d hd ↦ ?_⟩
  let p : S := ⟨(u, d), hd⟩
  refine ⟨T p, ?_, ?_⟩
  · have heq : T p = raw p := congrFun (ContinuousLinearMap.coeFn_ofSeqClosedGraph ..) p
    rw [heq]
    exact hraw p
  · have hnorm_p : ‖p‖ ≤ ‖u‖ + ∑ i, ‖d i‖ := by
      change max ‖u‖ ‖d‖ ≤ ‖u‖ + ∑ i, ‖d i‖
      refine max_le (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)) ?_
      refine le_add_of_nonneg_of_le (norm_nonneg u) ?_
      rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)]
      intro i
      exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (d j)) (Finset.mem_univ i)
    calc ‖T p‖ ≤ ‖T‖ * ‖p‖ := T.le_opNorm p
      _ ≤ (‖T‖ + 1) * (‖u‖ + ∑ i, ‖d i‖) :=
        mul_le_mul (by linarith) hnorm_p (norm_nonneg p) (by positivity)

/-- Existence of the product `ψ u` in `W^{m,2}(Ω)` for `IsBoundedContDiff m ψ`. -/
theorem exists_value_ae_eq_mul_of_isBoundedContDiff (m : ℕ) {ψ : F → ℝ}
    (hψ : IsBoundedContDiff m ψ) (u : Wkp volume Ω 2 m) :
    ∃ w : Wkp volume Ω 2 m,
      (Wkp.value m w : F → ℝ) =ᵐ[volume.restrict (Ω : Set F)]
        fun x ↦ ψ x * Wkp.value m u x := by
  have hLp : ∀ {φ : F → ℝ}, IsBoundedContDiff 0 φ → ∀ f : Lp ℝ 2 (volume.restrict (Ω : Set F)),
      ∃ g : Lp ℝ 2 (volume.restrict (Ω : Set F)),
        (g : F → ℝ) =ᵐ[volume.restrict (Ω : Set F)] fun x ↦ φ x * f x := fun {φ} hφ f ↦ by
    obtain ⟨M, hM⟩ := hφ.2
    have hmem_top : MemLp φ ∞ (volume.restrict (Ω : Set F)) :=
      memLp_top_of_bound hφ.1.aestronglyMeasurable M
        (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hM x)
    have hmem : MemLp (fun x ↦ φ x * f x) 2 (volume.restrict (Ω : Set F)) :=
      hmem_top.fun_mul (Lp.memLp f)
    exact ⟨hmem.toLp _, hmem.coeFn_toLp⟩
  induction m generalizing ψ with
  | zero => simpa only [Wkp.value_zero] using hLp hψ (Wkp.value 0 u)
  | succ m ih =>
    obtain ⟨g, hg⟩ := hLp (hψ.of_le (Nat.zero_le _)) (Wkp.value (m + 1) u)
    set b := stdOrthonormalBasis ℝ F
    refine (Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn b g m fun i ↦ ?_).imp
      fun w (hw : Wkp.value (m + 1) w = g) ↦ hw ▸ hg
    obtain ⟨d, hd⟩ := Wkp.exists_hasWeakLineDerivOn_value m u (b i)
    obtain ⟨w₁, hw₁⟩ := ih (hψ.of_le (Nat.le_succ m)) d
    obtain ⟨w₂, hw₂⟩ := ih (hψ.deriv (b i)) (Wkp.lowerOrder m u)
    refine ⟨w₁ + w₂,
      (((hd.contDiffOn_smul_of_ne_zero (hψ.contDiff.contDiffOn) (by simp)).congr_ae
        ?_).congr_ae_deriv ?_)⟩
    · filter_upwards [hg] with x hx
      rw [hx, smul_eq_mul]
    · filter_upwards [Wkp.value_add m w₁ w₂ ▸ Lp.coeFn_add (Wkp.value m w₁) (Wkp.value m w₂),
        hw₁, hw₂] with x hx h₁ h₂
      rw [hx, Pi.add_apply, h₁, h₂, ← Wkp.value_succ, smul_eq_mul, smul_eq_mul]

private def wkpBoundedSMulRaw (m : ℕ) {ψ : F → ℝ} (hψ : IsBoundedContDiff m ψ)
    (u : Wkp volume Ω 2 m) : Wkp volume Ω 2 m :=
  (exists_value_ae_eq_mul_of_isBoundedContDiff (Ω := Ω) m hψ u).choose

private theorem value_wkpBoundedSMulRaw_ae (m : ℕ) {ψ : F → ℝ} (hψ : IsBoundedContDiff m ψ)
    (u : Wkp volume Ω 2 m) :
    (Wkp.value m (wkpBoundedSMulRaw (Ω := Ω) m hψ u) : F → ℝ) =ᵐ[volume.restrict (Ω : Set F)]
      fun x ↦ ψ x * Wkp.value m u x :=
  (exists_value_ae_eq_mul_of_isBoundedContDiff (Ω := Ω) m hψ u).choose_spec

private def wkpBoundedSMulLin (m : ℕ) {ψ : F → ℝ} (hψ : IsBoundedContDiff m ψ) :
    Wkp volume Ω 2 m →ₗ[ℝ] Wkp volume Ω 2 m where
  toFun := wkpBoundedSMulRaw m hψ
  map_add' u v := Wkp.ext m (Lp.ext <| by
    filter_upwards [value_wkpBoundedSMulRaw_ae m hψ (u + v), value_wkpBoundedSMulRaw_ae m hψ u,
      value_wkpBoundedSMulRaw_ae m hψ v,
      Wkp.value_add m (wkpBoundedSMulRaw m hψ u) (wkpBoundedSMulRaw m hψ v) ▸
        Lp.coeFn_add (Wkp.value m (wkpBoundedSMulRaw m hψ u))
          (Wkp.value m (wkpBoundedSMulRaw m hψ v)),
      Wkp.value_add m u v ▸ Lp.coeFn_add (Wkp.value m u) (Wkp.value m v)]
      with x h1 h2 h3 h4 h5
    rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply, mul_add])
  map_smul' c u := Wkp.ext m (Lp.ext <| by
    rw [RingHom.id_apply]
    filter_upwards [value_wkpBoundedSMulRaw_ae m hψ (c • u), value_wkpBoundedSMulRaw_ae m hψ u,
      Wkp.value_smul m c (wkpBoundedSMulRaw m hψ u) ▸
        Lp.coeFn_smul c (Wkp.value m (wkpBoundedSMulRaw m hψ u)),
      Wkp.value_smul m c u ▸ Lp.coeFn_smul c (Wkp.value m u)] with x h1 h2 h3 h4
    rw [h1, h3, Pi.smul_apply, h2, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm])

/-- Multiplication by a globally bounded `C^m` function as a continuous linear endomorphism of
`W^{m,2}(Ω)`. -/
def wkpBoundedSMulL (m : ℕ) {ψ : F → ℝ} (hψ : IsBoundedContDiff m ψ) :
    Wkp volume Ω 2 m →L[ℝ] Wkp volume Ω 2 m :=
  ContinuousLinearMap.ofSeqClosedGraph
    (g := wkpBoundedSMulLin (Ω := Ω) m hψ) fun u x y hu hy ↦ by
    obtain ⟨M, hM⟩ := hψ.bounded
    have hval_lim : Tendsto (fun n ↦ Wkp.value m (wkpBoundedSMulLin (Ω := Ω) m hψ (u n))) atTop
        (𝓝 (Wkp.value m (wkpBoundedSMulLin (Ω := Ω) m hψ x))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hlim : Tendsto (fun n ↦ max M 0 * ‖u n - x‖) atTop (𝓝 (max M 0 * 0)) :=
        (tendsto_iff_norm_sub_tendsto_zero.1 hu).const_mul _
      rw [mul_zero] at hlim
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim
      have hsub : Wkp.value m (wkpBoundedSMulLin (Ω := Ω) m hψ (u n)) -
          Wkp.value m (wkpBoundedSMulLin (Ω := Ω) m hψ x) =
          Wkp.value m (wkpBoundedSMulRaw (Ω := Ω) m hψ (u n - x)) := by
        simp only [← Wkp.valueL_apply, ← map_sub]
        rfl
      rw [hsub]
      have hle : ‖Wkp.value m (wkpBoundedSMulRaw (Ω := Ω) m hψ (u n - x))‖ ≤
          max M 0 * ‖Wkp.value m (u n - x)‖ := by
        refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
        filter_upwards [value_wkpBoundedSMulRaw_ae (Ω := Ω) m hψ (u n - x)] with z hz
        rw [hz, norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((hM z).trans (le_max_left _ _)) (norm_nonneg _)
      exact hle.trans (mul_le_mul_of_nonneg_left (Wkp.norm_value_le m _) (le_max_right _ _))
    have hy' : Tendsto (fun n ↦ Wkp.value m (wkpBoundedSMulLin (Ω := Ω) m hψ (u n))) atTop
        (𝓝 (Wkp.value m y)) := by
      simp_rw [← Wkp.valueL_apply]
      exact ((Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) m).continuous.tendsto y).comp hy
    exact Wkp.ext m (tendsto_nhds_unique hy' hval_lim)

theorem value_wkpBoundedSMulL_ae (m : ℕ) {ψ : F → ℝ} (hψ : IsBoundedContDiff m ψ)
    (u : Wkp volume Ω 2 m) :
    (Wkp.value m (wkpBoundedSMulL (Ω := Ω) m hψ u) : F → ℝ) =ᵐ[volume.restrict (Ω : Set F)]
      fun x ↦ ψ x * Wkp.value m u x := by
  have heq : wkpBoundedSMulL (Ω := Ω) m hψ u = wkpBoundedSMulRaw (Ω := Ω) m hψ u :=
    congrFun (ContinuousLinearMap.coeFn_ofSeqClosedGraph ..) u
  rw [heq]
  exact value_wkpBoundedSMulRaw_ae (Ω := Ω) m hψ u

theorem lowerOrder_wkpBoundedSMulL (m : ℕ) {ψ : F → ℝ} (hψ : IsBoundedContDiff (m + 1) ψ)
    (u : Wkp volume Ω 2 (m + 1)) :
    Wkp.lowerOrder m (wkpBoundedSMulL (Ω := Ω) (m + 1) hψ u) =
      wkpBoundedSMulL (Ω := Ω) m (hψ.of_le (Nat.le_succ m)) (Wkp.lowerOrder m u) := by
  refine Wkp.ext m (Lp.ext ?_)
  filter_upwards [Wkp.value_succ m (wkpBoundedSMulL (Ω := Ω) (m + 1) hψ u) ▸
      value_wkpBoundedSMulL_ae (Ω := Ω) (m + 1) hψ u,
    value_wkpBoundedSMulL_ae (Ω := Ω) m (hψ.of_le (Nat.le_succ m)) (Wkp.lowerOrder m u)]
    with x h1 h2
  rw [h1, h2, ← Wkp.value_succ]

end WkpOperators

/-! ### Section 2: Smooth Collar Extensions and Quantitative $W^{k,2}(B)$ Multiplier Bound -/

section CollarExtensionsAndMultiplier

/-- Compactly supported radial collar extension of a real-valued function `f : S^d → ℝ` to
`ℝ^{d+1}`, agreeing with `f (‖x‖⁻¹ • x)` on `{2 / 3 ≤ ‖x‖ ≤ 3 / 2}` and vanishing for
`‖x‖ ≤ 1 / 3` and `2 ≤ ‖x‖`. -/
def collarExtendReal (d : ℕ) (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  ballBumpLift d x * sphereRadExt d f x

theorem collarExtendReal_def (d : ℕ)
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ) :
    collarExtendReal d f = fun x ↦ ballBumpLift d x * sphereRadExt d f x := by
  ext x; rw [collarExtendReal]

@[simp]
theorem collarExtendReal_apply (d : ℕ)
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    collarExtendReal d f x = ballBumpLift d x * sphereRadExt d f x := by
  rw [collarExtendReal]

theorem collarExtendReal_eq_on_annulus {d : ℕ}
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ)
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx1 : 2 / 3 ≤ ‖x‖) (hx2 : ‖x‖ ≤ 3 / 2) :
    collarExtendReal d f x =
      f ⟨‖x‖⁻¹ • x,
        mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (norm_pos_iff.mp (by linarith)))⟩ := by
  rw [collarExtendReal_apply, ballBumpLift_eq_one hx1 hx2, one_mul,
    sphereRadExt_of_ne_zero f (norm_pos_iff.mp (by linarith))]

theorem collarExtendReal_eq_on_collar {d : ℕ}
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ)
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx1 : 2 / 3 ≤ ‖x‖) (hx2 : ‖x‖ ≤ 1) :
    collarExtendReal d f x =
      f ⟨‖x‖⁻¹ • x,
        mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (norm_pos_iff.mp (by linarith)))⟩ :=
  collarExtendReal_eq_on_annulus f hx1 (hx2.trans (by norm_num))

theorem collarExtendReal_coe_sphere {d : ℕ}
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ)
    (θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    collarExtendReal d f (θ : EuclideanSpace ℝ (Fin (d + 1))) = f θ := by
  have hθ : ‖(θ : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := norm_eq_of_mem_sphere θ
  rw [collarExtendReal_apply, ballBumpLift_eq_one (by linarith) (by linarith), one_mul,
    sphereRadExt_coe_sphere]

theorem collarExtendReal_eq_zero_of_le {d : ℕ}
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ)
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : ‖x‖ ≤ 1 / 3) :
    collarExtendReal d f x = 0 := by
  rw [collarExtendReal_apply, ballBumpLift_eq_zero_of_le hx, zero_mul]

theorem collarExtendReal_eq_zero_of_ge {d : ℕ}
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ)
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : 2 ≤ ‖x‖) :
    collarExtendReal d f x = 0 := by
  rw [collarExtendReal_apply, ballBumpLift_eq_zero_of_ge hx, zero_mul]

theorem tsupport_collarExtendReal_subset {d : ℕ}
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ) :
    tsupport (collarExtendReal d f) ⊆ annulusClosure d := by
  refine (closure_mono fun x hx ↦ ?_).trans (tsupport_ballBumpLift_subset_annulusClosure d)
  by_contra hx0
  exact hx (by rw [collarExtendReal_apply, Function.notMem_support.mp hx0, zero_mul])

theorem hasCompactSupport_collarExtendReal {d : ℕ}
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ) :
    HasCompactSupport (collarExtendReal d f) :=
  (isCompact_annulusClosure d).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_collarExtendReal_subset f)

theorem contDiff_collarExtendReal {d k : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ} (hf : HasSphereCkReg d k f) :
    ContDiff ℝ k (collarExtendReal d f) := by
  rw [collarExtendReal_def, ← contDiffOn_univ]
  refine TauCeti.contDiffOn_smul_of_eventuallyEq_zero (isOpen_annulusOpen d)
    (fun z _ ↦ (contDiff_ballBumpLift d).contDiffAt.of_le (by simp))
    ((hasSphereCkReg_iff _ _ _).mp hf) fun z _ hz ↦ ?_
  exact notMem_tsupport_iff_eventuallyEq.mp fun hm ↦
    hz (annulusClosure_subset_annulusOpen d (tsupport_ballBumpLift_subset_annulusClosure d hm))

theorem collarExtendReal_isBoundedContDiff {d k : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ} (hf : HasSphereCkReg d k f) :
    IsBoundedContDiff k (collarExtendReal d f) :=
  IsBoundedContDiff.of_hasCompactSupport (contDiff_collarExtendReal hf)
    (hasCompactSupport_collarExtendReal f)

theorem exists_norm_iteratedFDeriv_collarExtendReal_le (d k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ,
      HasSphereCkReg d k f → ∀ j ≤ k, ∀ x : EuclideanSpace ℝ (Fin (d + 1)),
      ‖iteratedFDeriv ℝ j (collarExtendReal d f) x‖ ≤ C * sphereCkNorm d k f := by
  obtain ⟨M, hM_pos, hB_le⟩ := exists_bound_iteratedFDeriv_annulusClosure (k := k)
    (contDiff_ballBumpLift d).contDiffOn
  refine ⟨(2 : ℝ) ^ k * M, by positivity, fun f hf j hj x ↦ ?_⟩
  by_cases hx : x ∈ annulusClosure d
  · rw [collarExtendReal_def]
    exact (norm_iteratedFDeriv_mul_annulusOpen_le
      ((contDiff_ballBumpLift d).of_le (by simp)).contDiffOn
      ((hasSphereCkReg_iff _ _ _).mp hf) hM_pos.le (sphereCkNorm_nonneg d k f)
      (annulusClosure_subset_annulusOpen d hx) hj (fun l hl ↦ hB_le l (hl.trans hj) x hx)
      (fun l hl ↦ norm_iteratedFDeriv_sphereRadExt_le_sphereCkNorm hf (hl.trans hj) hx)).trans_eq
      (mul_assoc _ _ _).symm
  · have hx_supp : x ∉ tsupport (collarExtendReal d f) :=
      fun hm ↦ hx (tsupport_collarExtendReal_subset f hm)
    have h0 : iteratedFDeriv ℝ j (collarExtendReal d f) x = 0 :=
      Function.notMem_support.mp fun hm ↦ hx_supp (support_iteratedFDeriv_subset j hm)
    rw [h0, norm_zero]
    exact mul_nonneg (by positivity) (sphereCkNorm_nonneg d k f)

/-- Compactly supported radial collar extension of a complex-valued function `f : S^d → ℂ` to
`ℝ^{d+1}`, agreeing with `f (‖x‖⁻¹ • x)` on `{2 / 3 ≤ ‖x‖ ≤ 3 / 2}`. -/
def collarExtendComplex (d : ℕ) (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℂ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) : ℂ :=
  (ballBumpLift d x : ℂ) * sphereRadExt d f x

theorem collarExtendComplex_def (d : ℕ)
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℂ) :
    collarExtendComplex d f = fun x ↦ (ballBumpLift d x : ℂ) * sphereRadExt d f x := by
  ext x; rw [collarExtendComplex]

@[simp]
theorem collarExtendComplex_apply (d : ℕ)
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℂ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    collarExtendComplex d f x = (ballBumpLift d x : ℂ) * sphereRadExt d f x := by
  rw [collarExtendComplex]

theorem re_collarExtendComplex (d : ℕ)
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℂ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    (collarExtendComplex d f x).re = collarExtendReal d (fun θ ↦ (f θ).re) x := by
  rw [collarExtendComplex_apply, collarExtendReal_apply]
  simp [re_sphereRadExt]

theorem im_collarExtendComplex (d : ℕ)
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℂ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    (collarExtendComplex d f x).im = collarExtendReal d (fun θ ↦ (f θ).im) x := by
  rw [collarExtendComplex_apply, collarExtendReal_apply]
  simp [im_sphereRadExt]

theorem collarExtendComplex_eq_on_collar {d : ℕ}
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℂ)
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx1 : 2 / 3 ≤ ‖x‖) (hx2 : ‖x‖ ≤ 1) :
    collarExtendComplex d f x =
      f ⟨‖x‖⁻¹ • x,
        mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (norm_pos_iff.mp (by linarith)))⟩ := by
  rw [collarExtendComplex_apply, ballBumpLift_eq_one hx1 (hx2.trans (by norm_num)),
    Complex.ofReal_one, one_mul, sphereRadExt_of_ne_zero f (norm_pos_iff.mp (by linarith))]

theorem collarExtendComplex_coe_sphere {d : ℕ}
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℂ)
    (θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    collarExtendComplex d f (θ : EuclideanSpace ℝ (Fin (d + 1))) = f θ := by
  have hθ : ‖(θ : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := norm_eq_of_mem_sphere θ
  rw [collarExtendComplex_apply, ballBumpLift_eq_one (by linarith) (by linarith),
    Complex.ofReal_one, one_mul, sphereRadExt_coe_sphere]

theorem collarExtendComplex_eq_zero_of_le {d : ℕ}
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℂ)
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : ‖x‖ ≤ 1 / 3) :
    collarExtendComplex d f x = 0 := by
  rw [collarExtendComplex_apply, ballBumpLift_eq_zero_of_le hx, Complex.ofReal_zero, zero_mul]

theorem collarExtendComplex_eq_zero_of_ge {d : ℕ}
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℂ)
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : 2 ≤ ‖x‖) :
    collarExtendComplex d f x = 0 := by
  rw [collarExtendComplex_apply, ballBumpLift_eq_zero_of_ge hx, Complex.ofReal_zero, zero_mul]

theorem contDiff_collarExtendComplex {d k : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℂ} (hf : HasSphereCkReg d k f) :
    ContDiff ℝ k (collarExtendComplex d f) := by
  have h1 := Complex.ofRealCLM.contDiff.comp (contDiff_collarExtendReal hf.re)
  have h2 :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).contDiff.comp
      (contDiff_collarExtendReal hf.im)
  have heq : (Complex.ofRealCLM ∘ collarExtendReal d (fun θ ↦ (f θ).re)) +
      (((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I) ∘
        collarExtendReal d (fun θ ↦ (f θ).im)) = collarExtendComplex d f := by
    ext x
    simp only [Pi.add_apply, Function.comp_apply, Complex.ofRealCLM_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, Complex.real_smul,
      ← re_collarExtendComplex, ← im_collarExtendComplex, Complex.re_add_im]
  rw [← heq]
  exact h1.add h2

private lemma wkpLineDerivL_lowerOrder {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}
    (k : ℕ) (v : E) (u : Wkp (volume : Measure E) Ω 2 (k + 2)) :
    Wkp.lowerOrder k (Wkp.lineDerivL v (k + 1) u) =
      Wkp.lineDerivL v k (Wkp.lowerOrder (k + 1) u) := by
  symm; refine Wkp.lineDerivL_eq_of_hasWeakLineDerivOn ?_
  simpa only [← Wkp.value_succ] using Wkp.hasWeakLineDerivOn_lineDerivL v (k + 1) u

private lemma wkpLineDerivL_zero_ae {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}
    (v : E) (u : Wkp (volume : Measure E) Ω 2 1) :
    (Wkp.lineDerivL v 0 u : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ ⟪W1p.gradient u x, v⟫_ℝ := by
  have h1 := Wkp.hasWeakLineDerivOn_lineDerivL (mu := volume) (Omega := Ω) (p := 2) v 0 u
  have h2 : HasWeakLineDerivOn volume Ω (W1p.value u) (fun x ↦ ⟪W1p.gradient u x, v⟫_ℝ) v := by
    simpa only [innerSL_apply_apply] using (W1p.hasWeakFDerivOn u).hasWeakLineDerivOn v
  rw [Wkp.value_zero, Wkp.value_one u] at h1; exact h1.ae_eq h2

private def contractIterGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (v : E) :
    (j : ℕ) → IteratedGradient E (j + 1) →L[ℝ] IteratedGradient E j
  | 0 => LinearMap.mkContinuous
      { toFun := fun A : E →L[ℝ] E ↦ ContinuousLinearMap.adjoint A v
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
      ‖v‖ fun A ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        exact ((ContinuousLinearMap.adjoint A).le_opNorm v).trans_eq
          (by rw [ContinuousLinearMap.adjoint.norm_map, mul_comm])
  | j + 1 => ContinuousLinearMap.compL ℝ E _ _ (contractIterGrad v j)

private lemma contractIterGrad_zero_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (v : E) (A : E →L[ℝ] E) :
    contractIterGrad v 0 A = ContinuousLinearMap.adjoint A v := by
  rw [contractIterGrad, LinearMap.mkContinuous_apply]; rfl

private lemma contractIterGrad_succ_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (v : E) (j : ℕ)
    (A : IteratedGradient E (j + 2)) (h : E) :
    contractIterGrad v (j + 1) A h = contractIterGrad v j (A h) := by
  rw [contractIterGrad, ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply]

private theorem opNorm_contractIterGrad_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (v : E) :
    ∀ j : ℕ, ‖contractIterGrad v j‖ ≤ ‖v‖
  | 0 => LinearMap.mkContinuous_norm_le _ (norm_nonneg v) _
  | j + 1 => ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun A ↦
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg v) (norm_nonneg A)) fun h ↦ by
        rw [contractIterGrad_succ_apply]
        calc ‖contractIterGrad v j (A h)‖
            ≤ ‖contractIterGrad v j‖ * ‖A h‖ := (contractIterGrad v j).le_opNorm (A h)
          _ ≤ ‖v‖ * (‖A‖ * ‖h‖) :=
              mul_le_mul (opNorm_contractIterGrad_le v j) (A.le_opNorm h) (norm_nonneg _)
                (norm_nonneg v)
          _ = (‖v‖ * ‖A‖) * ‖h‖ := (mul_assoc _ _ _).symm

private theorem iteratedGradient_wkpLineDerivL {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Opens E} (v : E) : ∀ (k : ℕ) (u : Wkp (volume : Measure E) Ω 2 (k + 2)),
      Wkp.iteratedGradient k (Wkp.lineDerivL v (k + 1) u) =
        (contractIterGrad v k).compLp (Wkp.iteratedGradient (k + 1) u)
  | 0, u => Lp.ext <| by
      have hval_ae : (Wkp.value 1 (Wkp.lineDerivL v 1 u) : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
          ((innerSL ℝ v).compLp (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) : E → ℝ) := by
        have h1 := Wkp.hasWeakLineDerivOn_lineDerivL (mu := volume) (Omega := Ω) (p := 2) v 1 u
        have h2 : HasWeakLineDerivOn (volume : Measure E) Ω (Wkp.value 1 (Wkp.lowerOrder 1 u))
            (((innerSL ℝ v).compLp (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) :
              Lp ℝ 2 _) : E → ℝ) v := by
          refine ((Wkp.hasWeakFDerivOn_value (Wkp.lowerOrder 1 u)).hasWeakLineDerivOn
            v).congr_ae_deriv ?_
          filter_upwards [(innerSL ℝ v).coeFn_compLp
            (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u))] with x hx
          rw [hx, innerSL_apply_apply, innerSL_apply_apply, real_inner_comm]
        rw [Wkp.value_succ 1 u] at h1; exact h1.ae_eq h2
      have hd2 : HasWeakFDerivOn (volume : Measure E) Ω (Wkp.value 1 (Wkp.lineDerivL v 1 u))
          (fun x ↦ innerSL ℝ
            (((contractIterGrad v 0).compLp (Wkp.iteratedGradient 1 u) : Lp E 2 _) x)) := by
        refine (((Wkp.hasWeakFDerivOn_iteratedGradient 0 u).clm_comp
          (innerSL ℝ v)).congr_ae ?_).congr_ae_deriv ?_
        · filter_upwards [(innerSL ℝ v).coeFn_compLp
            (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)), hval_ae] with x hx1 hx2; rw [hx2, hx1]
        · filter_upwards [(contractIterGrad v 0).coeFn_compLp (Wkp.iteratedGradient 1 u)]
            with x hx
          ext h; rw [hx, innerSL_apply_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
            contractIterGrad_zero_apply]
          exact (ContinuousLinearMap.adjoint_inner_left (Wkp.iteratedGradient 1 u x) h v).symm
      filter_upwards [(Wkp.hasWeakFDerivOn_value (Wkp.lineDerivL v 1 u)).ae_eq hd2] with x hx
      exact innerSL_inj.mp hx
  | k + 1, u => Lp.ext <| by
      have hlow : Wkp.iteratedGradient k (Wkp.lowerOrder (k + 1) (Wkp.lineDerivL v (k + 2) u)) =
          (contractIterGrad v k).compLp
            (Wkp.iteratedGradient (k + 1) (Wkp.lowerOrder (k + 2) u)) := by
        rw [wkpLineDerivL_lowerOrder]
        exact iteratedGradient_wkpLineDerivL v k (Wkp.lowerOrder (k + 2) u)
      have hd2 : HasWeakFDerivOn (volume : Measure E) Ω
          (Wkp.iteratedGradient k (Wkp.lowerOrder (k + 1) (Wkp.lineDerivL v (k + 2) u)))
          ((contractIterGrad v (k + 1)).compLp (Wkp.iteratedGradient (k + 2) u)) := by
        rw [hlow]
        refine (((Wkp.hasWeakFDerivOn_iteratedGradient (k + 1) u).clm_comp
          (contractIterGrad v k)).congr_ae ?_).congr_ae_deriv ?_
        · filter_upwards [(contractIterGrad v k).coeFn_compLp
            (Wkp.iteratedGradient (k + 1) (Wkp.lowerOrder (k + 2) u))] with x hx; exact hx.symm
        · filter_upwards [(contractIterGrad v (k + 1)).coeFn_compLp
            (Wkp.iteratedGradient (k + 2) u)] with x hx
          ext h; rw [hx, ContinuousLinearMap.comp_apply, contractIterGrad_succ_apply]
      exact (Wkp.hasWeakFDerivOn_iteratedGradient k (Wkp.lineDerivL v (k + 2) u)).ae_eq hd2

private theorem norm_wkpLineDerivL_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} (v : E) :
    ∀ (k : ℕ) (u : Wkp (volume : Measure E) Ω 2 (k + 1)), ‖Wkp.lineDerivL v k u‖ ≤ ‖v‖ * ‖u‖
  | 0, u => by
      have heq : Wkp.lineDerivL v 0 u = (innerSL ℝ v).compLp (W1p.gradient u) := Lp.ext <| by
        filter_upwards [wkpLineDerivL_zero_ae v u,
          (innerSL ℝ v).coeFn_compLp (W1p.gradient u)] with x hx1 hx2
        rw [hx1, hx2, innerSL_apply_apply, real_inner_comm]
      rw [heq]
      refine (ContinuousLinearMap.norm_compLp_le (innerSL ℝ v) (W1p.gradient u)).trans ?_
      rw [innerSL_apply_norm]
      exact mul_le_mul_of_nonneg_left (W1p.norm_gradient_le u) (norm_nonneg v)
  | k + 1, u => by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
        Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq k,
        Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq (k + 1),
        mul_add, wkpLineDerivL_lowerOrder, iteratedGradient_wkpLineDerivL]
      have hlow : ‖Wkp.lineDerivL v k (Wkp.lowerOrder (k + 1) u)‖ ^ 2 ≤
          ‖v‖ ^ 2 * ‖Wkp.lowerOrder (k + 1) u‖ ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
          (norm_wkpLineDerivL_le v k (Wkp.lowerOrder (k + 1) u)) 2
      have hgrad : ‖(contractIterGrad v k).compLp (Wkp.iteratedGradient (k + 1) u)‖ ≤
          ‖v‖ * ‖Wkp.iteratedGradient (k + 1) u‖ :=
        (ContinuousLinearMap.norm_compLp_le _ _).trans
          (mul_le_mul_of_nonneg_right (opNorm_contractIterGrad_le v k) (norm_nonneg _))
      exact add_le_add hlow (by simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hgrad 2)

private theorem wkpLineDerivL_wkpBoundedSMulL_aux {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Ω : Opens F} (m : ℕ) {ψ : F → ℝ} (hψ : IsBoundedContDiff (m + 1) ψ)
    (v : F) (u : Wkp (volume : Measure F) Ω 2 (m + 1)) :
    Wkp.lineDerivL v m (wkpBoundedSMulL (Ω := Ω) (m + 1) hψ u) =
      wkpBoundedSMulL (Ω := Ω) m (hψ.of_le (Nat.le_succ m)) (Wkp.lineDerivL v m u) +
        wkpBoundedSMulL (Ω := Ω) m (hψ.deriv v) (Wkp.lowerOrder m u) := by
  refine Wkp.lineDerivL_eq_of_hasWeakLineDerivOn ?_
  have hleib := (Wkp.hasWeakLineDerivOn_lineDerivL v m u).contDiffOn_smul_of_ne_zero
    hψ.contDiff.contDiffOn (by simp)
  have hlhs : (fun x ↦ ψ x • (Wkp.value (m + 1) u : F → ℝ) x) =ᵐ[volume.restrict (Ω : Set F)]
      (Wkp.value (m + 1) (wkpBoundedSMulL (Ω := Ω) (m + 1) hψ u) : F → ℝ) :=
    (value_wkpBoundedSMulL_ae (Ω := Ω) (m + 1) hψ u).symm.mono fun x hx ↦ by
      simpa only [smul_eq_mul] using hx
  have hrhs : (fun x ↦ ψ x • (Wkp.value m (Wkp.lineDerivL v m u) : F → ℝ) x +
        fderiv ℝ ψ x v • (Wkp.value (m + 1) u : F → ℝ) x) =ᵐ[volume.restrict (Ω : Set F)]
      (Wkp.value m (wkpBoundedSMulL (Ω := Ω) m (hψ.of_le (Nat.le_succ m))
          (Wkp.lineDerivL v m u) +
        wkpBoundedSMulL (Ω := Ω) m (hψ.deriv v) (Wkp.lowerOrder m u)) : F → ℝ) := by
    rw [Wkp.value_add]
    filter_upwards [Lp.coeFn_add
        (Wkp.value m (wkpBoundedSMulL (Ω := Ω) m (hψ.of_le (Nat.le_succ m))
          (Wkp.lineDerivL v m u)))
        (Wkp.value m (wkpBoundedSMulL (Ω := Ω) m (hψ.deriv v) (Wkp.lowerOrder m u))),
      value_wkpBoundedSMulL_ae (Ω := Ω) m (hψ.of_le (Nat.le_succ m))
        (Wkp.lineDerivL v m u),
      value_wkpBoundedSMulL_ae (Ω := Ω) m (hψ.deriv v) (Wkp.lowerOrder m u)]
      with x hadd h1 h2
    rw [hadd, Pi.add_apply, h1, h2, Wkp.value_succ]
    simp only [smul_eq_mul]
  exact (hleib.congr_ae hlhs).congr_ae_deriv hrhs

/-- **Quantitative Sobolev multiplier inequality** on `W^{m,2}(Ω)`: for any open `Ω` and order
`m : ℕ`, there is a constant `C > 0` depending only on `F, Ω, m` such that
`‖wkpBoundedSMulL m hψ u‖ ≤ C * B * ‖u‖` whenever `‖D^j ψ x‖ ≤ B` on `Ω` for all `j ≤ m`. -/
theorem exists_norm_wkpBoundedSMulL_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (Ω : Opens F) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ψ : F → ℝ} (hψ : IsBoundedContDiff m ψ) {B : ℝ},
      0 ≤ B → (∀ j ≤ m, ∀ x ∈ (Ω : Set F), ‖iteratedFDeriv ℝ j ψ x‖ ≤ B) →
      ∀ u : Wkp (volume : Measure F) Ω 2 m,
      ‖wkpBoundedSMulL (Ω := Ω) m hψ u‖ ≤ C * B * ‖u‖ := by
  induction m with
  | zero =>
      refine ⟨1, one_pos, fun {ψ} hψ {B} _hB0 hB u ↦ ?_⟩
      rw [one_mul, ← congrArg norm (Wkp.value_zero (wkpBoundedSMulL (Ω := Ω) 0 hψ u)),
        ← congrArg norm (Wkp.value_zero u)]
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [value_wkpBoundedSMulL_ae (Ω := Ω) 0 hψ u,
        ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
      rw [Wkp.value_zero] at hx ⊢
      rw [hx, norm_mul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [← Real.norm_eq_abs]
      simpa only [norm_iteratedFDeriv_zero] using hB 0 le_rfl x hxΩ
  | succ m ih =>
      obtain ⟨C_m, hC_m_pos, hIH⟩ := ih
      let b := stdOrthonormalBasis ℝ F
      obtain ⟨C_r, hC_r_pos, hReasm⟩ := exists_wkp_reassemble_bound (Ω := Ω) b m
      refine ⟨C_r * (1 + 2 * (Module.finrank ℝ F : ℝ) * C_m), by positivity,
        fun {ψ} hψ {B} hB0 hB u ↦ ?_⟩
      let w := wkpBoundedSMulL (Ω := Ω) (m + 1) hψ u
      obtain ⟨w', hw'_val, hw'_norm⟩ := hReasm (Wkp.value (m + 1) w)
        (fun i ↦ Wkp.lineDerivL (b i) m w)
        (fun i ↦ Wkp.hasWeakLineDerivOn_lineDerivL (b i) m w)
      have hww' : w = w' := Wkp.ext (m + 1) hw'_val.symm
      have hval_le : ‖Wkp.value (m + 1) w‖ ≤ B * ‖u‖ := by
        have hlp : ‖Wkp.value (m + 1) w‖ ≤ B * ‖Wkp.value (m + 1) u‖ := by
          refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
          filter_upwards [value_wkpBoundedSMulL_ae (Ω := Ω) (m + 1) hψ u,
            ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
          rw [hx, norm_mul, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [← Real.norm_eq_abs]
          simpa only [norm_iteratedFDeriv_zero] using hB 0 (Nat.zero_le _) x hxΩ
        exact hlp.trans (mul_le_mul_of_nonneg_left (Wkp.norm_value_le (m + 1) u) hB0)
      have hderiv_le : ∀ i, ‖Wkp.lineDerivL (b i) m w‖ ≤
          2 * C_m * B * ‖u‖ := fun i ↦ by
        change ‖Wkp.lineDerivL (b i) m (wkpBoundedSMulL (Ω := Ω) (m + 1) hψ u)‖ ≤ _
        rw [wkpLineDerivL_wkpBoundedSMulL_aux]
        have ht1 :
            ‖wkpBoundedSMulL (Ω := Ω) m (hψ.of_le (Nat.le_succ m))
                (Wkp.lineDerivL (b i) m u)‖ ≤ C_m * B * ‖u‖ := by
          refine (hIH (hψ.of_le (Nat.le_succ m)) hB0 (fun j hj x hx ↦
            hB j (hj.trans (Nat.le_succ m)) x hx) _).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC_m_pos.le hB0)
          simpa only [b.orthonormal.1 i, one_mul] using norm_wkpLineDerivL_le (Ω := Ω) (b i) m u
        have hBd : ∀ j ≤ m, ∀ x ∈ (Ω : Set F),
            ‖iteratedFDeriv ℝ j (fun y ↦ fderiv ℝ ψ y (b i)) x‖ ≤ B := fun j hj x hx ↦ by
          have hfd := hψ.contDiff.norm_iteratedFDeriv_fderiv_apply_le
            (by simp only [minSmoothness_of_isRCLikeNormedField]
                exact_mod_cast Nat.succ_le_succ hj)
            (b i) x
          rw [b.orthonormal.1 i, mul_one] at hfd
          exact hfd.trans (hB (j + 1) (Nat.succ_le_succ hj) x hx)
        have ht2 :
            ‖wkpBoundedSMulL (Ω := Ω) m (hψ.deriv (b i)) (Wkp.lowerOrder m u)‖ ≤
              C_m * B * ‖u‖ :=
          (hIH (hψ.deriv (b i)) hB0 hBd (Wkp.lowerOrder m u)).trans
            (mul_le_mul_of_nonneg_left (Wkp.norm_lowerOrder_le m u) (mul_nonneg hC_m_pos.le hB0))
        exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
      calc ‖w‖ = ‖w'‖ := congrArg norm hww'
        _ ≤ C_r * (‖Wkp.value (m + 1) w‖ +
              ∑ i, ‖Wkp.lineDerivL (b i) m w‖) := hw'_norm
        _ ≤ C_r * (B * ‖u‖ + ∑ _i : Fin (Module.finrank ℝ F), 2 * C_m * B * ‖u‖) := by
            gcongr; exact hderiv_le _
        _ = C_r * (1 + 2 * (Module.finrank ℝ F : ℝ) * C_m) * B * ‖u‖ := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private theorem complexBallCollarSMulL_re_im_aux (d k : ℕ)
    (Mre Mim : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 k →L[ℝ]
      Wkp (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 k)
    (u : ComplexBallWkp d k) :
    ((complexifyCLM Mre + (complexifyMulIL _).comp (complexifyCLM Mim)) u.toComplex).ofLp.re =
      Mre u.re - Mim u.im ∧
    ((complexifyCLM Mre + (complexifyMulIL _).comp (complexifyCLM Mim)) u.toComplex).ofLp.im =
      Mim u.re + Mre u.im := by
  have h1 := complexifyCLM_apply_re Mre u.toComplex
  have h2 := complexifyCLM_apply_im Mre u.toComplex
  have h3 := complexifyCLM_apply_re Mim u.toComplex
  have h4 := complexifyCLM_apply_im Mim u.toComplex
  refine ⟨Wkp.ext k ?_, Wkp.ext k ?_⟩
  · change Wkp.value k ((complexifyCLM Mre u.toComplex).ofLp.re +
      (Complex.I.re • (complexifyCLM Mim u.toComplex).ofLp.re -
        Complex.I.im • (complexifyCLM Mim u.toComplex).ofLp.im)) =
      Wkp.value k (Mre u.re - Mim u.im)
    simp_rw [← Wkp.valueL_apply]
    simp only [map_add, map_sub, map_neg, h1, h3, h4, Complex.I_re, Complex.I_im,
      zero_smul, one_smul, zero_sub]
    rw [sub_eq_add_neg]; rfl
  · change Wkp.value k ((complexifyCLM Mre u.toComplex).ofLp.im +
      (Complex.I.im • (complexifyCLM Mim u.toComplex).ofLp.re +
        Complex.I.re • (complexifyCLM Mim u.toComplex).ofLp.im)) =
      Wkp.value k (Mim u.re + Mre u.im)
    simp_rw [← Wkp.valueL_apply]
    simp only [map_add, h2, h3, h4, Complex.I_re, Complex.I_im, zero_smul, one_smul, add_zero]
    exact add_comm _ _

/-- Continuous `ℂ`-linear multiplication by the collar extension `collarExtendComplex d f` on
`ComplexBallWkp d k` for any `HasSphereCkReg d k f`. -/
def complexBallCollarSMulL (d k : ℕ)
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℂ} (hf : HasSphereCkReg d k f) :
    ComplexBallWkp d k →L[ℂ] ComplexBallWkp d k :=
  (ComplexBallWkp.ofComplexL d k).comp <|
    (complexifyCLM (wkpBoundedSMulL (Ω := unitBallOpens d) k
        (collarExtendReal_isBoundedContDiff hf.re)) +
      (complexifyMulIL _).comp
        (complexifyCLM (wkpBoundedSMulL (Ω := unitBallOpens d) k
          (collarExtendReal_isBoundedContDiff hf.im)))).comp
    (ComplexBallWkp.toComplexL d k)

theorem complexBallCollarSMulL_def (d k : ℕ)
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℂ} (hf : HasSphereCkReg d k f) :
    complexBallCollarSMulL d k hf =
      (ComplexBallWkp.ofComplexL d k).comp
        ((complexifyCLM (wkpBoundedSMulL (Ω := unitBallOpens d) k
            (collarExtendReal_isBoundedContDiff hf.re)) +
          (complexifyMulIL _).comp
            (complexifyCLM (wkpBoundedSMulL (Ω := unitBallOpens d) k
              (collarExtendReal_isBoundedContDiff hf.im)))).comp
        (ComplexBallWkp.toComplexL d k)) := by
  rw [complexBallCollarSMulL]

@[simp]
theorem complexBallCollarSMulL_re (d k : ℕ)
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℂ} (hf : HasSphereCkReg d k f)
    (u : ComplexBallWkp d k) :
    (complexBallCollarSMulL d k hf u).re =
      wkpBoundedSMulL (Ω := unitBallOpens d) k
          (collarExtendReal_isBoundedContDiff hf.re) u.re -
        wkpBoundedSMulL (Ω := unitBallOpens d) k
          (collarExtendReal_isBoundedContDiff hf.im) u.im :=
  (complexBallCollarSMulL_re_im_aux d k
    (wkpBoundedSMulL (Ω := unitBallOpens d) k (collarExtendReal_isBoundedContDiff hf.re))
    (wkpBoundedSMulL (Ω := unitBallOpens d) k (collarExtendReal_isBoundedContDiff hf.im)) u).1

@[simp]
theorem complexBallCollarSMulL_im (d k : ℕ)
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℂ} (hf : HasSphereCkReg d k f)
    (u : ComplexBallWkp d k) :
    (complexBallCollarSMulL d k hf u).im =
      wkpBoundedSMulL (Ω := unitBallOpens d) k
          (collarExtendReal_isBoundedContDiff hf.im) u.re +
        wkpBoundedSMulL (Ω := unitBallOpens d) k
          (collarExtendReal_isBoundedContDiff hf.re) u.im :=
  (complexBallCollarSMulL_re_im_aux d k
    (wkpBoundedSMulL (Ω := unitBallOpens d) k (collarExtendReal_isBoundedContDiff hf.re))
    (wkpBoundedSMulL (Ω := unitBallOpens d) k (collarExtendReal_isBoundedContDiff hf.im)) u).2

theorem complexBallCollarSMulL_value_ae (d k : ℕ)
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℂ} (hf : HasSphereCkReg d k f)
    (u : ComplexBallWkp d k) :
    (ballL2ComplexEquivLp d).symm (complexBallValueL d k (complexBallCollarSMulL d k hf u))
      =ᵐ[volume.restrict (unitBallOpens d : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      fun x ↦ collarExtendComplex d f x *
        (ballL2ComplexEquivLp d).symm (complexBallValueL d k u) x := by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).restrict (unitBallOpens d)
  let hre := collarExtendReal_isBoundedContDiff hf.re
  let him := collarExtendReal_isBoundedContDiff hf.im
  let Mre := wkpBoundedSMulL (Ω := unitBallOpens d) k hre
  let Mim := wkpBoundedSMulL (Ω := unitBallOpens d) k him
  let w := complexBallCollarSMulL d k hf u
  have hcoe_equiv : ∀ z : BallL2Complex d,
      ((ballL2ComplexEquivLp d).symm z : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) =ᵐ[μ]
        fun x ↦ (z.ofLp.re x : ℂ) + Complex.I * (z.ofLp.im x : ℂ) := fun z ↦ by
    change ((Complex.ofRealCLM.compLp z.ofLp.re +
        ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLp z.ofLp.im : Lp ℂ 2 μ) :
          _ → ℂ) =ᵐ[μ] _
    filter_upwards [Lp.coeFn_add (Complex.ofRealCLM.compLp z.ofLp.re)
        (((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLp z.ofLp.im),
      Complex.ofRealCLM.coeFn_compLp z.ofLp.re,
      ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).coeFn_compLp z.ofLp.im]
      with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]
    simp [Complex.real_smul, mul_comm Complex.I]
  have hvsub : Wkp.value k w.re = Wkp.value k (Mre u.re) - Wkp.value k (Mim u.im) := by
    rw [show w.re = Mre u.re - Mim u.im from complexBallCollarSMulL_re d k hf u,
      ← Wkp.valueL_apply, map_sub, Wkp.valueL_apply, Wkp.valueL_apply]
  have hvadd : Wkp.value k w.im = Wkp.value k (Mim u.re) + Wkp.value k (Mre u.im) := by
    rw [show w.im = Mim u.re + Mre u.im from complexBallCollarSMulL_im d k hf u, Wkp.value_add]
  filter_upwards [hcoe_equiv (complexBallValueL d k w), hcoe_equiv (complexBallValueL d k u),
    Lp.coeFn_sub (Wkp.value k (Mre u.re)) (Wkp.value k (Mim u.im)),
    Lp.coeFn_add (Wkp.value k (Mim u.re)) (Wkp.value k (Mre u.im)),
    value_wkpBoundedSMulL_ae (Ω := unitBallOpens d) k hre u.re,
    value_wkpBoundedSMulL_ae (Ω := unitBallOpens d) k him u.im,
    value_wkpBoundedSMulL_ae (Ω := unitBallOpens d) k him u.re,
    value_wkpBoundedSMulL_ae (Ω := unitBallOpens d) k hre u.im]
    with x hzw hzu hsub hadd hrr hii hir hri
  rw [hzw, hzu, complexBallValueL_re, complexBallValueL_im, complexBallValueL_re,
    complexBallValueL_im, hvsub, hvadd, hsub, hadd, Pi.sub_apply, Pi.add_apply,
    hrr, hii, hir, hri]
  apply Complex.ext
  · simp [Complex.mul_re, re_sphereRadExt, im_sphereRadExt]
  · simp [Complex.mul_im, re_sphereRadExt, im_sphereRadExt]; ring

/-- **Quantitative $W^{k,2}(B)$ spherical multiplier estimate**: there exists `M > 0` depending
only on `d, k` such that `‖complexBallCollarSMulL d k hf u‖ ≤ M * sphereCkNorm d k f * ‖u‖`
for every `f : S^d → ℂ` with `HasSphereCkReg d k f` and every `u : ComplexBallWkp d k`. -/
theorem exists_norm_complexBallCollarSMulL_le (d k : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℂ}
      (hf : HasSphereCkReg d k f) (u : ComplexBallWkp d k),
      ‖complexBallCollarSMulL d k hf u‖ ≤ M * sphereCkNorm d k f * ‖u‖ := by
  obtain ⟨C_w, hC_w_pos, hWkp⟩ := exists_norm_wkpBoundedSMulL_le (unitBallOpens d) k
  obtain ⟨C_e, hC_e_pos, hExt⟩ := exists_norm_iteratedFDeriv_collarExtendReal_le d k
  refine ⟨2 * C_w * C_e, by positivity, fun {f} hf u ↦ ?_⟩
  let hre := collarExtendReal_isBoundedContDiff hf.re
  let him := collarExtendReal_isBoundedContDiff hf.im
  let Mre := wkpBoundedSMulL (Ω := unitBallOpens d) k hre
  let Mim := wkpBoundedSMulL (Ω := unitBallOpens d) k him
  have hre_bd : ∀ j ≤ k, ∀ x ∈ (unitBallOpens d : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      ‖iteratedFDeriv ℝ j (collarExtendReal d (fun θ ↦ (f θ).re)) x‖ ≤
        C_e * sphereCkNorm d k f := fun j hj x _ ↦
    (hExt _ hf.re j hj x).trans
      (mul_le_mul_of_nonneg_left (sphereCkNorm_re_le d k f hf) hC_e_pos.le)
  have him_bd : ∀ j ≤ k, ∀ x ∈ (unitBallOpens d : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      ‖iteratedFDeriv ℝ j (collarExtendReal d (fun θ ↦ (f θ).im)) x‖ ≤
        C_e * sphereCkNorm d k f := fun j hj x _ ↦
    (hExt _ hf.im j hj x).trans
      (mul_le_mul_of_nonneg_left (sphereCkNorm_im_le d k f hf) hC_e_pos.le)
  set K := C_w * (C_e * sphereCkNorm d k f)
  have hB_nn : 0 ≤ C_e * sphereCkNorm d k f :=
    mul_nonneg hC_e_pos.le (sphereCkNorm_nonneg d k f)
  have h1 : ‖Mre u.re‖ ≤ K * ‖u.re‖ := hWkp hre hB_nn hre_bd u.re
  have h2 : ‖Mim u.im‖ ≤ K * ‖u.im‖ := hWkp him hB_nn him_bd u.im
  have h3 : ‖Mim u.re‖ ≤ K * ‖u.re‖ := hWkp him hB_nn him_bd u.re
  have h4 : ‖Mre u.im‖ ≤ K * ‖u.im‖ := hWkp hre hB_nn hre_bd u.im
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg (by positivity)
    (sphereCkNorm_nonneg d k f)) (norm_nonneg u)),
    ComplexBallWkp.norm_sq_eq, complexBallCollarSMulL_re, complexBallCollarSMulL_im]
  have hre_sq : ‖Mre u.re - Mim u.im‖ ^ 2 ≤ 2 * (‖Mre u.re‖ ^ 2 + ‖Mim u.im‖ ^ 2) := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (Mre u.re) (Mim u.im)) 2
    nlinarith [sq_nonneg (‖Mre u.re‖ - ‖Mim u.im‖)]
  have him_sq : ‖Mim u.re + Mre u.im‖ ^ 2 ≤ 2 * (‖Mim u.re‖ ^ 2 + ‖Mre u.im‖ ^ 2) := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (Mim u.re) (Mre u.im)) 2
    nlinarith [sq_nonneg (‖Mim u.re‖ - ‖Mre u.im‖)]
  have hp1 : ‖Mre u.re‖ ^ 2 ≤ K ^ 2 * ‖u.re‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hp2 : ‖Mim u.im‖ ^ 2 ≤ K ^ 2 * ‖u.im‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h2 2
  have hp3 : ‖Mim u.re‖ ^ 2 ≤ K ^ 2 * ‖u.re‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h3 2
  have hp4 : ‖Mre u.im‖ ^ 2 ≤ K ^ 2 * ‖u.im‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h4 2
  calc ‖Mre u.re - Mim u.im‖ ^ 2 + ‖Mim u.re + Mre u.im‖ ^ 2
      ≤ 2 * (‖Mre u.re‖ ^ 2 + ‖Mim u.im‖ ^ 2) + 2 * (‖Mim u.re‖ ^ 2 + ‖Mre u.im‖ ^ 2) :=
        add_le_add hre_sq him_sq
    _ ≤ 2 * (K ^ 2 * ‖u.re‖ ^ 2 + K ^ 2 * ‖u.im‖ ^ 2) +
          2 * (K ^ 2 * ‖u.re‖ ^ 2 + K ^ 2 * ‖u.im‖ ^ 2) := by gcongr
    _ = 4 * K ^ 2 * (‖u.re‖ ^ 2 + ‖u.im‖ ^ 2) := by ring
    _ = (2 * C_w * C_e * sphereCkNorm d k f * ‖u‖) ^ 2 := by
        rw [← ComplexBallWkp.norm_sq_eq u]; dsimp only [K]; ring

end CollarExtensionsAndMultiplier

end PaperLib.SphereSobolev

end

end
