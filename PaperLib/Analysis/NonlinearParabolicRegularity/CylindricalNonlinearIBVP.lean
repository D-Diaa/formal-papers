/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalLinearSolver

import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalSchauder

/-!
# Nonlinear Parabolic Cylindrical Neumann IBVP via Picard Iteration

This module constructs canonical `[0, 1]`-valued classical Neumann solutions of the semilinear
cylindrical parabolic equation `(∂ₜ - Δ + ⟪k, ∇·⟫) u = f(u)` on
`closure (cylDomain Ω) × [a, b]` with `u(·, a) = u₀` and homogeneous lateral Neumann boundary
conditions, when `f` is Lipschitz on `[0, 1]` with `0 ≤ f 0` and `f 1 ≤ 0`. The proof uses
Picard iteration coupled with global atlas Schauder estimates, active-locus comparison,
exponentially weighted contraction, and uniform `ParabolicC2HolderSpace` limits, all proved under
standard Lean axioms.

## Main declarations

* `PaperLib.Analysis.NonlinearParabolicRegularity.fClamp`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.fClamp_of_mem_Icc`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.exists_fClamp_bounds`: `[0, 1]`-clamped
  reaction, agreement on `[0, 1]`, and global sup, Lipschitz, and monotonicity-shift bounds.
* `PaperLib.Analysis.NonlinearParabolicRegularity.compClampHolder`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.compClampHolder_apply`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.norm_compClampHolder_le`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.restrictHolderL_compClampHolder`: Hölder
  Nemytskii composition with `fClamp f`, pointwise evaluation, norm bound, and slab restriction.
* `PaperLib.Analysis.NonlinearParabolicRegularity.exists_cylDrift_sup_bound`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.hasHomogLateralNeumann_const`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.hasHomogLateralNeumann_sub`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.reconstructAtlas_sub`: uniform drift
  supremum bound and linearity/constant closure for lateral Neumann data and atlas reconstruction.
* `PaperLib.Analysis.NonlinearParabolicRegularity.exists_cylNonlinearNeumann_sol`: existence of
  canonical `[0, 1]`-valued classical `ParabolicC2HolderSpace (1 / 2)` Neumann solutions on
  arbitrary slabs `[a, b]`.

## References

* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996.
* A. Lunardi, *Analytic Semigroups and Optimal Regularity in Parabolic Problems*, Springer, 1995.
* G. M. Lieberman, "Mixed boundary value problems for elliptic and parabolic differential equations
  of second order", *J. Math. Anal. Appl.* 113 (1986), 422–440.
-/

public section
noncomputable section

open Set Metric Filter Topology InnerProductSpace TauCeti TauCeti.PDE
open ParabolicSpaceTime ParabolicC2HolderSpace
open scoped NNReal ContDiff BoundedContinuousFunction Laplacian

namespace PaperLib.Analysis.NonlinearParabolicRegularity

/-! ### Clamped reaction and its Hölder Nemytskii operator -/

section ClampedReaction

/-- Globally bounded Lipschitz clamping of `f : ℝ → ℝ` to `[0, 1]`. -/
def fClamp (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  f (max 0 (min 1 s))

private lemma clamp01_mem_Icc (s : ℝ) : max (0 : ℝ) (min 1 s) ∈ Icc 0 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- On `[0, 1]`, the clamped reaction `fClamp f` agrees pointwise with `f`. -/
theorem fClamp_of_mem_Icc {f : ℝ → ℝ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    fClamp f s = f s := by
  simp [fClamp, min_eq_right hs.2, max_eq_right hs.1]

private lemma abs_clamp01_sub_le (s₁ s₂ : ℝ) :
    |max (0 : ℝ) (min 1 s₁) - max 0 (min 1 s₂)| ≤ |s₁ - s₂| := by
  have hmin : ∀ a b : ℝ, min 1 a - min 1 b ≤ |a - b| := fun a b ↦ by
    rcases le_total 1 b with hb | hb
    · rw [min_eq_left hb]
      linarith [min_le_left (1 : ℝ) a, abs_nonneg (a - b)]
    · rw [min_eq_right hb]
      linarith [min_le_right (1 : ℝ) a, le_abs_self (a - b)]
  have hmax : ∀ a b : ℝ, max (0 : ℝ) (min 1 a) - max 0 (min 1 b) ≤ |a - b| := fun a b ↦ by
    rcases le_total 0 (min 1 a) with ha | ha
    · rw [max_eq_right ha]
      linarith [le_max_right (0 : ℝ) (min 1 b), hmin a b]
    · rw [max_eq_left ha]
      linarith [le_max_left (0 : ℝ) (min 1 b), abs_nonneg (a - b)]
  rw [abs_sub_le_iff]
  exact ⟨hmax s₁ s₂, by rw [abs_sub_comm]; exact hmax s₂ s₁⟩

/-- Global sup, Lipschitz, and monotonicity-shift bounds for `fClamp f` when `f` is Lipschitz
on `[0, 1]` with `0 ≤ f 0` and `f 1 ≤ 0`. -/
theorem exists_fClamp_bounds {f : ℝ → ℝ} {L : ℝ≥0}
    (hf_lip : LipschitzOnWith L f (Icc 0 1)) (hf0 : 0 ≤ f 0) (hf1 : f 1 ≤ 0) :
    ∃ M_f L_f : ℝ, 0 ≤ M_f ∧ 0 ≤ L_f ∧
      (∀ s : ℝ, |fClamp f s| ≤ M_f) ∧
      (∀ s₁ s₂ : ℝ, |fClamp f s₁ - fClamp f s₂| ≤ L_f * |s₁ - s₂|) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ fClamp f s + L_f * s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, fClamp f s + L_f * s ≤ L_f) := by
  let L_f : ℝ := (L : ℝ)
  let M_f : ℝ := |f 0| + L_f
  have hLf : 0 ≤ L_f := L.coe_nonneg
  have hMf : 0 ≤ M_f := by dsimp only [M_f]; positivity
  have hclip : ∀ s₁ s₂ : ℝ, |fClamp f s₁ - fClamp f s₂| ≤ L_f * |s₁ - s₂| := fun s₁ s₂ ↦ by
    have h1 : |fClamp f s₁ - fClamp f s₂| ≤ L_f * |max 0 (min 1 s₁) - max 0 (min 1 s₂)| := by
      simpa only [fClamp, Real.dist_eq] using
        hf_lip.dist_le_mul _ (clamp01_mem_Icc s₁) _ (clamp01_mem_Icc s₂)
    exact h1.trans (mul_le_mul_of_nonneg_left (abs_clamp01_sub_le s₁ s₂) hLf)
  have hcbdd : ∀ s : ℝ, |fClamp f s| ≤ M_f := fun s ↦ by
    have hc : |max (0 : ℝ) (min 1 s) - 0| ≤ 1 := by
      have hm := clamp01_mem_Icc s
      rw [sub_zero, abs_of_nonneg hm.1]
      exact hm.2
    have h1 : |fClamp f s - f 0| ≤ L_f := by
      have h0 : |fClamp f s - f 0| ≤ L_f * |max 0 (min 1 s) - 0| := by
        simpa only [fClamp, Real.dist_eq] using
          hf_lip.dist_le_mul _ (clamp01_mem_Icc s) 0 ⟨le_rfl, zero_le_one⟩
      exact h0.trans (mul_le_of_le_one_right hLf hc)
    have htri : |fClamp f s| ≤ |fClamp f s - f 0| + |f 0| := by
      simpa only [sub_add_cancel] using abs_add_le (fClamp f s - f 0) (f 0)
    linarith only [htri, h1]
  refine ⟨M_f, L_f, hMf, hLf, hcbdd, hclip, ?_, ?_⟩
  · intro s hs
    have h1 := hclip s 0
    rw [fClamp_of_mem_Icc ⟨le_rfl, zero_le_one⟩, sub_zero, abs_of_nonneg hs.1] at h1
    linarith [(abs_le.mp h1).1, hf0]
  · intro s hs
    have h1 := hclip s 1
    rw [fClamp_of_mem_Icc ⟨zero_le_one, le_rfl⟩, abs_of_nonpos (sub_nonpos.mpr hs.2)] at h1
    linarith [(abs_le.mp h1).2, hf1]

private lemma holderWith_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C α : ℝ≥0} {f : X → Y}
    (h : ∀ x y, dist (f x) (f y) ≤ (C : ℝ) * dist x y ^ (α : ℝ)) :
    HolderWith C α f := fun x y ↦ by
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg α),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h x y)

/-- Composition of a `HolderSpace` function with `fClamp f` under global boundedness and
Lipschitz continuity of `fClamp f`. -/
def compClampHolder {X : Type*} [MetricSpace X] {α : ℝ≥0} {f : ℝ → ℝ} {M_f L_f : ℝ}
    (_hMf : 0 ≤ M_f) (hLf : 0 ≤ L_f) (hbdd : ∀ s : ℝ, |fClamp f s| ≤ M_f)
    (hlip : ∀ s₁ s₂ : ℝ, |fClamp f s₁ - fClamp f s₂| ≤ L_f * |s₁ - s₂|)
    (v : HolderSpace α X ℝ) : HolderSpace α X ℝ :=
  let K_L : ℝ≥0 := ⟨L_f, hLf⟩
  have hfc : Continuous (fClamp f) :=
    (LipschitzWith.of_dist_le_mul (K := K_L) fun s₁ s₂ ↦ by
      rw [Real.dist_eq, Real.dist_eq]; exact hlip s₁ s₂).continuous
  let g : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun p ↦ fClamp f (v p))
    (hfc.comp v.continuous) M_f fun p ↦ by simpa [Real.norm_eq_abs] using hbdd (v p)
  have hhol : HolderWith (K_L * nnHolderNorm α (v : X → ℝ)) α (g : X → ℝ) := by
    refine holderWith_of_dist_le fun p q ↦ ?_
    have h1 : dist (g p) (g q) ≤ L_f * dist (v p) (v q) := by
      simpa [g, BoundedContinuousFunction.coe_ofNormedAddCommGroup, Real.dist_eq] using
        hlip (v p) (v q)
    have h2 := v.holderWith.dist_le p q
    calc dist (g p) (g q) ≤ L_f * dist (v p) (v q) := h1
      _ ≤ L_f * ((nnHolderNorm α (v : X → ℝ) : ℝ) * dist p q ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 hLf
      _ = ((K_L * nnHolderNorm α (v : X → ℝ) : ℝ≥0) : ℝ) * dist p q ^ (α : ℝ) := by
          rw [NNReal.coe_mul, mul_assoc]; rfl
  HolderSpace.ofBoundedContinuousFunction g hhol.memHolder

/-- Pointwise evaluation of the clamped Hölder Nemytskii composition `compClampHolder`. -/
@[simp]
theorem compClampHolder_apply {X : Type*} [MetricSpace X] {α : ℝ≥0} {f : ℝ → ℝ}
    {M_f L_f : ℝ} (hMf : 0 ≤ M_f) (hLf : 0 ≤ L_f) (hbdd : ∀ s : ℝ, |fClamp f s| ≤ M_f)
    (hlip : ∀ s₁ s₂ : ℝ, |fClamp f s₁ - fClamp f s₂| ≤ L_f * |s₁ - s₂|)
    (v : HolderSpace α X ℝ) (p : X) :
    compClampHolder hMf hLf hbdd hlip v p = fClamp f (v p) :=
  HolderSpace.ofBoundedContinuousFunction_apply _ _ p

/-- `HolderSpace` norm bound `‖compClampHolder ... v‖ ≤ M_f + L_f * ‖v‖` for the clamped
Nemytskii composition. -/
theorem norm_compClampHolder_le {X : Type*} [MetricSpace X] {α : ℝ≥0} {f : ℝ → ℝ}
    {M_f L_f : ℝ} (hMf : 0 ≤ M_f) (hLf : 0 ≤ L_f) (hbdd : ∀ s : ℝ, |fClamp f s| ≤ M_f)
    (hlip : ∀ s₁ s₂ : ℝ, |fClamp f s₁ - fClamp f s₂| ≤ L_f * |s₁ - s₂|)
    (v : HolderSpace α X ℝ) :
    ‖compClampHolder hMf hLf hbdd hlip v‖ ≤ M_f + L_f * ‖v‖ := by
  let K_L : ℝ≥0 := ⟨L_f, hLf⟩
  have hhol : HolderWith (K_L * nnHolderNorm α (v : X → ℝ)) α
      ((compClampHolder hMf hLf hbdd hlip v).toBoundedContinuousFunction : X → ℝ) := by
    refine holderWith_of_dist_le fun p q ↦ ?_
    have h1 : dist (compClampHolder hMf hLf hbdd hlip v p)
        (compClampHolder hMf hLf hbdd hlip v q) ≤ L_f * dist (v p) (v q) := by
      simpa [compClampHolder_apply, Real.dist_eq] using hlip (v p) (v q)
    have h2 := v.holderWith.dist_le p q
    calc dist ((compClampHolder hMf hLf hbdd hlip v).toBoundedContinuousFunction p)
          ((compClampHolder hMf hLf hbdd hlip v).toBoundedContinuousFunction q)
        ≤ L_f * dist (v p) (v q) := by
          simpa only [HolderSpace.toBoundedContinuousFunction_apply] using h1
      _ ≤ L_f * ((nnHolderNorm α (v : X → ℝ) : ℝ) * dist p q ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 hLf
      _ = ((K_L * nnHolderNorm α (v : X → ℝ) : ℝ≥0) : ℝ) * dist p q ^ (α : ℝ) := by
          rw [NNReal.coe_mul, mul_assoc]; rfl
  rw [HolderSpace.norm_def]
  have hb : ‖(compClampHolder hMf hLf hbdd hlip v).toBoundedContinuousFunction‖ ≤ M_f :=
    (BoundedContinuousFunction.norm_le hMf).mpr fun p ↦ by
      simpa [HolderSpace.toBoundedContinuousFunction_apply, Real.norm_eq_abs] using hbdd (v p)
  have hs : (nnHolderNorm α
      ((compClampHolder hMf hLf hbdd hlip v).toBoundedContinuousFunction : X → ℝ) : ℝ) ≤
      L_f * (nnHolderNorm α (v : X → ℝ) : ℝ) := by
    exact_mod_cast hhol.nnholderNorm_le
  have hv : (nnHolderNorm α (v : X → ℝ) : ℝ) ≤ ‖v‖ := by
    rw [← HolderSpace.coe_toBoundedContinuousFunction]
    exact v.nnHolderNorm_le
  have hmul : L_f * (nnHolderNorm α (v : X → ℝ) : ℝ) ≤ L_f * ‖v‖ :=
    mul_le_mul_of_nonneg_left hv hLf
  linarith only [hb, hs, hmul]

/-- Slab restriction `restrictHolderL` commutes with the clamped Hölder composition
`compClampHolder`. -/
theorem restrictHolderL_compClampHolder {E : Type*} [NormedAddCommGroup E]
    {α : ℝ≥0} {a b a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) {f : ℝ → ℝ} {M_f L_f : ℝ}
    (hMf : 0 ≤ M_f) (hLf : 0 ≤ L_f) (hbdd : ∀ s : ℝ, |fClamp f s| ≤ M_f)
    (hlip : ∀ s₁ s₂ : ℝ, |fClamp f s₁ - fClamp f s₂| ≤ L_f * |s₁ - s₂|)
    (v : HolderSpace α (slab (E := E) a b) ℝ) :
    restrictHolderL ha hb (compClampHolder hMf hLf hbdd hlip v) =
      compClampHolder hMf hLf hbdd hlip (restrictHolderL ha hb v) := by
  ext p
  simp [compClampHolder_apply]

end ClampedReaction

/-! ### Auxiliary drift, Neumann, and linear-operator lemmas -/

section NonlinearHelpers

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}

/-- Every localized cylindrical drift is uniformly bounded on `closure (cylDomain Ω)`. -/
theorem exists_cylDrift_sup_bound (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : ℝ}
    (hk : HasLocalizedCylDrift Ω k x₀) :
    ∃ M_k : ℝ, 0 ≤ M_k ∧ ∀ x ∈ closure (cylDomain Ω), ‖k x‖ ≤ M_k := by
  obtain ⟨-, hk_cd, hk_supp⟩ := hasLocalizedCylDrift_iff.mp hk
  let K_k : Set (EuclideanSpace ℝ (Fin n)) :=
    (cylSplitEquiv hn).symm '' (closure Ω ×ˢ Icc (-x₀) 0)
  have hKk_compact : IsCompact K_k :=
    (hΩ.isCompact_closure.prod isCompact_Icc).image (cylSplitEquiv hn).symm.continuous
  by_cases hne : K_k.Nonempty
  · obtain ⟨x_max, -, hx_max⟩ :=
      hKk_compact.exists_isMaxOn hne hk_cd.continuous.norm.continuousOn
    refine ⟨‖k x_max‖, norm_nonneg _, fun x hx ↦ ?_⟩
    by_cases hax : axialCoord x < -x₀ ∨ 0 < axialCoord x
    · rw [hk_supp x hx hax, norm_zero]; exact norm_nonneg _
    · push Not at hax
      have hxK : x ∈ K_k := ⟨(cylCrossProj x, axialCoord x),
        ⟨by rwa [closure_cylDomain hn, mem_preimage] at hx, hax⟩,
        by simp [cylCoordInsert_cylCrossProj_axialCoord hn]⟩
      exact hx_max hxK
  · refine ⟨0, le_rfl, fun x hx ↦ ?_⟩
    by_cases hax : axialCoord x < -x₀ ∨ 0 < axialCoord x
    · rw [hk_supp x hx hax, norm_zero]
    · push Not at hax
      exfalso
      exact hne ⟨x, (cylCrossProj x, axialCoord x),
        ⟨by rwa [closure_cylDomain hn, mem_preimage] at hx, hax⟩,
        by simp [cylCoordInsert_cylCrossProj_axialCoord hn]⟩

/-- Every spatially constant function satisfies the homogeneous lateral Neumann condition on
`cylDomain Ω`. -/
theorem hasHomogLateralNeumann_const (c : ℝ) :
    HasHomogLateralNeumann Ω (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) := by
  rw [hasHomogLateralNeumann_iff]
  intro x _ ν' _
  simp [gradient]

/-- The difference of two functions that are `C¹` on `cylLateralBoundary Ω` and satisfy the
homogeneous lateral Neumann condition again satisfies `HasHomogLateralNeumann Ω`. -/
theorem hasHomogLateralNeumann_sub {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : HasHomogLateralNeumann Ω u) (hv : HasHomogLateralNeumann Ω v)
    (hu_c1 : ∀ x ∈ cylLateralBoundary Ω, ContDiffAt ℝ 1 u x)
    (hv_c1 : ∀ x ∈ cylLateralBoundary Ω, ContDiffAt ℝ 1 v x) :
    HasHomogLateralNeumann Ω (fun x ↦ u x - v x) := by
  rw [hasHomogLateralNeumann_iff] at hu hv ⊢
  intro x hx ν' hν
  have hfd := ((hu_c1 x hx).differentiableAt one_ne_zero).hasFDerivAt.fun_sub
    ((hv_c1 x hx).differentiableAt one_ne_zero).hasFDerivAt
  have hgr : gradient (fun y ↦ u y - v y) x = gradient u x - gradient v x := by
    change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (fun y ↦ u y - v y) x) = _
    rw [hfd.fderiv, map_sub]; rfl
  rw [hgr, inner_sub_left, hu x hx ν' hν, hv x hx ν' hν, sub_self]

/-- Canonical atlas reconstruction `reconstructAtlas` is additive under subtraction of functions
with homogeneous lateral Neumann boundary conditions. -/
theorem reconstructAtlas_sub (hn : 2 ≤ n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {a b : ℝ} {hab : a < b}
    (u v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hu_neu : ∀ t : Icc a b, HasHomogLateralNeumann Ω (fun x ↦ u (slabMk x t)))
    (hv_neu : ∀ t : Icc a b, HasHomogLateralNeumann Ω (fun x ↦ v (slabMk x t)))
    (hsub_neu : ∀ t : Icc a b, HasHomogLateralNeumann Ω (fun x ↦ (u - v) (slabMk x t))) :
    reconstructAtlas hn A (u - v) hsub_neu =
      reconstructAtlas hn A u hu_neu - reconstructAtlas hn A v hv_neu := by
  ext p
  rw [ParabolicC2HolderSpace.sub_apply, reconstructAtlas_apply, reconstructAtlas_apply,
    reconstructAtlas_apply]
  simp only [ParabolicC2HolderSpace.sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

private lemma cylParabolicOpL_const_apply (hn : 0 < n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hk : ContDiff ℝ 1 k) {R : ℝ} (hR : 0 ≤ R) {α : ℝ≥0} (hα : α ≤ 1)
    (Λ : ℝ) {a b : ℝ} (hab : a < b) (c : ℝ)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) a b) :
    cylParabolicOpL hn A hk hR hα Λ hab (ParabolicC2HolderSpace.const c) p = Λ * c := by
  rw [cylParabolicOpL_eq_euclidean, euclideanParabolicOperatorL_apply]
  simp

private lemma cylParabolicOpL_zero_add_mul (hn : 0 < n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hk : ContDiff ℝ 1 k) {R : ℝ} (hR : 0 ≤ R) {α : ℝ≥0} (hα : α ≤ 1)
    (Λ : ℝ) {a b : ℝ} (hab : a < b)
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) a b) :
    cylParabolicOpL hn A hk hR hα Λ hab u p =
      cylParabolicOpL hn A hk hR hα 0 hab u p + Λ * u p := by
  rw [cylParabolicOpL_eq_euclidean, cylParabolicOpL_eq_euclidean,
    euclideanParabolicOperatorL_apply, euclideanParabolicOperatorL_apply]
  simp only [HolderSpace.const_apply, neg_zero, zero_mul, neg_mul]
  ring

private lemma tendsto_cylParabolicOpL_apply (hn : 0 < n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hk : ContDiff ℝ 1 k) {R : ℝ} (hR : 0 ≤ R) {α : ℝ≥0} (hα : α ≤ 1)
    (Λ : ℝ) {a b : ℝ} (hab : a < b)
    {u : ℕ → ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab}
    {u_lim : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab}
    (hv : Tendsto (fun j ↦ valueL (u j)) atTop (𝓝 (valueL u_lim)))
    (hvx : Tendsto (fun j ↦ spatialFDerivL (u j)) atTop (𝓝 (spatialFDerivL u_lim)))
    (hvxx : Tendsto (fun j ↦ (spatialSecondFDerivL (u j)).toBoundedContinuousFunction) atTop
      (𝓝 (spatialSecondFDerivL u_lim).toBoundedContinuousFunction))
    (hvt : Tendsto (fun j ↦ (timeDerivL (u j)).toBoundedContinuousFunction) atTop
      (𝓝 (timeDerivL u_lim).toBoundedContinuousFunction))
    (p : slab (E := EuclideanSpace ℝ (Fin n)) a b) :
    Tendsto (fun j ↦ cylParabolicOpL hn A hk hR hα Λ hab (u j) p) atTop
      (𝓝 (cylParabolicOpL hn A hk hR hα Λ hab u_lim p)) := by
  simp_rw [cylParabolicOpL_eq_euclidean, euclideanParabolicOperatorL_apply]
  have ht : Tendsto (fun j ↦ timeDerivL (u j) p) atTop (𝓝 (timeDerivL u_lim p)) := by
    simpa only [Function.comp_def, BoundedContinuousFunction.evalCLM_apply,
      HolderSpace.toBoundedContinuousFunction_apply] using
      ((BoundedContinuousFunction.evalCLM ℝ p).continuous.tendsto _).comp hvt
  have hval : Tendsto (fun j ↦ u j p) atTop (𝓝 (u_lim p)) :=
    ((BoundedContinuousFunction.evalCLM ℝ p).continuous.tendsto (valueL u_lim)).comp hv
  have h1 : ∀ i : Fin n, Tendsto (fun j ↦ spatialFDerivL (u j) p (EuclideanSpace.single i 1))
      atTop (𝓝 (spatialFDerivL u_lim p (EuclideanSpace.single i 1))) := fun i ↦
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.tendsto _).comp
      (((BoundedContinuousFunction.evalCLM ℝ p).continuous.tendsto (spatialFDerivL u_lim)).comp hvx)
  have h2 : ∀ i j' : Fin n,
      Tendsto (fun m ↦ spatialSecondFDerivL (u m) p (EuclideanSpace.single i 1)
          (EuclideanSpace.single j' 1))
        atTop (𝓝 (spatialSecondFDerivL u_lim p (EuclideanSpace.single i 1)
          (EuclideanSpace.single j' 1))) := fun i j' ↦ by
    have hpt : Tendsto (fun m ↦ spatialSecondFDerivL (u m) p) atTop
        (𝓝 (spatialSecondFDerivL u_lim p)) := by
      simpa only [Function.comp_def, BoundedContinuousFunction.evalCLM_apply,
        HolderSpace.toBoundedContinuousFunction_apply] using
        ((BoundedContinuousFunction.evalCLM ℝ p).continuous.tendsto _).comp hvxx
    exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j' (1 : ℝ))).continuous.tendsto
      _).comp
      (((ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i (1 : ℝ))).continuous.tendsto _).comp
        hpt)
  refine ht.sub (Tendsto.add (Tendsto.add ?_ ?_) ?_)
  · refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j' _ ↦ ?_
    exact tendsto_const_nhds.mul (h2 i j')
  · refine tendsto_finsetSum _ fun i _ ↦ ?_
    exact tendsto_const_nhds.mul (h1 i)
  · exact tendsto_const_nhds.mul hval

end NonlinearHelpers

/-! ### Canonical `[0, 1]`-valued nonlinear cylindrical Neumann IBVP existence -/

section NonlinearIBVP

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}

/-- **Existence of canonical `[0, 1]`-valued nonlinear cylindrical Neumann IBVP solutions**:
for any `a < b`, initial datum `u₀ ∈ C_b^{2, 1/2}` with homogeneous lateral Neumann BC and
`u₀ ∈ [0, 1]` on `closure (cylDomain Ω)`, and any reaction `f` Lipschitz on `[0, 1]` with
`0 ≤ f 0` and `f 1 ≤ 0`, there exists a canonical `ParabolicC2HolderSpace (1 / 2)` solution `u`
(`reconstructAtlas u = u`) of `(∂ₜ - Δ + ⟪k, ∇·⟫) u = f(u)` on `closure (cylDomain Ω) × [a, b]`
with `u ∈ [0, 1]` on `closure (cylDomain Ω)`, `u(·, a) = u₀`, and homogeneous lateral Neumann BC
at every time slice. -/
theorem exists_cylNonlinearNeumann_sol (hn : 2 ≤ n) (hΩ : IsSmoothBoundedDomain Ω)
    {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : ℝ}
    (hk : HasLocalizedCylDrift Ω k x₀) {f : ℝ → ℝ} {L : ℝ≥0}
    (hf_lip : LipschitzOnWith L f (Icc 0 1)) (hf0 : 0 ≤ f 0) (hf1 : f 1 ≤ 0)
    {a b : ℝ} (hab : a < b)
    (u₀ : CkHolderSpace 2 (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ)
    (hu₀_neu : HasHomogLateralNeumann Ω u₀)
    (hu₀_Icc : ∀ x ∈ closure (cylDomain Ω), u₀ x ∈ Icc (0 : ℝ) 1) :
    ∃ u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab,
      (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
        (p : ParabolicSpaceTime _).space ∈ closure (cylDomain Ω) →
          u p ∈ Icc (0 : ℝ) 1) ∧
      (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
        (p : ParabolicSpaceTime _).space ∈ closure (cylDomain Ω) →
          cylParabolicOpL (by omega) A (hasLocalizedCylDrift_iff.mp hk).2.1
            (hasLocalizedCylDrift_iff.mp hk).1.le (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
            0 hab u p = f (u p)) ∧
      (∀ x ∈ closure (cylDomain Ω),
        u (slabMk x ⟨a, left_mem_Icc.mpr hab.le⟩) = u₀ x) ∧
      ∃ hu_neu : ∀ t : Icc a b, HasHomogLateralNeumann Ω (fun x ↦ u (slabMk x t)),
        reconstructAtlas hn A u hu_neu = u := by
  have hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_two hn
  have hα : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  have hα₁ : (1 / 2 : ℝ≥0) < 1 := by norm_num
  have hk_cd : ContDiff ℝ 1 k := (hasLocalizedCylDrift_iff.mp hk).2.1
  have hk_R : (0 : ℝ) ≤ x₀ := (hasLocalizedCylDrift_iff.mp hk).1.le
  obtain ⟨M_k, hMk_nn, hk_bdd⟩ := exists_cylDrift_sup_bound hn0 hΩ hk
  obtain ⟨M_f, L_f, hMf, hLf, hcbdd, hclip, hpos_f, hle_f⟩ :=
    exists_fClamp_bounds hf_lip hf0 hf1
  let gFun : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab →
      HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ :=
    fun v ↦ compClampHolder hMf hLf hcbdd hclip (valueHolderL hα v) +
      L_f • valueHolderL hα v
  have hgFun_apply : ∀ v p, gFun v p = fClamp f (v p) + L_f * v p := fun v p ↦ by
    dsimp only [gFun]
    rw [HolderSpace.add_apply, compClampHolder_apply, valueHolderL_apply,
      HolderSpace.smul_apply, valueHolderL_apply, smul_eq_mul]
  -- Base iterate `u_init = reconstructAtlas (constTimeParabolicC2 hab u₀)`.
  let U₀ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab :=
    constTimeParabolicC2 hab u₀
  have hU₀_neu : ∀ t : Icc a b, HasHomogLateralNeumann Ω (fun x ↦ U₀ (slabMk x t)) := fun t ↦ by
    have heq : (fun x ↦ U₀ (slabMk x t)) = u₀ := by
      ext x; rw [constTimeParabolicC2_apply, space_slabMk]
    rwa [heq]
  let u_base : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab :=
    reconstructAtlas hn A U₀ hU₀_neu
  have hub_neu : ∀ t : Icc a b, HasHomogLateralNeumann Ω (fun x ↦ u_base (slabMk x t)) :=
    hasHomogLateralNeumann_reconstructAtlas hn hΩ A U₀ hU₀_neu
  have hub_can : reconstructAtlas hn A u_base hub_neu = u_base :=
    reconstructAtlas_idempotent hn hΩ A U₀ hU₀_neu
  -- Picard sequence `u : ℕ → ParabolicC2HolderSpace (1 / 2) ... hab`.
  let step : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab →
      ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab :=
    fun v ↦ (exists_cylNeumann_sol hn hΩ A hk L_f hab (gFun v) u₀ hu₀_neu).choose
  let u : ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab :=
    Nat.rec u_base (fun _ v ↦ step v)
  have hu_step_pde : ∀ (j : ℕ) (p : slab (E := EuclideanSpace ℝ (Fin n)) a b),
      (p : ParabolicSpaceTime _).space ∈ closure (cylDomain Ω) →
        cylParabolicOpL hn0 A hk_cd hk_R hα L_f hab (u (j + 1)) p = gFun (u j) p := fun j ↦
    (exists_cylNeumann_sol hn hΩ A hk L_f hab (gFun (u j)) u₀ hu₀_neu).choose_spec.1
  have hu_init : ∀ (j : ℕ), ∀ x ∈ closure (cylDomain Ω),
      u j (slabMk x ⟨a, left_mem_Icc.mpr hab.le⟩) = u₀ x := fun j x hx ↦ by
    cases j with
    | zero =>
      change u_base (slabMk x ⟨a, left_mem_Icc.mpr hab.le⟩) = u₀ x
      rw [reconstructAtlas_eq_on_closure hn A U₀ hU₀_neu (by simpa [space_slabMk] using hx),
        constTimeParabolicC2_apply, space_slabMk]
    | succ j =>
      exact (exists_cylNeumann_sol hn hΩ A hk L_f hab (gFun (u j)) u₀ hu₀_neu).choose_spec.2.1 x hx
  have hu_can_ex : ∀ j : ℕ,
      ∃ hneu : ∀ t : Icc a b, HasHomogLateralNeumann Ω (fun x ↦ u j (slabMk x t)),
        reconstructAtlas hn A (u j) hneu = u j := fun j ↦ by
    cases j with
    | zero => exact ⟨hub_neu, hub_can⟩
    | succ j =>
      exact (exists_cylNeumann_sol hn hΩ A hk L_f hab (gFun (u j)) u₀ hu₀_neu).choose_spec.2.2
  have hu_neu : ∀ (j : ℕ) (t : Icc a b), HasHomogLateralNeumann Ω (fun x ↦ u j (slabMk x t)) :=
    fun j ↦ (hu_can_ex j).choose
  have hu_can : ∀ j : ℕ, reconstructAtlas hn A (u j) (hu_neu j) = u j :=
    fun j ↦ (hu_can_ex j).choose_spec
  -- Step A: `[0, 1]`-invariance along the Picard iteration.
  have hu_Icc : ∀ (j : ℕ) (p : slab (E := EuclideanSpace ℝ (Fin n)) a b),
      (p : ParabolicSpaceTime _).space ∈ closure (cylDomain Ω) → u j p ∈ Icc (0 : ℝ) 1 := by
    intro j
    induction j with
    | zero =>
      intro p hp
      change u_base p ∈ Icc (0 : ℝ) 1
      rw [reconstructAtlas_eq_on_closure hn A U₀ hU₀_neu hp, constTimeParabolicC2_apply]
      exact hu₀_Icc _ hp
    | succ j ih =>
      have hge0 : ∀ t ∈ Icc a b, ∀ x ∈ closure (cylDomain Ω),
          0 ≤ parabolicC2TimeRightExt (u (j + 1)) t x := by
        refine cyl_weak_minimum_active hn hΩ hMk_nn (fun x hx ↦ hk_bdd x (subset_closure hx))
          hab L_f
          ((continuousOn_parabolicC2TimeRightExt (u (j + 1))).mono
            (Set.prod_mono_right (subset_univ _)))
          ⟨‖valueL (u (j + 1))‖, fun t ht x _ ↦
            (abs_le.mp (abs_parabolicC2TimeRightExt_le (u (j + 1)) ht x)).1⟩
          (fun t ht x _ ↦ differentiableAt_parabolicC2TimeRightExt (u (j + 1)) ht x)
          (fun t ht x _ ↦
            contDiffAt_one_parabolicC2TimeRightExt (u (j + 1)) (Ioc_subset_Icc_self ht) x)
          (fun t ht x _ ↦
            contDiffAt_parabolicC2TimeRightExt (u (j + 1)) (Ioc_subset_Icc_self ht) x)
          (fun x hx ↦ by
            rw [parabolicC2TimeRightExt_of_mem_Icc _ (left_mem_Icc.mpr hab.le),
              hu_init (j + 1) x hx]
            exact (hu₀_Icc x hx).1)
          (fun t ht x hx _ ↦ by
            have hx_cl : x ∈ closure (cylDomain Ω) := subset_closure hx
            let q : slab (E := EuclideanSpace ℝ (Fin n)) a b := slabMk x ⟨t, Ioc_subset_Icc_self ht⟩
            rw [pde_parabolicC2TimeRightExt_eq_cylParabolicOpL hn0 A hk L_f hab (u (j + 1)) ht
              hx_cl, hu_step_pde j q (by simpa [q, space_slabMk] using hx_cl), hgFun_apply]
            exact hpos_f _ (ih q (by simpa [q, space_slabMk] using hx_cl)))
          (fun t ht x hx _ ν' hν ↦
            (neumann_parabolicC2TimeRightExt (u (j + 1)) (Ioc_subset_Icc_self ht)
              (hu_neu (j + 1) ⟨t, Ioc_subset_Icc_self ht⟩) hx hν).le)
      let v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab :=
        ParabolicC2HolderSpace.const 1 - u (j + 1)
      have hv_neu : ∀ t : Icc a b, HasHomogLateralNeumann Ω (fun x ↦ v (slabMk x t)) := fun t ↦ by
        have heq : (fun x ↦ v (slabMk x t)) =
            fun x ↦ (fun _ ↦ (1 : ℝ)) x - u (j + 1) (slabMk x t) := by
          ext x; simp [v]
        rw [heq]
        exact hasHomogLateralNeumann_sub (hasHomogLateralNeumann_const 1) (hu_neu (j + 1) t)
          (fun _ _ ↦ contDiffAt_const)
          (fun x _ ↦ (((u (j + 1)).contDiff_spatialSlice t).of_le one_le_two).contDiffAt)
      have hv_ge0 : ∀ t ∈ Icc a b, ∀ x ∈ closure (cylDomain Ω),
          0 ≤ parabolicC2TimeRightExt v t x := by
        refine cyl_weak_minimum_active hn hΩ hMk_nn (fun x hx ↦ hk_bdd x (subset_closure hx))
          hab L_f
          ((continuousOn_parabolicC2TimeRightExt v).mono (Set.prod_mono_right (subset_univ _)))
          ⟨‖valueL v‖, fun t ht x _ ↦ (abs_le.mp (abs_parabolicC2TimeRightExt_le v ht x)).1⟩
          (fun t ht x _ ↦ differentiableAt_parabolicC2TimeRightExt v ht x)
          (fun t ht x _ ↦ contDiffAt_one_parabolicC2TimeRightExt v (Ioc_subset_Icc_self ht) x)
          (fun t ht x _ ↦ contDiffAt_parabolicC2TimeRightExt v (Ioc_subset_Icc_self ht) x)
          (fun x hx ↦ by
            rw [parabolicC2TimeRightExt_of_mem_Icc _ (left_mem_Icc.mpr hab.le)]
            simp only [v, ParabolicC2HolderSpace.sub_apply, ParabolicC2HolderSpace.const_apply,
              hu_init (j + 1) x hx]
            linarith [(hu₀_Icc x hx).2])
          (fun t ht x hx _ ↦ by
            have hx_cl : x ∈ closure (cylDomain Ω) := subset_closure hx
            let q : slab (E := EuclideanSpace ℝ (Fin n)) a b := slabMk x ⟨t, Ioc_subset_Icc_self ht⟩
            rw [pde_parabolicC2TimeRightExt_eq_cylParabolicOpL hn0 A hk L_f hab v ht hx_cl]
            dsimp only [v]
            rw [map_sub, HolderSpace.sub_apply, cylParabolicOpL_const_apply,
              hu_step_pde j q (by simpa [q, space_slabMk] using hx_cl), hgFun_apply, mul_one]
            linarith [hle_f _ (ih q (by simpa [q, space_slabMk] using hx_cl))])
          (fun t ht x hx _ ν' hν ↦
            (neumann_parabolicC2TimeRightExt v (Ioc_subset_Icc_self ht)
              (hv_neu ⟨t, Ioc_subset_Icc_self ht⟩) hx hν).le)
      intro p hp
      have h1 := hge0 (slabTime p) (slabTime p).2 (p : ParabolicSpaceTime _).space hp
      have h2 := hv_ge0 (slabTime p) (slabTime p).2 (p : ParabolicSpaceTime _).space hp
      rw [parabolicC2TimeRightExt_of_mem_Icc _ (slabTime p).2, slabMk_space_slabTime] at h1 h2
      simp only [v, ParabolicC2HolderSpace.sub_apply, ParabolicC2HolderSpace.const_apply] at h2
      exact ⟨h1, by linarith⟩
  -- Step B: Uniform `ParabolicC2HolderSpace` norm bound for `u j`.
  obtain ⟨C_s, hCs_pos, hschauder⟩ := exists_global_atlas_schauder hn A hk L_f
  obtain ⟨C_tr, hCtr_pos, htr_le⟩ := norm_spatialTrace_le_of_reconstructAtlas_eq_on_closure hn A
  let M_v : ℝ := 1 + (A.numCharts : ℝ)
  have hMv_pos : 0 < M_v := by dsimp only [M_v]; positivity
  have hu_val_le : ∀ j, ‖valueL (u j)‖ ≤ M_v := fun j ↦ by
    rw [← hu_can j]
    simpa [M_v] using norm_valueL_reconstructAtlas_le hn A (u j) (hu_neu j) zero_le_one
      fun p hp ↦ by
        have hI := hu_Icc j p hp
        exact abs_le.mpr ⟨by linarith [hI.1], hI.2⟩
  obtain ⟨C_int, hint⟩ := exists_norm_valueHolderL_add_norm_spatialFDerivHolderL_le
    (E := EuclideanSpace ℝ (Fin n)) (F := ℝ) hα₁
    (η := 1 / (2 * C_s * (2 * L_f + 1))) (by positivity)
  let K₀ : ℝ := C_s * (M_f + 2 * L_f * (max C_int 0 * M_v) + C_tr * ‖u₀‖ + M_v)
  have hK0_nn : 0 ≤ K₀ := by
    have h1 : 0 ≤ max C_int 0 := le_max_right _ _
    dsimp only [K₀]; positivity
  let M_u : ℝ := max ‖u 0‖ (2 * K₀)
  have hMu_bound : ∀ j, ‖u j‖ ≤ M_u := by
    intro j
    induction j with
    | zero => exact le_max_left _ _
    | succ j ih =>
      have hsch := hschauder (u (j + 1)) (hu_neu (j + 1)) (gFun (u j)) (hu_can (j + 1))
        (hu_step_pde j)
      have htr : ‖(u (j + 1)).spatialTrace ⟨a, left_mem_Icc.mpr hab.le⟩‖ ≤ C_tr * ‖u₀‖ :=
        htr_le (u (j + 1)) (hu_neu (j + 1)) ⟨a, left_mem_Icc.mpr hab.le⟩ u₀ hu₀_neu
          (hu_can (j + 1)) (hu_init (j + 1))
      have hg_norm : ‖gFun (u j)‖ ≤ M_f + 2 * L_f * ‖valueHolderL hα (u j)‖ := by
        dsimp only [gFun]
        have h1 := norm_add_le (compClampHolder hMf hLf hcbdd hclip (valueHolderL hα (u j)))
          (L_f • valueHolderL hα (u j))
        have h2 := norm_compClampHolder_le hMf hLf hcbdd hclip (valueHolderL hα (u j))
        have h3 : ‖L_f • valueHolderL hα (u j)‖ = L_f * ‖valueHolderL hα (u j)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hLf]
        linarith only [h1, h2, h3]
      have hi := hint (u j)
      have hv_hol : ‖valueHolderL hα (u j)‖ ≤
          (1 / (2 * C_s * (2 * L_f + 1))) * ‖u j‖ + max C_int 0 * M_v := by
        have h1 : C_int * ‖valueL (u j)‖ ≤ max C_int 0 * M_v :=
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_left (hu_val_le j) (le_max_right _ _))
        linarith only [hi, h1, norm_nonneg (spatialFDerivHolderL hα (u j))]
      have hcoeff : C_s * (2 * L_f * (1 / (2 * C_s * (2 * L_f + 1)))) ≤ 1 / 2 := by
        have hden : 0 < 2 * C_s * (2 * L_f + 1) := by positivity
        rw [show C_s * (2 * L_f * (1 / (2 * C_s * (2 * L_f + 1)))) =
            (2 * C_s * L_f) / (2 * C_s * (2 * L_f + 1)) by ring]
        rw [div_le_iff₀ hden]
        nlinarith only [hCs_pos, hLf]
      have hterm1 : C_s * (2 * L_f * ((1 / (2 * C_s * (2 * L_f + 1))) * ‖u j‖)) ≤
          (1 / 2) * ‖u j‖ := by
        have hr : C_s * (2 * L_f * ((1 / (2 * C_s * (2 * L_f + 1))) * ‖u j‖)) =
            (C_s * (2 * L_f * (1 / (2 * C_s * (2 * L_f + 1))))) * ‖u j‖ := by ring
        rw [hr]
        exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
      have hstep_le : ‖u (j + 1)‖ ≤ (1 / 2) * ‖u j‖ + K₀ := by
        have hsum_le : ‖gFun (u j)‖ + ‖(u (j + 1)).spatialTrace ⟨a, left_mem_Icc.mpr hab.le⟩‖ +
            ‖valueL (u (j + 1))‖ ≤
            M_f + 2 * L_f * ((1 / (2 * C_s * (2 * L_f + 1))) * ‖u j‖ + max C_int 0 * M_v) +
              C_tr * ‖u₀‖ + M_v := by
          have hm := mul_le_mul_of_nonneg_left hv_hol (by positivity : 0 ≤ 2 * L_f)
          linarith only [hg_norm, hm, htr, hu_val_le (j + 1)]
        have hmul := mul_le_mul_of_nonneg_left hsum_le hCs_pos.le
        have hring : C_s * (M_f + 2 * L_f * ((1 / (2 * C_s * (2 * L_f + 1))) * ‖u j‖ +
              max C_int 0 * M_v) + C_tr * ‖u₀‖ + M_v) =
            C_s * (2 * L_f * ((1 / (2 * C_s * (2 * L_f + 1))) * ‖u j‖)) + K₀ := by
          dsimp only [K₀]; ring
        linarith only [hsch, hmul, hring, hterm1]
      have h2K0 : 2 * K₀ ≤ M_u := le_max_right _ _
      linarith only [hstep_le, ih, h2K0]
  -- Step C: Exponentially weighted `C⁰` contraction along Picard iterates.
  let α_w : ℝ := 4 * L_f + 1
  have hαw_pos : 0 < α_w := by dsimp only [α_w]; linarith
  have hdiff_cl : ∀ (j : ℕ) (p : slab (E := EuclideanSpace ℝ (Fin n)) a b),
      (p : ParabolicSpaceTime _).space ∈ closure (cylDomain Ω) →
        |u (j + 1) p - u j p| ≤ (1 / 2 : ℝ) ^ j * Real.exp (α_w * ((slabTime p : ℝ) - a)) := by
    intro j
    induction j with
    | zero =>
      intro p hp
      have h0 := hu_Icc 0 p hp
      have h1 := hu_Icc 1 p hp
      have habs : |u 1 p - u 0 p| ≤ 1 :=
        abs_le.mpr ⟨by linarith [h1.1, h0.2], by linarith [h1.2, h0.1]⟩
      have hexp : 1 ≤ Real.exp (α_w * ((slabTime p : ℝ) - a)) :=
        Real.one_le_exp (mul_nonneg hαw_pos.le (sub_nonneg.mpr (slabTime p).2.1))
      simpa using habs.trans hexp
    | succ j ih =>
      let w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab :=
        u (j + 2) - u (j + 1)
      have hw_neu : ∀ t : Icc a b, HasHomogLateralNeumann Ω (fun x ↦ w (slabMk x t)) := fun t ↦ by
        have heq : (fun x ↦ w (slabMk x t)) =
            fun x ↦ u (j + 2) (slabMk x t) - u (j + 1) (slabMk x t) := by
          ext x; exact ParabolicC2HolderSpace.sub_apply _ _ _
        rw [heq]
        exact hasHomogLateralNeumann_sub (hu_neu (j + 2) t) (hu_neu (j + 1) t)
          (fun x _ ↦ (((u (j + 2)).contDiff_spatialSlice t).of_le one_le_two).contDiffAt)
          (fun x _ ↦ (((u (j + 1)).contDiff_spatialSlice t).of_le one_le_two).contDiffAt)
      have hbound := cyl_picard_weighted_sup_bound hn hΩ hMk_nn
        (fun x hx ↦ hk_bdd x (subset_closure hx)) hab hLf hαw_pos
        (show 0 ≤ 2 * L_f * (1 / 2 : ℝ) ^ j by positivity)
        ((continuousOn_parabolicC2TimeRightExt w).mono (Set.prod_mono_right (subset_univ _)))
        ⟨‖valueL w‖, fun t ht x _ ↦ abs_parabolicC2TimeRightExt_le w ht x⟩
        (fun t ht x _ ↦ differentiableAt_parabolicC2TimeRightExt w ht x)
        (fun t ht x _ ↦ contDiffAt_one_parabolicC2TimeRightExt w (Ioc_subset_Icc_self ht) x)
        (fun t ht x _ ↦ contDiffAt_parabolicC2TimeRightExt w (Ioc_subset_Icc_self ht) x)
        (fun x hx ↦ by
          rw [parabolicC2TimeRightExt_of_mem_Icc _ (left_mem_Icc.mpr hab.le)]
          dsimp only [w]
          rw [ParabolicC2HolderSpace.sub_apply, hu_init (j + 2) x hx, hu_init (j + 1) x hx,
            sub_self])
        (fun t ht x hx ↦ by
          have hx_cl : x ∈ closure (cylDomain Ω) := subset_closure hx
          let q : slab (E := EuclideanSpace ℝ (Fin n)) a b := slabMk x ⟨t, Ioc_subset_Icc_self ht⟩
          rw [pde_parabolicC2TimeRightExt_eq_cylParabolicOpL hn0 A hk L_f hab w ht hx_cl]
          dsimp only [w]
          rw [map_sub, HolderSpace.sub_apply,
            hu_step_pde (j + 1) q (by simpa [q, space_slabMk] using hx_cl),
            hu_step_pde j q (by simpa [q, space_slabMk] using hx_cl),
            hgFun_apply, hgFun_apply]
          have hsub : (fClamp f (u (j + 1) q) + L_f * u (j + 1) q) -
              (fClamp f (u j q) + L_f * u j q) =
              (fClamp f (u (j + 1) q) - fClamp f (u j q)) + L_f * (u (j + 1) q - u j q) := by ring
          rw [hsub]
          have htri : |(fClamp f (u (j + 1) q) - fClamp f (u j q)) +
              L_f * (u (j + 1) q - u j q)| ≤ 2 * L_f * |u (j + 1) q - u j q| := by
            have h1 := abs_add_le (fClamp f (u (j + 1) q) - fClamp f (u j q))
              (L_f * (u (j + 1) q - u j q))
            have h2 := hclip (u (j + 1) q) (u j q)
            rw [abs_mul, abs_of_nonneg hLf] at h1
            linarith only [h1, h2]
          have hih := ih q (by simpa [q, space_slabMk] using hx_cl)
          have hqt : (slabTime q : ℝ) = t := by simp [q]
          rw [hqt] at hih
          calc _ ≤ 2 * L_f * |u (j + 1) q - u j q| := htri
            _ ≤ 2 * L_f * ((1 / 2 : ℝ) ^ j * Real.exp (α_w * (t - a))) :=
                mul_le_mul_of_nonneg_left hih (by positivity)
            _ = (2 * L_f * (1 / 2 : ℝ) ^ j) * Real.exp (α_w * (t - a)) := by ring)
        (fun t ht x hx ν' hν ↦
          neumann_parabolicC2TimeRightExt w (Ioc_subset_Icc_self ht)
            (hw_neu ⟨t, Ioc_subset_Icc_self ht⟩) hx hν)
      intro p hp
      have h1 := hbound (slabTime p) (slabTime p).2 (p : ParabolicSpaceTime _).space hp
      rw [parabolicC2TimeRightExt_of_mem_Icc _ (slabTime p).2, slabMk_space_slabTime] at h1
      have hratio : 2 * L_f * (1 / 2 : ℝ) ^ j / (α_w + L_f) ≤ (1 / 2 : ℝ) ^ (j + 1) := by
        have hden : 0 < α_w + L_f := by linarith
        rw [div_le_iff₀ hden, pow_succ]
        have hp_nn : 0 ≤ (1 / 2 : ℝ) ^ j := by positivity
        have hcoef : 2 * L_f ≤ (1 / 2 : ℝ) * (α_w + L_f) := by dsimp only [α_w]; linarith
        nlinarith only [hp_nn, hcoef]
      have h1' : |u (j + 2) p - u (j + 1) p| ≤
          2 * L_f * (1 / 2 : ℝ) ^ j / (α_w + L_f) * Real.exp (α_w * ((slabTime p : ℝ) - a)) := by
        simpa only [w, ParabolicC2HolderSpace.sub_apply] using h1
      exact h1'.trans (mul_le_mul_of_nonneg_right hratio (Real.exp_pos _).le)
  have hcauchy : CauchySeq (fun j ↦ valueL (u j)) := by
    refine cauchySeq_of_le_geometric (1 / 2 : ℝ) (M_v * Real.exp (α_w * (b - a))) (by norm_num)
      fun j ↦ ?_
    rw [dist_eq_norm, norm_sub_rev, ← map_sub]
    let w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab :=
      u (j + 1) - u j
    have hw_neu : ∀ t : Icc a b, HasHomogLateralNeumann Ω (fun x ↦ w (slabMk x t)) := fun t ↦ by
      have heq : (fun x ↦ w (slabMk x t)) =
          fun x ↦ u (j + 1) (slabMk x t) - u j (slabMk x t) := by
        ext x; exact ParabolicC2HolderSpace.sub_apply _ _ _
      rw [heq]
      exact hasHomogLateralNeumann_sub (hu_neu (j + 1) t) (hu_neu j t)
        (fun x _ ↦ (((u (j + 1)).contDiff_spatialSlice t).of_le one_le_two).contDiffAt)
        (fun x _ ↦ (((u j).contDiff_spatialSlice t).of_le one_le_two).contDiffAt)
    have hw_can : reconstructAtlas hn A w hw_neu = w := by
      dsimp only [w]
      rw [reconstructAtlas_sub hn A (u (j + 1)) (u j) (hu_neu (j + 1)) (hu_neu j) hw_neu,
        hu_can (j + 1), hu_can j]
    have hbd : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
        (p : ParabolicSpaceTime _).space ∈ closure (cylDomain Ω) →
          |w p| ≤ (1 / 2) ^ j * Real.exp (α_w * (b - a)) := fun p hp ↦ by
      have h1 := hdiff_cl j p hp
      have hexp : Real.exp (α_w * ((slabTime p : ℝ) - a)) ≤ Real.exp (α_w * (b - a)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right (slabTime p).2.2 a)
          hαw_pos.le)
      have h2 := h1.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
      simpa only [w, ParabolicC2HolderSpace.sub_apply] using h2
    have hnorm := norm_valueL_reconstructAtlas_le hn A w hw_neu
      (show 0 ≤ (1 / 2 : ℝ) ^ j * Real.exp (α_w * (b - a)) by positivity) hbd
    rw [hw_can] at hnorm
    calc ‖valueL w‖ ≤ M_v * ((1 / 2 : ℝ) ^ j * Real.exp (α_w * (b - a))) := hnorm
      _ = M_v * Real.exp (α_w * (b - a)) * (1 / 2 : ℝ) ^ j := by ring
  -- Step D: Pass to the uniform `ParabolicC2HolderSpace` limit.
  obtain ⟨u_lim, -, hv, hvx, hvxx, hvt⟩ :=
    exists_parabolicC2_limit_of_uniform_bounded (by norm_num : (0 : ℝ≥0) < 1 / 2) hMu_bound hcauchy
  have hpt : ∀ p, Tendsto (fun j ↦ u j p) atTop (𝓝 (u_lim p)) := fun p ↦
    ((BoundedContinuousFunction.evalCLM ℝ p).continuous.tendsto (valueL u_lim)).comp hv
  have hlim_Icc : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
      (p : ParabolicSpaceTime _).space ∈ closure (cylDomain Ω) → u_lim p ∈ Icc (0 : ℝ) 1 :=
    fun p hp ↦
      ⟨ge_of_tendsto (hpt p) (Eventually.of_forall fun j ↦ (hu_Icc j p hp).1),
       le_of_tendsto (hpt p) (Eventually.of_forall fun j ↦ (hu_Icc j p hp).2)⟩
  have hlim_init : ∀ x ∈ closure (cylDomain Ω),
      u_lim (slabMk x ⟨a, left_mem_Icc.mpr hab.le⟩) = u₀ x := fun x hx ↦
    tendsto_nhds_unique (hpt (slabMk x ⟨a, left_mem_Icc.mpr hab.le⟩))
      (by simpa only [hu_init _ x hx] using tendsto_const_nhds)
  have hlim_neu : ∀ t : Icc a b, HasHomogLateralNeumann Ω (fun x ↦ u_lim (slabMk x t)) := fun t ↦ by
    rw [hasHomogLateralNeumann_iff]
    intro x hx ν' hν
    have hgrad_eq : ∀ v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab,
        inner ℝ (gradient (fun y ↦ v (slabMk y t)) x) (cylLiftNormal ν') =
          spatialFDerivL v (slabMk x t) (cylLiftNormal ν') := fun v ↦ by
      rw [gradient, InnerProductSpace.toDual_symm_apply, v.fderiv_eq t x]
    rw [hgrad_eq u_lim]
    have htend : Tendsto (fun j ↦ spatialFDerivL (u j) (slabMk x t) (cylLiftNormal ν')) atTop
        (𝓝 (spatialFDerivL u_lim (slabMk x t) (cylLiftNormal ν'))) :=
      ((ContinuousLinearMap.apply ℝ ℝ (cylLiftNormal ν')).continuous.tendsto _).comp
        (((BoundedContinuousFunction.evalCLM ℝ (slabMk x t)).continuous.tendsto
          (spatialFDerivL u_lim)).comp hvx)
    have hzero : ∀ j, spatialFDerivL (u j) (slabMk x t) (cylLiftNormal ν') = 0 := fun j ↦ by
      rw [← hgrad_eq (u j)]
      exact hasHomogLateralNeumann_iff.mp (hu_neu j t) x hx ν' hν
    exact tendsto_nhds_unique htend (by simpa only [hzero] using tendsto_const_nhds)
  have hlim_can : reconstructAtlas hn A u_lim hlim_neu = u_lim := by
    ext p
    have hlhs : Tendsto (fun j ↦ reconstructAtlas hn A (u j) (hu_neu j) p) atTop
        (𝓝 (reconstructAtlas hn A u_lim hlim_neu p)) := by
      simp_rw [reconstructAtlas_apply]
      refine (tendsto_const_nhds.mul (tendsto_const_nhds.mul (hpt p))).add ?_
      refine tendsto_finsetSum _ fun m _ ↦
        tendsto_const_nhds.mul (tendsto_const_nhds.mul (hpt _))
    have hrhs : Tendsto (fun j ↦ reconstructAtlas hn A (u j) (hu_neu j) p) atTop (𝓝 (u_lim p)) := by
      simpa only [hu_can] using hpt p
    exact tendsto_nhds_unique hlhs hrhs
  have hlim_pde : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
      (p : ParabolicSpaceTime _).space ∈ closure (cylDomain Ω) →
        cylParabolicOpL hn0 A hk_cd hk_R hα 0 hab u_lim p = f (u_lim p) := fun p hp ↦ by
    let K_L : ℝ≥0 := ⟨L_f, hLf⟩
    have hfc : Continuous (fClamp f) :=
      (LipschitzWith.of_dist_le_mul (K := K_L) fun s₁ s₂ ↦ by
        rw [Real.dist_eq, Real.dist_eq]; exact hclip s₁ s₂).continuous
    have hlhs : Tendsto (fun j ↦ cylParabolicOpL hn0 A hk_cd hk_R hα L_f hab (u (j + 1)) p)
        atTop (𝓝 (cylParabolicOpL hn0 A hk_cd hk_R hα L_f hab u_lim p)) :=
      (tendsto_cylParabolicOpL_apply hn0 A hk_cd hk_R hα L_f hab hv hvx hvxx hvt p).comp
        (tendsto_add_atTop_nat 1)
    have hrhs : Tendsto (fun j ↦ gFun (u j) p) atTop
        (𝓝 (fClamp f (u_lim p) + L_f * u_lim p)) := by
      simp_rw [hgFun_apply]
      exact (hfc.continuousAt.tendsto.comp (hpt p)).add (tendsto_const_nhds.mul (hpt p))
    have heq : cylParabolicOpL hn0 A hk_cd hk_R hα L_f hab u_lim p =
        fClamp f (u_lim p) + L_f * u_lim p :=
      tendsto_nhds_unique hlhs (by simpa only [← hu_step_pde _ p hp] using hrhs)
    rw [cylParabolicOpL_zero_add_mul hn0 A hk_cd hk_R hα L_f hab u_lim p,
      fClamp_of_mem_Icc (hlim_Icc p hp)] at heq
    linarith only [heq]
  exact ⟨u_lim, hlim_Icc, hlim_pde, hlim_init, hlim_neu, hlim_can⟩

end NonlinearIBVP

end PaperLib.Analysis.NonlinearParabolicRegularity

end
