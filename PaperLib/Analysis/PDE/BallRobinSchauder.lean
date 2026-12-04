/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.PoissonKernelMoments
public import PaperLib.Analysis.PDE.RadialPoissonRobin

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Planar Rotations and All-Order Rotational Schauder Bootstrap on the Unit Sphere

Building on `PaperLib.Analysis.PDE.RadialPoissonRobin` and
`PaperLib.Analysis.PDE.PoissonKernelMoments`, this module defines the planar rotation generators
`planarRotGen i j` and linear isometries `planarRotMap i j θ` on `ℝ^{m+1}`, introduces the
inductive rotational `C^{k, 1/2}(S^m)` regularity predicate `IsSphereRotHolder m k`, proves the
all-order Schauder gain `IsSphereRotHolder m k g → IsSphereRotHolder m (k + 1) ((T_lam g)|_{S^m})`,
establishes closure under smooth nonlinearities on positive intervals, and concludes that every
continuous strictly positive fixed point `v = (T_lam (v^q))|_{S^m}` lies in `IsSphereRotHolder m k`
for all `k : ℕ`.

## Main declarations

* `PaperLib.PDE.planarRotGen`, `PaperLib.PDE.planarRotMap`, `PaperLib.PDE.rotSphere`: planar
  rotation generators and one-parameter orthogonal rotation group on `ℝ^{m+1}` and `S^m`.
* `PaperLib.PDE.IsSphereRotHolder`: inductive rotational `C^{k, 1/2}(S^m)` regularity predicate.
* `PaperLib.PDE.isSphereRotHolder_zero_radialPoissonRobin_of_bdd`,
  `PaperLib.PDE.isSphereRotHolder_one_radialPoissonRobin_of_zero`,
  `PaperLib.PDE.isSphereRotHolder_succ_radialPoissonRobin`: Schauder gain of `radialPoissonRobin`.
* `PaperLib.PDE.forall_isSphereRotHolder_of_pos_fixedPoint`: all-order rotational regularity of
  strictly positive continuous fixed points `v = (T_lam (v^q))|_{S^m}`.
-/

public section

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Module Set TauCeti TopologicalSpace
  Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

namespace PaperLib.PDE

/-! ### 1. Planar Rotation Group and Rotational Hölder Spaces -/

/-- Infinitesimal generator `J_{ij} x = x_j e_i - x_i e_j` of planar rotation in `(i, j)`. -/
@[expose] def planarRotGen {m : ℕ} (i j : Fin (m + 1)) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  (EuclideanSpace.proj j).smulRight (EuclideanSpace.single i (1 : ℝ)) -
    (EuclideanSpace.proj i).smulRight (EuclideanSpace.single j (1 : ℝ))

@[simp] theorem planarRotGen_apply {m : ℕ} (i j : Fin (m + 1))
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    planarRotGen i j x =
      x j • EuclideanSpace.single i (1 : ℝ) - x i • EuclideanSpace.single j (1 : ℝ) := rfl

/-- Norm bound `‖planarRotGen i j x‖ ≤ ‖x‖`. -/
theorem norm_planarRotGen_apply_le {m : ℕ} (i j : Fin (m + 1))
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖planarRotGen i j x‖ ≤ ‖x‖ := by
  by_cases hij : i = j
  · subst hij; simp
  · have hsq : ‖planarRotGen i j x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hcoord : ∀ k : Fin (m + 1),
          ‖(planarRotGen i j x) k‖ ^ 2 =
            if k = i then ‖x j‖ ^ 2 else if k = j then ‖x i‖ ^ 2 else 0 := fun k ↦ by
        simp only [planarRotGen_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero]
        by_cases hki : k = i
        · subst hki; simp [hij]
        · by_cases hkj : k = j
          · subst hkj; simp [Ne.symm hij]
          · simp [hki, hkj]
      simp_rw [hcoord]
      rw [Finset.sum_ite, Finset.sum_ite]
      have h1 : (Finset.univ.filter fun k : Fin (m + 1) ↦ k = i) = {i} := by ext k; simp
      have h2 : ((Finset.univ.filter fun k : Fin (m + 1) ↦ ¬k = i).filter
          fun k : Fin (m + 1) ↦ k = j) = {j} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ Ne.symm hij, h⟩⟩
      rw [h1, h2]
      simp only [Finset.sum_singleton, Finset.sum_const_zero, add_zero]
      have hpair : ({i, j} : Finset (Fin (m + 1))) ⊆ Finset.univ := Finset.subset_univ _
      have hsum_pair : ∑ k ∈ ({i, j} : Finset (Fin (m + 1))), ‖x k‖ ^ 2 =
          ‖x i‖ ^ 2 + ‖x j‖ ^ 2 := Finset.sum_pair hij
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hpair (fun k _ _ ↦ sq_nonneg ‖x k‖)
      linarith
    nlinarith [norm_nonneg (planarRotGen i j x), norm_nonneg x]

/-- Raw coordinate planar rotation map in the `(i, j)`-plane through angle `θ`. -/
@[expose] def planarRotMapFun {m : ℕ} (i j : Fin (m + 1)) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin (m + 1)) :=
  if i = j then x
  else x + ((Real.cos θ - 1) * x i + Real.sin θ * x j) • EuclideanSpace.single i (1 : ℝ) +
    ((-Real.sin θ) * x i + (Real.cos θ - 1) * x j) • EuclideanSpace.single j (1 : ℝ)

theorem planarRotMapFun_coord {m : ℕ} (i j : Fin (m + 1)) (hij : i ≠ j) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) (k : Fin (m + 1)) :
    planarRotMapFun i j θ x k =
      if k = i then Real.cos θ * x i + Real.sin θ * x j
      else if k = j then -Real.sin θ * x i + Real.cos θ * x j
      else x k := by
  simp only [planarRotMapFun, hij, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero]
  by_cases hki : k = i
  · subst hki; simp [hij]; ring
  · by_cases hkj : k = j
    · subst hkj; simp [Ne.symm hij]; ring
    · simp [hki, hkj]

theorem planarRotMapFun_add {m : ℕ} (i j : Fin (m + 1)) (θ₁ θ₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    planarRotMapFun i j (θ₁ + θ₂) x =
      planarRotMapFun i j θ₁ (planarRotMapFun i j θ₂ x) := by
  by_cases hij : i = j
  · simp [planarRotMapFun, hij]
  · ext k
    rw [planarRotMapFun_coord i j hij, planarRotMapFun_coord i j hij]
    have hi2 := planarRotMapFun_coord i j hij θ₂ x i
    have hj2 := planarRotMapFun_coord i j hij θ₂ x j
    simp only [↓reduceIte, Ne.symm hij] at hi2 hj2
    by_cases hki : k = i
    · subst hki; simp only [↓reduceIte, hi2, hj2, Real.cos_add, Real.sin_add]; ring
    · by_cases hkj : k = j
      · subst hkj; simp only [Ne.symm hij, ↓reduceIte, hi2, hj2, Real.cos_add, Real.sin_add]; ring
      · simp only [hki, hkj, ↓reduceIte, planarRotMapFun_coord i j hij θ₂ x k]

theorem planarRotMapFun_norm {m : ℕ} (i j : Fin (m + 1)) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖planarRotMapFun i j θ x‖ = ‖x‖ := by
  by_cases hij : i = j
  · simp [planarRotMapFun, hij]
  · have hsq : ‖planarRotMapFun i j θ x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp_rw [Real.norm_eq_abs, sq_abs]
      have hsplit (f : Fin (m + 1) → ℝ) :
          ∑ k : Fin (m + 1), f k =
            f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
        have hj' : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i),
          ← Finset.add_sum_erase (Finset.univ.erase i) f hj']
        ring
      rw [hsplit, hsplit]
      have hci : planarRotMapFun i j θ x i = Real.cos θ * x i + Real.sin θ * x j := by
        rw [planarRotMapFun_coord i j hij]; simp
      have hcj : planarRotMapFun i j θ x j = -Real.sin θ * x i + Real.cos θ * x j := by
        rw [planarRotMapFun_coord i j hij]; simp [Ne.symm hij]
      have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, planarRotMapFun i j θ x k ^ 2 =
          ∑ k ∈ (Finset.univ.erase i).erase j, x k ^ 2 := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
        have hki : k ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
        rw [planarRotMapFun_coord i j hij]; simp [hki, hkj]
      rw [hci, hcj, hrest]
      nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (x i), sq_nonneg (x j)]
    nlinarith [norm_nonneg (planarRotMapFun i j θ x), norm_nonneg x]

theorem planarRotMapFun_map_add {m : ℕ} (i j : Fin (m + 1)) (θ : ℝ)
    (x y : EuclideanSpace ℝ (Fin (m + 1))) :
    planarRotMapFun i j θ (x + y) = planarRotMapFun i j θ x + planarRotMapFun i j θ y := by
  by_cases hij : i = j; · simp only [planarRotMapFun, hij, ↓reduceIte]
  · ext k; rw [PiLp.add_apply, planarRotMapFun_coord i j hij, planarRotMapFun_coord i j hij,
      planarRotMapFun_coord i j hij]
    by_cases hki : k = i; · simp only [hki, ↓reduceIte, PiLp.add_apply]; ring
    · simp only [hki, ↓reduceIte]; by_cases hkj : k = j
      · simp only [hkj, ↓reduceIte, PiLp.add_apply]; ring
      · simp only [hkj, ↓reduceIte, PiLp.add_apply]

theorem planarRotMapFun_map_smul {m : ℕ} (i j : Fin (m + 1)) (θ c : ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    planarRotMapFun i j θ (c • x) = c • planarRotMapFun i j θ x := by
  by_cases hij : i = j; · simp only [planarRotMapFun, hij, ↓reduceIte]
  · ext k; rw [PiLp.smul_apply, smul_eq_mul, planarRotMapFun_coord i j hij,
      planarRotMapFun_coord i j hij]
    by_cases hki : k = i; · simp only [hki, ↓reduceIte, PiLp.smul_apply, smul_eq_mul]; ring
    · simp only [hki, ↓reduceIte]; by_cases hkj : k = j
      · simp only [hkj, ↓reduceIte, PiLp.smul_apply, smul_eq_mul]; ring
      · simp only [hkj, ↓reduceIte, PiLp.smul_apply, smul_eq_mul]

/-- Planar rotation by angle `θ` in `(i, j)` as a linear isometric equivalence on `ℝ^{m+1}`. -/
@[expose] def planarRotMap {m : ℕ} (i j : Fin (m + 1)) (θ : ℝ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) where
  toFun := planarRotMapFun i j θ
  invFun := planarRotMapFun i j (-θ)
  left_inv x := by
    rw [← planarRotMapFun_add, neg_add_cancel]
    by_cases hij : i = j; · simp only [planarRotMapFun, hij, ↓reduceIte]
    · simp [planarRotMapFun, hij]
  right_inv x := by
    rw [← planarRotMapFun_add, add_neg_cancel]
    by_cases hij : i = j; · simp only [planarRotMapFun, hij, ↓reduceIte]
    · simp [planarRotMapFun, hij]
  map_add' := planarRotMapFun_map_add i j θ
  map_smul' c x := by rw [RingHom.id_apply]; exact planarRotMapFun_map_smul i j θ c x
  norm_map' := planarRotMapFun_norm i j θ

@[simp] theorem planarRotMap_zero {m : ℕ} (i j : Fin (m + 1)) :
    planarRotMap i j 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin (m + 1))) := by
  ext x k; change planarRotMapFun i j 0 x k = x k
  by_cases hij : i = j; · simp only [planarRotMapFun, hij, ↓reduceIte]
  · simp [planarRotMapFun, hij]

/-- Group law `planarRotMap i j (θ₁ + θ₂) x = planarRotMap i j θ₁ (planarRotMap i j θ₂ x)`. -/
theorem planarRotMap_add {m : ℕ} (i j : Fin (m + 1)) (θ₁ θ₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    planarRotMap i j (θ₁ + θ₂) x = planarRotMap i j θ₁ (planarRotMap i j θ₂ x) :=
  planarRotMapFun_add i j θ₁ θ₂ x

/-- Derivative of `θ ↦ planarRotMap i j θ x` at `θ = 0`. -/
theorem hasDerivAt_planarRotMap_zero {m : ℕ} (i j : Fin (m + 1))
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    HasDerivAt (fun θ : ℝ ↦ planarRotMap i j θ x) (planarRotGen i j x) 0 := by
  by_cases hij : i = j
  · subst hij; have hconst : (fun θ : ℝ ↦ planarRotMap i i θ x) = fun _ ↦ x := by
      ext θ k; change planarRotMapFun i i θ x k = x k; simp only [planarRotMapFun, ↓reduceIte]
    rw [hconst]; simpa using hasDerivAt_const (0 : ℝ) x
  · have hcos : HasDerivAt (fun θ : ℝ ↦ Real.cos θ - 1) 0 0 := by
      simpa using (Real.hasDerivAt_cos 0).sub_const (1 : ℝ)
    have hsin : HasDerivAt (fun θ : ℝ ↦ Real.sin θ) 1 0 := by simpa using Real.hasDerivAt_sin 0
    have hc1 : HasDerivAt (fun θ : ℝ ↦ (Real.cos θ - 1) * x i + Real.sin θ * x j) (x j) 0 :=
      ((hcos.mul_const (x i)).add (hsin.mul_const (x j))).congr_deriv (by ring)
    have hc2 : HasDerivAt (fun θ : ℝ ↦ (-Real.sin θ) * x i + (Real.cos θ - 1) * x j) (-x i) 0 :=
      ((hsin.neg.mul_const (x i)).add (hcos.mul_const (x j))).congr_deriv (by ring)
    have htot := ((hasDerivAt_const (0 : ℝ) x).add
      (hc1.smul_const (EuclideanSpace.single i (1 : ℝ)))).add
      (hc2.smul_const (EuclideanSpace.single j (1 : ℝ)))
    have hfun : (fun θ : ℝ ↦ planarRotMap i j θ x) = fun θ : ℝ ↦
        x + ((Real.cos θ - 1) * x i + Real.sin θ * x j) • EuclideanSpace.single i (1 : ℝ) +
          ((-Real.sin θ) * x i + (Real.cos θ - 1) * x j) • EuclideanSpace.single j (1 : ℝ) := by
      ext θ k; change planarRotMapFun i j θ x k = _; simp only [planarRotMapFun, hij, ↓reduceIte]
    rw [hfun]; convert htot using 1; simp [planarRotGen_apply, sub_eq_add_neg]

/-- Derivative of `θ ↦ planarRotMap i j θ x` at an arbitrary angle `θ₀ : ℝ`. -/
theorem hasDerivAt_planarRotMap (m : ℕ) (i j : Fin (m + 1)) (θ₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    HasDerivAt (fun θ : ℝ ↦ planarRotMap i j θ x)
      (planarRotGen i j (planarRotMap i j θ₀ x)) θ₀ := by
  let tr : ℝ → ℝ := fun θ ↦ θ - θ₀
  have htr : HasDerivAt tr 1 θ₀ := (hasDerivAt_id' θ₀).sub_const θ₀
  have h0 : HasDerivAt (fun θ : ℝ ↦ planarRotMap i j θ (planarRotMap i j θ₀ x))
      (planarRotGen i j (planarRotMap i j θ₀ x)) (tr θ₀) := by
    simp only [tr, sub_self]
    exact hasDerivAt_planarRotMap_zero i j (planarRotMap i j θ₀ x)
  have hcomp := h0.scomp θ₀ htr
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun θ ↦ ?_)).congr_deriv
    (one_smul ℝ _)
  dsimp only [Function.comp_def, tr]
  rw [← planarRotMap_add, sub_add_cancel]

/-- Chord bound `‖planarRotMap i j θ x - x‖ ≤ |θ| * ‖x‖` along planar rotations. -/
theorem norm_planarRotMap_sub_le {m : ℕ} (i j : Fin (m + 1)) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖planarRotMap i j θ x - x‖ ≤ |θ| * ‖x‖ := by
  have hd : ∀ τ : ℝ, HasDerivAt (fun s : ℝ ↦ planarRotMap i j s x)
      (planarRotGen i j (planarRotMap i j τ x)) τ :=
    fun τ ↦ hasDerivAt_planarRotMap m i j τ x
  have hbd : ∀ τ : ℝ, ‖planarRotGen i j (planarRotMap i j τ x)‖ ≤ ‖x‖ := fun τ ↦
    (norm_planarRotGen_apply_le i j _).trans_eq ((planarRotMap i j τ).norm_map x)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ ↦ planarRotMap i j s x)
    (fun τ _ ↦ (hd τ).hasDerivWithinAt) (fun τ _ ↦ hbd τ) convex_univ (mem_univ 0) (mem_univ θ)
  simpa [planarRotMap_zero, Real.norm_eq_abs, mul_comm] using hmvt

/-- Restriction of `planarRotMap i j θ` to `sphere 0 1`. -/
@[expose] def rotSphere {m : ℕ} (i j : Fin (m + 1)) (θ : ℝ) :
    sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
  sphereIsometryMap (planarRotMap i j θ)

@[simp] theorem coe_rotSphere {m : ℕ} (i j : Fin (m + 1)) (θ : ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    (rotSphere i j θ x : EuclideanSpace ℝ (Fin (m + 1))) = planarRotMap i j θ x := rfl

@[simp] theorem rotSphere_zero {m : ℕ} (i j : Fin (m + 1))
    (x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    rotSphere i j 0 x = x := by
  rw [rotSphere, planarRotMap_zero, sphereIsometryMap_refl]

/-- Base `C^{0, 1/2}(S^m)` Hölder regularity predicate on the unit sphere. -/
abbrev IsSphereRotHolderZero (m : ℕ)
    (h : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧
    ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      |h x - h y| ≤ L * Real.sqrt ‖(x : EuclideanSpace ℝ (Fin (m + 1))) - y‖

/-- Inductive rotational `C^{k, 1/2}(S^m)` regularity predicate along planar rotations. -/
abbrev IsSphereRotHolder (m : ℕ) (k : ℕ) :
    (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ) → Prop :=
  Nat.rec
    (motive := fun _ ↦ (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ) → Prop)
    (fun h ↦ IsSphereRotHolderZero m h)
    (fun _ ih h ↦ IsSphereRotHolderZero m h ∧
      ∀ i j : Fin (m + 1),
        ∃ d : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ,
          ih d ∧
          ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
            HasDerivAt (fun θ : ℝ ↦ h (rotSphere i j θ x)) (d x) 0)
    k

/-- Every `IsSphereRotHolder m k h` function satisfies `IsSphereRotHolder m 0 h`. -/
theorem IsSphereRotHolder.zero {m k : ℕ}
    {h : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    (hh : IsSphereRotHolder m k h) : IsSphereRotHolder m 0 h := by
  cases k with
  | zero => exact hh
  | succ _ => exact hh.1

/-- Monotonicity of `IsSphereRotHolder m k` in the order `k`. -/
theorem IsSphereRotHolder.mono {m : ℕ} {j k : ℕ} (hjk : j ≤ k)
    {h : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    (hh : IsSphereRotHolder m k h) : IsSphereRotHolder m j h := by
  induction k generalizing j h with
  | zero =>
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hjk
    exact hh
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · exact hh
    · cases j with
      | zero => exact hh.1
      | succ j =>
        refine ⟨hh.1, fun i l ↦ ?_⟩
        obtain ⟨d, hd, hderiv⟩ := hh.2 i l
        exact ⟨d, ih (Nat.succ_lt_succ_iff.mp hlt).le hd, hderiv⟩

/-- Continuity on `S^m` of any `IsSphereRotHolder m k` function. -/
theorem IsSphereRotHolder.continuous {m k : ℕ}
    {h : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    (hh : IsSphereRotHolder m k h) : Continuous h := by
  obtain ⟨L, hL0, hL⟩ := IsSphereRotHolder.zero hh
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨(ε / (L + 1)) ^ 2, by positivity, fun y hy ↦ ?_⟩
  rw [Subtype.dist_eq, dist_eq_norm] at hy
  rw [Real.dist_eq]
  have hsqrt : Real.sqrt ‖(y : EuclideanSpace ℝ (Fin (m + 1))) - x‖ ≤ ε / (L + 1) := by
    have h1 := Real.sqrt_le_sqrt hy.le
    rwa [Real.sqrt_sq (by positivity)] at h1
  calc |h y - h x| ≤ L * Real.sqrt ‖(y : EuclideanSpace ℝ (Fin (m + 1))) - x‖ := hL y x
    _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hsqrt hL0
    _ < (L + 1) * (ε / (L + 1)) :=
        mul_lt_mul_of_pos_right (lt_add_one L) (div_pos hε (by linarith))
    _ = ε := mul_div_cancel₀ _ (by linarith)

/-- Uniform bound on `S^m` for any `IsSphereRotHolder m k` function. -/
theorem IsSphereRotHolder.exists_abs_le {m k : ℕ}
    {h : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    (hh : IsSphereRotHolder m k h) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |h x| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (IsSphereRotHolder.continuous hh).continuousOn
  refine ⟨max B 0, le_max_right _ _, fun x ↦ ?_⟩
  have hbx : |h x| ≤ B := by simpa [Real.norm_eq_abs] using hB x (mem_univ x)
  exact hbx.trans (le_max_left _ _)

/-! ### 2. Schauder Gain of `radialPoissonRobin` and Smooth Nonlinear Closure -/

private lemma integrableOn_inv_sqrt_one_sub :
    IntegrableOn (fun t : ℝ ↦ 1 / Real.sqrt (1 - t)) (Ioo (0 : ℝ) 1) volume ∧
    ∫ t in Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t) = 2 := by
  have heq : EqOn (fun t : ℝ ↦ 1 / Real.sqrt (1 - t))
      (fun t : ℝ ↦ (1 - t) ^ (-(1 / 2 : ℝ))) (Ioo 0 1) := fun t ht ↦ by
    dsimp only
    have hpos : 0 < 1 - t := sub_pos.mpr ht.2
    rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, one_div]
  have hint_u : IntegrableOn (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) (Ioo (0 : ℝ) 1) volume :=
    integrableOn_rpow_Ioo_zero_one (by norm_num)
  have hval_u : ∫ u in Ioo (0 : ℝ) 1, u ^ (-(1 / 2 : ℝ)) = 2 := by
    rw [setIntegral_rpow_Ioo_zero_one (by norm_num)]; norm_num
  have hmap : MeasurePreserving (fun t : ℝ ↦ 1 - t) (volume.restrict (Ioo 0 1))
      (volume.restrict (Ioo 0 1)) := by
    have hmp : MeasurePreserving (fun t : ℝ ↦ 1 - t) volume volume :=
      (measurePreserving_add_left volume (1 : ℝ)).comp (Measure.measurePreserving_neg volume)
    refine ⟨by fun_prop, ?_⟩
    ext s hs
    have hms : MeasurableSet ((fun t : ℝ ↦ 1 - t) ⁻¹' s) :=
      (measurable_const.sub measurable_id) hs
    rw [Measure.map_apply (by fun_prop) hs, Measure.restrict_apply hs,
      Measure.restrict_apply hms]
    have hpre : ((fun t : ℝ ↦ 1 - t) ⁻¹' s) ∩ Ioo 0 1 =
        (fun t : ℝ ↦ 1 - t) ⁻¹' (s ∩ Ioo 0 1) := by
      ext t; simp only [mem_inter_iff, mem_preimage, mem_Ioo]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩
    rw [hpre, hmp.measure_preimage (hs.inter measurableSet_Ioo).nullMeasurableSet]
  have hint_sub : IntegrableOn (fun t : ℝ ↦ (1 - t) ^ (-(1 / 2 : ℝ))) (Ioo 0 1) volume :=
    hmap.integrable_comp_emb (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding |>.mpr hint_u
  refine ⟨hint_sub.congr_fun heq.symm measurableSet_Ioo, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo heq]
  have heq_int := hmap.integral_comp (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding
    (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ)))
  exact heq_int.trans hval_u

private lemma setIntegral_inv_sqrt_one_sub_tail {δ : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1 / 2) :
    ∫ t in Ioo (1 - δ) 1, 1 / Real.sqrt (1 - t) ≤ 2 * Real.sqrt δ := by
  have hmap : MeasurePreserving (fun t : ℝ ↦ 1 - t) (volume.restrict (Ioo (1 - δ) 1))
      (volume.restrict (Ioo 0 δ)) := by
    have hmp : MeasurePreserving (fun t : ℝ ↦ 1 - t) volume volume :=
      (measurePreserving_add_left volume (1 : ℝ)).comp (Measure.measurePreserving_neg volume)
    refine ⟨by fun_prop, ?_⟩
    ext s hs
    have hms : MeasurableSet ((fun t : ℝ ↦ 1 - t) ⁻¹' s) :=
      (measurable_const.sub measurable_id) hs
    rw [Measure.map_apply (by fun_prop) hs, Measure.restrict_apply hs,
      Measure.restrict_apply hms]
    have hpre : ((fun t : ℝ ↦ 1 - t) ⁻¹' s) ∩ Ioo (1 - δ) 1 =
        (fun t : ℝ ↦ 1 - t) ⁻¹' (s ∩ Ioo 0 δ) := by
      ext t; simp only [mem_inter_iff, mem_preimage, mem_Ioo]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩
    rw [hpre, hmp.measure_preimage (hs.inter measurableSet_Ioo).nullMeasurableSet]
  have heq : EqOn (fun t : ℝ ↦ 1 / Real.sqrt (1 - t))
      (fun t : ℝ ↦ (1 - t) ^ (-(1 / 2 : ℝ))) (Ioo (1 - δ) 1) := fun t ht ↦ by
    dsimp only
    have hpos : 0 < 1 - t := sub_pos.mpr ht.2
    rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, one_div]
  rw [setIntegral_congr_fun measurableSet_Ioo heq]
  have h1 := hmap.integral_comp (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding
    (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ)))
  rw [h1, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ0.le,
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2)))]
  have h2 : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [h2, Real.zero_rpow (by norm_num), sub_zero, ← Real.sqrt_eq_rpow]
  linarith [Real.sqrt_nonneg δ]

private lemma setIntegral_inv_one_sub_mul_sqrt_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    IntegrableOn (fun t : ℝ ↦ 1 / ((1 - t) * Real.sqrt (1 - t))) (Ioo 0 (1 - δ)) volume ∧
    ∫ t in Ioo 0 (1 - δ), 1 / ((1 - t) * Real.sqrt (1 - t)) ≤ 2 / Real.sqrt δ := by
  have h1δ_pos : 0 < 1 - δ := by linarith
  have hcont : ContinuousOn (fun t : ℝ ↦ 1 / ((1 - t) * Real.sqrt (1 - t))) (Icc 0 (1 - δ)) := by
    refine continuousOn_const.div
      ((continuousOn_const.sub continuousOn_id).mul
        (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub continuousOn_id)))
      fun t ht ↦ ?_
    have hpos : 0 < 1 - t := by linarith [ht.2]
    exact mul_ne_zero hpos.ne' (Real.sqrt_pos.mpr hpos).ne'
  have hint : IntegrableOn (fun t : ℝ ↦ 1 / ((1 - t) * Real.sqrt (1 - t)))
      (Ioo 0 (1 - δ)) volume :=
    (hcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  refine ⟨hint, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h1δ_pos.le]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ 2 * (1 - t) ^ (-(1 / 2 : ℝ)))
    (f' := fun t : ℝ ↦ 1 / ((1 - t) * Real.sqrt (1 - t)))
    (fun t ht ↦ by
      rw [Set.uIcc_of_le h1δ_pos.le] at ht
      have hpos : 0 < 1 - t := by linarith [ht.2]
      have hd := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).rpow_const
        (p := -(1 / 2 : ℝ)) (Or.inl hpos.ne')).const_mul 2
      refine hd.congr_deriv ?_
      simp only [Pi.sub_apply, id_eq]
      have hexp : (1 - t) ^ (-(1 / 2 : ℝ) - 1) = 1 / ((1 - t) * Real.sqrt (1 - t)) := by
        rw [show -(1 / 2 : ℝ) - 1 = -(1 + 1 / 2 : ℝ) by ring, Real.rpow_neg hpos.le,
          Real.rpow_add hpos, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]
      rw [hexp]; ring)
    (hcont.intervalIntegrable_of_Icc h1δ_pos.le)
  rw [hftc]
  have hsub_end : 1 - (1 - δ) = δ := by ring
  rw [hsub_end, sub_zero, Real.one_rpow, mul_one, Real.rpow_neg hδ0.le, ← Real.sqrt_eq_rpow,
    div_eq_mul_inv]
  linarith

private lemma integrableOn_radial_poisson_slice {m : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {f : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    (hf : Integrable f volume.toSphere) {Mf : ℝ} (hMf : ∀ y, |f y| ≤ Mf)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    IntegrableOn (fun t : ℝ ↦ t ^ (lam - 1) * TauCeti.ballPoissonIntegral f (t • (x : _)))
      (Ioo 0 1) volume := by
  have hcont_P : ContinuousOn (TauCeti.ballPoissonIntegral f)
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    fun z hz ↦ (TauCeti.harmonicOnNhd_ballPoissonIntegral z
      (fun hs ↦ (mem_ball_zero_iff.mp hz).ne (mem_sphere_zero_iff_norm.mp hs))
      ).1.continuousAt.continuousWithinAt
  have hsmul_cont : Continuous (fun t : ℝ ↦ t • (x : EuclideanSpace ℝ (Fin (m + 1)))) := by
    fun_prop
  refine ((integrableOn_rpow_Ioo_zero_one (a := lam - 1) (by linarith)).const_mul Mf).mono'
    ((((continuousOn_id' (Ioo (0 : ℝ) 1)).rpow_const fun t ht ↦ Or.inl ht.1.ne').mul
      (hcont_P.comp hsmul_cont.continuousOn fun t ht ↦ by
        rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere x, mul_one,
          Real.norm_of_nonneg ht.1.le]
        exact ht.2)).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have htx : ‖t • (x : EuclideanSpace ℝ (Fin (m + 1)))‖ < 1 := by
    rw [norm_smul, norm_eq_of_mem_sphere x, mul_one, Real.norm_of_nonneg ht.1.le]
    exact ht.2
  have hKi := integrableOn_univ.mp
    (TauCeti.integrableOn_ballPoissonKernel (t • (x : EuclideanSpace ℝ (Fin (m + 1)))) univ)
  have hPb : |TauCeti.ballPoissonIntegral f (t • (x : _))| ≤ Mf := by
    rw [TauCeti.ballPoissonIntegral_def]
    exact abs_integral_le_integral_abs.trans ((integral_mono
      (TauCeti.integrable_ballPoissonKernel_mul hf).abs (hKi.mul_const Mf) fun y ↦ by
        rw [abs_mul, abs_of_pos (TauCeti.ballPoissonKernel_pos_on_sphere _ htx y)]
        exact mul_le_mul_of_nonneg_left (hMf y)
          (TauCeti.ballPoissonKernel_pos_on_sphere _ htx y).le).trans_eq (by
        rw [integral_mul_const, TauCeti.integral_ballPoissonKernel (Nat.succ_ne_zero m) htx,
          one_mul]))
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht.1 _), mul_comm]
  exact mul_le_mul_of_nonneg_right hPb (Real.rpow_nonneg ht.1.le _)

/-- **`L^\infty \implies C^{0, 1/2}(S^m)` gain**: for bounded integrable `g` and `0 < lam`,
`(T_lam g)|_{S^m}` satisfies `IsSphereRotHolder m 0`. -/
theorem isSphereRotHolder_zero_radialPoissonRobin_of_bdd {m : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {g : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    (hg : Integrable g volume.toSphere) {M : ℝ} (hM : ∀ y, |g y| ≤ M) :
    IsSphereRotHolder m 0 (fun x ↦ radialPoissonRobin m lam g x) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  have hθ₀ : ‖EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)‖ = 1 := by simp
  let θ₀ : sphere (0 : E) 1 :=
    ⟨EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ), mem_sphere_zero_iff_norm.mpr hθ₀⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM θ₀)
  set C_lam : ℝ := max 1 ((1 / 2 : ℝ) ^ (lam - 1))
  have hC_lam_pos : 0 < C_lam := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have ht_lam_le : ∀ t : ℝ, 1 / 2 ≤ t → t ≤ 1 → t ^ (lam - 1) ≤ C_lam := fun t ht1 ht2 ↦ by
    by_cases hl1 : 0 ≤ lam - 1
    · exact (Real.rpow_le_one (by linarith) ht2 hl1).trans (le_max_left _ _)
    · push Not at hl1
      exact (Real.rpow_le_rpow_of_nonpos (by positivity) ht1 hl1.le).trans (le_max_right _ _)
  let L_out : ℝ :=
    (4 * Real.sqrt 2 * (m + 3 : ℝ) * M) / lam +
      8 * C_lam * (m + 3 : ℝ) * M +
      (Real.sqrt 2 / 2) * C_lam * M
  refine ⟨L_out, by dsimp [L_out]; positivity, fun x₁ x₂ ↦ ?_⟩
  by_cases h_eq : (x₁ : E) = x₂
  · obtain rfl : x₁ = x₂ := Subtype.ext h_eq
    simp
  · set d := ‖(x₁ : E) - x₂‖
    have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr h_eq)
    have hd_le2 : d ≤ 2 := calc
      ‖(x₁ : E) - x₂‖ ≤ ‖(x₁ : E)‖ + ‖(x₂ : E)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_eq_of_mem_sphere x₁, norm_eq_of_mem_sphere x₂]; norm_num
    have hd_le_sqrt : d ≤ Real.sqrt 2 * Real.sqrt d := by
      have h1 : Real.sqrt d ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hd_le2
      calc d = Real.sqrt d * Real.sqrt d := (Real.mul_self_sqrt hd_pos.le).symm
        _ ≤ Real.sqrt 2 * Real.sqrt d := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
    set δ := d / 4
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have hδ_half : δ ≤ 1 / 2 := by dsimp [δ]; linarith
    have hmvt_t : ∀ t ∈ Ioo (0 : ℝ) 1,
        |TauCeti.ballPoissonIntegral g (t • (x₁ : E)) -
          TauCeti.ballPoissonIntegral g (t • (x₂ : E))| ≤
          (2 * (m + 3 : ℝ) * M / (1 - t)) * d := fun t ht ↦ by
      have hfd_w : ∀ w ∈ closedBall (0 : E) t,
          HasFDerivWithinAt (TauCeti.ballPoissonIntegral g)
            (fderiv ℝ (TauCeti.ballPoissonIntegral g) w) (closedBall (0 : E) t) w :=
        fun w hw ↦ by
          have hw1 : ‖w‖ < 1 := (mem_closedBall_zero_iff.mp hw).trans_lt ht.2
          exact ((TauCeti.harmonicOnNhd_ballPoissonIntegral w
            (fun hs ↦ hw1.ne (mem_sphere_zero_iff_norm.mp hs))).1.differentiableAt
            (by norm_num)).hasFDerivAt.hasFDerivWithinAt
      have hgrad_le : ∀ w ∈ closedBall (0 : E) t,
          ‖fderiv ℝ (TauCeti.ballPoissonIntegral g) w‖ ≤ 2 * (m + 3 : ℝ) * M / (1 - t) :=
        fun w hw ↦ by
          rw [mem_closedBall_zero_iff] at hw
          have hw1 : ‖w‖ < 1 := hw.trans_lt ht.2
          have h1 := norm_fderiv_ballPoissonIntegral_sub_le hg hw1 θ₀
          have hint_le : ∫ y : sphere (0 : E) 1,
              TauCeti.ballPoissonKernel (m + 1) w y * |g y - g θ₀| ∂volume.toSphere ≤ 2 * M := by
            have hKi := integrableOn_univ.mp (TauCeti.integrableOn_ballPoissonKernel w univ)
            calc ∫ y, TauCeti.ballPoissonKernel (m + 1) w y * |g y - g θ₀| ∂volume.toSphere
                ≤ ∫ y, TauCeti.ballPoissonKernel (m + 1) w y * (2 * M) ∂volume.toSphere :=
                  integral_mono
                    (TauCeti.integrable_ballPoissonKernel_mul (hg.sub (integrable_const _)).abs)
                    (hKi.mul_const _) fun y ↦ mul_le_mul_of_nonneg_left
                      ((abs_sub _ _).trans (by linarith [hM y, hM θ₀]))
                      (TauCeti.ballPoissonKernel_pos_on_sphere w hw1 y).le
              _ = 2 * M := by
                  rw [integral_mul_const,
                    TauCeti.integral_ballPoissonKernel (Nat.succ_ne_zero m) hw1, one_mul]
          calc ‖fderiv ℝ (TauCeti.ballPoissonIntegral g) w‖
              ≤ ((m + 3 : ℝ) / (1 - ‖w‖)) * (2 * M) :=
                h1.trans (mul_le_mul_of_nonneg_left hint_le (by positivity))
            _ ≤ ((m + 3 : ℝ) / (1 - t)) * (2 * M) :=
                mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr ht.2) (by linarith))
                  (by positivity)
            _ = 2 * (m + 3 : ℝ) * M / (1 - t) := by ring
      have hx₂_mem : t • (x₂ : E) ∈ closedBall (0 : E) t := by
        rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere x₂, mul_one,
          Real.norm_of_nonneg ht.1.le]
      have hx₁_mem : t • (x₁ : E) ∈ closedBall (0 : E) t := by
        rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere x₁, mul_one,
          Real.norm_of_nonneg ht.1.le]
      have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hfd_w hgrad_le
        (convex_closedBall (0 : E) t) hx₂_mem hx₁_mem
      rw [Real.norm_eq_abs, ← smul_sub, norm_smul, Real.norm_of_nonneg ht.1.le] at hmvt
      exact hmvt.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hd_pos.le ht.2.le)
        (div_nonneg (by positivity) (sub_pos.mpr ht.2).le))
    let b₁ : ℝ → ℝ := fun t ↦ (4 * (m + 3 : ℝ) * M * d) * t ^ (lam - 1)
    let b₂ : ℝ → ℝ := fun t ↦
      (4 * C_lam * (m + 3 : ℝ) * M * Real.sqrt d) * (1 / Real.sqrt (1 - t))
    let b₃ : ℝ → ℝ := (Ioo (1 - δ) 1).indicator fun _ ↦ 2 * C_lam * M
    have hb₁_int : IntegrableOn b₁ (Ioo 0 1) volume :=
      (integrableOn_rpow_Ioo_zero_one (a := lam - 1) (by linarith)).const_mul _
    have hb₂_int : IntegrableOn b₂ (Ioo 0 1) volume :=
      integrableOn_inv_sqrt_one_sub.1.const_mul _
    have hb₃_int : IntegrableOn b₃ (Ioo 0 1) volume :=
      (integrableOn_const measure_Ioo_lt_top.ne).indicator measurableSet_Ioo
    have hae_single (c : ℝ) : ∀ᵐ t : ℝ ∂volume, t ≠ c :=
      ae_iff.mpr (by simpa only [ne_eq, Classical.not_not, Set.ofPred_eq_eq_singleton] using
        measure_singleton c)
    have hae_ne : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), t ≠ 1 / 2 ∧ t ≠ 1 - δ :=
      ae_restrict_of_ae ((hae_single (1 / 2)).and (hae_single (1 - δ)))
    have hdom_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
        |t ^ (lam - 1) * TauCeti.ballPoissonIntegral g (t • (x₁ : E)) -
          t ^ (lam - 1) * TauCeti.ballPoissonIntegral g (t • (x₂ : E))| ≤
          b₁ t + b₂ t + b₃ t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_ne] with t ht ⟨hne1, hne2⟩
      rw [← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht.1 _)]
      have hb1_nn : 0 ≤ b₁ t := by
        dsimp [b₁]; exact mul_nonneg (by positivity) (Real.rpow_nonneg ht.1.le _)
      have hb2_nn : 0 ≤ b₂ t := by
        dsimp [b₂]; exact mul_nonneg (by positivity) (by positivity)
      have hb3_nn : 0 ≤ b₃ t := indicator_nonneg (fun _ _ ↦ by positivity) t
      rcases lt_or_gt_of_ne hne1 with ht_lt_half | ht_gt_half
      · have hdiv : 2 * (m + 3 : ℝ) * M / (1 - t) * d ≤ 4 * (m + 3 : ℝ) * M * d := by
          have h0 : 1 / (1 - t) ≤ 2 := by rw [div_le_iff₀ (sub_pos.mpr ht.2)]; linarith
          calc 2 * (m + 3 : ℝ) * M / (1 - t) * d
              = (2 * (m + 3 : ℝ) * M * d) * (1 / (1 - t)) := by ring
            _ ≤ (2 * (m + 3 : ℝ) * M * d) * 2 :=
                mul_le_mul_of_nonneg_left h0 (by positivity)
            _ = 4 * (m + 3 : ℝ) * M * d := by ring
        have hle1 : t ^ (lam - 1) * |TauCeti.ballPoissonIntegral g (t • (x₁ : E)) -
            TauCeti.ballPoissonIntegral g (t • (x₂ : E))| ≤ b₁ t := by
          dsimp [b₁]; rw [mul_comm]
          exact mul_le_mul_of_nonneg_right ((hmvt_t t ht).trans hdiv) (Real.rpow_nonneg ht.1.le _)
        linarith
      · rcases lt_or_gt_of_ne hne2 with ht_lt_δ | ht_gt_δ
        · have ht_lam := ht_lam_le t ht_gt_half.le ht.2.le
          have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
          have hsqrt_le : Real.sqrt δ ≤ Real.sqrt (1 - t) := Real.sqrt_le_sqrt (by linarith)
          have hd_div : d / Real.sqrt δ = 2 * Real.sqrt d := by
            dsimp [δ]
            rw [Real.sqrt_div hd_pos.le, show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
            have hs_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
            field_simp [hs_pos.ne']
            rw [Real.sq_sqrt hd_pos.le]
          have h1t_inv : d / (1 - t) ≤ 2 * Real.sqrt d * (1 / Real.sqrt (1 - t)) := by
            have hsq_eq : 1 - t = Real.sqrt (1 - t) * Real.sqrt (1 - t) :=
              (Real.mul_self_sqrt h1t_pos.le).symm
            calc d / (1 - t) = (d / Real.sqrt (1 - t)) * (1 / Real.sqrt (1 - t)) := by
                  conv_lhs => rw [hsq_eq]
                  ring
              _ ≤ (d / Real.sqrt δ) * (1 / Real.sqrt (1 - t)) :=
                  mul_le_mul_of_nonneg_right
                    (div_le_div_of_nonneg_left hd_pos.le (Real.sqrt_pos.mpr hδ_pos) hsqrt_le)
                    (by positivity)
              _ = 2 * Real.sqrt d * (1 / Real.sqrt (1 - t)) := by rw [hd_div]
          have hle2 : t ^ (lam - 1) * |TauCeti.ballPoissonIntegral g (t • (x₁ : E)) -
              TauCeti.ballPoissonIntegral g (t • (x₂ : E))| ≤ b₂ t := by
            calc t ^ (lam - 1) * |TauCeti.ballPoissonIntegral g (t • (x₁ : E)) -
                  TauCeti.ballPoissonIntegral g (t • (x₂ : E))|
                ≤ C_lam * ((2 * (m + 3 : ℝ) * M / (1 - t)) * d) :=
                  mul_le_mul ht_lam (hmvt_t t ht) (abs_nonneg _) hC_lam_pos.le
              _ = (2 * C_lam * (m + 3 : ℝ) * M) * (d / (1 - t)) := by ring
              _ ≤ (2 * C_lam * (m + 3 : ℝ) * M) * (2 * Real.sqrt d * (1 / Real.sqrt (1 - t))) :=
                  mul_le_mul_of_nonneg_left h1t_inv (by positivity)
              _ = b₂ t := by dsimp [b₂]; ring
          linarith
        · have ht_lam := ht_lam_le t ht_gt_half.le ht.2.le
          have hP_bdd (x : sphere (0 : E) 1) :
              |TauCeti.ballPoissonIntegral g (t • (x : E))| ≤ M := by
            have htx : ‖t • (x : E)‖ < 1 := by
              rw [norm_smul, norm_eq_of_mem_sphere x, mul_one, Real.norm_of_nonneg ht.1.le]
              exact ht.2
            have hKi := integrableOn_univ.mp
              (TauCeti.integrableOn_ballPoissonKernel (t • (x : E)) univ)
            rw [TauCeti.ballPoissonIntegral_def]
            exact abs_integral_le_integral_abs.trans
              ((integral_mono (TauCeti.integrable_ballPoissonKernel_mul hg).abs (hKi.mul_const M)
                fun y ↦ by
                  rw [abs_mul, abs_of_pos (TauCeti.ballPoissonKernel_pos_on_sphere _ htx y)]
                  exact mul_le_mul_of_nonneg_left (hM y)
                    (TauCeti.ballPoissonKernel_pos_on_sphere _ htx y).le).trans_eq (by
                  rw [integral_mul_const,
                    TauCeti.integral_ballPoissonKernel (Nat.succ_ne_zero m) htx, one_mul]))
          have hmem_tail : t ∈ Ioo (1 - δ) 1 := ⟨ht_gt_δ, ht.2⟩
          have hle3 : t ^ (lam - 1) * |TauCeti.ballPoissonIntegral g (t • (x₁ : E)) -
              TauCeti.ballPoissonIntegral g (t • (x₂ : E))| ≤ b₃ t := by
            dsimp [b₃]
            rw [indicator_of_mem hmem_tail]
            have hsub_le : |TauCeti.ballPoissonIntegral g (t • (x₁ : E)) -
                TauCeti.ballPoissonIntegral g (t • (x₂ : E))| ≤ 2 * M :=
              (abs_sub _ _).trans (by linarith [hP_bdd x₁, hP_bdd x₂])
            exact (mul_le_mul ht_lam hsub_le (abs_nonneg _) hC_lam_pos.le).trans_eq (by ring)
          linarith
    have hint1 := integrableOn_radial_poisson_slice hlam hg hM x₁
    have hint2 := integrableOn_radial_poisson_slice hlam hg hM x₂
    dsimp only
    rw [radialPoissonRobin_def, radialPoissonRobin_def, ← integral_sub hint1 hint2]
    have htot := (abs_integral_le_integral_abs.trans
      (integral_mono_ae (hint1.sub hint2).abs ((hb₁_int.add hb₂_int).add hb₃_int) hdom_ae)).trans_eq
      ((integral_add (hb₁_int.add hb₂_int) hb₃_int).trans
        (congrArg (· + ∫ t in Ioo 0 1, b₃ t) (integral_add hb₁_int hb₂_int)))
    have hI1 : ∫ t in Ioo 0 1, b₁ t = (4 * (m + 3 : ℝ) * M * d) / lam := by
      dsimp [b₁]
      rw [integral_const_mul, setIntegral_rpow_Ioo_zero_one (by linarith), sub_add_cancel]
      ring
    have hI2 : ∫ t in Ioo 0 1, b₂ t = 8 * C_lam * (m + 3 : ℝ) * M * Real.sqrt d := by
      dsimp [b₂]
      rw [integral_const_mul, integrableOn_inv_sqrt_one_sub.2]; ring
    have hI3 : ∫ t in Ioo 0 1, b₃ t = (C_lam * M / 2) * d := by
      dsimp [b₃]
      have hsub_I : Ioo (1 - δ) 1 ⊆ Ioo (0 : ℝ) 1 := fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
      rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub_I,
        setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
        show 1 - (1 - δ) = δ by ring, ENNReal.toReal_ofReal hδ_pos.le]
      dsimp [δ]; ring
    rw [hI1, hI2, hI3] at htot
    refine (le_of_eq_of_le rfl htot).trans ?_
    calc (4 * (m + 3 : ℝ) * M * d) / lam +
            8 * C_lam * (m + 3 : ℝ) * M * Real.sqrt d +
            (C_lam * M / 2) * d
        ≤ (4 * (m + 3 : ℝ) * M * (Real.sqrt 2 * Real.sqrt d)) / lam +
            8 * C_lam * (m + 3 : ℝ) * M * Real.sqrt d +
            (C_lam * M / 2) * (Real.sqrt 2 * Real.sqrt d) := by gcongr
      _ = L_out * Real.sqrt d := by dsimp [L_out]; ring

/-- **`C^{0, 1/2}(S^m) \implies C^{1, 1/2}(S^m)` gain**: if `IsSphereRotHolder m 0 g` and `0 < lam`,
then `(T_lam g)|_{S^m}` satisfies `IsSphereRotHolder m 1`. -/
theorem isSphereRotHolder_one_radialPoissonRobin_of_zero {m : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {g : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    (hg0 : IsSphereRotHolder m 0 g) :
    IsSphereRotHolder m 1 (fun x ↦ radialPoissonRobin m lam g x) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  have hg_cont : Continuous g := IsSphereRotHolder.continuous (k := 0) hg0
  have hg_int : Integrable g volume.toSphere :=
    hg_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
  obtain ⟨M, _, hM⟩ := IsSphereRotHolder.exists_abs_le (k := 0) hg0
  obtain ⟨L, hL0, hLip⟩ := hg0
  have hzero_Tg : IsSphereRotHolder m 0 (fun x ↦ radialPoissonRobin m lam g x) :=
    isSphereRotHolder_zero_radialPoissonRobin_of_bdd hlam hg_int hM
  obtain ⟨C_mom, hC_mom, hmom⟩ := exists_integral_ballPoissonKernel_mul_sqrt_le m
  have hθ₀_norm : ‖EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)‖ = 1 := by simp
  let θ₀ : sphere (0 : E) 1 :=
    ⟨EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ), mem_sphere_zero_iff_norm.mpr hθ₀_norm⟩
  have hmom_ball : ∀ z : E, ‖z‖ < 1 →
      ∃ θ : sphere (0 : E) 1,
        ∫ y : sphere (0 : E) 1,
          TauCeti.ballPoissonKernel (m + 1) z y * |g y - g θ| ∂volume.toSphere ≤
        L * C_mom * Real.sqrt (1 - ‖z‖) := fun z hz ↦ by
    let θ_z : sphere (0 : E) 1 :=
      if hz0 : z = 0 then θ₀ else
        ⟨‖z‖⁻¹ • z, by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)]⟩
    have hz_eq : z = ‖z‖ • (θ_z : E) := by
      dsimp [θ_z]; split_ifs with hz0
      · simp [hz0]
      · simp [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz0)]
    refine ⟨θ_z, ?_⟩
    have hKi : Integrable (fun y : sphere (0 : E) 1 ↦
        TauCeti.ballPoissonKernel (m + 1) z y * Real.sqrt ‖(y : E) - θ_z‖) volume.toSphere :=
      ((TauCeti.continuous_ballPoissonKernel_on_sphere z).mul
        (Real.continuous_sqrt.comp ((continuous_subtype_val.sub continuous_const).norm))
        ).integrable_of_hasCompactSupport (.of_compactSpace _)
    calc ∫ y : sphere (0 : E) 1,
          TauCeti.ballPoissonKernel (m + 1) z (y : E) * |g y - g θ_z| ∂volume.toSphere
        ≤ ∫ y : sphere (0 : E) 1,
            TauCeti.ballPoissonKernel (m + 1) z (y : E) * (L * Real.sqrt ‖(y : E) - θ_z‖)
            ∂volume.toSphere :=
          integral_mono
            (TauCeti.integrable_ballPoissonKernel_mul (hg_int.sub (integrable_const _)).abs)
            (hKi.const_mul L |>.congr (ae_of_all _ fun y ↦ by dsimp only; ring))
            fun y ↦ mul_le_mul_of_nonneg_left (hLip y θ_z)
              (TauCeti.ballPoissonKernel_pos_on_sphere z hz y).le
      _ = L * ∫ y : sphere (0 : E) 1,
            TauCeti.ballPoissonKernel (m + 1) (‖z‖ • (θ_z : E)) (y : E) *
            Real.sqrt ‖(y : E) - θ_z‖ ∂volume.toSphere := by
          conv_lhs => rw [hz_eq]
          rw [← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; ring)
      _ ≤ L * (C_mom * Real.sqrt (1 - ‖z‖)) :=
          mul_le_mul_of_nonneg_left (hmom (norm_nonneg z) hz θ_z) hL0
      _ = L * C_mom * Real.sqrt (1 - ‖z‖) := by ring
  set C₁' : ℝ := (m + 3 : ℝ) * C_mom * L
  set C₂' : ℝ := (m + 4 : ℝ) * (m + 5 : ℝ) * C_mom * L
  have hD1_ball : ∀ z : E, ‖z‖ < 1 →
      ‖∇ (TauCeti.ballPoissonIntegral g) z‖ ≤ C₁' / Real.sqrt (1 - ‖z‖) := fun z hz ↦ by
    obtain ⟨θ_z, hθ_z⟩ := hmom_ball z hz
    have hpos : 0 < 1 - ‖z‖ := sub_pos.mpr hz
    have hnorm_eq : ‖∇ (TauCeti.ballPoissonIntegral g) z‖ =
        ‖fderiv ℝ (TauCeti.ballPoissonIntegral g) z‖ :=
      LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ E).symm _
    rw [hnorm_eq]
    calc ‖fderiv ℝ (TauCeti.ballPoissonIntegral g) z‖
        ≤ ((m + 3 : ℝ) / (1 - ‖z‖)) * (L * C_mom * Real.sqrt (1 - ‖z‖)) :=
          (norm_fderiv_ballPoissonIntegral_sub_le hg_int hz θ_z).trans
            (mul_le_mul_of_nonneg_left hθ_z (by positivity))
      _ = C₁' / Real.sqrt (1 - ‖z‖) := by
          dsimp [C₁']
          have hs_pos : 0 < Real.sqrt (1 - ‖z‖) := Real.sqrt_pos.mpr hpos
          have hsq : Real.sqrt (1 - ‖z‖) * Real.sqrt (1 - ‖z‖) = 1 - ‖z‖ :=
            Real.mul_self_sqrt hpos.le
          rw [div_mul_eq_mul_div, eq_div_iff hs_pos.ne', div_mul_eq_mul_div, div_eq_iff hpos.ne']
          linear_combination ((m + 3 : ℝ) * C_mom * L) * hsq
  have hD2_ball : ∀ z : E, ‖z‖ < 1 →
      ‖fderiv ℝ (fderiv ℝ (TauCeti.ballPoissonIntegral g)) z‖ ≤
        C₂' / ((1 - ‖z‖) * Real.sqrt (1 - ‖z‖)) := fun z hz ↦ by
    obtain ⟨θ_z, hθ_z⟩ := hmom_ball z hz
    have hpos : 0 < 1 - ‖z‖ := sub_pos.mpr hz
    calc ‖fderiv ℝ (fderiv ℝ (TauCeti.ballPoissonIntegral g)) z‖
        ≤ (((m + 4 : ℝ) * (m + 5 : ℝ)) / (1 - ‖z‖) ^ 2) *
            (L * C_mom * Real.sqrt (1 - ‖z‖)) :=
          (norm_fderiv_fderiv_ballPoissonIntegral_sub_le hg_int hz θ_z).trans
            (mul_le_mul_of_nonneg_left hθ_z (by positivity))
      _ = C₂' / ((1 - ‖z‖) * Real.sqrt (1 - ‖z‖)) := by
          dsimp [C₂']
          have hs_pos : 0 < Real.sqrt (1 - ‖z‖) := Real.sqrt_pos.mpr hpos
          have hden_ne : (1 - ‖z‖) * Real.sqrt (1 - ‖z‖) ≠ 0 := mul_ne_zero hpos.ne' hs_pos.ne'
          have hsq : Real.sqrt (1 - ‖z‖) * Real.sqrt (1 - ‖z‖) = 1 - ‖z‖ :=
            Real.mul_self_sqrt hpos.le
          rw [div_mul_eq_mul_div, eq_div_iff hden_ne, div_mul_eq_mul_div,
            div_eq_iff (pow_ne_zero 2 hpos.ne')]
          linear_combination ((m + 4 : ℝ) * (m + 5 : ℝ) * C_mom * L * (1 - ‖z‖)) * hsq
  let W : E → E := fun x ↦
    ∫ t in Ioo (0 : ℝ) 1, t ^ lam • ∇ (TauCeti.ballPoissonIntegral g) (t • x)
  have hW_int : ∀ x ∈ closedBall (0 : E) 1,
      IntegrableOn (fun t : ℝ ↦ t ^ lam • ∇ (TauCeti.ballPoissonIntegral g) (t • x))
        (Ioo (0 : ℝ) 1) volume := fun x hx ↦ by
    have hcont_grad : ContinuousOn (∇ (TauCeti.ballPoissonIntegral g)) (ball (0 : E) 1) := by
      have hharm := TauCeti.harmonicOnNhd_ballPoissonIntegral (g := g)
      intro z hz
      have hcd : ContDiffAt ℝ 2 (TauCeti.ballPoissonIntegral g) z :=
        (hharm z (fun hs ↦ (mem_ball_zero_iff.mp hz).ne (mem_sphere_zero_iff_norm.mp hs))).1
      exact ((InnerProductSpace.toDual ℝ E).symm.continuous.continuousAt.comp
        ((hcd.of_le (by norm_num)).continuousAt_fderiv one_ne_zero)).continuousWithinAt
    have hsmul_x : Continuous (fun t : ℝ ↦ t • x) := by fun_prop
    have hcont : ContinuousOn (fun t : ℝ ↦
        t ^ lam • ∇ (TauCeti.ballPoissonIntegral g) (t • x)) (Ioo 0 1) :=
      ((continuousOn_id' (Ioo (0 : ℝ) 1)).rpow_const fun t ht ↦ Or.inl ht.1.ne').smul
        (hcont_grad.comp hsmul_x.continuousOn fun t ht ↦ by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1.le]
          exact (mul_le_of_le_one_right ht.1.le (mem_closedBall_zero_iff.mp hx)).trans_lt ht.2)
    refine (integrableOn_inv_sqrt_one_sub.1.const_mul C₁').mono'
      (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htx : ‖t • x‖ ≤ t := by
      rw [norm_smul, Real.norm_of_nonneg ht.1.le]
      exact mul_le_of_le_one_right ht.1.le (mem_closedBall_zero_iff.mp hx)
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    calc t ^ lam * ‖∇ (TauCeti.ballPoissonIntegral g) (t • x)‖
        ≤ 1 * (C₁' / Real.sqrt (1 - ‖t • x‖)) :=
          mul_le_mul (Real.rpow_le_one ht.1.le ht.2.le hlam.le)
            (hD1_ball (t • x) (htx.trans_lt ht.2)) (norm_nonneg _) zero_le_one
      _ ≤ C₁' * (1 / Real.sqrt (1 - t)) := by
          rw [one_mul, div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_left
            (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (sub_pos.mpr ht.2))
              (Real.sqrt_le_sqrt (by linarith)))
            (by dsimp [C₁']; positivity)
  have hW_norm_le : ∀ x : sphere (0 : E) 1, ‖W x‖ ≤ 2 * C₁' := fun x ↦ by
    dsimp [W]
    refine (norm_integral_le_of_norm_le
      (integrableOn_inv_sqrt_one_sub.1.const_mul C₁') ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have htx : ‖t • (x : E)‖ = t := by
        rw [norm_smul, norm_eq_of_mem_sphere x, mul_one, Real.norm_of_nonneg ht.1.le]
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
      calc t ^ lam * ‖∇ (TauCeti.ballPoissonIntegral g) (t • (x : E))‖
          ≤ 1 * (C₁' / Real.sqrt (1 - ‖t • (x : E)‖)) :=
            mul_le_mul (Real.rpow_le_one ht.1.le ht.2.le hlam.le)
              (hD1_ball _ (htx.trans_lt ht.2)) (norm_nonneg _) zero_le_one
        _ = C₁' * (1 / Real.sqrt (1 - t)) := by rw [htx]; ring
    · rw [integral_const_mul, integrableOn_inv_sqrt_one_sub.2]; ring
  have hW_holder : ∀ x₁ x₂ : sphere (0 : E) 1,
      ‖W x₁ - W x₂‖ ≤ (4 * C₂' + 2 * C₁') * Real.sqrt ‖(x₁ : E) - x₂‖ := fun x₁ x₂ ↦ by
    by_cases h_eq : (x₁ : E) = x₂
    · rw [h_eq]; simp
    · set d := ‖(x₁ : E) - x₂‖
      have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr h_eq)
      have hd_le2 : d ≤ 2 := calc
        ‖(x₁ : E) - x₂‖ ≤ ‖(x₁ : E)‖ + ‖(x₂ : E)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_eq_of_mem_sphere x₁, norm_eq_of_mem_sphere x₂]; norm_num
      set δ := d / 4
      have hδ_pos : 0 < δ := by dsimp [δ]; positivity
      have hδ_half : δ ≤ 1 / 2 := by dsimp [δ]; linarith
      let w₁ : ℝ → ℝ := (Ioo 0 (1 - δ)).indicator fun t ↦
        (C₂' * d) * (1 / ((1 - t) * Real.sqrt (1 - t)))
      let w₂ : ℝ → ℝ := (Ioo (1 - δ) 1).indicator fun t ↦
        (2 * C₁') * (1 / Real.sqrt (1 - t))
      have hw₁_int : IntegrableOn w₁ (Ioo 0 1) volume :=
        ((integrable_indicator_iff measurableSet_Ioo).mpr
          ((setIntegral_inv_one_sub_mul_sqrt_le hδ_pos hδ_half).1.const_mul _)).integrableOn
      have hsub_w₂ : Ioo (1 - δ) 1 ⊆ Ioo (0 : ℝ) 1 := fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
      have hw₂_int : IntegrableOn w₂ (Ioo 0 1) volume :=
        ((integrable_indicator_iff measurableSet_Ioo).mpr
          ((integrableOn_inv_sqrt_one_sub.1.mono_set hsub_w₂).const_mul _)).integrableOn
      have hmvt_W : ∀ t ∈ Ioo 0 (1 - δ),
          ‖t ^ lam • ∇ (TauCeti.ballPoissonIntegral g) (t • (x₁ : E)) -
            t ^ lam • ∇ (TauCeti.ballPoissonIntegral g) (t • (x₂ : E))‖ ≤
            (C₂' * d) * (1 / ((1 - t) * Real.sqrt (1 - t))) := fun t ht ↦ by
        have ht1 : t < 1 := by linarith [ht.2]
        have hfd_w : ∀ w ∈ closedBall (0 : E) t,
            HasFDerivWithinAt (fderiv ℝ (TauCeti.ballPoissonIntegral g))
              (fderiv ℝ (fderiv ℝ (TauCeti.ballPoissonIntegral g)) w)
              (closedBall (0 : E) t) w := fun w hw ↦ by
          have hw1 : ‖w‖ < 1 := (mem_closedBall_zero_iff.mp hw).trans_lt ht1
          have hcd : ContDiffAt ℝ 2 (TauCeti.ballPoissonIntegral g) w :=
            (TauCeti.harmonicOnNhd_ballPoissonIntegral w
              (fun hs ↦ hw1.ne (mem_sphere_zero_iff_norm.mp hs))).1
          exact ((hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt
            one_ne_zero).hasFDerivAt.hasFDerivWithinAt
        have hbd_w : ∀ w ∈ closedBall (0 : E) t,
            ‖fderiv ℝ (fderiv ℝ (TauCeti.ballPoissonIntegral g)) w‖ ≤
              C₂' / ((1 - t) * Real.sqrt (1 - t)) := fun w hw ↦ by
          rw [mem_closedBall_zero_iff] at hw
          have hw1 : ‖w‖ < 1 := hw.trans_lt ht1
          have h1t : 0 < 1 - t := sub_pos.mpr ht1
          exact (hD2_ball w hw1).trans (div_le_div_of_nonneg_left (by dsimp [C₂']; positivity)
            (mul_pos h1t (Real.sqrt_pos.mpr h1t))
            (mul_le_mul (by linarith) (Real.sqrt_le_sqrt (by linarith))
              (Real.sqrt_nonneg _) (by linarith)))
        have hx₂_mem : t • (x₂ : E) ∈ closedBall (0 : E) t := by
          rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere x₂, mul_one,
            Real.norm_of_nonneg ht.1.le]
        have hx₁_mem : t • (x₁ : E) ∈ closedBall (0 : E) t := by
          rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere x₁, mul_one,
            Real.norm_of_nonneg ht.1.le]
        have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hfd_w hbd_w
          (convex_closedBall (0 : E) t) hx₂_mem hx₁_mem
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg ht.1.le] at hmvt
        have hgrad_sub : ‖∇ (TauCeti.ballPoissonIntegral g) (t • (x₁ : E)) -
            ∇ (TauCeti.ballPoissonIntegral g) (t • (x₂ : E))‖ =
            ‖fderiv ℝ (TauCeti.ballPoissonIntegral g) (t • (x₁ : E)) -
              fderiv ℝ (TauCeti.ballPoissonIntegral g) (t • (x₂ : E))‖ := by
          change ‖(InnerProductSpace.toDual ℝ E).symm _ -
            (InnerProductSpace.toDual ℝ E).symm _‖ = _
          rw [← map_sub, LinearIsometryEquiv.norm_map]
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _), hgrad_sub]
        calc t ^ lam * ‖fderiv ℝ (TauCeti.ballPoissonIntegral g) (t • (x₁ : E)) -
              fderiv ℝ (TauCeti.ballPoissonIntegral g) (t • (x₂ : E))‖
            ≤ 1 * ((C₂' / ((1 - t) * Real.sqrt (1 - t))) * (t * d)) :=
              mul_le_mul (Real.rpow_le_one ht.1.le ht1.le hlam.le) hmvt (norm_nonneg _) zero_le_one
          _ ≤ 1 * ((C₂' / ((1 - t) * Real.sqrt (1 - t))) * (1 * d)) := by
              have hC₂_nn : 0 ≤ C₂' := by dsimp [C₂']; positivity
              have ht_le : t ≤ 1 := ht1.le
              gcongr
          _ = (C₂' * d) * (1 / ((1 - t) * Real.sqrt (1 - t))) := by ring
      have hae_ne : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), t ≠ 1 - δ :=
        ae_restrict_of_ae (ae_iff.mpr (by
          simpa only [ne_eq, Classical.not_not, Set.ofPred_eq_eq_singleton] using
            measure_singleton (1 - δ)))
      have hdom_W : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
          ‖t ^ lam • ∇ (TauCeti.ballPoissonIntegral g) (t • (x₁ : E)) -
            t ^ lam • ∇ (TauCeti.ballPoissonIntegral g) (t • (x₂ : E))‖ ≤ w₁ t + w₂ t := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_ne] with t ht hne
        have hw1_nn : 0 ≤ w₁ t := indicator_nonneg (fun s hs ↦ by
          have hs1 : 0 < 1 - s := by linarith [hs.2]
          exact mul_nonneg (by dsimp [C₂']; positivity) (by positivity)) t
        have hw2_nn : 0 ≤ w₂ t := indicator_nonneg (fun s hs ↦ by
          have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
          exact mul_nonneg (by dsimp [C₁']; positivity) (by positivity)) t
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hmem : t ∈ Ioo 0 (1 - δ) := ⟨ht.1, hlt⟩
          have h1 : w₁ t = (C₂' * d) * (1 / ((1 - t) * Real.sqrt (1 - t))) :=
            indicator_of_mem hmem _
          linarith [hmvt_W t hmem, h1]
        · have hmem : t ∈ Ioo (1 - δ) 1 := ⟨hgt, ht.2⟩
          have h2 : w₂ t = (2 * C₁') * (1 / Real.sqrt (1 - t)) := indicator_of_mem hmem _
          have htx (x : sphere (0 : E) 1) :
              ‖t ^ lam • ∇ (TauCeti.ballPoissonIntegral g) (t • (x : E))‖ ≤
                C₁' * (1 / Real.sqrt (1 - t)) := by
            have hn : ‖t • (x : E)‖ = t := by
              rw [norm_smul, norm_eq_of_mem_sphere x, mul_one, Real.norm_of_nonneg ht.1.le]
            rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
            calc t ^ lam * ‖∇ (TauCeti.ballPoissonIntegral g) (t • (x : E))‖
                ≤ 1 * (C₁' / Real.sqrt (1 - ‖t • (x : E)‖)) :=
                  mul_le_mul (Real.rpow_le_one ht.1.le ht.2.le hlam.le)
                    (hD1_ball _ (hn.trans_lt ht.2)) (norm_nonneg _) zero_le_one
              _ = C₁' * (1 / Real.sqrt (1 - t)) := by rw [hn]; ring
          have htri := (norm_sub_le _ _).trans (add_le_add (htx x₁) (htx x₂))
          linarith [htri, h2]
      dsimp [W]
      rw [← integral_sub (hW_int x₁ (sphere_subset_closedBall x₁.2))
        (hW_int x₂ (sphere_subset_closedBall x₂.2))]
      have htot := (norm_integral_le_of_norm_le (hw₁_int.add hw₂_int) hdom_W).trans_eq
        (integral_add hw₁_int hw₂_int)
      have hIw1 : ∫ t in Ioo 0 1, w₁ t ≤ 4 * C₂' * Real.sqrt d := by
        dsimp [w₁]
        have hsub : Ioo 0 (1 - δ) ⊆ Ioo (0 : ℝ) 1 := fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩
        rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub, integral_const_mul]
        calc (C₂' * d) * ∫ t in Ioo 0 (1 - δ), 1 / ((1 - t) * Real.sqrt (1 - t))
            ≤ (C₂' * d) * (2 / Real.sqrt δ) :=
              mul_le_mul_of_nonneg_left (setIntegral_inv_one_sub_mul_sqrt_le hδ_pos hδ_half).2
                (by dsimp [C₂']; positivity)
          _ = 4 * C₂' * Real.sqrt d := by
              dsimp [δ]
              rw [Real.sqrt_div hd_pos.le, show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
              have hs_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
              field_simp [hs_pos.ne']
              rw [Real.sq_sqrt hd_pos.le]; ring
      have hIw2 : ∫ t in Ioo 0 1, w₂ t ≤ 2 * C₁' * Real.sqrt d := by
        dsimp [w₂]
        have hsub : Ioo (1 - δ) 1 ⊆ Ioo (0 : ℝ) 1 := fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
        rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub, integral_const_mul]
        calc (2 * C₁') * ∫ t in Ioo (1 - δ) 1, 1 / Real.sqrt (1 - t)
            ≤ (2 * C₁') * (2 * Real.sqrt δ) :=
              mul_le_mul_of_nonneg_left (setIntegral_inv_sqrt_one_sub_tail hδ_pos hδ_half)
                (by dsimp [C₁']; positivity)
          _ = 2 * C₁' * Real.sqrt d := by
              dsimp [δ]
              rw [Real.sqrt_div hd_pos.le, show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
              ring
      linarith
  refine ⟨hzero_Tg, fun i j ↦ ?_⟩
  let d_ij : sphere (0 : E) 1 → ℝ := fun x ↦ ⟪W x, planarRotGen i j x⟫_ℝ
  refine ⟨d_ij, ?_, fun x ↦ ?_⟩
  · refine ⟨(4 * C₂' + 2 * C₁') + 2 * Real.sqrt 2 * C₁',
      by dsimp [C₁', C₂']; positivity, fun x₁ x₂ ↦ ?_⟩
    dsimp only [d_ij]
    have hsplit : ⟪W x₁, planarRotGen i j x₁⟫_ℝ - ⟪W x₂, planarRotGen i j x₂⟫_ℝ =
        ⟪W x₁ - W x₂, planarRotGen i j x₁⟫_ℝ +
          ⟪W x₂, planarRotGen i j (x₁ - x₂)⟫_ℝ := by
      rw [map_sub, inner_sub_left, inner_sub_right]; ring
    rw [hsplit]
    have ht1 : |⟪W x₁ - W x₂, planarRotGen i j x₁⟫_ℝ| ≤
        (4 * C₂' + 2 * C₁') * Real.sqrt ‖(x₁ : E) - x₂‖ := calc
      |⟪W x₁ - W x₂, planarRotGen i j x₁⟫_ℝ|
          ≤ ‖W x₁ - W x₂‖ * ‖planarRotGen i j x₁‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖W x₁ - W x₂‖ * 1 := mul_le_mul_of_nonneg_left
            ((norm_planarRotGen_apply_le i j _).trans_eq (norm_eq_of_mem_sphere x₁))
            (norm_nonneg _)
      _ ≤ (4 * C₂' + 2 * C₁') * Real.sqrt ‖(x₁ : E) - x₂‖ := by
          rw [mul_one]; exact hW_holder x₁ x₂
    have ht2 : |⟪W x₂, planarRotGen i j (x₁ - x₂)⟫_ℝ| ≤
        2 * Real.sqrt 2 * C₁' * Real.sqrt ‖(x₁ : E) - x₂‖ := by
      have hd_le2 : ‖(x₁ : E) - x₂‖ ≤ 2 := calc
        ‖(x₁ : E) - x₂‖ ≤ ‖(x₁ : E)‖ + ‖(x₂ : E)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_eq_of_mem_sphere x₁, norm_eq_of_mem_sphere x₂]; norm_num
      have hd_sqrt : ‖(x₁ : E) - x₂‖ ≤ Real.sqrt 2 * Real.sqrt ‖(x₁ : E) - x₂‖ := by
        calc ‖(x₁ : E) - x₂‖
            = Real.sqrt ‖(x₁ : E) - x₂‖ * Real.sqrt ‖(x₁ : E) - x₂‖ :=
              (Real.mul_self_sqrt (norm_nonneg _)).symm
          _ ≤ Real.sqrt 2 * Real.sqrt ‖(x₁ : E) - x₂‖ :=
              mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hd_le2) (Real.sqrt_nonneg _)
      calc |⟪W x₂, planarRotGen i j (x₁ - x₂)⟫_ℝ|
          ≤ ‖W x₂‖ * ‖planarRotGen i j ((x₁ : E) - x₂)‖ := abs_real_inner_le_norm _ _
        _ ≤ (2 * C₁') * ‖(x₁ : E) - x₂‖ :=
            mul_le_mul (hW_norm_le x₂) (norm_planarRotGen_apply_le i j _)
              (norm_nonneg _) (by dsimp [C₁']; positivity)
        _ ≤ (2 * C₁') * (Real.sqrt 2 * Real.sqrt ‖(x₁ : E) - x₂‖) :=
            mul_le_mul_of_nonneg_left hd_sqrt (by dsimp [C₁']; positivity)
        _ = 2 * Real.sqrt 2 * C₁' * Real.sqrt ‖(x₁ : E) - x₂‖ := by ring
    exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
  · let F : ℝ → ℝ → ℝ := fun θ t ↦
      t ^ (lam - 1) * TauCeti.ballPoissonIntegral g (t • planarRotMap i j θ x)
    let F' : ℝ → ℝ → ℝ := fun θ t ↦
      ⟪t ^ lam • ∇ (TauCeti.ballPoissonIntegral g) (t • planarRotMap i j θ x),
        planarRotGen i j (planarRotMap i j θ x)⟫_ℝ
    have hcont_P : ContinuousOn (TauCeti.ballPoissonIntegral g) (ball (0 : E) 1) :=
      fun z hz ↦ (TauCeti.harmonicOnNhd_ballPoissonIntegral z
        (fun hs ↦ (mem_ball_zero_iff.mp hz).ne (mem_sphere_zero_iff_norm.mp hs))
        ).1.continuousAt.continuousWithinAt
    have hF_meas : ∀ᶠ θ in 𝓝 (0 : ℝ),
        AEStronglyMeasurable (F θ) (volume.restrict (Ioo (0 : ℝ) 1)) :=
      Eventually.of_forall fun θ ↦ by
        have hsmul_rot : Continuous (fun t : ℝ ↦ t • planarRotMap i j θ (x : E)) := by fun_prop
        have hc : ContinuousOn (F θ) (Ioo 0 1) :=
          ((continuousOn_id' (Ioo (0 : ℝ) 1)).rpow_const fun t ht ↦ Or.inl ht.1.ne').mul
            (hcont_P.comp hsmul_rot.continuousOn fun t ht ↦ by
              rw [mem_ball_zero_iff, norm_smul, (planarRotMap i j θ).norm_map,
                norm_eq_of_mem_sphere x, mul_one, Real.norm_of_nonneg ht.1.le]
              exact ht.2)
        exact hc.aestronglyMeasurable measurableSet_Ioo
    have hF0_int : Integrable (F 0) (volume.restrict (Ioo (0 : ℝ) 1)) := by
      have heq0 : F 0 = fun t ↦
          t ^ (lam - 1) * TauCeti.ballPoissonIntegral g (t • (x : E)) := by
        ext t; simp [F]
      rw [heq0]
      exact integrableOn_radial_poisson_slice hlam hg_int hM x
    have hF'0_meas : AEStronglyMeasurable (F' 0) (volume.restrict (Ioo (0 : ℝ) 1)) := by
      have hW_i := hW_int x (sphere_subset_closedBall x.2)
      have heq_0 : F' 0 = fun t ↦
          ⟪t ^ lam • ∇ (TauCeti.ballPoissonIntegral g) (t • (x : E)),
            planarRotGen i j x⟫_ℝ := by
        ext t; dsimp only [F']; rw [planarRotMap_zero]; rfl
      rw [heq_0]
      exact (innerSL ℝ (planarRotGen i j x)).continuous.comp_aestronglyMeasurable
        hW_i.aestronglyMeasurable |>.congr (ae_of_all _ fun t ↦ by
          dsimp only [Function.comp_def, innerSL_apply_apply]
          exact real_inner_comm _ (planarRotGen i j x))
    have hbound : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
        ∀ θ ∈ ball (0 : ℝ) 1, ‖F' θ t‖ ≤ C₁' * (1 / Real.sqrt (1 - t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht θ _
      dsimp only [F']
      have hn : ‖t • planarRotMap i j θ (x : E)‖ = t := by
        rw [norm_smul, (planarRotMap i j θ).norm_map, norm_eq_of_mem_sphere x, mul_one,
          Real.norm_of_nonneg ht.1.le]
      have hrg : ‖planarRotGen i j (planarRotMap i j θ (x : E))‖ ≤ 1 :=
        (norm_planarRotGen_apply_le i j _).trans_eq
          (((planarRotMap i j θ).norm_map x).trans (norm_eq_of_mem_sphere x))
      rw [Real.norm_eq_abs]
      calc |⟪t ^ lam • ∇ (TauCeti.ballPoissonIntegral g) (t • planarRotMap i j θ x),
              planarRotGen i j (planarRotMap i j θ x)⟫_ℝ|
          ≤ ‖t ^ lam • ∇ (TauCeti.ballPoissonIntegral g) (t • planarRotMap i j θ x)‖ * 1 :=
            (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hrg (norm_nonneg _))
        _ = t ^ lam * ‖∇ (TauCeti.ballPoissonIntegral g) (t • planarRotMap i j θ x)‖ := by
            rw [mul_one, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
        _ ≤ 1 * (C₁' / Real.sqrt (1 - ‖t • planarRotMap i j θ (x : E)‖)) :=
            mul_le_mul (Real.rpow_le_one ht.1.le ht.2.le hlam.le)
              (hD1_ball _ (hn.trans_lt ht.2)) (norm_nonneg _) zero_le_one
        _ = C₁' * (1 / Real.sqrt (1 - t)) := by rw [hn]; ring
    have hdiff : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
        ∀ θ ∈ ball (0 : ℝ) 1, HasDerivAt (F · t) (F' θ t) θ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht θ _
      have hn : ‖t • planarRotMap i j θ (x : E)‖ < 1 := by
        rw [norm_smul, (planarRotMap i j θ).norm_map, norm_eq_of_mem_sphere x, mul_one,
          Real.norm_of_nonneg ht.1.le]
        exact ht.2
      have hP_diff : DifferentiableAt ℝ (TauCeti.ballPoissonIntegral g)
          (t • planarRotMap i j θ (x : E)) :=
        (TauCeti.harmonicOnNhd_ballPoissonIntegral _
          (fun hs ↦ hn.ne (mem_sphere_zero_iff_norm.mp hs))).1.differentiableAt (by norm_num)
      have hcurve : HasDerivAt (fun s : ℝ ↦ t • planarRotMap i j s (x : E))
          (t • planarRotGen i j (planarRotMap i j θ (x : E))) θ :=
        (hasDerivAt_planarRotMap m i j θ (x : E)).const_smul t
      have hcomp := (hP_diff.hasFDerivAt.comp_hasDerivAt θ hcurve).const_mul (t ^ (lam - 1))
      refine hcomp.congr_deriv ?_
      dsimp [F']
      rw [← inner_gradient_left, real_inner_smul_right, real_inner_smul_left, ← mul_assoc]
      have hexp : t ^ (lam - 1) * t = t ^ lam := by
        rw [← Real.rpow_add_one ht.1.ne', sub_add_cancel]
      rw [hexp]
    have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds 0 zero_lt_one)
      hF_meas hF0_int hF'0_meas hbound
      (integrableOn_inv_sqrt_one_sub.1.const_mul C₁') hdiff).2
    have hd_eq : ∫ t in Ioo (0 : ℝ) 1, F' 0 t = d_ij x := by
      have heq0 : F' 0 = fun t ↦
          ⟪t ^ lam • ∇ (TauCeti.ballPoissonIntegral g) (t • (x : E)),
            planarRotGen i j x⟫_ℝ := by
        ext t; dsimp only [F']; rw [planarRotMap_zero]; rfl
      rw [heq0]
      dsimp only [d_ij, W]
      have hclm := ContinuousLinearMap.integral_comp_comm
        (innerSL ℝ (planarRotGen i j x))
        (hW_int x (sphere_subset_closedBall x.2))
      dsimp only [Function.comp_def, innerSL_apply_apply] at hclm
      rw [real_inner_comm, ← hclm]
      exact integral_congr_ae (ae_of_all _ fun t ↦ real_inner_comm _ _)
    rw [← hd_eq]
    exact hmain

/-- Derivative along `θ ↦ h (rotSphere i j θ x)` at arbitrary `θ₀`
when `IsSphereRotHolder m 1 h`. -/
theorem hasDerivAt_rotSphere_of_one {m : ℕ} {i j : Fin (m + 1)}
    {h d : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    (hd : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      HasDerivAt (fun θ : ℝ ↦ h (rotSphere i j θ x)) (d x) 0)
    (θ₀ : ℝ) (x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    HasDerivAt (fun θ : ℝ ↦ h (rotSphere i j θ x)) (d (rotSphere i j θ₀ x)) θ₀ := by
  let tr : ℝ → ℝ := fun θ ↦ θ - θ₀
  have htr : HasDerivAt tr 1 θ₀ := (hasDerivAt_id' θ₀).sub_const θ₀
  have h0 : HasDerivAt (fun θ : ℝ ↦ h (rotSphere i j θ (rotSphere i j θ₀ x)))
      (d (rotSphere i j θ₀ x)) (tr θ₀) := by
    simp only [tr, sub_self]
    exact hd (rotSphere i j θ₀ x)
  have hcomp := h0.comp θ₀ htr
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun θ ↦ ?_)).congr_deriv (by simp)
  dsimp only [Function.comp_def, tr]
  congr 1
  apply Subtype.ext
  change planarRotMap i j θ x = planarRotMap i j (θ - θ₀) (planarRotMap i j θ₀ x)
  rw [← planarRotMap_add, sub_add_cancel]

/-- **All-order rotational Schauder gain**: for every `k : ℕ` and `0 < lam`,
`IsSphereRotHolder m k g → IsSphereRotHolder m (k + 1) ((T_lam g)|_{S^m})`. -/
theorem isSphereRotHolder_succ_radialPoissonRobin {m : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (k : ℕ) {g : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    (hg : IsSphereRotHolder m k g) :
    IsSphereRotHolder m (k + 1) (fun x ↦ radialPoissonRobin m lam g x) := by
  induction k generalizing g with
  | zero => exact isSphereRotHolder_one_radialPoissonRobin_of_zero hlam hg
  | succ r ih =>
    have hzero_Tg : IsSphereRotHolder m 0 (fun x ↦ radialPoissonRobin m lam g x) :=
      (isSphereRotHolder_one_radialPoissonRobin_of_zero hlam hg.1).1
    refine ⟨hzero_Tg, fun i j ↦ ?_⟩
    obtain ⟨dg, hdg_r, hdg_deriv⟩ := hg.2 i j
    refine ⟨fun x ↦ radialPoissonRobin m lam dg x, ih hdg_r, fun x ↦ ?_⟩
    obtain ⟨Ld, hLd0, hLd⟩ := IsSphereRotHolder.zero hdg_r
    have hg_cont_r : Continuous g := IsSphereRotHolder.continuous (k := r + 1) hg
    have hdg_cont_r : Continuous dg := IsSphereRotHolder.continuous hdg_r
    have hg_int : Integrable g volume.toSphere :=
      hg_cont_r.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hdg_int : Integrable dg volume.toSphere :=
      hdg_cont_r.integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [hasDerivAt_iff_tendsto]
    have hlim : Tendsto (fun θ : ℝ ↦ (Ld / lam) * Real.sqrt |θ|) (𝓝 0) (𝓝 0) := by
      simpa using ((Real.continuous_sqrt.comp continuous_abs).tendsto 0).const_mul (Ld / lam)
    refine squeeze_zero_norm (fun θ ↦ ?_) hlim
    simp only [sub_zero, Real.norm_eq_abs, smul_eq_mul]
    rcases eq_or_ne θ 0 with rfl | hθ
    · simp
    · let q_θ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ :=
        fun y ↦ θ⁻¹ * (g (rotSphere i j θ y) - g y) - dg y
      have hrot_cont_fn : Continuous (rotSphere i j θ) :=
        (planarRotMap i j θ).continuous.subtype_map fun z hz ↦ by
          rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
          exact mem_sphere_zero_iff_norm.mp hz
      have hq_int : Integrable q_θ volume.toSphere := by
        have hrot_cont : Continuous (fun y ↦ g (rotSphere i j θ y)) :=
          hg_cont_r.comp hrot_cont_fn
        exact (((hrot_cont.integrable_of_hasCompactSupport (.of_compactSpace _)).sub hg_int
          ).const_mul θ⁻¹).sub hdg_int
      have hq_bound : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
          |q_θ y| ≤ Ld * Real.sqrt |θ| := fun y ↦ by
        let φ_y : ℝ → ℝ := fun τ ↦ g (rotSphere i j τ y) - τ * dg y
        have hφ_deriv : ∀ τ : ℝ, HasDerivAt φ_y (dg (rotSphere i j τ y) - dg y) τ := fun τ ↦
          (hasDerivAt_rotSphere_of_one hdg_deriv τ y).sub
            ((hasDerivAt_id τ).mul_const (dg y) |>.congr_deriv (one_mul _))
        have hφ_bd : ∀ τ ∈ Set.uIcc 0 θ, |dg (rotSphere i j τ y) - dg y| ≤ Ld * Real.sqrt |θ| :=
          fun τ hτ ↦ by
            have hτ_le : |τ| ≤ |θ| := by
              rcases le_or_gt 0 θ with h0θ | hθ0
              · rw [Set.uIcc_of_le h0θ] at hτ
                rw [abs_of_nonneg hτ.1, abs_of_nonneg h0θ]; exact hτ.2
              · rw [Set.uIcc_of_ge hθ0.le] at hτ
                rw [abs_of_nonpos hτ.2, abs_of_neg hθ0]; linarith [hτ.1]
            have hchord : ‖(rotSphere i j τ y : EuclideanSpace ℝ (Fin (m + 1))) - y‖ ≤ |θ| :=
              (norm_planarRotMap_sub_le i j τ (y : _)).trans
                (by rw [norm_eq_of_mem_sphere y, mul_one]; exact hτ_le)
            exact (hLd (rotSphere i j τ y) y).trans
              (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hchord) hLd0)
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := φ_y) (fun τ _ ↦ (hφ_deriv τ).hasDerivWithinAt)
          (fun τ hτ ↦ by simpa [Real.norm_eq_abs] using hφ_bd τ hτ)
          (convex_uIcc 0 θ) Set.left_mem_uIcc Set.right_mem_uIcc
        have hφ0 : φ_y 0 = g y := by simp [φ_y]
        rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, hφ0] at hmvt
        dsimp [q_θ]
        have hid : θ⁻¹ * (g (rotSphere i j θ y) - g y) - dg y = θ⁻¹ * (φ_y θ - g y) := by
          dsimp [φ_y]; field_simp [hθ]; ring
        rw [hid, abs_mul, abs_inv]
        calc |θ|⁻¹ * |φ_y θ - g y|
            ≤ |θ|⁻¹ * (Ld * Real.sqrt |θ| * |θ|) :=
              mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr (abs_nonneg θ))
          _ = Ld * Real.sqrt |θ| := by
              have hne : |θ| ≠ 0 := abs_ne_zero.mpr hθ
              field_simp [hne]
      have hlin : |θ|⁻¹ * |radialPoissonRobin m lam g (rotSphere i j θ x) -
          radialPoissonRobin m lam g x - θ * radialPoissonRobin m lam dg x| =
          |radialPoissonRobin m lam q_θ x| := by
        have hrot_eq : radialPoissonRobin m lam g (rotSphere i j θ x) =
            radialPoissonRobin m lam (g ∘ rotSphere i j θ) x :=
          (radialPoissonRobin_comp_linearIsometryEquiv lam (planarRotMap i j θ) g x).symm
        have hlin_P : ∀ z : EuclideanSpace ℝ (Fin (m + 1)),
            TauCeti.ballPoissonIntegral q_θ z =
              θ⁻¹ * (TauCeti.ballPoissonIntegral (g ∘ rotSphere i j θ) z -
                TauCeti.ballPoissonIntegral g z) - TauCeti.ballPoissonIntegral dg z := fun z ↦ by
          have hg_rot_int : Integrable (g ∘ rotSphere i j θ) volume.toSphere :=
            (hg_cont_r.comp hrot_cont_fn).integrable_of_hasCompactSupport (.of_compactSpace _)
          have h1 : q_θ = θ⁻¹ • (g ∘ rotSphere i j θ - g) - dg := by ext y; rfl
          rw [h1]
          have hsub1 : g ∘ rotSphere i j θ - g = g ∘ rotSphere i j θ + (-1 : ℝ) • g := by
            ext y; simp [sub_eq_add_neg]
          have hsub2 : θ⁻¹ • (g ∘ rotSphere i j θ - g) - dg =
              θ⁻¹ • (g ∘ rotSphere i j θ - g) + (-1 : ℝ) • dg := by
            ext y; simp [sub_eq_add_neg]
          rw [hsub2, TauCeti.ballPoissonIntegral_add
              ((hg_rot_int.sub hg_int).smul θ⁻¹) (hdg_int.smul (-1)),
            TauCeti.ballPoissonIntegral_smul, TauCeti.ballPoissonIntegral_smul,
            hsub1, TauCeti.ballPoissonIntegral_add hg_rot_int (hg_int.smul (-1)),
            TauCeti.ballPoissonIntegral_smul]
          simp [smul_eq_mul]; ring
        have hlin_T : radialPoissonRobin m lam q_θ x =
            θ⁻¹ * (radialPoissonRobin m lam g (rotSphere i j θ x) -
              radialPoissonRobin m lam g x - θ * radialPoissonRobin m lam dg x) := by
          obtain ⟨Mg, _, hMg⟩ := IsSphereRotHolder.exists_abs_le (k := r + 1) hg
          obtain ⟨Mdg, _, hMdg⟩ := IsSphereRotHolder.exists_abs_le hdg_r
          have hint_grot : IntegrableOn (fun t : ℝ ↦
              t ^ (lam - 1) * TauCeti.ballPoissonIntegral (g ∘ rotSphere i j θ) (t • (x : _)))
              (Ioo 0 1) volume := by
            have hfun : (fun t : ℝ ↦
                t ^ (lam - 1) * TauCeti.ballPoissonIntegral (g ∘ rotSphere i j θ) (t • (x : _))) =
                fun t ↦ t ^ (lam - 1) *
                  TauCeti.ballPoissonIntegral g (t • (rotSphere i j θ x : _)) := by
              ext t
              rw [rotSphere, ballPoissonIntegral_comp_linearIsometryEquiv, map_smul,
                coe_sphereIsometryMap]
            rw [hfun]
            exact integrableOn_radial_poisson_slice hlam hg_int hMg (rotSphere i j θ x)
          have hg_t := integrableOn_radial_poisson_slice hlam hg_int hMg x
          have hdg_t := integrableOn_radial_poisson_slice hlam hdg_int hMdg x
          rw [hrot_eq, radialPoissonRobin_def, radialPoissonRobin_def, radialPoissonRobin_def,
            radialPoissonRobin_def]
          have hint_diff : IntegrableOn (fun t : ℝ ↦
              t ^ (lam - 1) * TauCeti.ballPoissonIntegral (g ∘ rotSphere i j θ) (t • (x : _)) -
                t ^ (lam - 1) * TauCeti.ballPoissonIntegral g (t • (x : _)))
              (Ioo 0 1) volume := hint_grot.sub hg_t
          have hlhs_eq : ∫ t in Ioo 0 1,
              t ^ (lam - 1) * TauCeti.ballPoissonIntegral q_θ (t • (x : _)) =
              ∫ t in Ioo 0 1, θ⁻¹ *
                ((t ^ (lam - 1) * TauCeti.ballPoissonIntegral (g ∘ rotSphere i j θ) (t • (x : _)) -
                  t ^ (lam - 1) * TauCeti.ballPoissonIntegral g (t • (x : _))) -
                  θ * (t ^ (lam - 1) * TauCeti.ballPoissonIntegral dg (t • (x : _)))) :=
            setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
              rw [hlin_P (t • (x : _))]; field_simp [hθ]
          rw [hlhs_eq, integral_const_mul, integral_sub hint_diff (hdg_t.const_mul θ),
            integral_sub hint_grot hg_t, integral_const_mul]
        rw [hlin_T, abs_mul, abs_inv]
      rw [rotSphere_zero, hlin, abs_abs]
      exact (abs_radialPoissonRobin_le hlam hq_int hq_bound
        (sphere_subset_closedBall x.2)).trans_eq (by ring)

/-- Addition of two `IsSphereRotHolder m k` functions lies in `IsSphereRotHolder m k`. -/
theorem IsSphereRotHolder.add {m k : ℕ}
    {f₁ f₂ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    (hf₁ : IsSphereRotHolder m k f₁) (hf₂ : IsSphereRotHolder m k f₂) :
    IsSphereRotHolder m k (fun z ↦ f₁ z + f₂ z) := by
  induction k generalizing f₁ f₂ with
  | zero =>
    obtain ⟨M₁, hM₁0, hM₁⟩ := hf₁
    obtain ⟨M₂, hM₂0, hM₂⟩ := hf₂
    refine ⟨M₁ + M₂, add_nonneg hM₁0 hM₂0, fun z₁ z₂ ↦ ?_⟩
    rw [show f₁ z₁ + f₂ z₁ - (f₁ z₂ + f₂ z₂) = (f₁ z₁ - f₁ z₂) + (f₂ z₁ - f₂ z₂) by ring]
    exact (abs_add_le _ _).trans ((add_le_add (hM₁ z₁ z₂) (hM₂ z₁ z₂)).trans_eq (by ring))
  | succ r ihr =>
    refine ⟨IsSphereRotHolder.zero (ihr (IsSphereRotHolder.mono (Nat.le_succ r) hf₁)
      (IsSphereRotHolder.mono (Nat.le_succ r) hf₂)), fun a b ↦ ?_⟩
    obtain ⟨g₁, hg₁, hdg₁⟩ := hf₁.2 a b
    obtain ⟨g₂, hg₂, hdg₂⟩ := hf₂.2 a b
    exact ⟨fun z ↦ g₁ z + g₂ z, ihr hg₁ hg₂, fun z ↦ (hdg₁ z).add (hdg₂ z)⟩

/-- Scalar multiplication preserves `IsSphereRotHolder m k`. -/
theorem IsSphereRotHolder.const_mul {m k : ℕ} (c : ℝ)
    {f : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    (hf : IsSphereRotHolder m k f) :
    IsSphereRotHolder m k (fun z ↦ c * f z) := by
  induction k generalizing f with
  | zero =>
    obtain ⟨L, hL0, hL⟩ := hf
    refine ⟨|c| * L, mul_nonneg (abs_nonneg c) hL0, fun z₁ z₂ ↦ ?_⟩
    rw [← mul_sub, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hL z₁ z₂) (abs_nonneg c)).trans_eq (by ring)
  | succ r ihr =>
    refine ⟨IsSphereRotHolder.zero (ihr (IsSphereRotHolder.mono (Nat.le_succ r) hf)),
      fun a b ↦ ?_⟩
    obtain ⟨g, hg, hdg⟩ := hf.2 a b
    exact ⟨fun z ↦ c * g z, ihr hg, fun z ↦ (hdg z).const_mul c⟩

/-- Product of two `IsSphereRotHolder m k` functions lies in `IsSphereRotHolder m k`. -/
theorem IsSphereRotHolder.mul {m k : ℕ}
    {h₁ h₂ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    (hh₁ : IsSphereRotHolder m k h₁) (hh₂ : IsSphereRotHolder m k h₂) :
    IsSphereRotHolder m k (fun x ↦ h₁ x * h₂ x) := by
  induction k generalizing h₁ h₂ with
  | zero =>
    obtain ⟨B₁, hB₁0, hB₁⟩ := IsSphereRotHolder.exists_abs_le (k := 0) hh₁
    obtain ⟨B₂, hB₂0, hB₂⟩ := IsSphereRotHolder.exists_abs_le (k := 0) hh₂
    obtain ⟨L₁, hL₁0, hL₁⟩ := hh₁
    obtain ⟨L₂, hL₂0, hL₂⟩ := hh₂
    refine ⟨B₁ * L₂ + B₂ * L₁, by positivity, fun x y ↦ ?_⟩
    have hid : h₁ x * h₂ x - h₁ y * h₂ y =
        h₁ x * (h₂ x - h₂ y) + h₂ y * (h₁ x - h₁ y) := by ring
    rw [hid]
    calc |h₁ x * (h₂ x - h₂ y) + h₂ y * (h₁ x - h₁ y)|
        ≤ |h₁ x| * |h₂ x - h₂ y| + |h₂ y| * |h₁ x - h₁ y| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ B₁ * (L₂ * Real.sqrt ‖(x : EuclideanSpace ℝ (Fin (m + 1))) - y‖) +
            B₂ * (L₁ * Real.sqrt ‖(x : EuclideanSpace ℝ (Fin (m + 1))) - y‖) :=
          add_le_add (mul_le_mul (hB₁ x) (hL₂ x y) (abs_nonneg _) hB₁0)
            (mul_le_mul (hB₂ y) (hL₁ x y) (abs_nonneg _) hB₂0)
      _ = (B₁ * L₂ + B₂ * L₁) *
            Real.sqrt ‖(x : EuclideanSpace ℝ (Fin (m + 1))) - y‖ := by ring
  | succ k ih =>
    have hh₁_k := IsSphereRotHolder.mono (Nat.le_succ k) hh₁
    have hh₂_k := IsSphereRotHolder.mono (Nat.le_succ k) hh₂
    refine ⟨IsSphereRotHolder.zero (ih hh₁_k hh₂_k), fun i j ↦ ?_⟩
    obtain ⟨d₁, hd₁, hderiv₁⟩ := hh₁.2 i j
    obtain ⟨d₂, hd₂, hderiv₂⟩ := hh₂.2 i j
    refine ⟨fun x ↦ d₁ x * h₂ x + h₁ x * d₂ x,
      IsSphereRotHolder.add (ih hd₁ hh₂_k) (ih hh₁_k hd₂), fun x ↦ ?_⟩
    exact ((hderiv₁ x).mul (hderiv₂ x)).congr_deriv (by rw [rotSphere_zero])

/-- Composition with a `C^{k+1}` function on an open interval `(a, b)` containing `[ε₀, M₀]`
preserves `IsSphereRotHolder m k`. -/
theorem IsSphereRotHolder.comp_contDiffOn {m k : ℕ}
    {h : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    (hh : IsSphereRotHolder m k h) {ε₀ M₀ a b : ℝ}
    (ha : a < ε₀) (hb : M₀ < b) (hε : ∀ x, ε₀ ≤ h x) (hM : ∀ x, h x ≤ M₀)
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) φ (Ioo a b)) :
    IsSphereRotHolder m k (fun x ↦ φ (h x)) := by
  induction k generalizing φ with
  | zero =>
    obtain ⟨Lh, hLh0, hLh⟩ := hh
    have hsub : Icc ε₀ M₀ ⊆ Ioo a b := fun t ht ↦ ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
    have hcont_d : ContinuousOn (deriv φ) (Icc ε₀ M₀) := by
      have hcd_open : ContinuousOn (fderiv ℝ φ) (Ioo a b) :=
        hφ.continuousOn_fderiv_of_isOpen isOpen_Ioo (by norm_num)
      have heq_d : EqOn (deriv φ) (fun t ↦ fderiv ℝ φ t 1) (Ioo a b) := fun t _ ↦ rfl
      exact ((hcd_open.clm_apply continuousOn_const).congr heq_d).mono hsub
    obtain ⟨Kφ, hKφ⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_d
    set K₀ : ℝ := max Kφ 0
    have hK₀_nn : 0 ≤ K₀ := le_max_right Kφ 0
    refine ⟨K₀ * Lh, mul_nonneg hK₀_nn hLh0, fun x y ↦ ?_⟩
    have hdiff_ab : ∀ t ∈ Icc ε₀ M₀, HasDerivWithinAt φ (deriv φ t) (Icc ε₀ M₀) t := fun t ht ↦
      ((hφ.contDiffAt (isOpen_Ioo.mem_nhds (hsub ht))).differentiableAt one_ne_zero
        ).hasDerivAt.hasDerivWithinAt
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := K₀) hdiff_ab
      (fun t ht ↦ (hKφ t ht).trans (le_max_left Kφ 0)) (convex_Icc ε₀ M₀)
      ⟨hε y, hM y⟩ ⟨hε x, hM x⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    exact hmvt.trans ((mul_le_mul_of_nonneg_left (hLh x y) hK₀_nn).trans_eq (by ring))
  | succ k ih =>
    have hsub : Icc ε₀ M₀ ⊆ Ioo a b := fun t ht ↦ ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
    have hh_k := IsSphereRotHolder.mono (Nat.le_succ k) hh
    have hφ_k : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) φ (Ioo a b) :=
      hφ.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.le_succ k))
    refine ⟨IsSphereRotHolder.zero (ih hh_k hφ_k), fun i j ↦ ?_⟩
    obtain ⟨dh, hdh, hderiv⟩ := hh.2 i j
    have hdφ : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (deriv φ) (Ioo a b) := by
      have hf := hφ.fderiv_of_isOpen isOpen_Ioo (m := (k + 1 : ℕ)) (by exact_mod_cast le_rfl)
      have heq_d : EqOn (deriv φ) (fun t ↦ fderiv ℝ φ t 1) (Ioo a b) := fun t _ ↦ rfl
      exact (hf.clm_apply contDiffOn_const).congr heq_d
    have hcomp_d : IsSphereRotHolder m k (fun x ↦ deriv φ (h x)) := ih hh_k hdφ
    refine ⟨fun x ↦ deriv φ (h x) * dh x, IsSphereRotHolder.mul hcomp_d hdh, fun x ↦ ?_⟩
    have hx_mem : h x ∈ Ioo a b := hsub ⟨hε x, hM x⟩
    have hφ_at : HasDerivAt φ (deriv φ (h x)) (h (rotSphere i j 0 x)) := by
      rw [rotSphere_zero]
      exact ((hφ.contDiffAt (isOpen_Ioo.mem_nhds hx_mem)).differentiableAt (by norm_num)).hasDerivAt
    exact hφ_at.comp 0 (hderiv x)

/-- **All-order rotational regularity of strictly positive Robin fixed points**: if `0 < ε₀ ≤ v` on
`S^m`, `Continuous v`, and `v z = radialPoissonRobin m lam (v^q) z` everywhere on `S^m`, then
`IsSphereRotHolder m k v` holds for every `k : ℕ`. -/
theorem forall_isSphereRotHolder_of_pos_fixedPoint {m : ℕ} {q lam ε₀ : ℝ}
    (hlam : 0 < lam) (hε₀ : 0 < ε₀)
    {v : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    (hv_cont : Continuous v) (hv_ge : ∀ z, ε₀ ≤ v z)
    (hv_fp : ∀ z : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      v z = radialPoissonRobin m lam (fun y ↦ (v y) ^ q) z) :
    ∀ k : ℕ, IsSphereRotHolder m k v := by
  obtain ⟨M₀_raw, hM₀_raw⟩ := isCompact_univ.exists_bound_of_continuousOn hv_cont.continuousOn
  set M₀ := max M₀_raw ε₀
  have hv_le : ∀ z, v z ≤ M₀ := fun z ↦ by
    have hz : |v z| ≤ M₀_raw := by simpa [Real.norm_eq_abs] using hM₀_raw z (mem_univ z)
    exact (le_abs_self _).trans (hz.trans (le_max_left _ _))
  have hpow_cd : ∀ k : ℕ,
      ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun t : ℝ ↦ t ^ q)
        (Ioo (ε₀ / 2) (M₀ + 1)) := fun k t ht ↦
    (Real.contDiffAt_rpow_const_of_ne (by linarith [ht.1] : t ≠ 0)).contDiffWithinAt
  have hv_eq_fun : v = fun z : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
      radialPoissonRobin m lam (fun y ↦ (v y) ^ q) z := funext hv_fp
  intro k
  induction k with
  | zero =>
    have hvq_cont : Continuous (fun y : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
        (v y) ^ q) :=
      hv_cont.rpow_const fun y ↦ Or.inl (lt_of_lt_of_le hε₀ (hv_ge y)).ne'
    obtain ⟨Mq, hMq⟩ := isCompact_univ.exists_bound_of_continuousOn hvq_cont.continuousOn
    rw [hv_eq_fun]
    exact isSphereRotHolder_zero_radialPoissonRobin_of_bdd hlam
      (hvq_cont.integrable_of_hasCompactSupport (.of_compactSpace _))
      fun y ↦ by simpa [Real.norm_eq_abs] using hMq y (mem_univ y)
  | succ k ih =>
    have hvq_k : IsSphereRotHolder m k (fun y ↦ (v y) ^ q) :=
      IsSphereRotHolder.comp_contDiffOn ih (by linarith) (by linarith) hv_ge hv_le (hpow_cd k)
    rw [hv_eq_fun]
    exact isSphereRotHolder_succ_radialPoissonRobin hlam k hvq_k

end PaperLib.PDE

end
