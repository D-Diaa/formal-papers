/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Riemannian.NashGuntherOps
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Free Spherical Base Maps for Günther's Nash Embedding Construction

This file constructs, for every dimension `n ≥ 1`, a smooth globally bounded `2π`-periodic free map
`u₀ : EuclideanSpace ℝ (Fin n) → Fin (nashFreeDim n) → ℝ` taking values in a Euclidean sphere of
positive radius `R₀`, bi-Lipschitz on `Metric.closedBall 0 (1 / 2)`, and equipped with smooth
globally bounded right-inverse fields `(E₁, E₂)` satisfying the first- and second-order freeness
identities required by `exists_gunther_spherical_perturbation`.

## Main declarations

* `nashFreeDim`: ambient dimension of the free spherical base map (`2` for `n = 1`, `6` for `n = 2`,
  and `(n + 1) + (n + 1) * (n + 2) / 2 + 1` for `n ≥ 3`).
* `nashFreeDim_add_spiral_le`: arithmetic bound showing that `nashFreeDim n + 1` together with
  Günther's `n * (n + 1) + 2` spiral and constant coordinates fits inside `n * (3 * n + 11) / 2`.
* `exists_free_spherical_base`: existence of `(u₀, E₁, E₂, R₀, c_lip)` for every `n ≥ 1`.
-/

public section

noncomputable section

namespace TauCeti

open Filter Metric Set Topology
open scoped ContDiff Real Matrix

/-- Ambient dimension of the free spherical base map `u₀ : ℝⁿ → S^{q₀ - 1}`. -/
@[expose] def nashFreeDim (n : ℕ) : ℕ :=
  if n = 1 then 2
  else if n = 2 then 6
  else (n + 1) + (n + 1) * (n + 2) / 2 + 1

@[simp]
theorem nashFreeDim_one : nashFreeDim 1 = 2 := rfl

@[simp]
theorem nashFreeDim_two : nashFreeDim 2 = 6 := rfl

/-- The free spherical base map (`nashFreeDim n + 1` coordinates including `c₀`) together with
Günther's `n * (n + 1) + 2` spiral and constant coordinates fits inside the local Nash dimension
`n * (3 * n + 11) / 2` for every `n ≥ 1`. -/
theorem nashFreeDim_add_spiral_le {n : ℕ} (hn : 1 ≤ n) :
    nashFreeDim n + 1 + (n * (n + 1) + 2) ≤ n * (3 * n + 11) / 2 := by
  by_cases h1 : n = 1
  · subst h1; norm_num [nashFreeDim]
  by_cases h2 : n = 2
  · subst h2; norm_num [nashFreeDim]
  have h3 : 3 ≤ n := by omega
  have hdef : nashFreeDim n = (n + 1) + (n + 1) * (n + 2) / 2 + 1 := by
    simp [nashFreeDim, h1, h2]
  rw [hdef]
  have hev1 : Even ((n + 1) * (n + 2)) := Nat.even_mul_succ_self (n + 1)
  have hev2 : Even (n * (3 * n + 11)) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (3 * (k + k) + 11), by ring⟩
    · exact ⟨(2 * k + 1) * (3 * k + 7), by ring⟩
  obtain ⟨a, ha⟩ := hev1
  obtain ⟨b, hb⟩ := hev2
  have hdiv1 : (n + 1) * (n + 2) / 2 = a := by omega
  have hdiv2 : n * (3 * n + 11) / 2 = b := by omega
  rw [hdiv1, hdiv2]
  nlinarith

section PeriodicAndTrigHelpers

/-- Predicate expressing `2π`-periodicity in every coordinate of `EuclideanSpace ℝ (Fin n)`. -/
private def IsPeriodic2Pi {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin n)) (m : Fin n → ℤ),
    g (x + WithLp.toLp 2 (fun i ↦ (m i : ℝ) * (2 * π))) = g x

private theorem isPeriodic2Pi_const {n : ℕ} (c : ℝ) :
    IsPeriodic2Pi (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) := fun _ _ ↦ rfl

private theorem isPeriodic2Pi_add {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsPeriodic2Pi f) (hg : IsPeriodic2Pi g) :
    IsPeriodic2Pi (fun x ↦ f x + g x) := fun x m ↦ by simp [hf x m, hg x m]

private theorem isPeriodic2Pi_sub {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsPeriodic2Pi f) (hg : IsPeriodic2Pi g) :
    IsPeriodic2Pi (fun x ↦ f x - g x) := fun x m ↦ by simp [hf x m, hg x m]

private theorem isPeriodic2Pi_neg {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsPeriodic2Pi f) : IsPeriodic2Pi (fun x ↦ -f x) := fun x m ↦ by simp [hf x m]

private theorem isPeriodic2Pi_mul {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsPeriodic2Pi f) (hg : IsPeriodic2Pi g) :
    IsPeriodic2Pi (fun x ↦ f x * g x) := fun x m ↦ by simp [hf x m, hg x m]

private theorem isPeriodic2Pi_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ i ∈ s, IsPeriodic2Pi (f i)) :
    IsPeriodic2Pi (fun x ↦ ∑ i ∈ s, f i x) := fun x m ↦
  Finset.sum_congr rfl fun i hi ↦ hf i hi x m

private theorem isPeriodic2Pi_cos_coord {n : ℕ} (i : Fin n) :
    IsPeriodic2Pi (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.cos (x i)) := fun x m ↦ by
  simp only [PiLp.add_apply]
  exact Real.cos_add_int_mul_two_pi (x i) (m i)

private theorem isPeriodic2Pi_sin_coord {n : ℕ} (i : Fin n) :
    IsPeriodic2Pi (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.sin (x i)) := fun x m ↦ by
  simp only [PiLp.add_apply]
  exact Real.sin_add_int_mul_two_pi (x i) (m i)

private theorem isPeriodic2Pi_fderiv_apply {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : IsPeriodic2Pi g) (v : EuclideanSpace ℝ (Fin n)) :
    IsPeriodic2Pi (fun x ↦ fderiv ℝ g x v) := fun x m ↦ by
  let p : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ (m i : ℝ) * (2 * π))
  have hfun : (fun z ↦ g (z + p)) = g := funext fun z ↦ hg z m
  have hfd : fderiv ℝ g (x + p) = fderiv ℝ (fun z ↦ g (z + p)) x :=
    (fderiv_comp_add_right p).symm
  change fderiv ℝ g (x + p) v = fderiv ℝ g x v
  rw [hfd, hfun]

private theorem boundedSmooth_of_periodic {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ ∞ g) (hper : IsPeriodic2Pi g) : BoundedSmooth g := by
  refine ⟨hg, fun k ↦ ?_⟩
  let R : ℝ := Real.sqrt (n : ℝ) * (2 * π)
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
    isCompact_closedBall 0 R
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn
    (hg.continuous_iteratedFDeriv (m := k) (by simp)).continuousOn
  refine ⟨C, fun x ↦ ?_⟩
  let m : Fin n → ℤ := fun i ↦ ⌊x i / (2 * π)⌋
  let p : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ (m i : ℝ) * (2 * π))
  let y : EuclideanSpace ℝ (Fin n) := x - p
  have hxy : x = y + p := (sub_add_cancel x p).symm
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hy_mem : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖y‖ ^ 2 ≤ R ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcoord : ∀ i : Fin n, ‖y i‖ ^ 2 ≤ (2 * π) ^ 2 := fun i ↦ by
        have hyi : y i = x i - (m i : ℝ) * (2 * π) := rfl
        have hlo : 0 ≤ y i := by
          rw [hyi, sub_nonneg]
          exact (le_div_iff₀ h2pi).mp (Int.floor_le (x i / (2 * π)))
        have hhi : y i ≤ 2 * π := by
          rw [hyi]
          have hlt : x i / (2 * π) < (m i : ℝ) + 1 := Int.lt_floor_add_one (x i / (2 * π))
          have := (div_lt_iff₀ h2pi).mp hlt
          linarith
        rw [Real.norm_eq_abs, sq_abs]
        nlinarith
      calc ∑ i : Fin n, ‖y i‖ ^ 2
          ≤ ∑ _i : Fin n, (2 * π) ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
        _ = (n : ℝ) * (2 * π) ^ 2 := by simp
        _ = R ^ 2 := by
            dsimp only [R]
            rw [mul_pow (Real.sqrt _), Real.sq_sqrt (Nat.cast_nonneg n)]
    have hRnn : 0 ≤ R := by positivity
    nlinarith [norm_nonneg y]
  have hfun : (fun z ↦ g (z + p)) = g := funext fun z ↦ hper z m
  have hfd : iteratedFDeriv ℝ k g x = iteratedFDeriv ℝ k g y := by
    rw [hxy, ← iteratedFDeriv_comp_add_right, hfun]
  rw [hfd]
  exact hC y hy_mem

private theorem half_abs_sub_le_abs_sin_sub {t s : ℝ} (ht : |t| ≤ 1 / 2) (hs : |s| ≤ 1 / 2) :
    (1 / 2 : ℝ) * |t - s| ≤ |Real.sin t - Real.sin s| := by
  have hstep : ∀ a b : ℝ, |a| ≤ 1 / 2 → |b| ≤ 1 / 2 → a < b →
      (1 / 2 : ℝ) * (b - a) ≤ Real.sin b - Real.sin a := fun a b ha hb hab ↦ by
    obtain ⟨c, ⟨hac, hcb⟩, hc⟩ := exists_deriv_eq_slope Real.sin hab
      Real.continuous_sin.continuousOn Real.differentiable_sin.differentiableOn
    rw [Real.deriv_sin] at hc
    have hc_abs : |c| ≤ 1 / 2 := abs_le.mpr
      ⟨by linarith [(abs_le.mp ha).1], by linarith [(abs_le.mp hb).2]⟩
    have hpi3 : (1 / 2 : ℝ) < π / 3 := by linarith [Real.two_le_pi]
    have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos c := by
      rw [← Real.cos_abs c, ← Real.cos_pi_div_three]
      exact (Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨abs_nonneg c, by linarith⟩)
        (Set.mem_Icc.mpr ⟨by positivity, by linarith [Real.pi_pos]⟩)
        (lt_of_le_of_lt hc_abs hpi3)).le
    have hmul := (eq_div_iff (sub_pos.mpr hab).ne').mp hc
    nlinarith [sub_pos.mpr hab]
  rcases lt_trichotomy s t with hst | rfl | hts
  · have h1 := hstep s t hs ht hst
    rw [abs_of_pos (sub_pos.mpr hst)]
    exact h1.trans (le_abs_self _)
  · simp
  · have h1 := hstep t s ht hs hts
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hts), abs_sub_comm]
    exact h1.trans (le_abs_self _)

private theorem contDiff_coord {n : ℕ} (i : Fin n) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private theorem fderiv_coord_basis {n : ℕ} (i p : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) x (EuclideanSpace.basisFun (Fin n) ℝ p) =
      if i = p then 1 else 0 := by
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  rw [hd.fderiv]
  simp [EuclideanSpace.basisFun_apply, PiLp.single_apply]

private theorem fderiv_cos_comp {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ ∞ g) (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y ↦ Real.cos (g y)) x v = -Real.sin (g x) * fderiv ℝ g x v := by
  have hd : HasFDerivAt (fun y ↦ Real.cos (g y)) ((-Real.sin (g x)) • fderiv ℝ g x) x :=
    (Real.hasDerivAt_cos (g x)).comp_hasFDerivAt x (hg.differentiable (by simp) x).hasFDerivAt
  rw [hd.fderiv]
  rfl

private theorem fderiv_sin_comp {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ ∞ g) (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y ↦ Real.sin (g y)) x v = Real.cos (g x) * fderiv ℝ g x v := by
  have hd : HasFDerivAt (fun y ↦ Real.sin (g y)) ((Real.cos (g x)) • fderiv ℝ g x) x :=
    (Real.hasDerivAt_sin (g x)).comp_hasFDerivAt x (hg.differentiable (by simp) x).hasFDerivAt
  rw [hd.fderiv]
  rfl

private theorem fderiv_mul_apply {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y ↦ f y * g y) x v = f x * fderiv ℝ g x v + g x * fderiv ℝ f x v := by
  have hd := ((hf.differentiable (by simp) x).hasFDerivAt.fun_mul
    (hg.differentiable (by simp) x).hasFDerivAt).fderiv
  rw [hd]
  simp [smul_eq_mul]

private theorem fderiv_fderiv_symm {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ ∞ g) (x v w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y ↦ fderiv ℝ g y w) x v = fderiv ℝ (fun y ↦ fderiv ℝ g y v) x w := by
  have hev : ∀ p q : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (fun y ↦ fderiv ℝ g y q) x p = fderiv ℝ (fderiv ℝ g) x p q := fun p q ↦ by
    have hd : HasFDerivAt (fun y ↦ fderiv ℝ g y q)
        ((ContinuousLinearMap.apply ℝ ℝ q).comp (fderiv ℝ (fderiv ℝ g) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ q).hasFDerivAt.comp x
        ((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
    rw [hd.fderiv]; rfl
  rw [hev v w, hev w v]
  exact hg.contDiffAt.isSymmSndFDerivAt (by simp) v w

end PeriodicAndTrigHelpers

section SmallDimCases

/-- Explicit free spherical base map in dimension `n = 1` (`q₀ = 2`, unit circle `S¹ ⊂ ℝ²`). -/
private theorem exists_free_spherical_base_one :
    ∃ (u₀ : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ)
      (E₁ : Fin 1 → EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ)
      (E₂ : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ)
      (R₀ c_lip : ℝ),
      0 < R₀ ∧ 0 < c_lip ∧
      (∀ a, BoundedSmooth (fun x ↦ u₀ x a)) ∧
      (∀ j a, BoundedSmooth (fun x ↦ E₁ j x a)) ∧
      (∀ i j a, BoundedSmooth (fun x ↦ E₂ i j x a)) ∧
      (∀ x, ∑ a : Fin 2, (u₀ x a) ^ 2 = R₀ ^ 2) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2),
       ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2),
         c_lip ^ 2 * ‖x - y‖ ^ 2 ≤ ∑ a : Fin 2, (u₀ x a - u₀ y a) ^ 2) ∧
      (∀ x p j, ∑ a : Fin 2,
        fderiv ℝ (fun y ↦ u₀ y a) x (EuclideanSpace.basisFun (Fin 1) ℝ p) * E₁ j x a =
          if p = j then 1 else 0) ∧
      (∀ x p i j, ∑ a : Fin 2,
        fderiv ℝ (fun y ↦ u₀ y a) x (EuclideanSpace.basisFun (Fin 1) ℝ p) * E₂ i j x a = 0) ∧
      (∀ x p q j, ∑ a : Fin 2,
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u₀ z a) y (EuclideanSpace.basisFun (Fin 1) ℝ q))
          x (EuclideanSpace.basisFun (Fin 1) ℝ p) * E₁ j x a = 0) ∧
      (∀ x (g : Fin 1 → Fin 1 → ℝ), (∀ i j, g i j = g j i) → ∀ p q,
        ∑ a : Fin 2,
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u₀ z a) y (EuclideanSpace.basisFun (Fin 1) ℝ q))
            x (EuclideanSpace.basisFun (Fin 1) ℝ p) *
            (∑ i : Fin 1, ∑ j : Fin 1, E₂ i j x a * g i j) = g p q) := by
  let u₀ : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ := fun x ↦ ![Real.cos (x 0), Real.sin (x 0)]
  let E₁ : Fin 1 → EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ :=
    fun _ x ↦ ![-Real.sin (x 0), Real.cos (x 0)]
  let E₂ : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ :=
    fun _ _ x ↦ ![-Real.cos (x 0), -Real.sin (x 0)]
  have hproj : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) := contDiff_coord 0
  have hcos_bs : BoundedSmooth (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (x 0)) :=
    boundedSmooth_of_periodic (Real.contDiff_cos.comp hproj) (isPeriodic2Pi_cos_coord 0)
  have hsin_bs : BoundedSmooth (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (x 0)) :=
    boundedSmooth_of_periodic (Real.contDiff_sin.comp hproj) (isPeriodic2Pi_sin_coord 0)
  have hncos_bs : BoundedSmooth (fun x : EuclideanSpace ℝ (Fin 1) ↦ -Real.cos (x 0)) :=
    boundedSmooth_of_periodic (Real.contDiff_cos.comp hproj).neg
      (isPeriodic2Pi_neg (isPeriodic2Pi_cos_coord 0))
  have hnsin_bs : BoundedSmooth (fun x : EuclideanSpace ℝ (Fin 1) ↦ -Real.sin (x 0)) :=
    boundedSmooth_of_periodic (Real.contDiff_sin.comp hproj).neg
      (isPeriodic2Pi_neg (isPeriodic2Pi_sin_coord 0))
  have hd1_0 : ∀ x, fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (y 0)) x
      (EuclideanSpace.basisFun (Fin 1) ℝ 0) = -Real.sin (x 0) := fun x ↦ by
    rw [fderiv_cos_comp hproj x _, fderiv_coord_basis]; simp
  have hd1_1 : ∀ x, fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (y 0)) x
      (EuclideanSpace.basisFun (Fin 1) ℝ 0) = Real.cos (x 0) := fun x ↦ by
    rw [fderiv_sin_comp hproj x _, fderiv_coord_basis]; simp
  have hd2_0 : ∀ x, fderiv ℝ (fun y ↦ fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦
      Real.cos (z 0)) y (EuclideanSpace.basisFun (Fin 1) ℝ 0)) x
      (EuclideanSpace.basisFun (Fin 1) ℝ 0) = -Real.cos (x 0) := fun x ↦ by
    simp_rw [hd1_0]
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ -Real.sin (y 0))
        (-(fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (y 0)) x)) x :=
      ((Real.contDiff_sin.comp hproj).differentiable (by simp) x).hasFDerivAt.neg
    rw [hd.fderiv, neg_apply, hd1_1]
  have hd2_1 : ∀ x, fderiv ℝ (fun y ↦ fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦
      Real.sin (z 0)) y (EuclideanSpace.basisFun (Fin 1) ℝ 0)) x
      (EuclideanSpace.basisFun (Fin 1) ℝ 0) = -Real.sin (x 0) := fun x ↦ by
    simp_rw [hd1_1]; exact hd1_0 x
  refine ⟨u₀, E₁, E₂, 1, 1 / 2, zero_lt_one, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a; fin_cases a
    · exact hcos_bs
    · exact hsin_bs
  · intro j a; fin_cases a
    · exact hnsin_bs
    · exact hcos_bs
  · intro i j a; fin_cases a
    · exact hncos_bs
    · exact hnsin_bs
  · intro x; simp [u₀, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
  · intro x hx y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    have hx0 : |x 0| ≤ 1 / 2 :=
      le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin 1)) hx
    have hy0 : |y 0| ≤ 1 / 2 :=
      le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y (0 : Fin 1)) hy
    have hsin := half_abs_sub_le_abs_sin_sub hx0 hy0
    have hsq : ((1 / 2 : ℝ) * |x 0 - y 0|) ^ 2 ≤ |Real.sin (x 0) - Real.sin (y 0)| ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsin 2
    rw [mul_pow, sq_abs, sq_abs] at hsq
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, u₀, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (Real.cos (x 0) - Real.cos (y 0))]
  · intro x p j; fin_cases p; fin_cases j
    simp only [u₀, E₁, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.zero_eta, hd1_0, hd1_1, ↓reduceIte]
    linear_combination Real.sin_sq_add_cos_sq (x 0)
  · intro x p i j; fin_cases p; fin_cases i; fin_cases j
    simp only [u₀, E₂, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.zero_eta, hd1_0, hd1_1]
    ring
  · intro x p q j; fin_cases p; fin_cases q; fin_cases j
    simp only [u₀, E₁, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.zero_eta, hd2_0, hd2_1]
    ring
  · intro x g _ p q; fin_cases p; fin_cases q
    simp only [u₀, E₂, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, hd2_0, hd2_1]
    linear_combination g 0 0 * Real.cos_sq_add_sin_sq (x 0)

/-- Explicit free spherical base map in dimension `n = 2` (`q₀ = 6`, sphere of radius `√3`). -/
private theorem exists_free_spherical_base_two :
    ∃ (u₀ : EuclideanSpace ℝ (Fin 2) → Fin 6 → ℝ)
      (E₁ : Fin 2 → EuclideanSpace ℝ (Fin 2) → Fin 6 → ℝ)
      (E₂ : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → Fin 6 → ℝ)
      (R₀ c_lip : ℝ),
      0 < R₀ ∧ 0 < c_lip ∧
      (∀ a, BoundedSmooth (fun x ↦ u₀ x a)) ∧
      (∀ j a, BoundedSmooth (fun x ↦ E₁ j x a)) ∧
      (∀ i j a, BoundedSmooth (fun x ↦ E₂ i j x a)) ∧
      (∀ x, ∑ a : Fin 6, (u₀ x a) ^ 2 = R₀ ^ 2) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2),
       ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2),
         c_lip ^ 2 * ‖x - y‖ ^ 2 ≤ ∑ a : Fin 6, (u₀ x a - u₀ y a) ^ 2) ∧
      (∀ x p j, ∑ a : Fin 6,
        fderiv ℝ (fun y ↦ u₀ y a) x (EuclideanSpace.basisFun (Fin 2) ℝ p) * E₁ j x a =
          if p = j then 1 else 0) ∧
      (∀ x p i j, ∑ a : Fin 6,
        fderiv ℝ (fun y ↦ u₀ y a) x (EuclideanSpace.basisFun (Fin 2) ℝ p) * E₂ i j x a = 0) ∧
      (∀ x p q j, ∑ a : Fin 6,
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u₀ z a) y (EuclideanSpace.basisFun (Fin 2) ℝ q))
          x (EuclideanSpace.basisFun (Fin 2) ℝ p) * E₁ j x a = 0) ∧
      (∀ x (g : Fin 2 → Fin 2 → ℝ), (∀ i j, g i j = g j i) → ∀ p q,
        ∑ a : Fin 6,
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u₀ z a) y (EuclideanSpace.basisFun (Fin 2) ℝ q))
            x (EuclideanSpace.basisFun (Fin 2) ℝ p) *
            (∑ i : Fin 2, ∑ j : Fin 2, E₂ i j x a * g i j) = g p q) := by
  let u₀ : EuclideanSpace ℝ (Fin 2) → Fin 6 → ℝ := fun x ↦
    ![Real.cos (x 0), Real.sin (x 0), Real.cos (x 1), Real.sin (x 1),
      Real.cos (x 0 + x 1), Real.sin (x 0 + x 1)]
  let v1 (x : EuclideanSpace ℝ (Fin 2)) := ![-Real.sin (x 0), Real.cos (x 0), 0, 0, 0, 0]
  let v2 (x : EuclideanSpace ℝ (Fin 2)) := ![-Real.cos (x 0), -Real.sin (x 0), 0, 0, 0, 0]
  let v3 (x : EuclideanSpace ℝ (Fin 2)) := ![0, 0, -Real.sin (x 1), Real.cos (x 1), 0, 0]
  let v4 (x : EuclideanSpace ℝ (Fin 2)) := ![0, 0, -Real.cos (x 1), -Real.sin (x 1), 0, 0]
  let v6 (x : EuclideanSpace ℝ (Fin 2)) :=
    ![0, 0, 0, 0, -Real.cos (x 0 + x 1), -Real.sin (x 0 + x 1)]
  let E₁ : Fin 2 → EuclideanSpace ℝ (Fin 2) → Fin 6 → ℝ := fun j x ↦ if j = 0 then v1 x else v3 x
  let E₂ : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → Fin 6 → ℝ := fun i j x a ↦
    if i = 0 ∧ j = 0 then v2 x a else if i = 1 ∧ j = 1 then v4 x a
    else (1 / 2 : ℝ) * (v6 x a - v2 x a - v4 x a)
  have hproj0 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := contDiff_coord 0
  have hproj1 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := contDiff_coord 1
  have hproj01 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 + x 1) := hproj0.add hproj1
  have harg01 : ∀ (x : EuclideanSpace ℝ (Fin 2)) (m : Fin 2 → ℤ),
      (x + WithLp.toLp 2 (fun i ↦ (m i : ℝ) * (2 * π))) 0 +
        (x + WithLp.toLp 2 (fun i ↦ (m i : ℝ) * (2 * π))) 1 =
        (x 0 + x 1) + ((m 0 + m 1 : ℤ) : ℝ) * (2 * π) := fun x m ↦ by
    simp only [PiLp.add_apply, Int.cast_add]; ring
  have hper_cos01 : IsPeriodic2Pi (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (x 0 + x 1)) :=
    fun x m ↦ by dsimp only; rw [harg01 x m, Real.cos_add_int_mul_two_pi]
  have hper_sin01 : IsPeriodic2Pi (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (x 0 + x 1)) :=
    fun x m ↦ by dsimp only; rw [harg01 x m, Real.sin_add_int_mul_two_pi]
  let mkBS := fun {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hc : ContDiff ℝ ∞ f)
    (hp : IsPeriodic2Pi f) ↦ boundedSmooth_of_periodic hc hp
  let mkN := fun {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hc : ContDiff ℝ ∞ f)
    (hp : IsPeriodic2Pi f) ↦ boundedSmooth_of_periodic hc.neg (isPeriodic2Pi_neg hp)
  have hbs_zero := mkBS contDiff_const (isPeriodic2Pi_const 0)
  have hbs_c0 := mkBS (Real.contDiff_cos.comp hproj0) (isPeriodic2Pi_cos_coord 0)
  have hbs_s0 := mkBS (Real.contDiff_sin.comp hproj0) (isPeriodic2Pi_sin_coord 0)
  have hbs_c1 := mkBS (Real.contDiff_cos.comp hproj1) (isPeriodic2Pi_cos_coord 1)
  have hbs_s1 := mkBS (Real.contDiff_sin.comp hproj1) (isPeriodic2Pi_sin_coord 1)
  have hbs_c01 := mkBS (Real.contDiff_cos.comp hproj01) hper_cos01
  have hbs_s01 := mkBS (Real.contDiff_sin.comp hproj01) hper_sin01
  have hbs_nc0 := mkN (Real.contDiff_cos.comp hproj0) (isPeriodic2Pi_cos_coord 0)
  have hbs_ns0 := mkN (Real.contDiff_sin.comp hproj0) (isPeriodic2Pi_sin_coord 0)
  have hbs_nc1 := mkN (Real.contDiff_cos.comp hproj1) (isPeriodic2Pi_cos_coord 1)
  have hbs_ns1 := mkN (Real.contDiff_sin.comp hproj1) (isPeriodic2Pi_sin_coord 1)
  have hbs_nc01 := mkN (Real.contDiff_cos.comp hproj01) hper_cos01
  have hbs_ns01 := mkN (Real.contDiff_sin.comp hproj01) hper_sin01
  have hbs_v : ∀ a : Fin 6, BoundedSmooth (fun x ↦ v1 x a) ∧ BoundedSmooth (fun x ↦ v2 x a) ∧
      BoundedSmooth (fun x ↦ v3 x a) ∧ BoundedSmooth (fun x ↦ v4 x a) ∧
      BoundedSmooth (fun x ↦ v6 x a) := fun a ↦ by
    fin_cases a
    · exact ⟨hbs_ns0, hbs_nc0, hbs_zero, hbs_zero, hbs_zero⟩
    · exact ⟨hbs_c0, hbs_ns0, hbs_zero, hbs_zero, hbs_zero⟩
    · exact ⟨hbs_zero, hbs_zero, hbs_ns1, hbs_nc1, hbs_zero⟩
    · exact ⟨hbs_zero, hbs_zero, hbs_c1, hbs_ns1, hbs_zero⟩
    · exact ⟨hbs_zero, hbs_zero, hbs_zero, hbs_zero, hbs_nc01⟩
    · exact ⟨hbs_zero, hbs_zero, hbs_zero, hbs_zero, hbs_ns01⟩
  have hf_sum : ∀ x p, fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 + y 1) x
      (EuclideanSpace.basisFun (Fin 2) ℝ p) = 1 := fun x p ↦ by
    have hd := ((hproj0.differentiable (by simp) x).hasFDerivAt.fun_add
      (hproj1.differentiable (by simp) x).hasFDerivAt).fderiv
    rw [hd, add_apply, fderiv_coord_basis, fderiv_coord_basis]; fin_cases p <;> norm_num
  have hd1 : ∀ x (p : Fin 2) (a : Fin 6),
      fderiv ℝ (fun y ↦ u₀ y a) x (EuclideanSpace.basisFun (Fin 2) ℝ p) =
        ![if p = 0 then -Real.sin (x 0) else 0, if p = 0 then Real.cos (x 0) else 0,
          if p = 1 then -Real.sin (x 1) else 0, if p = 1 then Real.cos (x 1) else 0,
          -Real.sin (x 0 + x 1), Real.cos (x 0 + x 1)] a := fun x p a ↦ by
    fin_cases a
    · change fderiv ℝ (fun y ↦ Real.cos (y 0)) x _ = _
      rw [fderiv_cos_comp hproj0, fderiv_coord_basis]; fin_cases p <;> simp
    · change fderiv ℝ (fun y ↦ Real.sin (y 0)) x _ = _
      rw [fderiv_sin_comp hproj0, fderiv_coord_basis]; fin_cases p <;> simp
    · change fderiv ℝ (fun y ↦ Real.cos (y 1)) x _ = _
      rw [fderiv_cos_comp hproj1, fderiv_coord_basis]; fin_cases p <;> simp
    · change fderiv ℝ (fun y ↦ Real.sin (y 1)) x _ = _
      rw [fderiv_sin_comp hproj1, fderiv_coord_basis]; fin_cases p <;> simp
    · change fderiv ℝ (fun y ↦ Real.cos (y 0 + y 1)) x _ = _
      rw [fderiv_cos_comp hproj01, hf_sum]; simp
    · change fderiv ℝ (fun y ↦ Real.sin (y 0 + y 1)) x _ = _
      rw [fderiv_sin_comp hproj01, hf_sum]; simp
  have hd2 : ∀ x (p q : Fin 2) (a : Fin 6),
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u₀ z a) y (EuclideanSpace.basisFun (Fin 2) ℝ q))
        x (EuclideanSpace.basisFun (Fin 2) ℝ p) =
        ![if p = 0 ∧ q = 0 then -Real.cos (x 0) else 0,
          if p = 0 ∧ q = 0 then -Real.sin (x 0) else 0,
          if p = 1 ∧ q = 1 then -Real.cos (x 1) else 0,
          if p = 1 ∧ q = 1 then -Real.sin (x 1) else 0,
          -Real.cos (x 0 + x 1), -Real.sin (x 0 + x 1)] a := fun x p q a ↦ by
    simp_rw [hd1 _ q a]
    fin_cases a
    · fin_cases q
      · change fderiv ℝ (fun y ↦ -Real.sin (y 0)) x _ = _
        rw [fderiv_fun_neg, neg_apply, fderiv_sin_comp hproj0,
          fderiv_coord_basis]; fin_cases p <;> simp
      · simp
    · fin_cases q
      · change fderiv ℝ (fun y ↦ Real.cos (y 0)) x _ = _
        rw [fderiv_cos_comp hproj0, fderiv_coord_basis]; fin_cases p <;> simp
      · simp
    · fin_cases q
      · simp
      · change fderiv ℝ (fun y ↦ -Real.sin (y 1)) x _ = _
        rw [fderiv_fun_neg, neg_apply, fderiv_sin_comp hproj1,
          fderiv_coord_basis]; fin_cases p <;> simp
    · fin_cases q
      · simp
      · change fderiv ℝ (fun y ↦ Real.cos (y 1)) x _ = _
        rw [fderiv_cos_comp hproj1, fderiv_coord_basis]; fin_cases p <;> simp
    · change fderiv ℝ (fun y ↦ -Real.sin (y 0 + y 1)) x _ = _
      rw [fderiv_fun_neg, neg_apply, fderiv_sin_comp hproj01, hf_sum]; simp
    · change fderiv ℝ (fun y ↦ Real.cos (y 0 + y 1)) x _ = _
      rw [fderiv_cos_comp hproj01, hf_sum]; simp
  refine ⟨u₀, E₁, E₂, Real.sqrt 3, 1 / 2, by positivity, by norm_num,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a; fin_cases a <;> assumption
  · intro j a; fin_cases j
    · simpa [E₁] using (hbs_v a).1
    · simpa [E₁] using (hbs_v a).2.2.1
  · intro i j a
    have hmix : BoundedSmooth (fun x ↦ (1 / 2 : ℝ) * (v6 x a - v2 x a - v4 x a)) := by
      refine mkBS (contDiff_const.mul (((hbs_v a).2.2.2.2.1.sub (hbs_v a).2.1.1).sub
        (hbs_v a).2.2.2.1.1)) (isPeriodic2Pi_mul (isPeriodic2Pi_const _) ?_)
      have hp : IsPeriodic2Pi (fun x ↦ v6 x a) ∧ IsPeriodic2Pi (fun x ↦ v2 x a) ∧
          IsPeriodic2Pi (fun x ↦ v4 x a) := by
        fin_cases a
        · exact ⟨isPeriodic2Pi_const 0, isPeriodic2Pi_neg (isPeriodic2Pi_cos_coord 0),
            isPeriodic2Pi_const 0⟩
        · exact ⟨isPeriodic2Pi_const 0, isPeriodic2Pi_neg (isPeriodic2Pi_sin_coord 0),
            isPeriodic2Pi_const 0⟩
        · exact ⟨isPeriodic2Pi_const 0, isPeriodic2Pi_const 0,
            isPeriodic2Pi_neg (isPeriodic2Pi_cos_coord 1)⟩
        · exact ⟨isPeriodic2Pi_const 0, isPeriodic2Pi_const 0,
            isPeriodic2Pi_neg (isPeriodic2Pi_sin_coord 1)⟩
        · exact ⟨isPeriodic2Pi_neg hper_cos01, isPeriodic2Pi_const 0, isPeriodic2Pi_const 0⟩
        · exact ⟨isPeriodic2Pi_neg hper_sin01, isPeriodic2Pi_const 0, isPeriodic2Pi_const 0⟩
      exact isPeriodic2Pi_sub (isPeriodic2Pi_sub hp.1 hp.2.1) hp.2.2
    fin_cases i <;> fin_cases j
    · simpa [E₂] using (hbs_v a).2.1
    · simpa [E₂] using hmix
    · simpa [E₂] using hmix
    · simpa [E₂] using (hbs_v a).2.2.2.1
  · intro x
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    simp only [u₀, Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith [Real.cos_sq_add_sin_sq (x 0), Real.cos_sq_add_sin_sq (x 1),
      Real.cos_sq_add_sin_sq (x 0 + x 1)]
  · intro x hx y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    have hbd : ∀ (z : EuclideanSpace ℝ (Fin 2)) (hz : ‖z‖ ≤ 1 / 2) (i : Fin 2), |z i| ≤ 1 / 2 :=
      fun z hz i ↦ le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i) hz
    have hs0 := pow_le_pow_left₀ (by positivity)
      (half_abs_sub_le_abs_sin_sub (hbd x hx 0) (hbd y hy 0)) 2
    have hs1 := pow_le_pow_left₀ (by positivity)
      (half_abs_sub_le_abs_sin_sub (hbd x hx 1) (hbd y hy 1)) 2
    rw [mul_pow, sq_abs, sq_abs] at hs0 hs1
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Fin.sum_univ_six, u₀, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (Real.cos (x 0) - Real.cos (y 0)),
      sq_nonneg (Real.cos (x 1) - Real.cos (y 1)),
      sq_nonneg (Real.cos (x 0 + x 1) - Real.cos (y 0 + y 1)),
      sq_nonneg (Real.sin (x 0 + x 1) - Real.sin (y 0 + y 1))]
  · intro x p j
    simp_rw [hd1 x p]
    fin_cases p <;> fin_cases j
    · simp [E₁, v1, Fin.sum_univ_six]; linear_combination Real.sin_sq_add_cos_sq (x 0)
    · simp [E₁, v3, Fin.sum_univ_six]
    · simp [E₁, v1, Fin.sum_univ_six]
    · simp [E₁, v3, Fin.sum_univ_six]; linear_combination Real.sin_sq_add_cos_sq (x 1)
  · intro x p i j
    simp_rw [hd1 x p]
    fin_cases p <;> fin_cases i <;> fin_cases j <;>
      simp [E₂, v2, v4, v6, Fin.sum_univ_six] <;> ring
  · intro x p q j
    simp_rw [hd2 x p q]
    fin_cases p <;> fin_cases q <;> fin_cases j <;>
      simp [E₁, v1, v3, Fin.sum_univ_six] <;> ring
  · intro x g hgs p q
    simp_rw [hd2 x p q]
    have h0 := Real.cos_sq_add_sin_sq (x 0)
    have h1 := Real.cos_sq_add_sin_sq (x 1)
    have h2 := Real.cos_sq_add_sin_sq (x 0 + x 1)
    have hsym := hgs 0 1
    fin_cases p <;> fin_cases q
    · simp [E₂, v2, v4, v6, Fin.sum_univ_six, Fin.sum_univ_two]
      linear_combination (g 0 0 - (1 / 2) * (g 0 1 + g 1 0)) * h0 +
        (1 / 2) * (g 0 1 + g 1 0) * h2
    · simp [E₂, v2, v4, v6, Fin.sum_univ_six, Fin.sum_univ_two]
      linear_combination (1 / 2) * (g 0 1 + g 1 0) * h2 - (1 / 2) * hsym
    · simp [E₂, v2, v4, v6, Fin.sum_univ_six, Fin.sum_univ_two]
      linear_combination (1 / 2) * (g 0 1 + g 1 0) * h2 + (1 / 2) * hsym
    · simp [E₂, v2, v4, v6, Fin.sum_univ_six, Fin.sum_univ_two]
      linear_combination (g 1 1 - (1 / 2) * (g 0 1 + g 1 0)) * h1 +
        (1 / 2) * (g 0 1 + g 1 0) * h2

end SmallDimCases

section IteratedTorusAndVeronese

/-- Recursive outer radius bound for the iterated orthogonal torus
`iterTorus k : ℝ^{k+1} → ℝ^{k+2}`. -/
private def torusRad : ℕ → ℝ
  | 0 => 1
  | k + 1 => 2 * torusRad k + 1

private theorem one_le_torusRad (k : ℕ) : 1 ≤ torusRad k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => dsimp only [torusRad]; linarith

/-- Iterated orthogonal torus embedding `𝕋^{k+1} → ℝ^{k+2}` whose partial derivatives are pairwise
orthogonal with squared norm at least `1` everywhere. -/
private def iterTorus : (k : ℕ) → (Fin (k + 1) → ℝ) → Fin (k + 2) → ℝ
  | 0, x => ![Real.cos (x 0), Real.sin (x 0)]
  | k + 1, x =>
      let y := iterTorus k (Fin.init x)
      let r := (torusRad k + 1) + y 0
      let t := x (Fin.last (k + 1))
      Fin.cons (r * Real.cos t) (Fin.cons (r * Real.sin t) (Fin.tail y))

private theorem iterTorus_norm_sq_le (k : ℕ) (x : Fin (k + 1) → ℝ) :
    ∑ c : Fin (k + 2), (iterTorus k x c) ^ 2 ≤ (torusRad k) ^ 2 := by
  induction k with
  | zero =>
    simp [iterTorus, torusRad, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
  | succ k ih =>
    let y := iterTorus k (Fin.init x)
    let C := torusRad k + 1
    let r := C + y 0
    let t := x (Fin.last (k + 1))
    have hy : ∑ c : Fin (k + 2), (y c) ^ 2 ≤ (torusRad k) ^ 2 := ih (Fin.init x)
    have hysplit : (y 0) ^ 2 + ∑ j : Fin (k + 1), (Fin.tail y j) ^ 2 ≤ (torusRad k) ^ 2 := by
      simpa [Fin.sum_univ_succ, Fin.tail] using hy
    have hy0_le : y 0 ≤ torusRad k := by
      have hsq : (y 0) ^ 2 ≤ (torusRad k) ^ 2 := by
        have hnn : 0 ≤ ∑ j : Fin (k + 1), (Fin.tail y j) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        linarith
      nlinarith [one_le_torusRad k]
    have hsum : ∑ c : Fin (k + 3), (iterTorus (k + 1) x c) ^ 2 =
        r ^ 2 + ∑ j : Fin (k + 1), (Fin.tail y j) ^ 2 := by
      simp only [iterTorus, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have hsc := Real.cos_sq_add_sin_sq t
      nlinarith
    rw [hsum]
    have hCpos : 0 ≤ C := by linarith [one_le_torusRad k]
    change (C + y 0) ^ 2 + ∑ j : Fin (k + 1), (Fin.tail y j) ^ 2 ≤ (2 * torusRad k + 1) ^ 2
    nlinarith

private theorem one_le_torusRad_add_iterTorus (k : ℕ) (x : Fin (k + 1) → ℝ) :
    1 ≤ (torusRad k + 1) + iterTorus k x 0 := by
  have hy := iterTorus_norm_sq_le k x
  have hsq : (iterTorus k x 0) ^ 2 ≤ (torusRad k) ^ 2 :=
    (Finset.single_le_sum (fun c _ ↦ sq_nonneg (iterTorus k x c)) (Finset.mem_univ 0)).trans hy
  nlinarith [one_le_torusRad k]

private theorem iterTorus_contDiff_and_periodic (k : ℕ) :
    (∀ c : Fin (k + 2), ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin (k + 1)) ↦ iterTorus k x c)) ∧
    (∀ c : Fin (k + 2),
      IsPeriodic2Pi (fun x : EuclideanSpace ℝ (Fin (k + 1)) ↦ iterTorus k x c)) := by
  induction k with
  | zero =>
    have hproj : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) := contDiff_coord 0
    refine ⟨fun c ↦ ?_, fun c ↦ ?_⟩
    · fin_cases c
      · exact Real.contDiff_cos.comp hproj
      · exact Real.contDiff_sin.comp hproj
    · fin_cases c
      · exact isPeriodic2Pi_cos_coord 0
      · exact isPeriodic2Pi_sin_coord 0
  | succ k ih =>
    let initL : EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun x ↦ WithLp.toLp 2 (Fin.init (fun i ↦ x i))
          map_add' := fun _ _ ↦ by ext i; rfl
          map_smul' := fun _ _ ↦ by ext i; rfl }
    have hinit_eq : ∀ (x : EuclideanSpace ℝ (Fin (k + 2))),
        (fun i ↦ (initL x) i) = Fin.init (fun i ↦ x i) := fun _ ↦ rfl
    have hlast : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin (k + 2)) ↦ x (Fin.last (k + 1))) :=
      contDiff_coord (Fin.last (k + 1))
    have hy_cd : ∀ c : Fin (k + 2), ContDiff ℝ ∞
        (fun x : EuclideanSpace ℝ (Fin (k + 2)) ↦ iterTorus k (Fin.init x) c) := fun c ↦
      (ih.1 c).comp initL.contDiff
    have hy_per : ∀ c : Fin (k + 2), IsPeriodic2Pi
        (fun x : EuclideanSpace ℝ (Fin (k + 2)) ↦ iterTorus k (Fin.init x) c) := fun c x m ↦ by
      dsimp only
      have harg : Fin.init (fun i ↦ (x + WithLp.toLp 2 (fun j ↦ (m j : ℝ) * (2 * π))) i) =
          fun i ↦ (initL x + WithLp.toLp 2 (fun j ↦ (Fin.init m j : ℝ) * (2 * π))) i := by
        ext i; simp [initL, Fin.init, PiLp.add_apply]
      rw [harg]
      exact ih.2 c (initL x) (Fin.init m)
    refine ⟨fun c ↦ ?_, fun c ↦ ?_⟩
    · refine Fin.cases ?_ (fun c' ↦ Fin.cases ?_ (fun c'' ↦ ?_) c') c
      · exact (contDiff_const.add (hy_cd 0)).mul (Real.contDiff_cos.comp hlast)
      · exact (contDiff_const.add (hy_cd 0)).mul (Real.contDiff_sin.comp hlast)
      · simpa [iterTorus, Fin.tail] using hy_cd c''.succ
    · refine Fin.cases ?_ (fun c' ↦ Fin.cases ?_ (fun c'' ↦ ?_) c') c
      · exact isPeriodic2Pi_mul (isPeriodic2Pi_add (isPeriodic2Pi_const _) (hy_per 0))
          (isPeriodic2Pi_cos_coord (Fin.last (k + 1)))
      · exact isPeriodic2Pi_mul (isPeriodic2Pi_add (isPeriodic2Pi_const _) (hy_per 0))
          (isPeriodic2Pi_sin_coord (Fin.last (k + 1)))
      · simpa [iterTorus, Fin.tail] using hy_per c''.succ

private theorem iterTorus_deriv_ortho (k : ℕ) (x : EuclideanSpace ℝ (Fin (k + 1))) :
    (∀ i j : Fin (k + 1), i ≠ j →
      ∑ c : Fin (k + 2),
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (k + 1)) ↦ iterTorus k z c) x
            (EuclideanSpace.basisFun (Fin (k + 1)) ℝ i) *
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (k + 1)) ↦ iterTorus k z c) x
            (EuclideanSpace.basisFun (Fin (k + 1)) ℝ j) = 0) ∧
    (∀ i : Fin (k + 1),
      1 ≤ ∑ c : Fin (k + 2),
        (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (k + 1)) ↦ iterTorus k z c) x
            (EuclideanSpace.basisFun (Fin (k + 1)) ℝ i)) ^ 2) := by
  induction k with
  | zero =>
    have hproj : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) := contDiff_coord 0
    refine ⟨fun i j hij ↦ (hij (Fin.ext (by omega))).elim, fun i ↦ ?_⟩
    have hi : i = 0 := Fin.ext (by omega)
    subst hi
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (z 0)) x
        (EuclideanSpace.basisFun (Fin 1) ℝ 0)) ^ 2 +
      (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (z 0)) x
        (EuclideanSpace.basisFun (Fin 1) ℝ 0)) ^ 2 ≥ 1
    rw [fderiv_cos_comp hproj, fderiv_sin_comp hproj, fderiv_coord_basis]
    simp [Real.sin_sq_add_cos_sq]
  | succ k ih =>
    let b := EuclideanSpace.basisFun (Fin (k + 2)) ℝ
    let b' := EuclideanSpace.basisFun (Fin (k + 1)) ℝ
    let initL : EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun z ↦ WithLp.toLp 2 (Fin.init (fun i ↦ z i))
          map_add' := fun _ _ ↦ by ext i; rfl
          map_smul' := fun _ _ ↦ by ext i; rfl }
    have hinit_last : initL (b (Fin.last (k + 1))) = 0 := by
      ext i; simp [initL, b, Fin.init, EuclideanSpace.basisFun_apply, PiLp.single_apply,
        Fin.castSucc_ne_last]
    have hinit_cast : ∀ i' : Fin (k + 1), initL (b (Fin.castSucc i')) = b' i' := fun i' ↦ by
      ext j; simp [initL, b, b', Fin.init, EuclideanSpace.basisFun_apply,
        PiLp.single_apply, Fin.castSucc_inj]
    have hy_cd : ∀ c : Fin (k + 2), ContDiff ℝ ∞
        (fun z : EuclideanSpace ℝ (Fin (k + 2)) ↦ iterTorus k (Fin.init z) c) := fun c ↦
      (iterTorus_contDiff_and_periodic k).1 c |>.comp initL.contDiff
    have hy_fd : ∀ (c : Fin (k + 2)) (v : EuclideanSpace ℝ (Fin (k + 2))),
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (k + 2)) ↦ iterTorus k (Fin.init z) c) x v =
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (k + 1)) ↦ iterTorus k z c) (initL x) (initL v) :=
      fun c v ↦ by
        have hd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (k + 2)) ↦ iterTorus k (initL z) c)
            ((fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (k + 1)) ↦ iterTorus k z c)
              (initL x)).comp initL) x := by
          have h0 := ((iterTorus_contDiff_and_periodic k).1 c).differentiable (by simp) (initL x)
          exact h0.hasFDerivAt.comp x initL.hasFDerivAt
        exact congrArg (fun L : EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ] ℝ ↦ L v) hd.fderiv
    have hlast_cd : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin (k + 2)) ↦ z (Fin.last (k + 1))) :=
      contDiff_coord (Fin.last (k + 1))
    have hcos_cd : ContDiff ℝ ∞
        (fun z : EuclideanSpace ℝ (Fin (k + 2)) ↦ Real.cos (z (Fin.last (k + 1)))) :=
      Real.contDiff_cos.comp hlast_cd
    have hsin_cd : ContDiff ℝ ∞
        (fun z : EuclideanSpace ℝ (Fin (k + 2)) ↦ Real.sin (z (Fin.last (k + 1)))) :=
      Real.contDiff_sin.comp hlast_cd
    let r : ℝ := (torusRad k + 1) + iterTorus k (Fin.init x) 0
    let t : ℝ := x (Fin.last (k + 1))
    have hr_cd : ContDiff ℝ ∞
        (fun z : EuclideanSpace ℝ (Fin (k + 2)) ↦ (torusRad k + 1) + iterTorus k (Fin.init z) 0) :=
      contDiff_const.add (hy_cd 0)
    have hr_fd : ∀ v, fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (k + 2)) ↦
        (torusRad k + 1) + iterTorus k (Fin.init z) 0) x v =
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (k + 1)) ↦ iterTorus k z 0) (initL x) (initL v) :=
      fun v ↦ by rw [fderiv_const_add, hy_fd]
    have hfd_0 : ∀ p : Fin (k + 2),
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (k + 2)) ↦ iterTorus (k + 1) z 0) x
          (EuclideanSpace.basisFun (Fin (k + 2)) ℝ p) =
          r * (-Real.sin t * (if Fin.last (k + 1) = p then 1 else 0)) +
          Real.cos t * fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (k + 1)) ↦ iterTorus k z 0)
            (initL x) (initL (b p)) := fun p ↦ by
      simp only [iterTorus, Fin.cons_zero]
      rw [fderiv_mul_apply hr_cd hcos_cd, fderiv_cos_comp hlast_cd, fderiv_coord_basis, hr_fd]
    have hfd_1 : ∀ p : Fin (k + 2),
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (k + 2)) ↦
            iterTorus (k + 1) z (0 : Fin (k + 2)).succ) x
          (EuclideanSpace.basisFun (Fin (k + 2)) ℝ p) =
          r * (Real.cos t * (if Fin.last (k + 1) = p then 1 else 0)) +
          Real.sin t * fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (k + 1)) ↦ iterTorus k z 0)
            (initL x) (initL (b p)) := fun p ↦ by
      simp only [iterTorus, Fin.cons_succ, Fin.cons_zero]
      rw [fderiv_mul_apply hr_cd hsin_cd, fderiv_sin_comp hlast_cd, fderiv_coord_basis, hr_fd]
    have hfd_tail : ∀ (j : Fin (k + 1)) (p : Fin (k + 2)),
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (k + 2)) ↦
          iterTorus (k + 1) z j.succ.succ) x (EuclideanSpace.basisFun (Fin (k + 2)) ℝ p) =
          fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (k + 1)) ↦ iterTorus k z j.succ)
            (initL x) (initL (b p)) := fun j p ↦ by
      simp only [iterTorus, Fin.cons_succ, Fin.tail]
      exact hy_fd j.succ (b p)
    have hih := ih (initL x)
    have hsc := Real.cos_sq_add_sin_sq t
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun i' ↦ Fin.lastCases ?_ (fun j' ↦ ?_) j) i
      · refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun j' _ ↦ ?_) j
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [hfd_0, hfd_1, hfd_tail, hinit_last, hinit_cast, map_zero, ↓reduceIte,
          Ne.symm (Fin.castSucc_ne_last j'), mul_zero, zero_mul, add_zero, zero_add,
          Finset.sum_const_zero]
        ring
      · intro _
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [hfd_0, hfd_1, hfd_tail, hinit_last, hinit_cast, map_zero, ↓reduceIte,
          Ne.symm (Fin.castSucc_ne_last i'), mul_zero, add_zero, zero_add,
          Finset.sum_const_zero]
        ring
      · intro hij'
        have hne : i' ≠ j' := fun h ↦ hij' (congrArg Fin.castSucc h)
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [hfd_0, hfd_1, hfd_tail, hinit_cast, Ne.symm (Fin.castSucc_ne_last _),
          ↓reduceIte, mul_zero, zero_add]
        have hih0 := hih.1 i' j' hne
        rw [Fin.sum_univ_succ] at hih0
        dsimp only [b'] at *
        linear_combination (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (k + 1)) ↦ iterTorus k z 0)
            (initL x) (EuclideanSpace.basisFun (Fin (k + 1)) ℝ i') *
          fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (k + 1)) ↦ iterTorus k z 0)
            (initL x) (EuclideanSpace.basisFun (Fin (k + 1)) ℝ j')) * hsc + hih0
    · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [hfd_0, hfd_1, hfd_tail]
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · simp only [hinit_last, map_zero, ↓reduceIte, mul_zero, add_zero, mul_one,
          zero_pow (by norm_num : (2 : ℕ) ≠ 0), Finset.sum_const_zero]
        have hr1 : 1 ≤ r := one_le_torusRad_add_iterTorus k (Fin.init x)
        have hsq : (r * -Real.sin t) ^ 2 + (r * Real.cos t) ^ 2 = r ^ 2 := by
          linear_combination r ^ 2 * hsc
        nlinarith
      · simp only [hinit_cast, Ne.symm (Fin.castSucc_ne_last i'), ↓reduceIte, mul_zero, zero_add]
        have hih1 := hih.2 i'
        rw [Fin.sum_univ_succ] at hih1
        dsimp only [b'] at *
        nlinarith

private theorem iterTorus_bilip (k : ℕ) :
    ∃ c_sq : ℝ, 0 < c_sq ∧
      ∀ (x y : Fin (k + 1) → ℝ), (∀ i, |x i| ≤ 1 / 2) → (∀ i, |y i| ≤ 1 / 2) →
        c_sq * ∑ i : Fin (k + 1), (x i - y i) ^ 2 ≤
          ∑ c : Fin (k + 2), (iterTorus k x c - iterTorus k y c) ^ 2 := by
  induction k with
  | zero =>
    refine ⟨1 / 4, by norm_num, fun x y hx hy ↦ ?_⟩
    have hsin := pow_le_pow_left₀ (by positivity) (half_abs_sub_le_abs_sin_sub (hx 0) (hy 0)) 2
    rw [mul_pow, sq_abs, sq_abs] at hsin
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, iterTorus,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.succ_zero_eq_one]
    nlinarith [sq_nonneg (Real.cos (x 0) - Real.cos (y 0))]
  | succ k ih =>
    obtain ⟨ck, hck, hbilip_k⟩ := ih
    refine ⟨min (ck / 2) (1 / 8), lt_min (by positivity) (by norm_num), fun x y hx hy ↦ ?_⟩
    let rx := (torusRad k + 1) + iterTorus k (Fin.init x) 0
    let ry := (torusRad k + 1) + iterTorus k (Fin.init y) 0
    let tx := x (Fin.last (k + 1))
    let ty := y (Fin.last (k + 1))
    have hrx : 1 ≤ rx := one_le_torusRad_add_iterTorus k (Fin.init x)
    have hry : 1 ≤ ry := one_le_torusRad_add_iterTorus k (Fin.init y)
    have hpolar : (rx * Real.cos tx - ry * Real.cos ty) ^ 2 +
        (rx * Real.sin tx - ry * Real.sin ty) ^ 2 =
        (rx - ry) ^ 2 + 4 * rx * ry * (Real.sin ((tx - ty) / 2)) ^ 2 := by
      have hsub : Real.cos (tx - ty) = Real.cos tx * Real.cos ty + Real.sin tx * Real.sin ty :=
        Real.cos_sub tx ty
      have hhalf : Real.cos (tx - ty) = 1 - 2 * (Real.sin ((tx - ty) / 2)) ^ 2 := by
        have h2 := Real.cos_two_mul ((tx - ty) / 2)
        have hsc := Real.cos_sq_add_sin_sq ((tx - ty) / 2)
        rw [show 2 * ((tx - ty) / 2) = tx - ty by ring] at h2
        linarith
      have h1 : (rx * Real.cos tx - ry * Real.cos ty) ^ 2 +
          (rx * Real.sin tx - ry * Real.sin ty) ^ 2 =
          rx ^ 2 * (Real.cos tx ^ 2 + Real.sin tx ^ 2) +
          ry ^ 2 * (Real.cos ty ^ 2 + Real.sin ty ^ 2) -
          2 * rx * ry * (Real.cos tx * Real.cos ty + Real.sin tx * Real.sin ty) := by ring
      rw [h1, Real.cos_sq_add_sin_sq tx, Real.cos_sq_add_sin_sq ty, ← hsub, hhalf]
      ring
    have hD_eq : ∑ c : Fin (k + 3), (iterTorus (k + 1) x c - iterTorus (k + 1) y c) ^ 2 =
        (rx - ry) ^ 2 + 4 * rx * ry * (Real.sin ((tx - ty) / 2)) ^ 2 +
        ∑ j : Fin (k + 1), (iterTorus k (Fin.init x) j.succ -
          iterTorus k (Fin.init y) j.succ) ^ 2 := by
      simp only [Fin.sum_univ_succ, iterTorus, Fin.cons_zero, Fin.cons_succ, Fin.tail]
      linarith [hpolar]
    have hD_prev : ck * ∑ i : Fin (k + 1), (Fin.init x i - Fin.init y i) ^ 2 ≤
        ∑ c : Fin (k + 3), (iterTorus (k + 1) x c - iterTorus (k + 1) y c) ^ 2 := by
      have h1 := hbilip_k (Fin.init x) (Fin.init y) (fun i ↦ hx i.castSucc) (fun i ↦ hy i.castSucc)
      conv_rhs at h1 => rw [Fin.sum_univ_succ]
      have hdiff : rx - ry = iterTorus k (Fin.init x) 0 - iterTorus k (Fin.init y) 0 := by
        dsimp only [rx, ry]; ring
      have hmid_nn : 0 ≤ 4 * rx * ry * (Real.sin ((tx - ty) / 2)) ^ 2 :=
        mul_nonneg (by nlinarith) (sq_nonneg _)
      rw [hD_eq, hdiff]
      linarith
    have hD_last : (1 / 4 : ℝ) * (tx - ty) ^ 2 ≤
        ∑ c : Fin (k + 3), (iterTorus (k + 1) x c - iterTorus (k + 1) y c) ^ 2 := by
      have hmid : |(tx - ty) / 2| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have htx := hx (Fin.last (k + 1))
        have hty := hy (Fin.last (k + 1))
        have htri : |tx - ty| ≤ |tx| + |ty| := by
          simpa [sub_eq_add_neg, abs_neg] using abs_add_le tx (-ty)
        linarith
      have hsin0 := half_abs_sub_le_abs_sin_sub hmid (by norm_num : |(0 : ℝ)| ≤ 1 / 2)
      simp only [sub_zero, Real.sin_zero] at hsin0
      have hsin := pow_le_pow_left₀ (by positivity) hsin0 2
      rw [mul_pow, sq_abs, sq_abs] at hsin
      have h16 : (1 / 16 : ℝ) * (tx - ty) ^ 2 ≤ (Real.sin ((tx - ty) / 2)) ^ 2 := by
        have hdiv : ((tx - ty) / 2) ^ 2 = (1 / 4 : ℝ) * (tx - ty) ^ 2 := by ring
        linarith
      have hprod : (1 / 4 : ℝ) * (tx - ty) ^ 2 ≤ 4 * rx * ry * (Real.sin ((tx - ty) / 2)) ^ 2 := by
        have hrxy : 4 ≤ 4 * rx * ry := by nlinarith
        calc (1 / 4 : ℝ) * (tx - ty) ^ 2
            = 4 * ((1 / 16 : ℝ) * (tx - ty) ^ 2) := by ring
          _ ≤ 4 * (Real.sin ((tx - ty) / 2)) ^ 2 := by linarith
          _ ≤ (4 * rx * ry) * (Real.sin ((tx - ty) / 2)) ^ 2 :=
              mul_le_mul_of_nonneg_right hrxy (sq_nonneg _)
      have htail_nn : 0 ≤ ∑ j : Fin (k + 1), (iterTorus k (Fin.init x) j.succ -
          iterTorus k (Fin.init y) j.succ) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rw [hD_eq]
      linarith [sq_nonneg (rx - ry)]
    have hsum_nn : 0 ≤ ∑ i : Fin (k + 1), (Fin.init x i - Fin.init y i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [Fin.sum_univ_castSucc]
    have hm1 : min (ck / 2) (1 / 8) ≤ ck / 2 := min_le_left _ _
    have hm2 : min (ck / 2) (1 / 8) ≤ 1 / 8 := min_le_right _ _
    change min (ck / 2) (1 / 8) *
        ((∑ i : Fin (k + 1), (Fin.init x i - Fin.init y i) ^ 2) + (tx - ty) ^ 2) ≤ _
    nlinarith [sq_nonneg (tx - ty)]

/-- Smoothness of the determinant of a matrix-valued smooth map. -/
private theorem contDiff_matrix_det {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {A : EuclideanSpace ℝ (Fin n) → Matrix α α ℝ}
    (hA : ∀ i j, ContDiff ℝ ∞ (fun x ↦ A x i j)) :
    ContDiff ℝ ∞ (fun x ↦ (A x).det) := by
  have hEq : (fun x ↦ (A x).det) =
      fun x ↦ ∑ σ : Equiv.Perm α, (Equiv.Perm.sign σ : ℝ) * ∏ i : α, A x (σ i) i := by
    ext x
    rw [Matrix.det_apply']
  rw [hEq]
  exact ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun i _ ↦ hA (σ i) i)

/-- Smoothness of every entry of the inverse of a pointwise nonsingular smooth matrix family. -/
private theorem contDiff_matrix_inv_entry {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {A : EuclideanSpace ℝ (Fin n) → Matrix α α ℝ}
    (hA : ∀ i j, ContDiff ℝ ∞ (fun x ↦ A x i j))
    (hdet : ∀ x, (A x).det ≠ 0) (i j : α) :
    ContDiff ℝ ∞ (fun x ↦ (A x)⁻¹ i j) := by
  have hEq : (fun x ↦ (A x)⁻¹ i j) =
      fun x ↦ ((A x).det)⁻¹ * ((A x).updateRow j (Pi.single i (1 : ℝ))).det := by
    ext x
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', Matrix.adjugate_apply]
  rw [hEq]
  refine ((contDiff_matrix_det hA).inv hdet).mul (contDiff_matrix_det fun r c ↦ ?_)
  by_cases hr : r = j
  · subst hr; simpa [Matrix.updateRow_self] using contDiff_const
  · simpa [Matrix.updateRow_ne hr] using hA r c

/-- Veronese lift of the orthogonal iterated torus `iterTorus m` into
`Fin (m + 2) ⊕ Sym2 (Fin (m + 2))`. -/
private def veroneseMap (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    Fin (m + 2) ⊕ Sym2 (Fin (m + 2)) → ℝ :=
  Sum.elim (fun p ↦ iterTorus m x p)
    (Sym2.lift ⟨fun p q ↦ iterTorus m x p * iterTorus m x q, fun _ _ ↦ mul_comm _ _⟩)

private theorem veroneseMap_contDiff_and_periodic (m : ℕ) :
    (∀ c, ContDiff ℝ ∞ (fun x ↦ veroneseMap m x c)) ∧
    (∀ c, IsPeriodic2Pi (fun x ↦ veroneseMap m x c)) := by
  have he_cd := (iterTorus_contDiff_and_periodic m).1
  have he_per := (iterTorus_contDiff_and_periodic m).2
  refine ⟨fun c ↦ ?_, fun c ↦ ?_⟩
  · rcases c with p | s
    · exact he_cd p
    · refine Sym2.inductionOn s fun p q ↦ ?_
      exact (he_cd p).mul (he_cd q)
  · rcases c with p | s
    · exact he_per p
    · refine Sym2.inductionOn s fun p q ↦ ?_
      exact isPeriodic2Pi_mul (he_per p) (he_per q)

/-- First- and second-order partial derivative matrix of `veroneseMap m`. -/
private def veroneseDeriv (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1)))
    (γ : Fin (m + 1) ⊕ Sym2 (Fin (m + 1))) (c : Fin (m + 2) ⊕ Sym2 (Fin (m + 2))) : ℝ :=
  let b := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  match γ with
  | Sum.inl i => fderiv ℝ (fun y ↦ veroneseMap m y c) x (b i)
  | Sum.inr s => Sym2.lift
      ⟨fun i j ↦ fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ veroneseMap m z c) y (b j)) x (b i),
       fun i j ↦ fderiv_fderiv_symm ((veroneseMap_contDiff_and_periodic m).1 c) x (b i) (b j)⟩ s

private theorem veroneseDeriv_contDiff_and_periodic (m : ℕ) :
    (∀ γ c, ContDiff ℝ ∞ (fun x ↦ veroneseDeriv m x γ c)) ∧
    (∀ γ c, IsPeriodic2Pi (fun x ↦ veroneseDeriv m x γ c)) := by
  have hF_cd := (veroneseMap_contDiff_and_periodic m).1
  have hF_per := (veroneseMap_contDiff_and_periodic m).2
  let b := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  refine ⟨fun γ c ↦ ?_, fun γ c ↦ ?_⟩
  · rcases γ with i | s
    · exact ((hF_cd c).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    · refine Sym2.inductionOn s fun i j ↦ ?_
      exact ((((hF_cd c).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).fderiv_right
        (m := ∞) (by simp)).clm_apply contDiff_const
  · rcases γ with i | s
    · exact isPeriodic2Pi_fderiv_apply (hF_per c) (b i)
    · refine Sym2.inductionOn s fun i j ↦ ?_
      exact isPeriodic2Pi_fderiv_apply (isPeriodic2Pi_fderiv_apply (hF_per c) (b j)) (b i)

private theorem veroneseDeriv_linear_independent (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1)))
    (w : Fin (m + 1) ⊕ Sym2 (Fin (m + 1)) → ℝ)
    (hw : ∀ c, ∑ γ, w γ * veroneseDeriv m x γ c = 0) : w = 0 := by
  classical
  let n : ℕ := m + 1
  let M : ℕ := m + 2
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let e : EuclideanSpace ℝ (Fin n) → Fin M → ℝ := fun z p ↦ iterTorus m z p
  have he_cd : ∀ p : Fin M, ContDiff ℝ ∞ (fun z ↦ e z p) := (iterTorus_contDiff_and_periodic m).1
  have hortho := iterTorus_deriv_ortho m x
  let de : Fin n → Fin M → ℝ := fun i p ↦ fderiv ℝ (fun y ↦ e y p) x (b i)
  let d2e : Fin n → Fin n → Fin M → ℝ := fun i j p ↦
    fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ e z p) y (b j)) x (b i)
  have hw_lin : ∀ p : Fin M,
      (∑ i : Fin n, w (Sum.inl i) * de i p) +
      (∑ s : Sym2 (Fin n), w (Sum.inr s) *
        Sym2.lift ⟨fun i j ↦ d2e i j p, fun i j ↦ fderiv_fderiv_symm (he_cd p) x (b i) (b j)⟩ s) =
      0 := fun p ↦ by
    have h1 := hw (Sum.inl p)
    rwa [Fintype.sum_sum_type] at h1
  have hprod_d1 : ∀ (y : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin (m + 1)) (p q : Fin (m + 2)),
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ iterTorus m z p * iterTorus m z q) y
          (EuclideanSpace.basisFun (Fin (m + 1)) ℝ i) =
        iterTorus m y p *
          fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ iterTorus m z q) y
            (EuclideanSpace.basisFun (Fin (m + 1)) ℝ i) +
        iterTorus m y q *
          fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ iterTorus m z p) y
            (EuclideanSpace.basisFun (Fin (m + 1)) ℝ i) :=
    fun y i p q ↦ fderiv_mul_apply (he_cd p) (he_cd q) y _
  have hprod_d2 : ∀ (i j : Fin (m + 1)) (p q : Fin (m + 2)),
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦
          fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ iterTorus m z p * iterTorus m z q) y
            (EuclideanSpace.basisFun (Fin (m + 1)) ℝ j)) x
          (EuclideanSpace.basisFun (Fin (m + 1)) ℝ i) =
        iterTorus m x p * d2e i j q + de i p * de j q +
        (iterTorus m x q * d2e i j p + de i q * de j p) := by
    intro i j p q
    simp_rw [hprod_d1 _ j p q]
    have h1_cd : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ iterTorus m y p *
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ iterTorus m z q) y
          (EuclideanSpace.basisFun (Fin (m + 1)) ℝ j)) :=
      (he_cd p).mul (((he_cd q).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
    have h2_cd : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ iterTorus m y q *
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ iterTorus m z p) y
          (EuclideanSpace.basisFun (Fin (m + 1)) ℝ j)) :=
      (he_cd q).mul (((he_cd p).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
    have hadd := ((h1_cd.differentiable (by simp) x).hasFDerivAt.fun_add
      (h2_cd.differentiable (by simp) x).hasFDerivAt).fderiv
    rw [hadd, add_apply,
      fderiv_mul_apply (he_cd p)
        (((he_cd q).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const),
      fderiv_mul_apply (he_cd q)
        (((he_cd p).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)]
    dsimp only [de, d2e, e, b]; ring
  have hw_quad : ∀ p q : Fin M,
      ∑ s : Sym2 (Fin n), w (Sum.inr s) *
        Sym2.lift ⟨fun i j ↦ de i p * de j q + de j p * de i q,
          fun i j ↦ by ring⟩ s = 0 := fun p q ↦ by
    have h2 := hw (Sum.inr s(p, q))
    rw [Fintype.sum_sum_type] at h2
    have hterm1 : ∑ i : Fin n, w (Sum.inl i) * veroneseDeriv m x (Sum.inl i) (Sum.inr s(p, q)) =
        e x p * (∑ i : Fin n, w (Sum.inl i) * de i q) +
        e x q * (∑ i : Fin n, w (Sum.inl i) * de i p) := by
      simp only [veroneseDeriv, veroneseMap, Sum.elim_inr, Sym2.lift_mk, hprod_d1, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [de, e, b]; ring
    have hterm2 : ∑ s : Sym2 (Fin n),
        w (Sum.inr s) * veroneseDeriv m x (Sum.inr s) (Sum.inr s(p, q)) =
        e x p * (∑ s : Sym2 (Fin n), w (Sum.inr s) *
          Sym2.lift ⟨fun i j ↦ d2e i j q,
            fun i j ↦ fderiv_fderiv_symm (he_cd q) x (b i) (b j)⟩ s) +
        e x q * (∑ s : Sym2 (Fin n), w (Sum.inr s) *
          Sym2.lift ⟨fun i j ↦ d2e i j p,
            fun i j ↦ fderiv_fderiv_symm (he_cd p) x (b i) (b j)⟩ s) +
        ∑ s : Sym2 (Fin n), w (Sum.inr s) *
          Sym2.lift ⟨fun i j ↦ de i p * de j q + de j p * de i q,
            fun i j ↦ by ring⟩ s := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      refine Sym2.inductionOn s fun i j ↦ ?_
      simp only [veroneseDeriv, veroneseMap, Sum.elim_inr, Sym2.lift_mk, hprod_d2]
      dsimp only [e]; ring
    rw [hterm1, hterm2] at h2
    linear_combination h2 - e x p * hw_lin q - e x q * hw_lin p
  have hw_inr : ∀ s : Sym2 (Fin n), w (Sum.inr s) = 0 := fun s ↦ by
    refine Sym2.inductionOn s fun k l ↦ ?_
    have hdot : ∀ i j : Fin n, ∑ p : Fin M, de i p * de j p =
        if i = j then ∑ p : Fin M, (de i p) ^ 2 else 0 := fun i j ↦ by
      split_ifs with hij
      · subst hij; exact Finset.sum_congr rfl fun p _ ↦ (sq _).symm
      · exact hortho.1 i j hij
    have hsum0 : ∑ p : Fin M, ∑ q : Fin M, de k p * de l q *
        (∑ t : Sym2 (Fin n), w (Sum.inr t) *
          Sym2.lift ⟨fun i j ↦ de i p * de j q + de j p * de i q,
            fun i j ↦ by ring⟩ t) = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
      rw [hw_quad p q, mul_zero]
    have hswap : ∑ p : Fin M, ∑ q : Fin M, de k p * de l q *
        (∑ t : Sym2 (Fin n), w (Sum.inr t) *
          Sym2.lift ⟨fun i j ↦ de i p * de j q + de j p * de i q,
            fun i j ↦ by ring⟩ t) =
        ∑ t : Sym2 (Fin n), w (Sum.inr t) *
          Sym2.lift ⟨fun i j ↦
            (∑ p : Fin M, de i p * de k p) * (∑ q : Fin M, de j q * de l q) +
            (∑ p : Fin M, de j p * de k p) * (∑ q : Fin M, de i q * de l q),
            fun i j ↦ by ring⟩ t := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext q
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      refine Sym2.inductionOn t fun i j ↦ ?_
      simp only [Sym2.lift_mk]
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
      · exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hswap] at hsum0
    have honly : ∀ t : Sym2 (Fin n), t ≠ s(k, l) →
        w (Sum.inr t) * Sym2.lift ⟨fun i j ↦
          (∑ p : Fin M, de i p * de k p) * (∑ q : Fin M, de j q * de l q) +
          (∑ p : Fin M, de j p * de k p) * (∑ q : Fin M, de i q * de l q),
          fun i j ↦ by ring⟩ t = 0 := fun t ht ↦ by
      refine Sym2.inductionOn t (fun i j hij ↦ ?_) ht
      simp only [Sym2.lift_mk, hdot]
      have hne1 : ¬ (i = k ∧ j = l) := fun ⟨hi, hj⟩ ↦ hij (by rw [hi, hj])
      have hne2 : ¬ (j = k ∧ i = l) := fun ⟨hj, hi⟩ ↦ hij (by rw [hi, hj, Sym2.eq_swap])
      have h1 : (if i = k then ∑ p : Fin M, (de i p) ^ 2 else 0) *
          (if j = l then ∑ q : Fin M, (de j q) ^ 2 else 0) = 0 := by
        by_cases hik : i = k
        · have hjl : j ≠ l := fun h ↦ hne1 ⟨hik, h⟩
          simp [hik, hjl]
        · simp [hik]
      have h2' : (if j = k then ∑ p : Fin M, (de j p) ^ 2 else 0) *
          (if i = l then ∑ q : Fin M, (de i q) ^ 2 else 0) = 0 := by
        by_cases hjk : j = k
        · have hil : i ≠ l := fun h ↦ hne2 ⟨hjk, h⟩
          simp [hjk, hil]
        · simp [hjk]
      rw [h1, h2', add_zero, mul_zero]
    rw [Finset.sum_eq_single s(k, l) (fun t _ ht ↦ honly t ht) (by simp)] at hsum0
    simp only [Sym2.lift_mk, hdot, ↓reduceIte] at hsum0
    have hdk : 1 ≤ ∑ p : Fin M, (de k p) ^ 2 := hortho.2 k
    have hdl : 1 ≤ ∑ q : Fin M, (de l q) ^ 2 := hortho.2 l
    have hcoeff_pos : 0 < (∑ p : Fin M, (de k p) ^ 2) * (∑ q : Fin M, (de l q) ^ 2) +
        (if l = k then ∑ p : Fin M, (de l p) ^ 2 else 0) *
        (if k = l then ∑ q : Fin M, (de k q) ^ 2 else 0) := by
      split_ifs <;> nlinarith
    exact (mul_eq_zero.mp hsum0).resolve_right hcoeff_pos.ne'
  have hw_inl : ∀ k : Fin n, w (Sum.inl k) = 0 := fun k ↦ by
    have h0 : ∑ p : Fin M, de k p * (∑ i : Fin n, w (Sum.inl i) * de i p) = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hp := hw_lin p
      simp only [hw_inr, zero_mul, Finset.sum_const_zero, add_zero] at hp
      rw [hp, mul_zero]
    have hswap : ∑ p : Fin M, de k p * (∑ i : Fin n, w (Sum.inl i) * de i p) =
        ∑ i : Fin n, w (Sum.inl i) * (∑ p : Fin M, de i p * de k p) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hswap] at h0
    rw [Finset.sum_eq_single k (fun i _ hik ↦ by rw [hortho.1 i k hik, mul_zero]) (by simp)] at h0
    have hdk : 1 ≤ ∑ p : Fin M, (de k p) ^ 2 := hortho.2 k
    have hsq : ∑ p : Fin M, de k p * de k p = ∑ p : Fin M, (de k p) ^ 2 :=
      Finset.sum_congr rfl fun p _ ↦ (sq _).symm
    rw [hsq] at h0
    exact (mul_eq_zero.mp h0).resolve_right (by linarith)
  funext γ
  rcases γ with k | s
  · exact hw_inl k
  · exact hw_inr s

private theorem veronese_gram_inv (m : ℕ) :
    ∃ W : EuclideanSpace ℝ (Fin (m + 1)) →
        Fin (m + 1) ⊕ Sym2 (Fin (m + 1)) → Fin (m + 2) ⊕ Sym2 (Fin (m + 2)) → ℝ,
      (∀ γ c, ContDiff ℝ ∞ (fun x ↦ W x γ c)) ∧
      (∀ γ c, IsPeriodic2Pi (fun x ↦ W x γ c)) ∧
      (∀ x γ₁ γ₂, ∑ c, veroneseDeriv m x γ₁ c * W x γ₂ c = if γ₁ = γ₂ then 1 else 0) := by
  classical
  have hD_cd := (veroneseDeriv_contDiff_and_periodic m).1
  have hD_per := (veroneseDeriv_contDiff_and_periodic m).2
  let G : EuclideanSpace ℝ (Fin (m + 1)) →
      Matrix (Fin (m + 1) ⊕ Sym2 (Fin (m + 1))) (Fin (m + 1) ⊕ Sym2 (Fin (m + 1))) ℝ :=
    fun x ↦ Matrix.of fun γ₁ γ₂ ↦ ∑ c, veroneseDeriv m x γ₁ c * veroneseDeriv m x γ₂ c
  have hG_cd : ∀ γ₁ γ₂, ContDiff ℝ ∞ (fun x ↦ G x γ₁ γ₂) := fun γ₁ γ₂ ↦ by
    simp only [G, Matrix.of_apply]
    exact ContDiff.sum fun c _ ↦ (hD_cd γ₁ c).mul (hD_cd γ₂ c)
  have hG_per : ∀ γ₁ γ₂, IsPeriodic2Pi (fun x ↦ G x γ₁ γ₂) := fun γ₁ γ₂ ↦
    isPeriodic2Pi_sum Finset.univ fun c _ ↦ isPeriodic2Pi_mul (hD_per γ₁ c) (hD_per γ₂ c)
  have hG_det : ∀ x, (G x).det ≠ 0 := fun x hdet ↦ by
    obtain ⟨w, hw_ne, hw_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hquad : ∑ c, (∑ γ, w γ * veroneseDeriv m x γ c) ^ 2 = 0 := by
      have hdot : dotProduct w ((G x) *ᵥ w) = 0 := by rw [hw_mul, dotProduct_zero]
      have hEq : dotProduct w ((G x) *ᵥ w) = ∑ c, (∑ γ, w γ * veroneseDeriv m x γ c) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, G, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext γ₂
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ₁ _ ↦ Finset.sum_congr rfl fun γ₂ _ ↦ by ring
      linarith
    have hall : ∀ c, ∑ γ, w γ * veroneseDeriv m x γ c = 0 := fun c ↦ by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun c' _ ↦ sq_nonneg _)).mp hquad c
        (Finset.mem_univ c)
      exact sq_eq_zero_iff.mp h0
    exact hw_ne (veroneseDeriv_linear_independent m x w hall)
  have hGinv_cd : ∀ γ₁ γ₂, ContDiff ℝ ∞ (fun x ↦ (G x)⁻¹ γ₁ γ₂) :=
    contDiff_matrix_inv_entry hG_cd hG_det
  have hGinv_per : ∀ γ₁ γ₂, IsPeriodic2Pi (fun x ↦ (G x)⁻¹ γ₁ γ₂) := fun γ₁ γ₂ x m' ↦ by
    dsimp only
    have hGeq : G (x + WithLp.toLp 2 (fun i ↦ (m' i : ℝ) * (2 * π))) = G x := by
      ext a b'; exact hG_per a b' x m'
    rw [hGeq]
  let W : EuclideanSpace ℝ (Fin (m + 1)) →
      Fin (m + 1) ⊕ Sym2 (Fin (m + 1)) → Fin (m + 2) ⊕ Sym2 (Fin (m + 2)) → ℝ :=
    fun x γ c ↦ ∑ γ', veroneseDeriv m x γ' c * (G x)⁻¹ γ' γ
  refine ⟨W, fun γ c ↦ ContDiff.sum fun γ' _ ↦ (hD_cd γ' c).mul (hGinv_cd γ' γ),
    fun γ c ↦ isPeriodic2Pi_sum Finset.univ fun γ' _ ↦
      isPeriodic2Pi_mul (hD_per γ' c) (hGinv_per γ' γ), fun x γ₁ γ₂ ↦ ?_⟩
  have h1 : ∑ c, veroneseDeriv m x γ₁ c * W x γ₂ c = ((G x) * (G x)⁻¹) γ₁ γ₂ := by
    simp only [W, Matrix.mul_apply, G, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun γ' _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
  rw [h1, Matrix.mul_nonsing_inv (G x) (isUnit_iff_ne_zero.mpr (hG_det x)), Matrix.one_apply]

private theorem veronese_norm_sq_le (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ∑ c, (veroneseMap m x c) ^ 2 ≤ (torusRad m) ^ 2 + (torusRad m) ^ 4 := by
  classical
  let M : ℕ := m + 2
  rw [Fintype.sum_sum_type]
  have he2 : ∑ p : Fin M, (iterTorus m x p) ^ 2 ≤ (torusRad m) ^ 2 := iterTorus_norm_sq_le m x
  have hsym_le : ∑ s : Sym2 (Fin M), (veroneseMap m x (Sum.inr s)) ^ 2 ≤ (torusRad m) ^ 4 := by
    have hdouble : ∑ s : Sym2 (Fin M), (veroneseMap m x (Sum.inr s)) ^ 2 ≤
        ∑ p : Fin M, ∑ q : Fin M, (iterTorus m x p * iterTorus m x q) ^ 2 := by
      have hstep : ∑ s : Sym2 (Fin M), (veroneseMap m x (Sum.inr s)) ^ 2 ≤
          ∑ pq : Fin M × Fin M, (iterTorus m x pq.1 * iterTorus m x pq.2) ^ 2 := by
        have hsurj : ∀ s : Sym2 (Fin M), ∃ pq : Fin M × Fin M, s(pq.1, pq.2) = s := fun s ↦
          Sym2.inductionOn s fun p q ↦ ⟨(p, q), rfl⟩
        choose g hg using hsurj
        have hginj : Function.Injective g := fun s₁ s₂ h ↦ by rw [← hg s₁, ← hg s₂, h]
        calc ∑ s : Sym2 (Fin M), (veroneseMap m x (Sum.inr s)) ^ 2
            = ∑ s : Sym2 (Fin M), (iterTorus m x (g s).1 * iterTorus m x (g s).2) ^ 2 := by
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              conv_lhs => rw [← hg s]
              rfl
          _ = ∑ pq ∈ Finset.univ.image g, (iterTorus m x pq.1 * iterTorus m x pq.2) ^ 2 := by
              rw [Finset.sum_image (fun _ _ _ _ h ↦ hginj h)]
          _ ≤ ∑ pq : Fin M × Fin M, (iterTorus m x pq.1 * iterTorus m x pq.2) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      simpa [Fintype.sum_prod_type] using hstep
    have hfact : ∑ p : Fin M, ∑ q : Fin M, (iterTorus m x p * iterTorus m x q) ^ 2 =
        (∑ p : Fin M, (iterTorus m x p) ^ 2) ^ 2 := by
      simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [hfact] at hdouble
    have hnn : 0 ≤ ∑ p : Fin M, (iterTorus m x p) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith
  change (∑ p : Fin M, (iterTorus m x p) ^ 2) + _ ≤ _
  linarith

/-- Veronese lift of the orthogonal iterated torus `iterTorus m` into
`Fin (m + 2) ⊕ Sym2 (Fin (m + 2))`, giving a globally free `2π`-periodic map for any `n = m + 1`. -/
private theorem exists_free_spherical_base_veronese (m : ℕ) :
    let n := m + 1
    let q := (n + 1) + (n + 1) * (n + 2) / 2 + 1
    ∃ (u₀ : EuclideanSpace ℝ (Fin n) → Fin q → ℝ)
      (E₁ : Fin n → EuclideanSpace ℝ (Fin n) → Fin q → ℝ)
      (E₂ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → Fin q → ℝ)
      (R₀ c_lip : ℝ),
      0 < R₀ ∧ 0 < c_lip ∧
      (∀ a, BoundedSmooth (fun x ↦ u₀ x a)) ∧
      (∀ j a, BoundedSmooth (fun x ↦ E₁ j x a)) ∧
      (∀ i j a, BoundedSmooth (fun x ↦ E₂ i j x a)) ∧
      (∀ x, ∑ a : Fin q, (u₀ x a) ^ 2 = R₀ ^ 2) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
       ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
         c_lip ^ 2 * ‖x - y‖ ^ 2 ≤ ∑ a : Fin q, (u₀ x a - u₀ y a) ^ 2) ∧
      (∀ x p j, ∑ a : Fin q,
        fderiv ℝ (fun y ↦ u₀ y a) x (EuclideanSpace.basisFun (Fin n) ℝ p) * E₁ j x a =
          if p = j then 1 else 0) ∧
      (∀ x p i j, ∑ a : Fin q,
        fderiv ℝ (fun y ↦ u₀ y a) x (EuclideanSpace.basisFun (Fin n) ℝ p) * E₂ i j x a = 0) ∧
      (∀ x p q' j, ∑ a : Fin q,
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u₀ z a) y (EuclideanSpace.basisFun (Fin n) ℝ q'))
          x (EuclideanSpace.basisFun (Fin n) ℝ p) * E₁ j x a = 0) ∧
      (∀ x (g : Fin n → Fin n → ℝ), (∀ i j, g i j = g j i) → ∀ p q',
        ∑ a : Fin q,
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u₀ z a) y (EuclideanSpace.basisFun (Fin n) ℝ q'))
            x (EuclideanSpace.basisFun (Fin n) ℝ p) *
            (∑ i : Fin n, ∑ j : Fin n, E₂ i j x a * g i j) = g p q') := by
  classical
  dsimp only
  set qF : ℕ := (m + 1 + 1) + (m + 1 + 1) * (m + 1 + 2) / 2
  have hF_cd := (veroneseMap_contDiff_and_periodic m).1
  have hF_per := (veroneseMap_contDiff_and_periodic m).2
  obtain ⟨W, hW_cd, hW_per, hDW⟩ := veronese_gram_inv m
  let BF : ℝ := (torusRad m) ^ 2 + (torusRad m) ^ 4
  let R₀ : ℝ := Real.sqrt (BF + 1)
  have hrad_ge : ∀ x, 1 ≤ R₀ ^ 2 - ∑ c, (veroneseMap m x c) ^ 2 := fun x ↦ by
    have hBFnn : 0 ≤ BF := by positivity
    have hRsq : R₀ ^ 2 = BF + 1 := Real.sq_sqrt (by linarith)
    linarith [veronese_norm_sq_le m x]
  let u_last : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun x ↦ Real.sqrt (R₀ ^ 2 - ∑ c, (veroneseMap m x c) ^ 2)
  have hu_last_cd : ContDiff ℝ ∞ u_last :=
    (contDiff_const.sub (ContDiff.sum fun c _ ↦ (hF_cd c).pow 2)).sqrt
      fun x ↦ (lt_of_lt_of_le zero_lt_one (hrad_ge x)).ne'
  have hu_last_per : IsPeriodic2Pi u_last := fun x m' ↦ by
    dsimp only [u_last]; congr 2
    exact Finset.sum_congr rfl fun c _ ↦ congrArg (· ^ 2) (hF_per c x m')
  have hcard : Fintype.card (Fin (m + 2) ⊕ Sym2 (Fin (m + 2))) = qF := by
    rw [Fintype.card_sum, Fintype.card_fin, Sym2.card, Fintype.card_fin, Nat.choose_two_right,
      Nat.add_sub_cancel, mul_comm (m + 2 + 1) (m + 2)]
  let eIdx : Fin (m + 2) ⊕ Sym2 (Fin (m + 2)) ≃ Fin qF := Fintype.equivFinOfCardEq hcard
  let u₀ : EuclideanSpace ℝ (Fin (m + 1)) → Fin (qF + 1) → ℝ :=
    fun x ↦ Fin.snoc (α := fun _ ↦ ℝ) (fun a ↦ veroneseMap m x (eIdx.symm a)) (u_last x)
  let E₁ : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) → Fin (qF + 1) → ℝ :=
    fun j x ↦ Fin.snoc (α := fun _ ↦ ℝ) (fun a ↦ W x (Sum.inl j) (eIdx.symm a)) 0
  let E₂ : Fin (m + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) → Fin (qF + 1) → ℝ :=
    fun i j x ↦ Fin.snoc (α := fun _ ↦ ℝ)
      (fun a ↦ (if i = j then (1 : ℝ) else 1 / 2) * W x (Sum.inr s(i, j)) (eIdx.symm a)) 0
  obtain ⟨c_sq, hc_sq, hbilip⟩ := iterTorus_bilip m
  have hR0_pos : 0 < R₀ := by dsimp only [R₀, BF]; positivity
  refine ⟨u₀, E₁, E₂, R₀, Real.sqrt c_sq, hR0_pos, Real.sqrt_pos.mpr hc_sq,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    refine Fin.lastCases ?_ (fun a' ↦ ?_) a
    · simp only [u₀, Fin.snoc_last]; exact boundedSmooth_of_periodic hu_last_cd hu_last_per
    · simp only [u₀, Fin.snoc_castSucc]
      exact boundedSmooth_of_periodic (hF_cd (eIdx.symm a')) (hF_per (eIdx.symm a'))
  · intro j a
    refine Fin.lastCases ?_ (fun a' ↦ ?_) a
    · simp only [E₁, Fin.snoc_last]
      exact boundedSmooth_of_periodic contDiff_const (isPeriodic2Pi_const 0)
    · simp only [E₁, Fin.snoc_castSucc]
      exact boundedSmooth_of_periodic (hW_cd (Sum.inl j) (eIdx.symm a'))
        (hW_per (Sum.inl j) (eIdx.symm a'))
  · intro i j a
    refine Fin.lastCases ?_ (fun a' ↦ ?_) a
    · simp only [E₂, Fin.snoc_last]
      exact boundedSmooth_of_periodic contDiff_const (isPeriodic2Pi_const 0)
    · simp only [E₂, Fin.snoc_castSucc]
      exact boundedSmooth_of_periodic
        (contDiff_const.mul (hW_cd (Sum.inr s(i, j)) (eIdx.symm a')))
        (isPeriodic2Pi_mul (isPeriodic2Pi_const _) (hW_per (Sum.inr s(i, j)) (eIdx.symm a')))
  · intro x
    rw [Fin.sum_univ_castSucc]
    simp only [u₀, Fin.snoc_castSucc, Fin.snoc_last]
    rw [eIdx.symm.sum_comp (fun c ↦ (veroneseMap m x c) ^ 2)]
    rw [Real.sq_sqrt (by linarith [hrad_ge x])]; ring
  · intro x hx y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    have hbd : ∀ (z : EuclideanSpace ℝ (Fin (m + 1))) (hz : ‖z‖ ≤ 1 / 2) (i : Fin (m + 1)),
        |z i| ≤ 1 / 2 :=
      fun z hz i ↦ le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i) hz
    have hb := hbilip x y (hbd x hx) (hbd y hy)
    rw [Real.sq_sqrt hc_sq.le, EuclideanSpace.norm_sq_eq]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    simp only [u₀, Fin.snoc_castSucc, Fin.snoc_last]
    rw [eIdx.symm.sum_comp (fun c ↦ (veroneseMap m x c - veroneseMap m y c) ^ 2),
      Fintype.sum_sum_type]
    have hnn1 : 0 ≤ ∑ s : Sym2 (Fin (m + 2)),
        (veroneseMap m x (Sum.inr s) - veroneseMap m y (Sum.inr s)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnn2 : 0 ≤ (u_last x - u_last y) ^ 2 := sq_nonneg _
    have hinl : ∑ p : Fin (m + 2), (veroneseMap m x (Sum.inl p) - veroneseMap m y (Sum.inl p)) ^ 2 =
        ∑ p : Fin (m + 2), (iterTorus m x p - iterTorus m y p) ^ 2 := rfl
    linarith
  · intro x p j
    rw [Fin.sum_univ_castSucc]
    simp only [u₀, E₁, Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero]
    have hsum := (eIdx.symm.sum_comp (fun c ↦ veroneseDeriv m x (Sum.inl p) c *
      W x (Sum.inl j) c)).trans (hDW x (Sum.inl p) (Sum.inl j))
    dsimp only [veroneseDeriv] at hsum; rw [hsum]; simp
  · intro x p i j
    rw [Fin.sum_univ_castSucc]
    simp only [u₀, E₂, Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero]
    have hsum : ∑ a : Fin qF, fderiv ℝ (fun y ↦ veroneseMap m y (eIdx.symm a)) x
          (EuclideanSpace.basisFun (Fin (m + 1)) ℝ p) *
        ((if i = j then (1 : ℝ) else 1 / 2) * W x (Sum.inr s(i, j)) (eIdx.symm a)) =
        (if i = j then (1 : ℝ) else 1 / 2) *
          ∑ c, veroneseDeriv m x (Sum.inl p) c * W x (Sum.inr s(i, j)) c := by
      rw [← eIdx.symm.sum_comp
        (fun c ↦ veroneseDeriv m x (Sum.inl p) c * W x (Sum.inr s(i, j)) c), Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by dsimp only [veroneseDeriv]; ring
    rw [hsum, hDW x (Sum.inl p) (Sum.inr s(i, j))]; simp
  · intro x p q' j
    rw [Fin.sum_univ_castSucc]
    simp only [u₀, E₁, Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero]
    have hsum := (eIdx.symm.sum_comp (fun c ↦ veroneseDeriv m x (Sum.inr s(p, q')) c *
      W x (Sum.inl j) c)).trans (hDW x (Sum.inr s(p, q')) (Sum.inl j))
    simp only [veroneseDeriv, Sym2.lift_mk] at hsum; rw [hsum]; simp
  · intro x g hgs p q'
    rw [Fin.sum_univ_castSucc]
    simp only [u₀, E₂, Fin.snoc_castSucc, Fin.snoc_last, zero_mul, Finset.sum_const_zero,
      mul_zero, add_zero]
    have hswap : ∑ a : Fin qF,
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ veroneseMap m z (eIdx.symm a)) y
          (EuclideanSpace.basisFun (Fin (m + 1)) ℝ q')) x
          (EuclideanSpace.basisFun (Fin (m + 1)) ℝ p) *
          (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            ((if i = j then (1 : ℝ) else 1 / 2) * W x (Sum.inr s(i, j)) (eIdx.symm a)) * g i j) =
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          ((if i = j then (1 : ℝ) else 1 / 2) * g i j) *
            ∑ c, veroneseDeriv m x (Sum.inr s(p, q')) c * W x (Sum.inr s(i, j)) c := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← eIdx.symm.sum_comp (fun c ↦ ((if i = j then (1 : ℝ) else 1 / 2) * g i j) *
        (veroneseDeriv m x (Sum.inr s(p, q')) c * W x (Sum.inr s(i, j)) c))]
      exact Finset.sum_congr rfl fun a _ ↦ by simp only [veroneseDeriv, Sym2.lift_mk]; ring
    rw [hswap]
    simp_rw [hDW x (Sum.inr s(p, q')) (Sum.inr s(_, _))]
    have hite0 : ∀ (a b c d : Fin (m + 1)), ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) →
        (if (Sum.inr s(a, b) : Fin (m + 1) ⊕ Sym2 (Fin (m + 1))) = Sum.inr s(c, d)
          then (1 : ℝ) else 0) = 0 :=
      fun _ _ _ _ h ↦ ite_eq_right_iff.mpr fun heq ↦ (h (Sym2.eq_iff.mp (Sum.inr.inj heq))).elim
    by_cases hpq : p = q'
    · subst hpq
      rw [Finset.sum_eq_single p]
      · rw [Finset.sum_eq_single p]
        · simp
        · intro j _ hjp; rw [hite0 p p p j (by tauto), mul_zero]
        · simp
      · intro i _ hip
        exact Finset.sum_eq_zero fun j _ ↦ by rw [hite0 p p i j (by tauto), mul_zero]
      · simp
    · have hpair : ∀ i : Fin (m + 1), ∑ j : Fin (m + 1),
          ((if i = j then (1 : ℝ) else 1 / 2) * g i j) *
            (if (Sum.inr s(p, q') : Fin (m + 1) ⊕ Sym2 (Fin (m + 1))) = Sum.inr s(i, j)
              then 1 else 0) =
          if i = p then (1 / 2 : ℝ) * g p q' else if i = q' then (1 / 2 : ℝ) * g q' p else 0 := by
        intro i
        by_cases hip : i = p
        · subst hip
          rw [Finset.sum_eq_single q']
          · simp [hpq]
          · intro j _ hjq; rw [hite0 i q' i j (by tauto), mul_zero]
          · simp
        · by_cases hiq : i = q'
          · subst hiq
            rw [Finset.sum_eq_single p]
            · simp [Ne.symm hpq]
            · intro j _ hjp; rw [hite0 p i i j (by tauto), mul_zero]
            · simp
          · simp only [hip, hiq, ↓reduceIte]
            exact Finset.sum_eq_zero fun j _ ↦ by rw [hite0 p q' i j (by tauto), mul_zero]
      simp_rw [hpair]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
      have herase : ∑ i ∈ Finset.univ.erase p,
          (if i = p then (1 / 2 : ℝ) * g p q' else if i = q' then (1 / 2 : ℝ) * g q' p else 0) =
          (1 / 2 : ℝ) * g q' p := by
        rw [Finset.sum_congr rfl fun i hi ↦ ite_eq_right_iff.mpr fun h ↦
          absurd h (Finset.mem_erase.mp hi).1]
        rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦
          absurd (Finset.mem_erase.mpr ⟨Ne.symm hpq, Finset.mem_univ q'⟩) h]
      rw [herase, hgs q' p]; ring

end IteratedTorusAndVeronese

/-- **Existence of a free spherical base map**: for every dimension `n ≥ 1`, there exists a smooth
globally bounded `2π`-periodic map `u₀ : ℝⁿ → S^{nashFreeDim n - 1}(R₀)` that is bi-Lipschitz on
`Metric.closedBall 0 (1 / 2)` and admits smooth globally bounded right-inverse fields `(E₁, E₂)`
satisfying all four freeness equations required by `exists_gunther_spherical_perturbation`. -/
theorem exists_free_spherical_base {n : ℕ} (hn : 1 ≤ n) :
    ∃ (u₀ : EuclideanSpace ℝ (Fin n) → Fin (nashFreeDim n) → ℝ)
      (E₁ : Fin n → EuclideanSpace ℝ (Fin n) → Fin (nashFreeDim n) → ℝ)
      (E₂ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → Fin (nashFreeDim n) → ℝ)
      (R₀ c_lip : ℝ),
      0 < R₀ ∧ 0 < c_lip ∧
      (∀ a, BoundedSmooth (fun x ↦ u₀ x a)) ∧
      (∀ j a, BoundedSmooth (fun x ↦ E₁ j x a)) ∧
      (∀ i j a, BoundedSmooth (fun x ↦ E₂ i j x a)) ∧
      (∀ x, ∑ a : Fin (nashFreeDim n), (u₀ x a) ^ 2 = R₀ ^ 2) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
       ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
         c_lip ^ 2 * ‖x - y‖ ^ 2 ≤ ∑ a : Fin (nashFreeDim n), (u₀ x a - u₀ y a) ^ 2) ∧
      (∀ x p j, ∑ a : Fin (nashFreeDim n),
        fderiv ℝ (fun y ↦ u₀ y a) x (EuclideanSpace.basisFun (Fin n) ℝ p) * E₁ j x a =
          if p = j then 1 else 0) ∧
      (∀ x p i j, ∑ a : Fin (nashFreeDim n),
        fderiv ℝ (fun y ↦ u₀ y a) x (EuclideanSpace.basisFun (Fin n) ℝ p) * E₂ i j x a = 0) ∧
      (∀ x p q j, ∑ a : Fin (nashFreeDim n),
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u₀ z a) y (EuclideanSpace.basisFun (Fin n) ℝ q))
          x (EuclideanSpace.basisFun (Fin n) ℝ p) * E₁ j x a = 0) ∧
      (∀ x (g : Fin n → Fin n → ℝ), (∀ i j, g i j = g j i) → ∀ p q,
        ∑ a : Fin (nashFreeDim n),
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u₀ z a) y (EuclideanSpace.basisFun (Fin n) ℝ q))
            x (EuclideanSpace.basisFun (Fin n) ℝ p) *
            (∑ i : Fin n, ∑ j : Fin n, E₂ i j x a * g i j) = g p q) := by
  by_cases h1 : n = 1
  · subst h1; exact exists_free_spherical_base_one
  by_cases h2 : n = 2
  · subst h2; exact exists_free_spherical_base_two
  have hdef : nashFreeDim n = (n + 1) + (n + 1) * (n + 2) / 2 + 1 := by
    simp [nashFreeDim, h1, h2]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [hdef]
  exact exists_free_spherical_base_veronese m

end TauCeti

end
