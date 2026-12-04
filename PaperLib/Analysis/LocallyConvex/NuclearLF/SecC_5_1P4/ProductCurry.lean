/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_1P4.VectorSchwartz
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

/-!
# Currying Isomorphism for Vector-Valued Schwartz Functions on `ℝᵐ × ℝⁿ`

This module establishes coordinate splitting/joining utilities on `Fin (m + n)` and proves
Theorem C.5.1.30(4) for Euclidean products `(ℝᵐ, ℝⁿ)`: the canonical topological `ℂ`-linear
isomorphism
`VectorSchwartz (m + n) ℂ ≃L[ℂ] VectorSchwartz m (VectorSchwartz n ℂ)`
mapping `f ↦ (x ↦ (y ↦ f (x, y)))`, verified via the fundamental theorem of calculus
`h⁻¹ * (f (x + h e_j, y) - f (x, y)) = ∫ t in 0..1, (∂_j f)(x + t h e_j, y)` together with
polynomial-weight seminorm equivalence.

## Main declarations

* `LocallyConvex.joinFin`, `LocallyConvex.splitFinLeft`, `LocallyConvex.splitFinRight`
* `LocallyConvex.complex_diffQuot_sub_eq_integral`
* `LocallyConvex.VectorSchwartz.sliceAt`, `LocallyConvex.VectorSchwartz.seminorm_sliceAt_le`,
  `LocallyConvex.VectorSchwartz.curryFun`, `LocallyConvex.VectorSchwartz.uncurryFun`,
  `LocallyConvex.VectorSchwartz.curryCLE`, `LocallyConvex.VectorSchwartz.curryCLE_deriv`

## Source correspondence

Corresponds to Theorem C.5.1.30(4) (`(C.5.1.47)` and `(C.5.1.48)`) for `(ℝᵐ, ℝⁿ)` in Section C.5.1.
-/

@[expose] public section

open Filter Set Topology Bornology
open scoped BigOperators ComplexOrder NNReal Pointwise Topology Uniformity

namespace LocallyConvex

/-! ### Coordinate splitting and joining on `Fin (m + n)` -/

section FinSplit

/-- Concatenate `x : Fin m → α` and `y : Fin n → α` into `Fin (m + n) → α`. -/
def joinFin {m n : ℕ} {α : Type*} (x : Fin m → α) (y : Fin n → α) : Fin (m + n) → α :=
  Fin.append x y

/-- Left `m` coordinates of `z : Fin (m + n) → α`. -/
def splitFinLeft {m n : ℕ} {α : Type*} (z : Fin (m + n) → α) : Fin m → α :=
  fun i ↦ z (Fin.castAdd n i)

/-- Right `n` coordinates of `z : Fin (m + n) → α`. -/
def splitFinRight {m n : ℕ} {α : Type*} (z : Fin (m + n) → α) : Fin n → α :=
  fun j ↦ z (Fin.natAdd m j)

@[simp] theorem joinFin_left {m n : ℕ} {α : Type*} (x : Fin m → α) (y : Fin n → α) (i : Fin m) :
    joinFin x y (Fin.castAdd n i) = x i := by
  simp [joinFin, Fin.append_left]

@[simp] theorem joinFin_right {m n : ℕ} {α : Type*} (x : Fin m → α) (y : Fin n → α) (j : Fin n) :
    joinFin x y (Fin.natAdd m j) = y j := by
  simp [joinFin, Fin.append_right]

@[simp] theorem splitFinLeft_apply {m n : ℕ} {α : Type*} (z : Fin (m + n) → α) (i : Fin m) :
    splitFinLeft z i = z (Fin.castAdd n i) := rfl

@[simp] theorem splitFinRight_apply {m n : ℕ} {α : Type*} (z : Fin (m + n) → α) (j : Fin n) :
    splitFinRight z j = z (Fin.natAdd m j) := rfl

@[simp] theorem splitFinLeft_joinFin {m n : ℕ} {α : Type*} (x : Fin m → α) (y : Fin n → α) :
    splitFinLeft (joinFin x y) = x := by
  ext i; simp

@[simp] theorem splitFinRight_joinFin {m n : ℕ} {α : Type*} (x : Fin m → α) (y : Fin n → α) :
    splitFinRight (joinFin x y) = y := by
  ext j; simp

@[simp] theorem joinFin_splitFin {m n : ℕ} {α : Type*} (z : Fin (m + n) → α) :
    joinFin (splitFinLeft z) (splitFinRight z) = z := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

@[simp] theorem joinFin_zero {m n : ℕ} {α : Type*} [Zero α] :
    joinFin (0 : Fin m → α) (0 : Fin n → α) = 0 := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

theorem joinFin_add {m n : ℕ} {α : Type*} [Add α] (x₁ x₂ : Fin m → α) (y₁ y₂ : Fin n → α) :
    joinFin (x₁ + x₂) (y₁ + y₂) = joinFin x₁ y₁ + joinFin x₂ y₂ := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

theorem joinFin_single_left {m n : ℕ} {α : Type*} [Zero α] (i : Fin m) (a : α) :
    joinFin (Pi.single i a) (0 : Fin n → α) = Pi.single (Fin.castAdd n i) a := by
  ext k
  refine Fin.addCases (fun i' ↦ ?_) (fun j' ↦ ?_) k
  · simp [Pi.single_apply]
  · have hne : Fin.natAdd m j' ≠ Fin.castAdd n i := by
      intro h; have := congr_arg Fin.val h; simp at this; omega
    simp [hne]

theorem joinFin_single_right {m n : ℕ} {α : Type*} [Zero α] (j : Fin n) (a : α) :
    joinFin (0 : Fin m → α) (Pi.single j a) = Pi.single (Fin.natAdd m j) a := by
  ext k
  refine Fin.addCases (fun i' ↦ ?_) (fun j' ↦ ?_) k
  · have hne : Fin.castAdd n i' ≠ Fin.natAdd m j := by
      intro h; have := congr_arg Fin.val h; simp at this; omega
    simp [hne]
  · simp [Pi.single_apply]

theorem coordStep_joinFin_left {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ) (i : Fin m) (h : ℝ) :
    joinFin (coordStep x i h) y = coordStep (joinFin x y) (Fin.castAdd n i) h := by
  ext k
  refine Fin.addCases (fun i' ↦ ?_) (fun j' ↦ ?_) k
  · by_cases hi : i' = i
    · subst hi; simp
    · have hne : Fin.castAdd n i' ≠ Fin.castAdd n i := fun heq ↦ hi (Fin.castAdd_injective _ _ heq)
      simp [hi, hne]
  · have hne : Fin.natAdd m j' ≠ Fin.castAdd n i := by
      intro heq; have := congr_arg Fin.val heq; simp at this; omega
    simp [hne]

theorem coordStep_joinFin_right {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ) (j : Fin n) (h : ℝ) :
    joinFin x (coordStep y j h) = coordStep (joinFin x y) (Fin.natAdd m j) h := by
  ext k
  refine Fin.addCases (fun i' ↦ ?_) (fun j' ↦ ?_) k
  · have hne : Fin.castAdd n i' ≠ Fin.natAdd m j := by
      intro heq; have := congr_arg Fin.val heq; simp at this; omega
    simp [hne]
  · by_cases hj : j' = j
    · subst hj; simp
    · have hne : Fin.natAdd m j' ≠ Fin.natAdd m j := fun heq ↦ hj (Fin.natAdd_injective _ _ heq)
      simp [hj, hne]

theorem continuous_joinFin {m n : ℕ} {α : Type*} [TopologicalSpace α] :
    Continuous (fun p : (Fin m → α) × (Fin n → α) ↦ joinFin p.1 p.2) :=
  continuous_pi fun k ↦
    Fin.addCases
      (fun i ↦ by
        simp only [joinFin, Fin.append_left]
        exact (continuous_apply i).comp continuous_fst)
      (fun j ↦ by
        simp only [joinFin, Fin.append_right]
        exact (continuous_apply j).comp continuous_snd) k

theorem norm_joinFin_eq_max {m n : ℕ} {α : Type*} [SeminormedAddCommGroup α]
    (x : Fin m → α) (y : Fin n → α) :
    ‖joinFin x y‖ = max ‖x‖ ‖y‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg x) (le_max_left _ _))]
    intro k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp only [joinFin, Fin.append_left]
      exact (norm_le_pi_norm x i).trans (le_max_left _ _)
    · simp only [joinFin, Fin.append_right]
      exact (norm_le_pi_norm y j).trans (le_max_right _ _)
  · refine max_le ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      simpa [joinFin, Fin.append_left] using norm_le_pi_norm (joinFin x y) (Fin.castAdd n i)
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro j
      simpa [joinFin, Fin.append_right] using norm_le_pi_norm (joinFin x y) (Fin.natAdd m j)

theorem one_add_norm_left_le_joinFin {m n : ℕ} {α : Type*} [SeminormedAddCommGroup α]
    (x : Fin m → α) (y : Fin n → α) :
    1 + ‖x‖ ≤ 1 + ‖joinFin x y‖ := by
  rw [norm_joinFin_eq_max]; linarith [le_max_left ‖x‖ ‖y‖]

theorem one_add_norm_right_le_joinFin {m n : ℕ} {α : Type*} [SeminormedAddCommGroup α]
    (x : Fin m → α) (y : Fin n → α) :
    1 + ‖y‖ ≤ 1 + ‖joinFin x y‖ := by
  rw [norm_joinFin_eq_max]; linarith [le_max_right ‖x‖ ‖y‖]

theorem one_add_norm_joinFin_le_mul {m n : ℕ} {α : Type*} [SeminormedAddCommGroup α]
    (x : Fin m → α) (y : Fin n → α) :
    1 + ‖joinFin x y‖ ≤ (1 + ‖x‖) * (1 + ‖y‖) := by
  rw [norm_joinFin_eq_max]
  have hx : 0 ≤ ‖x‖ := norm_nonneg x
  have hy : 0 ≤ ‖y‖ := norm_nonneg y
  rcases le_total ‖x‖ ‖y‖ with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

end FinSplit

/-! ### Currying isomorphism for `VectorSchwartz`: `𝒮(ℝᵐ⁺ⁿ, ℂ) ≃L[ℂ] 𝒮(ℝᵐ, 𝒮(ℝⁿ, ℂ))` -/

section VectorSchwartzCurry

/-- FTC difference-quotient formula: `(f (z + h e_j) - f z) / h - ∂_j f z` equals
`∫ t in 0..1, (∂_j f (z + t h e_j) - ∂_j f z)`. -/
theorem complex_diffQuot_sub_eq_integral {d : ℕ} {f g : (Fin d → ℝ) → ℂ} {j : Fin d}
    (hderiv : ∀ z, HasRealPartialDerivAt j f (g z) z) (hg_cont : Continuous g)
    (z : Fin d → ℝ) {h : ℝ} (hh : h ≠ 0) :
    h⁻¹ • (f (coordStep z j h) - f z) - g z =
      ∫ t in (0 : ℝ)..1, (g (coordStep z j (t * h)) - g z) := by
  let ψ : ℝ → ℂ := fun t ↦ f (coordStep z j (t * h)) - (t * h : ℝ) • g z
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ ((h : ℂ) * (g (coordStep z j (t * h)) - g z)) t := by
    intro t
    have hcomp : HasDerivAt (fun s : ℝ ↦ f (coordStep z j (s * h)))
        (h • g (coordStep z j (t * h))) t := by
      rw [hasDerivAt_iff_tendsto_slope]
      have h0 := hderiv (coordStep z j (t * h))
      rw [hasRealPartialDerivAt_iff] at h0
      have hmap : Tendsto (fun s : ℝ ↦ (s - t) * h) (𝓝[≠] t) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hc : Continuous (fun s : ℝ ↦ (s - t) * h) :=
            (continuous_sub_right t).mul continuous_const
          simpa [sub_self] using (hc.tendsto t).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s hs
          exact mul_ne_zero (sub_ne_zero.mpr hs) hh
      have hlim : Tendsto
          (fun s : ℝ ↦ h • (((s - t) * h)⁻¹ •
            (f (coordStep (coordStep z j (t * h)) j ((s - t) * h)) - f (coordStep z j (t * h)))))
          (𝓝[≠] t) (𝓝 (h • g (coordStep z j (t * h)))) :=
        ((continuous_const_smul h).tendsto _).comp (h0.comp hmap)
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hst : s - t ≠ 0 := sub_ne_zero.mpr hs
      have hcoord : coordStep (coordStep z j (t * h)) j ((s - t) * h) = coordStep z j (s * h) := by
        rw [coordStep_add]; congr 1; ring
      rw [hcoord, slope_def_module, smul_smul]
      congr 1
      field_simp [hh, hst]
    have h2 : HasDerivAt (fun s : ℝ ↦ (s * h : ℝ) • g z) (h • g z) t := by
      have hmul : HasDerivAt (fun s : ℝ ↦ s * h) h t := by
        simpa using (hasDerivAt_id t).mul_const h
      exact hmul.smul_const (g z)
    have hsub := hcomp.sub h2
    have hsm : h • g (coordStep z j (t * h)) - h • g z =
        (h : ℂ) * (g (coordStep z j (t * h)) - g z) := by
      rw [Complex.real_smul, Complex.real_smul]; ring
    rwa [hsm] at hsub
  have hcont : Continuous (fun t : ℝ ↦ (h : ℂ) * (g (coordStep z j (t * h)) - g z)) :=
    continuous_const.mul
      (((hg_cont.comp ((continuous_coordStep z j).comp (continuous_id.mul continuous_const))).sub
        continuous_const))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (fun t _ ↦ hψ_deriv t) hcont.continuousOn.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at hftc
  simp only [ψ, zero_mul, coordStep_zero, zero_smul, sub_zero, one_mul] at hftc
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  rw [Complex.real_smul]
  have hstep : (h : ℂ) * (∫ t in (0 : ℝ)..1, (g (coordStep z j (t * h)) - g z)) =
      (f (coordStep z j h) - f z) - (h : ℂ) * g z := by
    rw [hftc, Complex.real_smul]; ring
  calc ((h⁻¹ : ℝ) : ℂ) * (f (coordStep z j h) - f z) - g z
      = (h : ℂ)⁻¹ * ((f (coordStep z j h) - f z) - (h : ℂ) * g z) := by
        rw [Complex.ofReal_inv]; field_simp [hhC]
    _ = (h : ℂ)⁻¹ * ((h : ℂ) * ∫ t in (0 : ℝ)..1, (g (coordStep z j (t * h)) - g z)) := by
        rw [hstep]
    _ = ∫ t in (0 : ℝ)..1, (g (coordStep z j (t * h)) - g z) := inv_mul_cancel_left₀ hhC _

/-- Slice of `f : VectorSchwartz (m + n) ℂ` at fixed `x : Fin m → ℝ` and left multi-index
`α : Fin m → ℕ`, yielding a `VectorSchwartz n ℂ`. -/
noncomputable def VectorSchwartz.sliceAt {m n : ℕ} (f : VectorSchwartz (m + n) ℂ)
    (α : Fin m → ℕ) (x : Fin m → ℝ) : VectorSchwartz n ℂ where
  deriv β y := f.deriv (joinFin α β) (joinFin x y)
  continuous_deriv β :=
    (f.continuous_deriv (joinFin α β)).comp
      (continuous_joinFin.comp (continuous_const.prodMk continuous_id))
  hasPartialDeriv β j y := by
    rw [hasRealPartialDerivAt_iff]
    have h := f.hasPartialDeriv (joinFin α β) (Fin.natAdd m j) (joinFin x y)
    rw [← joinFin_single_right, ← joinFin_add, add_zero] at h
    refine h.congr fun t ↦ ?_
    rw [coordStep_joinFin_right]
  decay q hq k β := by
    -- Every continuous `ℂ`-seminorm `q` on `ℂ` satisfies `q z = ‖z‖ * q 1`.
    obtain ⟨C, hC⟩ := f.decay (normSeminorm ℂ ℂ) continuous_norm k (joinFin α β)
    refine ⟨q 1 * max C 0, fun y ↦ ?_⟩
    have hq_eq : ∀ z : ℂ, q z = ‖z‖ * q 1 := fun z ↦ by
      have : z = z • (1 : ℂ) := by simp
      conv_lhs => rw [this, map_smul_eq_mul]
    rw [hq_eq]
    have h1 : (1 + ‖y‖) ^ k * ‖f.deriv (joinFin α β) (joinFin x y)‖ ≤ C := by
      have hy : (1 + ‖y‖) ^ k ≤ (1 + ‖joinFin x y‖) ^ k :=
        pow_le_pow_left₀ (by positivity) (one_add_norm_right_le_joinFin x y) k
      calc (1 + ‖y‖) ^ k * ‖f.deriv (joinFin α β) (joinFin x y)‖
          ≤ (1 + ‖joinFin x y‖) ^ k * ‖f.deriv (joinFin α β) (joinFin x y)‖ :=
            mul_le_mul_of_nonneg_right hy (norm_nonneg _)
        _ ≤ C := hC (joinFin x y)
    have h2 : (1 + ‖y‖) ^ k * (‖f.deriv (joinFin α β) (joinFin x y)‖ * q 1) =
        q 1 * ((1 + ‖y‖) ^ k * ‖f.deriv (joinFin α β) (joinFin x y)‖) := by ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left (h1.trans (le_max_left C 0)) (apply_nonneg q 1)

/-- Quantitative weighted seminorm bound for `VectorSchwartz.sliceAt` in terms of `f`. -/
theorem VectorSchwartz.seminorm_sliceAt_le {m n : ℕ} (f : VectorSchwartz (m + n) ℂ)
    (α : Fin m → ℕ) (k₁ k₂ : ℕ) (β : Fin n → ℕ) (x : Fin m → ℝ) :
    (1 + ‖x‖) ^ k₁ *
      VectorSchwartz.seminorm (normSeminorm ℂ ℂ) continuous_norm k₂ β (f.sliceAt α x) ≤
      VectorSchwartz.seminorm (normSeminorm ℂ ℂ) continuous_norm (k₁ + k₂) (joinFin α β) f := by
  have hx_pos : 0 < (1 + ‖x‖) ^ k₁ := by positivity
  rw [mul_comm, ← le_div_iff₀ hx_pos]
  refine (VectorSchwartz.seminorm_le_iff (normSeminorm ℂ ℂ) continuous_norm k₂ β
    (f.sliceAt α x)).mpr fun y ↦ ?_
  rw [le_div_iff₀ hx_pos]
  have h1 : (1 + ‖y‖) ^ k₂ * (1 + ‖x‖) ^ k₁ ≤ (1 + ‖joinFin x y‖) ^ (k₁ + k₂) := by
    rw [pow_add, mul_comm]
    exact mul_le_mul
      (pow_le_pow_left₀ (by positivity) (one_add_norm_left_le_joinFin x y) k₁)
      (pow_le_pow_left₀ (by positivity) (one_add_norm_right_le_joinFin x y) k₂)
      (by positivity) (by positivity)
  calc (1 + ‖y‖) ^ k₂ * ‖f.deriv (joinFin α β) (joinFin x y)‖ * (1 + ‖x‖) ^ k₁
      = ((1 + ‖y‖) ^ k₂ * (1 + ‖x‖) ^ k₁) * ‖f.deriv (joinFin α β) (joinFin x y)‖ := by ring
    _ ≤ (1 + ‖joinFin x y‖) ^ (k₁ + k₂) * ‖f.deriv (joinFin α β) (joinFin x y)‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ ≤ VectorSchwartz.seminorm (normSeminorm ℂ ℂ) continuous_norm (k₁ + k₂) (joinFin α β) f :=
        VectorSchwartz.le_seminorm (normSeminorm ℂ ℂ) continuous_norm (k₁ + k₂) (joinFin α β) f
          (joinFin x y)

/-- Currying a scalar Schwartz function `f : VectorSchwartz (m + n) ℂ` to a vector-valued Schwartz
function `VectorSchwartz m (VectorSchwartz n ℂ)`. -/
noncomputable def VectorSchwartz.curryFun {m n : ℕ} (f : VectorSchwartz (m + n) ℂ) :
    VectorSchwartz m (VectorSchwartz n ℂ) where
  deriv α x := f.sliceAt α x
  continuous_deriv α := by
    have hws_n := VectorSchwartz.withSeminorms_of_withSeminorms (d := n)
      (p := fun _ : Unit ↦ normSeminorm ℂ ℂ) (norm_withSeminorms ℂ ℂ)
    rw [continuous_iff_continuousAt]
    intro x₀
    rw [ContinuousAt, hws_n.tendsto_nhds _ _]
    rintro ⟨⟨⟩, k, β⟩ ε hε
    set M := VectorSchwartz.seminorm (normSeminorm ℂ ℂ) continuous_norm (k + 1) (joinFin α β) f
    have hM0 : 0 ≤ M := apply_nonneg _ _
    let R : ℝ := 4 * (M + 1) / ε
    have hR0 : 0 < R := by positivity
    let K : Set ((Fin m → ℝ) × (Fin n → ℝ)) :=
      Metric.closedBall x₀ 1 ×ˢ Metric.closedBall 0 R
    have hK_comp : IsCompact K := (isCompact_closedBall x₀ 1).prod (isCompact_closedBall 0 R)
    have hcont_w : Continuous (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦
        (1 + ‖p.2‖) ^ k • f.deriv (joinFin α β) (joinFin p.1 p.2)) :=
      ((continuous_const.add continuous_snd.norm).pow k).smul
        ((f.continuous_deriv (joinFin α β)).comp continuous_joinFin)
    have huc := hK_comp.uniformContinuousOn_of_continuous hcont_w.continuousOn
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
    filter_upwards [Metric.ball_mem_nhds x₀ (lt_min one_pos hδ_pos)] with x hx
    have hx_dist1 : dist x x₀ < 1 := lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_left _ _)
    have hx_distδ : dist x x₀ < δ := lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_right _ _)
    have hle : VectorSchwartz.seminorm (normSeminorm ℂ ℂ) continuous_norm k β
        (f.sliceAt α x - f.sliceAt α x₀) ≤ ε / 2 := by
      refine (VectorSchwartz.seminorm_le_iff (normSeminorm ℂ ℂ) continuous_norm k β _).mpr
        fun y ↦ ?_
      change (1 + ‖y‖) ^ k * ‖f.deriv (joinFin α β) (joinFin x y) -
          f.deriv (joinFin α β) (joinFin x₀ y)‖ ≤ ε / 2
      by_cases hyR : ‖y‖ ≤ R
      · have hp1 : (x, y) ∈ K :=
          ⟨Metric.mem_closedBall.mpr hx_dist1.le, by simpa [Metric.mem_closedBall] using hyR⟩
        have hp2 : (x₀, y) ∈ K :=
          ⟨Metric.mem_closedBall_self zero_le_one, by simpa [Metric.mem_closedBall] using hyR⟩
        have hdist_p : dist (x, y) (x₀, y) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hx_distδ
        have hclose := (hδ (x, y) hp1 (x₀, y) hp2 hdist_p).le
        rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)] at hclose
        exact hclose
      · push Not at hyR
        have hy1 : 0 < 1 + ‖y‖ := by positivity
        have h1 : (1 + ‖y‖) ^ k * ‖f.deriv (joinFin α β) (joinFin x y)‖ ≤ M / (1 + ‖y‖) := by
          rw [le_div_iff₀ hy1]
          have hpow : (1 + ‖y‖) ^ k * ‖f.deriv (joinFin α β) (joinFin x y)‖ * (1 + ‖y‖) =
              (1 + ‖y‖) ^ (k + 1) * ‖f.deriv (joinFin α β) (joinFin x y)‖ := by rw [pow_succ]; ring
          rw [hpow]
          have hmon : (1 + ‖y‖) ^ (k + 1) ≤ (1 + ‖joinFin x y‖) ^ (k + 1) :=
            pow_le_pow_left₀ (by positivity) (one_add_norm_right_le_joinFin x y) (k + 1)
          exact (mul_le_mul_of_nonneg_right hmon (norm_nonneg _)).trans
            (VectorSchwartz.le_seminorm (normSeminorm ℂ ℂ) continuous_norm (k + 1)
              (joinFin α β) f (joinFin x y))
        have h2 : (1 + ‖y‖) ^ k * ‖f.deriv (joinFin α β) (joinFin x₀ y)‖ ≤ M / (1 + ‖y‖) := by
          rw [le_div_iff₀ hy1]
          have hpow : (1 + ‖y‖) ^ k * ‖f.deriv (joinFin α β) (joinFin x₀ y)‖ * (1 + ‖y‖) =
              (1 + ‖y‖) ^ (k + 1) * ‖f.deriv (joinFin α β) (joinFin x₀ y)‖ := by rw [pow_succ]; ring
          rw [hpow]
          have hmon : (1 + ‖y‖) ^ (k + 1) ≤ (1 + ‖joinFin x₀ y‖) ^ (k + 1) :=
            pow_le_pow_left₀ (by positivity) (one_add_norm_right_le_joinFin x₀ y) (k + 1)
          exact (mul_le_mul_of_nonneg_right hmon (norm_nonneg _)).trans
            (VectorSchwartz.le_seminorm (normSeminorm ℂ ℂ) continuous_norm (k + 1)
              (joinFin α β) f (joinFin x₀ y))
        calc (1 + ‖y‖) ^ k * ‖f.deriv (joinFin α β) (joinFin x y) -
              f.deriv (joinFin α β) (joinFin x₀ y)‖
            ≤ (1 + ‖y‖) ^ k * (‖f.deriv (joinFin α β) (joinFin x y)‖ +
                ‖f.deriv (joinFin α β) (joinFin x₀ y)‖) :=
              mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
          _ = (1 + ‖y‖) ^ k * ‖f.deriv (joinFin α β) (joinFin x y)‖ +
              (1 + ‖y‖) ^ k * ‖f.deriv (joinFin α β) (joinFin x₀ y)‖ := by ring
          _ ≤ M / (1 + ‖y‖) + M / (1 + ‖y‖) := add_le_add h1 h2
          _ = 2 * M / (1 + ‖y‖) := by ring
          _ ≤ 2 * (M + 1) / R := by
              have hle1 : 2 * M ≤ 2 * (M + 1) := by linarith
              have hle2 : R ≤ 1 + ‖y‖ := by linarith
              exact div_le_div₀ (by positivity) hle1 hR0 hle2
          _ = ε / 2 := by
              dsimp only [R]
              field_simp [hε.ne', (show M + 1 ≠ 0 by linarith)]
              ring
    exact lt_of_le_of_lt hle (half_lt_self hε)
  hasPartialDeriv α j x := by
    have hws_n := VectorSchwartz.withSeminorms_of_withSeminorms (d := n)
      (p := fun _ : Unit ↦ normSeminorm ℂ ℂ) (norm_withSeminorms ℂ ℂ)
    rw [hasRealPartialDerivAt_iff, hws_n.tendsto_nhds _ _]
    rintro ⟨⟨⟩, k, β⟩ ε hε
    let α' : Fin m → ℕ := α + Pi.single j 1
    let gFun : (Fin (m + n) → ℝ) → ℂ := f.deriv (joinFin α' β)
    set M := VectorSchwartz.seminorm (normSeminorm ℂ ℂ) continuous_norm (k + 1) (joinFin α' β) f
    have hM0 : 0 ≤ M := apply_nonneg _ _
    let R : ℝ := 4 * (M + 1) / ε
    have hR0 : 0 < R := by positivity
    let K : Set ((Fin m → ℝ) × (Fin n → ℝ)) :=
      Metric.closedBall x 1 ×ˢ Metric.closedBall 0 R
    have hK_comp : IsCompact K := (isCompact_closedBall x 1).prod (isCompact_closedBall 0 R)
    have hcont_w : Continuous (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦
        (1 + ‖p.2‖) ^ k • gFun (joinFin p.1 p.2)) :=
      ((continuous_const.add continuous_snd.norm).pow k).smul
        ((f.continuous_deriv (joinFin α' β)).comp continuous_joinFin)
    have huc := hK_comp.uniformContinuousOn_of_continuous hcont_w.continuousOn
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (lt_min one_pos hδ_pos)),
      self_mem_nhdsWithin] with h hh_ball hh_ne
    have hh_abs : |h| < min 1 δ := by simpa [Metric.mem_ball, Real.dist_eq] using hh_ball
    have hh1 : |h| < 1 := lt_of_lt_of_le hh_abs (min_le_left _ _)
    have hhδ : |h| < δ := lt_of_lt_of_le hh_abs (min_le_right _ _)
    have hle : VectorSchwartz.seminorm (normSeminorm ℂ ℂ) continuous_norm k β
        (h⁻¹ • (f.sliceAt α (coordStep x j h) - f.sliceAt α x) - f.sliceAt α' x) ≤ ε / 2 := by
      refine (VectorSchwartz.seminorm_le_iff (normSeminorm ℂ ℂ) continuous_norm k β _).mpr
        fun y ↦ ?_
      change (1 + ‖y‖) ^ k * ‖h⁻¹ • (f.deriv (joinFin α β) (joinFin (coordStep x j h) y) -
          f.deriv (joinFin α β) (joinFin x y)) - gFun (joinFin x y)‖ ≤ ε / 2
      rw [coordStep_joinFin_left]
      have hderiv_f : ∀ z, HasRealPartialDerivAt (Fin.castAdd n j) (f.deriv (joinFin α β))
          (gFun z) z := fun z ↦ by
        have h0 := f.hasPartialDeriv (joinFin α β) (Fin.castAdd n j) z
        have hidx : joinFin α β + Pi.single (Fin.castAdd n j) 1 = joinFin α' β := by
          rw [← joinFin_single_left, ← joinFin_add, add_zero]
        rwa [hidx] at h0
      rw [complex_diffQuot_sub_eq_integral hderiv_f (f.continuous_deriv (joinFin α' β))
        (joinFin x y) hh_ne]
      have hpoint : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
          (1 + ‖y‖) ^ k * ‖gFun (coordStep (joinFin x y) (Fin.castAdd n j) (t * h)) -
            gFun (joinFin x y)‖ ≤ ε / 2 := by
        intro t ht
        rw [Set.uIoc_of_le zero_le_one] at ht
        rw [← coordStep_joinFin_left]
        by_cases hyR : ‖y‖ ≤ R
        · have hdist_le : dist (coordStep x j (t * h)) x ≤ |h| := by
            rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (abs_nonneg h)]
            intro i
            by_cases hi : i = j
            · subst hi
              simp only [Pi.sub_apply, coordStep_self, add_sub_cancel_left,
                Real.norm_eq_abs, abs_mul, abs_of_pos ht.1]
              exact mul_le_of_le_one_left (abs_nonneg h) ht.2
            · simp [hi]
          have hp1 : (coordStep x j (t * h), y) ∈ K :=
            ⟨Metric.mem_closedBall.mpr (hdist_le.trans hh1.le),
              by simpa [Metric.mem_closedBall] using hyR⟩
          have hp2 : (x, y) ∈ K :=
            ⟨Metric.mem_closedBall_self zero_le_one, by simpa [Metric.mem_closedBall] using hyR⟩
          have hdist_p : dist (coordStep x j (t * h), y) (x, y) < δ := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
            exact lt_of_le_of_lt hdist_le hhδ
          have hclose := (hδ _ hp1 _ hp2 hdist_p).le
          rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)] at hclose
          exact hclose
        · push Not at hyR
          have hy1 : 0 < 1 + ‖y‖ := by positivity
          have hbd_any : ∀ x' : Fin m → ℝ,
              (1 + ‖y‖) ^ k * ‖gFun (joinFin x' y)‖ ≤ M / (1 + ‖y‖) := fun x' ↦ by
            rw [le_div_iff₀ hy1]
            have hpow : (1 + ‖y‖) ^ k * ‖gFun (joinFin x' y)‖ * (1 + ‖y‖) =
                (1 + ‖y‖) ^ (k + 1) * ‖gFun (joinFin x' y)‖ := by rw [pow_succ]; ring
            rw [hpow]
            have hmon : (1 + ‖y‖) ^ (k + 1) ≤ (1 + ‖joinFin x' y‖) ^ (k + 1) :=
              pow_le_pow_left₀ (by positivity) (one_add_norm_right_le_joinFin x' y) (k + 1)
            exact (mul_le_mul_of_nonneg_right hmon (norm_nonneg _)).trans
              (VectorSchwartz.le_seminorm (normSeminorm ℂ ℂ) continuous_norm (k + 1)
                (joinFin α' β) f (joinFin x' y))
          calc (1 + ‖y‖) ^ k * ‖gFun (joinFin (coordStep x j (t * h)) y) - gFun (joinFin x y)‖
              ≤ (1 + ‖y‖) ^ k * (‖gFun (joinFin (coordStep x j (t * h)) y)‖ +
                  ‖gFun (joinFin x y)‖) :=
                mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
            _ = (1 + ‖y‖) ^ k * ‖gFun (joinFin (coordStep x j (t * h)) y)‖ +
                (1 + ‖y‖) ^ k * ‖gFun (joinFin x y)‖ := by ring
            _ ≤ M / (1 + ‖y‖) + M / (1 + ‖y‖) := add_le_add (hbd_any _) (hbd_any _)
            _ = 2 * M / (1 + ‖y‖) := by ring
            _ ≤ 2 * (M + 1) / R := by
                exact div_le_div₀ (by positivity) (by linarith) hR0 (by linarith)
            _ = ε / 2 := by
                dsimp only [R]; field_simp [hε.ne', (show M + 1 ≠ 0 by linarith)]; ring
      have hwy_pos : 0 < (1 + ‖y‖) ^ k := by positivity
      have hint_bound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
          ‖gFun (coordStep (joinFin x y) (Fin.castAdd n j) (t * h)) - gFun (joinFin x y)‖ ≤
            (ε / 2) / (1 + ‖y‖) ^ k := fun t ht ↦ by
        rw [le_div_iff₀ hwy_pos, mul_comm]
        exact hpoint t ht
      have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const hint_bound
      simp only [sub_zero, abs_one, mul_one] at hnorm_int
      calc (1 + ‖y‖) ^ k *
            ‖∫ t in (0 : ℝ)..1,
              (gFun (coordStep (joinFin x y) (Fin.castAdd n j) (t * h)) - gFun (joinFin x y))‖
          ≤ (1 + ‖y‖) ^ k * ((ε / 2) / (1 + ‖y‖) ^ k) :=
            mul_le_mul_of_nonneg_left hnorm_int hwy_pos.le
        _ = ε / 2 := mul_div_cancel₀ _ hwy_pos.ne'
    exact lt_of_le_of_lt hle (half_lt_self hε)
  decay q hq k α := by
    have hws_n := VectorSchwartz.withSeminorms_of_withSeminorms (d := n)
      (p := fun _ : Unit ↦ normSeminorm ℂ ℂ) (norm_withSeminorms ℂ ℂ)
    obtain ⟨s, C, _, hs⟩ := Seminorm.bound_of_continuous hws_n q hq
    let M : ℝ := (C : ℝ) * ∑ j ∈ s,
      VectorSchwartz.seminorm (normSeminorm ℂ ℂ) continuous_norm (k + j.2.1) (joinFin α j.2.2) f
    refine ⟨M, fun x ↦ ?_⟩
    have hq_le : q (f.sliceAt α x) ≤
        (C : ℝ) * ∑ j ∈ s,
          VectorSchwartz.seminorm (normSeminorm ℂ ℂ) continuous_norm
            j.2.1 j.2.2 (f.sliceAt α x) := by
      refine (hs (f.sliceAt α x)).trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
      refine Seminorm.finset_sup_apply_le (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _)
        fun j hj ↦ Finset.single_le_sum
          (f := fun j : Unit × ℕ × (Fin n → ℕ) ↦
            VectorSchwartz.seminorm (normSeminorm ℂ ℂ) continuous_norm j.2.1 j.2.2
              (f.sliceAt α x))
          (fun _ _ ↦ apply_nonneg _ _) hj
    calc (1 + ‖x‖) ^ k * q (f.sliceAt α x)
        ≤ (1 + ‖x‖) ^ k * ((C : ℝ) * ∑ j ∈ s,
            VectorSchwartz.seminorm (normSeminorm ℂ ℂ) continuous_norm j.2.1 j.2.2
              (f.sliceAt α x)) :=
          mul_le_mul_of_nonneg_left hq_le (by positivity)
      _ = (C : ℝ) * ∑ j ∈ s,
            ((1 + ‖x‖) ^ k *
              VectorSchwartz.seminorm (normSeminorm ℂ ℂ) continuous_norm j.2.1 j.2.2
                (f.sliceAt α x)) := by
          rw [mul_left_comm, Finset.mul_sum]
      _ ≤ (C : ℝ) * ∑ j ∈ s,
            VectorSchwartz.seminorm (normSeminorm ℂ ℂ) continuous_norm (k + j.2.1)
              (joinFin α j.2.2) f := by
          gcongr with j _
          exact VectorSchwartz.seminorm_sliceAt_le f α k j.2.1 j.2.2 x

/-- Uncurrying `F : VectorSchwartz m (VectorSchwartz n ℂ)` back to `VectorSchwartz (m + n) ℂ`. -/
noncomputable def VectorSchwartz.uncurryFun {m n : ℕ}
    (F : VectorSchwartz m (VectorSchwartz n ℂ)) : VectorSchwartz (m + n) ℂ where
  deriv γ z := (F.deriv (splitFinLeft γ) (splitFinLeft z)).deriv (splitFinRight γ) (splitFinRight z)
  continuous_deriv γ := by
    -- Continuity in `(x, y) ↦ (F.deriv α x).deriv β y`:
    -- For `(x, y)` near `(x₀, y₀)`, split via the `(0, β)` seminorm of
    -- `F.deriv α x - F.deriv α x₀` and continuity of `y ↦ (F.deriv α x₀).deriv β y`.
    rw [continuous_iff_continuousAt]
    intro z₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    let α := splitFinLeft γ
    let β := splitFinRight γ
    let x₀ := splitFinLeft z₀
    let y₀ := splitFinRight z₀
    -- Continuity of `x ↦ F.deriv α x` gives `δ₁ > 0` for the `(0, β)` seminorm.
    have hcont_F : Continuous (fun x ↦ VectorSchwartz.seminorm (normSeminorm ℂ ℂ) continuous_norm
        0 β (F.deriv α x - F.deriv α x₀)) := by
      have hp_cont : Continuous (VectorSchwartz.seminorm (normSeminorm ℂ ℂ) continuous_norm 0 β) :=
        VectorSchwartz.withSeminorms.continuous_seminorm (⟨normSeminorm ℂ ℂ, continuous_norm⟩, 0, β)
      exact hp_cont.comp ((F.continuous_deriv α).sub continuous_const)
    have h0_F : VectorSchwartz.seminorm (normSeminorm ℂ ℂ) continuous_norm 0 β
        (F.deriv α x₀ - F.deriv α x₀) = 0 := by simp
    have hδ₁_ev : ∀ᶠ x in 𝓝 x₀,
        VectorSchwartz.seminorm (normSeminorm ℂ ℂ) continuous_norm 0 β
          (F.deriv α x - F.deriv α x₀) < ε / 2 :=
      (hcont_F.tendsto x₀).eventually (by rw [h0_F]; exact Iio_mem_nhds (half_pos hε))
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp hδ₁_ev
    -- Continuity of `y ↦ (F.deriv α x₀).deriv β y` at `y₀` gives `δ₂ > 0`.
    have hδ₂_ev : ∀ᶠ y in 𝓝 y₀,
        dist ((F.deriv α x₀).deriv β y) ((F.deriv α x₀).deriv β y₀) < ε / 2 :=
      Metric.tendsto_nhds.mp ((F.deriv α x₀).continuous_deriv β |>.tendsto y₀) (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp hδ₂_ev
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun z hz ↦ ?_⟩
    have hx_dist : dist (splitFinLeft z) x₀ < δ₁ := by
      refine lt_of_le_of_lt ?_ (lt_of_lt_of_le hz (min_le_left _ _))
      rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      simpa [splitFinLeft, x₀] using norm_le_pi_norm (z - z₀) (Fin.castAdd n i)
    have hy_dist : dist (splitFinRight z) y₀ < δ₂ := by
      refine lt_of_le_of_lt ?_ (lt_of_lt_of_le hz (min_le_right _ _))
      rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro j
      simpa [splitFinRight, y₀] using norm_le_pi_norm (z - z₀) (Fin.natAdd m j)
    have h1 : ‖(F.deriv α (splitFinLeft z)).deriv β (splitFinRight z) -
        (F.deriv α x₀).deriv β (splitFinRight z)‖ < ε / 2 := by
      have hle := VectorSchwartz.seminorm_deriv_le (normSeminorm ℂ ℂ) continuous_norm 0 β
        (F.deriv α (splitFinLeft z) - F.deriv α x₀) (splitFinRight z)
      exact lt_of_le_of_lt hle (hδ₁ hx_dist)
    have h2 : ‖(F.deriv α x₀).deriv β (splitFinRight z) - (F.deriv α x₀).deriv β y₀‖ < ε / 2 := by
      simpa [dist_eq_norm] using hδ₂ hy_dist
    rw [dist_eq_norm]
    calc ‖(F.deriv α (splitFinLeft z)).deriv β (splitFinRight z) - (F.deriv α x₀).deriv β y₀‖
        = ‖((F.deriv α (splitFinLeft z)).deriv β (splitFinRight z) -
              (F.deriv α x₀).deriv β (splitFinRight z)) +
            ((F.deriv α x₀).deriv β (splitFinRight z) - (F.deriv α x₀).deriv β y₀)‖ := by
          ring_nf
      _ ≤ ‖(F.deriv α (splitFinLeft z)).deriv β (splitFinRight z) -
              (F.deriv α x₀).deriv β (splitFinRight z)‖ +
            ‖(F.deriv α x₀).deriv β (splitFinRight z) - (F.deriv α x₀).deriv β y₀‖ :=
          norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  hasPartialDeriv γ k z := by
    let α := splitFinLeft γ
    let β := splitFinRight γ
    let x := splitFinLeft z
    let y := splitFinRight z
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · -- Left coordinate `Fin.castAdd n i`: `F.hasPartialDeriv α i x` evaluated at `(β, y)`.
      have hsplit_idx : splitFinLeft (γ + Pi.single (Fin.castAdd n i) 1) = α + Pi.single i 1 ∧
          splitFinRight (γ + Pi.single (Fin.castAdd n i) 1) = β := by
        constructor
        · ext i'; simp [splitFinLeft, α, Pi.single_apply]
        · ext j'; simp only [splitFinRight, β, Pi.add_apply, Pi.single_apply]
          have hne : Fin.natAdd m j' ≠ Fin.castAdd n i := by
            intro h; have := congr_arg Fin.val h; simp at this; omega
          simp [hne]
      rw [hasRealPartialDerivAt_iff, hsplit_idx.1, hsplit_idx.2]
      have hF := F.hasPartialDeriv α i x
      -- Evaluation `G ↦ G.deriv β y` is continuous on `VectorSchwartz n ℂ`.
      let ev : VectorSchwartz n ℂ →L[ℂ] ℂ :=
        ContinuousLinearMap.mk
          { toFun := fun G ↦ G.deriv β y
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
          (WithSeminorms.continuous_of_isBounded VectorSchwartz.withSeminorms
            (norm_withSeminorms ℂ ℂ) _ fun _ ↦ by
            refine ⟨{(⟨normSeminorm ℂ ℂ, continuous_norm⟩, 0, β)}, 1,
              Seminorm.le_def.mpr fun G ↦ ?_⟩
            simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply,
              VectorSchwartz.seminormFamily_apply, coe_normSeminorm,
              LinearMap.coe_mk, AddHom.coe_mk]
            exact VectorSchwartz.seminorm_deriv_le (normSeminorm ℂ ℂ) continuous_norm 0 β G y)
      have hlim := (ev.continuous.tendsto _).comp hF
      refine hlim.congr fun t ↦ ?_
      dsimp only [Function.comp_apply, ev, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
        AddHom.coe_mk]
      have hstep : splitFinLeft (coordStep z (Fin.castAdd n i) t) = coordStep x i t ∧
          splitFinRight (coordStep z (Fin.castAdd n i) t) = y := by
        constructor
        · ext i'
          by_cases hi : i' = i
          · subst hi; simp [x]
          · have hne : Fin.castAdd n i' ≠ Fin.castAdd n i :=
              fun h ↦ hi (Fin.castAdd_injective _ _ h)
            simp [x, hi, hne]
        · ext j'
          have hne : Fin.natAdd m j' ≠ Fin.castAdd n i := by
            intro h; have := congr_arg Fin.val h; simp at this; omega
          simp [y, hne]
      rw [hstep.1, hstep.2, VectorSchwartz.deriv_smul_real, VectorSchwartz.deriv_sub]
    · -- Right coordinate `Fin.natAdd m j`: comes from `(F.deriv α x).hasPartialDeriv β j y`.
      have hsplit_idx : splitFinLeft (γ + Pi.single (Fin.natAdd m j) 1) = α ∧
          splitFinRight (γ + Pi.single (Fin.natAdd m j) 1) = β + Pi.single j 1 := by
        constructor
        · ext i'; simp only [splitFinLeft, α, Pi.add_apply, Pi.single_apply]
          have hne : Fin.castAdd n i' ≠ Fin.natAdd m j := by
            intro h; have := congr_arg Fin.val h; simp at this; omega
          simp [hne]
        · ext j'; simp [splitFinRight, β, Pi.single_apply]
      rw [hasRealPartialDerivAt_iff, hsplit_idx.1, hsplit_idx.2]
      have hG := (F.deriv α x).hasPartialDeriv β j y
      refine hG.congr fun t ↦ ?_
      have hstep : splitFinLeft (coordStep z (Fin.natAdd m j) t) = x ∧
          splitFinRight (coordStep z (Fin.natAdd m j) t) = coordStep y j t := by
        constructor
        · ext i'
          have hne : Fin.castAdd n i' ≠ Fin.natAdd m j := by
            intro h; have := congr_arg Fin.val h; simp at this; omega
          simp [x, hne]
        · ext j'
          by_cases hj : j' = j
          · subst hj; simp [y]
          · have hne : Fin.natAdd m j' ≠ Fin.natAdd m j :=
              fun h ↦ hj (Fin.natAdd_injective _ _ h)
            simp [y, hj, hne]
      rw [hstep.1, hstep.2]
  decay q hq k γ := by
    -- `(1 + ‖z‖)^k ≤ (1 + ‖splitFinLeft z‖)^k * (1 + ‖splitFinRight z‖)^k`.
    let qn := VectorSchwartz.seminorm (normSeminorm ℂ ℂ) continuous_norm k (splitFinRight γ)
    have hqn_cont : Continuous qn :=
      VectorSchwartz.withSeminorms.continuous_seminorm
        (⟨normSeminorm ℂ ℂ, continuous_norm⟩, k, splitFinRight γ)
    obtain ⟨C, hC⟩ := F.decay qn hqn_cont k (splitFinLeft γ)
    refine ⟨q 1 * max C 0, fun z ↦ ?_⟩
    have hq_eq : ∀ w : ℂ, q w = ‖w‖ * q 1 := fun w ↦ by
      have : w = w • (1 : ℂ) := by simp
      conv_lhs => rw [this, map_smul_eq_mul]
    rw [hq_eq]
    have hz_pow : (1 + ‖z‖) ^ k ≤ (1 + ‖splitFinLeft z‖) ^ k * (1 + ‖splitFinRight z‖) ^ k := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ k
      simpa [joinFin_splitFin] using one_add_norm_joinFin_le_mul (splitFinLeft z) (splitFinRight z)
    have h1 : (1 + ‖z‖) ^ k *
        ‖(F.deriv (splitFinLeft γ) (splitFinLeft z)).deriv (splitFinRight γ) (splitFinRight z)‖ ≤
        C := by
      calc (1 + ‖z‖) ^ k *
            ‖(F.deriv (splitFinLeft γ) (splitFinLeft z)).deriv (splitFinRight γ)
              (splitFinRight z)‖
          ≤ ((1 + ‖splitFinLeft z‖) ^ k * (1 + ‖splitFinRight z‖) ^ k) *
              ‖(F.deriv (splitFinLeft γ) (splitFinLeft z)).deriv (splitFinRight γ)
                (splitFinRight z)‖ :=
            mul_le_mul_of_nonneg_right hz_pow (norm_nonneg _)
        _ = (1 + ‖splitFinLeft z‖) ^ k *
              ((1 + ‖splitFinRight z‖) ^ k *
                ‖(F.deriv (splitFinLeft γ) (splitFinLeft z)).deriv (splitFinRight γ)
                  (splitFinRight z)‖) := by ring
        _ ≤ (1 + ‖splitFinLeft z‖) ^ k * qn (F.deriv (splitFinLeft γ) (splitFinLeft z)) :=
            mul_le_mul_of_nonneg_left
              (VectorSchwartz.le_seminorm (normSeminorm ℂ ℂ) continuous_norm k
                (splitFinRight γ) _ _) (by positivity)
        _ ≤ C := hC (splitFinLeft z)
    have h2 : (1 + ‖z‖) ^ k *
        (‖(F.deriv (splitFinLeft γ) (splitFinLeft z)).deriv (splitFinRight γ) (splitFinRight z)‖ *
          q 1) =
        q 1 * ((1 + ‖z‖) ^ k *
          ‖(F.deriv (splitFinLeft γ) (splitFinLeft z)).deriv (splitFinRight γ)
            (splitFinRight z)‖) := by ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left (h1.trans (le_max_left C 0)) (apply_nonneg q 1)

/-- **Theorem C.5.1.30(4) for `ℝᵐ × ℝⁿ`**: canonical topological `ℂ`-linear isomorphism
`VectorSchwartz (m + n) ℂ ≃L[ℂ] VectorSchwartz m (VectorSchwartz n ℂ)` mapping
`f ↦ (x ↦ (y ↦ f (x, y)))`. -/
noncomputable def VectorSchwartz.curryCLE (m n : ℕ) :
    VectorSchwartz (m + n) ℂ ≃L[ℂ] VectorSchwartz m (VectorSchwartz n ℂ) where
  toFun := VectorSchwartz.curryFun
  invFun := VectorSchwartz.uncurryFun
  map_add' _ _ := VectorSchwartz.ext_deriv (funext fun _ ↦ funext fun _ ↦
    VectorSchwartz.ext_deriv rfl)
  map_smul' _ _ := VectorSchwartz.ext_deriv (funext fun _ ↦ funext fun _ ↦
    VectorSchwartz.ext_deriv rfl)
  left_inv f := VectorSchwartz.ext_deriv (funext fun γ ↦ funext fun z ↦ by
    simp [VectorSchwartz.uncurryFun, VectorSchwartz.curryFun, VectorSchwartz.sliceAt])
  right_inv F := VectorSchwartz.ext_deriv (funext fun α ↦ funext fun x ↦
    VectorSchwartz.ext_deriv (funext fun β ↦ funext fun y ↦ by
      simp [VectorSchwartz.uncurryFun, VectorSchwartz.curryFun, VectorSchwartz.sliceAt]))
  continuous_toFun := by
    have hws_src := VectorSchwartz.withSeminorms_of_withSeminorms (d := m + n)
      (p := fun _ : Unit ↦ normSeminorm ℂ ℂ) (norm_withSeminorms ℂ ℂ)
    have hws_n := VectorSchwartz.withSeminorms_of_withSeminorms (d := n)
      (p := fun _ : Unit ↦ normSeminorm ℂ ℂ) (norm_withSeminorms ℂ ℂ)
    have hws_dst := VectorSchwartz.withSeminorms_of_withSeminorms (d := m) hws_n
    let L : VectorSchwartz (m + n) ℂ →ₗ[ℂ] VectorSchwartz m (VectorSchwartz n ℂ) :=
      { toFun := VectorSchwartz.curryFun
        map_add' := fun _ _ ↦ VectorSchwartz.ext_deriv (funext fun _ ↦ funext fun _ ↦
          VectorSchwartz.ext_deriv rfl)
        map_smul' := fun _ _ ↦ VectorSchwartz.ext_deriv (funext fun _ ↦ funext fun _ ↦
          VectorSchwartz.ext_deriv rfl) }
    refine WithSeminorms.continuous_of_isBounded hws_src hws_dst L fun ⟨⟨⟨⟩, k₂, β⟩, k₁, α⟩ ↦ ?_
    refine ⟨{(⟨⟩, k₁ + k₂, joinFin α β)}, 1, Seminorm.le_def.mpr fun f ↦ ?_⟩
    simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply]
    refine (VectorSchwartz.seminorm_le_iff _ _ k₁ α (L f)).mpr fun x ↦ ?_
    exact VectorSchwartz.seminorm_sliceAt_le f α k₁ k₂ β x
  continuous_invFun := by
    have hws_dst := VectorSchwartz.withSeminorms_of_withSeminorms (d := m + n)
      (p := fun _ : Unit ↦ normSeminorm ℂ ℂ) (norm_withSeminorms ℂ ℂ)
    have hws_n := VectorSchwartz.withSeminorms_of_withSeminorms (d := n)
      (p := fun _ : Unit ↦ normSeminorm ℂ ℂ) (norm_withSeminorms ℂ ℂ)
    have hws_src := VectorSchwartz.withSeminorms_of_withSeminorms (d := m) hws_n
    let Linv : VectorSchwartz m (VectorSchwartz n ℂ) →ₗ[ℂ] VectorSchwartz (m + n) ℂ :=
      { toFun := VectorSchwartz.uncurryFun
        map_add' := fun _ _ ↦ VectorSchwartz.ext_deriv rfl
        map_smul' := fun _ _ ↦ VectorSchwartz.ext_deriv rfl }
    refine WithSeminorms.continuous_of_isBounded hws_src hws_dst Linv fun ⟨⟨⟩, k, γ⟩ ↦ ?_
    refine ⟨{((⟨⟩, k, splitFinRight γ), k, splitFinLeft γ)}, 1, Seminorm.le_def.mpr fun F ↦ ?_⟩
    simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply]
    refine (VectorSchwartz.seminorm_le_iff _ _ k γ (Linv F)).mpr fun z ↦ ?_
    change (1 + ‖z‖) ^ k *
        ‖(F.deriv (splitFinLeft γ) (splitFinLeft z)).deriv (splitFinRight γ) (splitFinRight z)‖ ≤ _
    have hz_pow : (1 + ‖z‖) ^ k ≤ (1 + ‖splitFinLeft z‖) ^ k * (1 + ‖splitFinRight z‖) ^ k := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ k
      simpa [joinFin_splitFin] using one_add_norm_joinFin_le_mul (splitFinLeft z) (splitFinRight z)
    calc (1 + ‖z‖) ^ k *
          ‖(F.deriv (splitFinLeft γ) (splitFinLeft z)).deriv (splitFinRight γ)
            (splitFinRight z)‖
        ≤ ((1 + ‖splitFinLeft z‖) ^ k * (1 + ‖splitFinRight z‖) ^ k) *
            ‖(F.deriv (splitFinLeft γ) (splitFinLeft z)).deriv (splitFinRight γ)
              (splitFinRight z)‖ :=
          mul_le_mul_of_nonneg_right hz_pow (norm_nonneg _)
      _ = (1 + ‖splitFinLeft z‖) ^ k *
            ((1 + ‖splitFinRight z‖) ^ k *
              ‖(F.deriv (splitFinLeft γ) (splitFinLeft z)).deriv (splitFinRight γ)
                (splitFinRight z)‖) := by ring
      _ ≤ (1 + ‖splitFinLeft z‖) ^ k *
            VectorSchwartz.seminorm (normSeminorm ℂ ℂ) continuous_norm k (splitFinRight γ)
              (F.deriv (splitFinLeft γ) (splitFinLeft z)) :=
          mul_le_mul_of_nonneg_left
            (VectorSchwartz.le_seminorm (normSeminorm ℂ ℂ) continuous_norm k (splitFinRight γ) _ _)
            (by positivity)
      _ ≤ _ := VectorSchwartz.le_seminorm _ _ k (splitFinLeft γ) F (splitFinLeft z)

/-- Evaluation formula for `VectorSchwartz.curryCLE`. -/
@[simp] theorem VectorSchwartz.curryCLE_deriv {m n : ℕ} (f : VectorSchwartz (m + n) ℂ)
    (α : Fin m → ℕ) (x : Fin m → ℝ) (β : Fin n → ℕ) (y : Fin n → ℝ) :
    ((VectorSchwartz.curryCLE m n f).deriv α x).deriv β y =
      f.deriv (joinFin α β) (joinFin x y) := rfl

end VectorSchwartzCurry

end LocallyConvex
