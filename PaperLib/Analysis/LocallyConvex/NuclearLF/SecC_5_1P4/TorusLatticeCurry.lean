/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_1P4.ProductCurry
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_1P4.RapidDecayLattice
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_1P4.VectorTorusSmooth

import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

/-!
# Torus and Lattice Currying Isomorphisms (Theorem C.5.1.30(4))

This module completes Theorem C.5.1.30(4) for the remaining two families of elementary abelian Lie
groups:

1. **Torus product currying (`VectorTorusSmooth.curryCLE`)**:
   `VectorTorusSmooth (m + n) ℂ ≃L[ℂ] VectorTorusSmooth m (VectorTorusSmooth n ℂ)`
   mapping `f ↦ (x ↦ (y ↦ f (x, y)))`, verified via the fundamental theorem of calculus
   `h⁻¹ * (f (x + h e_j, y) - f (x, y)) = ∫ t in 0..1, (∂_j f)(x + t h e_j, y)` and exact
   seminorm equality `sup_x sup_y |∂^α_x ∂^β_y f(x, y)| = sup_{(x, y)} |∂^{(α, β)} f(x, y)|`.
2. **Discrete lattice product currying (`RapidDecayLattice.curryCLE`)**:
   `RapidDecayLattice (m + n) ℂ ≃L[ℂ] RapidDecayLattice m (RapidDecayLattice n ℂ)`
   mapping `f ↦ (a ↦ (b ↦ f (a, b)))`, with explicit polynomial-weight seminorm equivalence.

## Main declarations

* `LocallyConvex.VectorTorusSmooth.sliceAt`, `LocallyConvex.VectorTorusSmooth.curryFun`,
  `LocallyConvex.VectorTorusSmooth.uncurryFun`, `LocallyConvex.VectorTorusSmooth.curryCLE`,
  `LocallyConvex.VectorTorusSmooth.curryCLE_deriv`
* `LocallyConvex.RapidDecayLattice.sliceAt`, `LocallyConvex.RapidDecayLattice.curryFun`,
  `LocallyConvex.RapidDecayLattice.uncurryFun`, `LocallyConvex.RapidDecayLattice.curryCLE`,
  `LocallyConvex.RapidDecayLattice.curryCLE_apply`

## Source correspondence

Corresponds to Theorem C.5.1.30(4) (`(C.5.1.47)` and `(C.5.1.48)`) for `(𝕋ᵐ, 𝕋ⁿ)` and `(ℤᵐ, ℤⁿ)`.
-/

@[expose] public section

open Filter Set Topology Bornology
open scoped BigOperators ComplexOrder NNReal Pointwise Topology Uniformity

namespace LocallyConvex

/-! ### Torus product currying: `𝒮(𝕋ᵐ⁺ⁿ, ℂ) ≃L[ℂ] 𝒮(𝕋ᵐ, 𝒮(𝕋ⁿ, ℂ))` -/

section VectorTorusSmoothCurry

/-- Slice of `f : VectorTorusSmooth (m + n) ℂ` at fixed `x : Fin m → ℝ` and left multi-index
`α : Fin m → ℕ`, yielding a `VectorTorusSmooth n ℂ`. -/
noncomputable def VectorTorusSmooth.sliceAt {m n : ℕ} (f : VectorTorusSmooth (m + n) ℂ)
    (α : Fin m → ℕ) (x : Fin m → ℝ) : VectorTorusSmooth n ℂ where
  deriv β y := f.deriv (joinFin α β) (joinFin x y)
  continuous_deriv β :=
    (f.continuous_deriv (joinFin α β)).comp
      (continuous_joinFin.comp (continuous_const.prodMk continuous_id))
  periodic_deriv β k y := by
    have hjoin : joinFin x (y + fun j ↦ (k j : ℝ)) =
        joinFin x y + fun i ↦ ((joinFin (0 : Fin m → ℤ) k i : ℤ) : ℝ) := by
      ext i
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i <;> simp
    rw [hjoin]
    exact f.periodic_deriv (joinFin α β) (joinFin 0 k) (joinFin x y)
  hasPartialDeriv β j y := by
    rw [hasRealPartialDerivAt_iff]
    have h := f.hasPartialDeriv (joinFin α β) (Fin.natAdd m j) (joinFin x y)
    rw [← joinFin_single_right, ← joinFin_add, add_zero] at h
    refine h.congr fun t ↦ ?_
    rw [coordStep_joinFin_right]

/-- Exact seminorm bound for `VectorTorusSmooth.sliceAt`. -/
theorem VectorTorusSmooth.seminorm_sliceAt_le {m n : ℕ} (f : VectorTorusSmooth (m + n) ℂ)
    (α : Fin m → ℕ) (β : Fin n → ℕ) (x : Fin m → ℝ) :
    VectorTorusSmooth.seminorm (normSeminorm ℂ ℂ) continuous_norm β (f.sliceAt α x) ≤
      VectorTorusSmooth.seminorm (normSeminorm ℂ ℂ) continuous_norm (joinFin α β) f := by
  refine (VectorTorusSmooth.seminorm_le_iff (normSeminorm ℂ ℂ) continuous_norm β
    (f.sliceAt α x)).mpr fun y ↦ ?_
  exact VectorTorusSmooth.le_seminorm (normSeminorm ℂ ℂ) continuous_norm (joinFin α β) f
    (joinFin x y)

/-- Helper: uniform continuity of a continuous `ℤᵈ`-periodic function on `ℝᵈ` (reduces to the
compact cube `[-1, 2]ᵈ` by shifting by an integer vector). -/
private theorem uniformContinuous_of_periodic {d : ℕ} {u : (Fin d → ℝ) → ℂ}
    (hu_cont : Continuous u)
    (hu_per : ∀ m : Fin d → ℤ, ∀ x : Fin d → ℝ, u (x + fun i ↦ (m i : ℝ)) = u x) :
    UniformContinuous u := by
  let K : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 2
  have hK_comp : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have huc := hK_comp.uniformContinuousOn_of_continuous hu_cont.continuousOn
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  refine ⟨min δ 1, lt_min hδ_pos one_pos, fun x y hxy ↦ ?_⟩
  have hxy_δ : dist x y < δ := lt_of_lt_of_le hxy (min_le_left _ _)
  have hxy_1 : dist x y < 1 := lt_of_lt_of_le hxy (min_le_right _ _)
  let m : Fin d → ℤ := fun i ↦ -⌊x i⌋
  let x' : Fin d → ℝ := x + fun i ↦ (m i : ℝ)
  let y' : Fin d → ℝ := y + fun i ↦ (m i : ℝ)
  have hx'_bounds : ∀ i, 0 ≤ x' i ∧ x' i ≤ 1 := fun i ↦ by
    simp only [x', m, Pi.add_apply, Int.cast_neg, ← sub_eq_add_neg]
    have hlo : (⌊x i⌋ : ℝ) ≤ x i := Int.floor_le (x i)
    have hhi : x i < (⌊x i⌋ : ℝ) + 1 := Int.lt_floor_add_one (x i)
    exact ⟨by linarith, by linarith⟩
  have hx'_mem : x' ∈ K := by
    intro i _
    have ⟨h0, h1⟩ := hx'_bounds i
    exact ⟨by linarith, by linarith⟩
  have hy'_mem : y' ∈ K := by
    intro i _
    have hxi := hx'_bounds i
    have hdiff : |y' i - x' i| < 1 := by
      have heq : y' i - x' i = y i - x i := by simp [x', y']
      rw [heq, ← Real.dist_eq, dist_comm]
      exact lt_of_le_of_lt (dist_le_pi_dist x y i) hxy_1
    have hlo := neg_lt_of_abs_lt hdiff
    have hhi := lt_of_abs_lt hdiff
    exact ⟨by linarith, by linarith⟩
  have hdist' : dist x' y' < δ := by
    have heq : x' - y' = x - y := by ext i; simp [x', y']
    rw [dist_eq_norm, heq, ← dist_eq_norm]
    exact hxy_δ
  rw [← hu_per m x, ← hu_per m y]
  exact hδ x' hx'_mem y' hy'_mem hdist'

/-- Currying `f : VectorTorusSmooth (m + n) ℂ` to `VectorTorusSmooth m (VectorTorusSmooth n ℂ)`. -/
noncomputable def VectorTorusSmooth.curryFun {m n : ℕ} (f : VectorTorusSmooth (m + n) ℂ) :
    VectorTorusSmooth m (VectorTorusSmooth n ℂ) where
  deriv α x := f.sliceAt α x
  continuous_deriv α := by
    have hws_n := VectorTorusSmooth.withSeminorms_of_withSeminorms (d := n)
      (p := fun _ : Unit ↦ normSeminorm ℂ ℂ) (norm_withSeminorms ℂ ℂ)
    rw [continuous_iff_continuousAt]
    intro x₀
    rw [ContinuousAt, hws_n.tendsto_nhds _ _]
    rintro ⟨⟨⟩, β⟩ ε hε
    have huc := uniformContinuous_of_periodic (f.continuous_deriv (joinFin α β))
      (f.periodic_deriv (joinFin α β))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
    filter_upwards [Metric.ball_mem_nhds x₀ hδ_pos] with x hx
    have hle : VectorTorusSmooth.seminorm (normSeminorm ℂ ℂ) continuous_norm β
        (f.sliceAt α x - f.sliceAt α x₀) ≤ ε / 2 := by
      refine (VectorTorusSmooth.seminorm_le_iff (normSeminorm ℂ ℂ) continuous_norm β _).mpr
        fun y ↦ ?_
      change ‖f.deriv (joinFin α β) (joinFin x y) - f.deriv (joinFin α β) (joinFin x₀ y)‖ ≤ ε / 2
      have hdist : dist (joinFin x y) (joinFin x₀ y) < δ := by
        have hsub : joinFin x y - joinFin x₀ y = joinFin (x - x₀) (0 : Fin n → ℝ) := by
          ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
        rw [dist_eq_norm, hsub, norm_joinFin_eq_max, norm_zero, max_eq_left (norm_nonneg _),
          ← dist_eq_norm]
        exact Metric.mem_ball.mp hx
      have hd := hδ hdist
      rw [dist_eq_norm] at hd
      exact hd.le
    exact lt_of_le_of_lt hle (half_lt_self hε)
  periodic_deriv α k x := by
    refine VectorTorusSmooth.ext_deriv (funext fun β ↦ funext fun y ↦ ?_)
    change f.deriv (joinFin α β) (joinFin (x + fun i ↦ (k i : ℝ)) y) =
      f.deriv (joinFin α β) (joinFin x y)
    have hjoin : joinFin (x + fun i ↦ (k i : ℝ)) y =
        joinFin x y + fun l ↦ ((joinFin k (0 : Fin n → ℤ) l : ℤ) : ℝ) := by
      ext l; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) l <;> simp
    rw [hjoin]
    exact f.periodic_deriv (joinFin α β) (joinFin k 0) (joinFin x y)
  hasPartialDeriv α j x := by
    have hws_n := VectorTorusSmooth.withSeminorms_of_withSeminorms (d := n)
      (p := fun _ : Unit ↦ normSeminorm ℂ ℂ) (norm_withSeminorms ℂ ℂ)
    rw [hasRealPartialDerivAt_iff, hws_n.tendsto_nhds _ _]
    rintro ⟨⟨⟩, β⟩ ε hε
    let α' : Fin m → ℕ := α + Pi.single j 1
    let gFun : (Fin (m + n) → ℝ) → ℂ := f.deriv (joinFin α' β)
    have huc := uniformContinuous_of_periodic (f.continuous_deriv (joinFin α' β))
      (f.periodic_deriv (joinFin α' β))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ_pos),
      self_mem_nhdsWithin] with h hh_ball hh_ne
    have hhδ : |h| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hh_ball
    have hle : VectorTorusSmooth.seminorm (normSeminorm ℂ ℂ) continuous_norm β
        (h⁻¹ • (f.sliceAt α (coordStep x j h) - f.sliceAt α x) - f.sliceAt α' x) ≤ ε / 2 := by
      refine (VectorTorusSmooth.seminorm_le_iff (normSeminorm ℂ ℂ) continuous_norm β _).mpr
        fun y ↦ ?_
      change ‖h⁻¹ • (f.deriv (joinFin α β) (joinFin (coordStep x j h) y) -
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
      have hint_bound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
          ‖gFun (coordStep (joinFin x y) (Fin.castAdd n j) (t * h)) - gFun (joinFin x y)‖ ≤
            ε / 2 := by
        intro t ht
        rw [Set.uIoc_of_le zero_le_one] at ht
        have hdist :
            dist (coordStep (joinFin x y) (Fin.castAdd n j) (t * h)) (joinFin x y) < δ := by
          rw [dist_eq_norm]
          have hle_h :
              ‖coordStep (joinFin x y) (Fin.castAdd n j) (t * h) - joinFin x y‖ ≤ |h| := by
            rw [pi_norm_le_iff_of_nonneg (abs_nonneg h)]
            intro i
            by_cases hi : i = Fin.castAdd n j
            · subst hi
              simp only [Pi.sub_apply, coordStep_self, add_sub_cancel_left,
                Real.norm_eq_abs, abs_mul, abs_of_pos ht.1]
              exact mul_le_of_le_one_left (abs_nonneg h) ht.2
            · simp [hi]
          exact lt_of_le_of_lt hle_h hhδ
        have hd := hδ hdist
        rw [dist_eq_norm] at hd
        exact hd.le
      simpa [sub_zero, abs_one, mul_one] using
        intervalIntegral.norm_integral_le_of_norm_le_const hint_bound
    exact lt_of_le_of_lt hle (half_lt_self hε)

/-- Uncurrying `F : VectorTorusSmooth m (VectorTorusSmooth n ℂ)` to
`VectorTorusSmooth (m + n) ℂ`. -/
noncomputable def VectorTorusSmooth.uncurryFun {m n : ℕ}
    (F : VectorTorusSmooth m (VectorTorusSmooth n ℂ)) : VectorTorusSmooth (m + n) ℂ where
  deriv γ z := (F.deriv (splitFinLeft γ) (splitFinLeft z)).deriv (splitFinRight γ) (splitFinRight z)
  continuous_deriv γ := by
    rw [continuous_iff_continuousAt]
    intro z₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    let α := splitFinLeft γ
    let β := splitFinRight γ
    let x₀ := splitFinLeft z₀
    let y₀ := splitFinRight z₀
    have hcont_F : Continuous (fun x ↦ VectorTorusSmooth.seminorm (normSeminorm ℂ ℂ)
        continuous_norm β (F.deriv α x - F.deriv α x₀)) := by
      have hp_cont : Continuous (VectorTorusSmooth.seminorm (normSeminorm ℂ ℂ) continuous_norm β) :=
        VectorTorusSmooth.withSeminorms.continuous_seminorm (⟨normSeminorm ℂ ℂ, continuous_norm⟩, β)
      exact hp_cont.comp ((F.continuous_deriv α).sub continuous_const)
    have h0_F : VectorTorusSmooth.seminorm (normSeminorm ℂ ℂ) continuous_norm β
        (F.deriv α x₀ - F.deriv α x₀) = 0 := by simp
    have hδ₁_ev : ∀ᶠ x in 𝓝 x₀,
        VectorTorusSmooth.seminorm (normSeminorm ℂ ℂ) continuous_norm β
          (F.deriv α x - F.deriv α x₀) < ε / 2 :=
      (hcont_F.tendsto x₀).eventually (by rw [h0_F]; exact Iio_mem_nhds (half_pos hε))
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp hδ₁_ev
    have hδ₂_ev : ∀ᶠ y in 𝓝 y₀,
        dist ((F.deriv α x₀).deriv β y) ((F.deriv α x₀).deriv β y₀) < ε / 2 :=
      Metric.tendsto_nhds.mp (((F.deriv α x₀).continuous_deriv β).tendsto y₀) (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp hδ₂_ev
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun z hz ↦ ?_⟩
    have hx_dist : dist (splitFinLeft z) x₀ < δ₁ := by
      refine lt_of_le_of_lt ?_ (lt_of_lt_of_le hz (min_le_left _ _))
      rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i; simpa [x₀] using norm_le_pi_norm (z - z₀) (Fin.castAdd n i)
    have hy_dist : dist (splitFinRight z) y₀ < δ₂ := by
      refine lt_of_le_of_lt ?_ (lt_of_lt_of_le hz (min_le_right _ _))
      rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro j; simpa [y₀] using norm_le_pi_norm (z - z₀) (Fin.natAdd m j)
    have h1 : ‖(F.deriv α (splitFinLeft z)).deriv β (splitFinRight z) -
        (F.deriv α x₀).deriv β (splitFinRight z)‖ < ε / 2 :=
      lt_of_le_of_lt (VectorTorusSmooth.le_seminorm (normSeminorm ℂ ℂ) continuous_norm β
        (F.deriv α (splitFinLeft z) - F.deriv α x₀) (splitFinRight z)) (hδ₁ hx_dist)
    have h2 : ‖(F.deriv α x₀).deriv β (splitFinRight z) - (F.deriv α x₀).deriv β y₀‖ < ε / 2 := by
      simpa [dist_eq_norm] using hδ₂ hy_dist
    rw [dist_eq_norm]
    calc ‖(F.deriv α (splitFinLeft z)).deriv β (splitFinRight z) - (F.deriv α x₀).deriv β y₀‖
        = ‖((F.deriv α (splitFinLeft z)).deriv β (splitFinRight z) -
              (F.deriv α x₀).deriv β (splitFinRight z)) +
            ((F.deriv α x₀).deriv β (splitFinRight z) - (F.deriv α x₀).deriv β y₀)‖ := by ring_nf
      _ ≤ ‖(F.deriv α (splitFinLeft z)).deriv β (splitFinRight z) -
              (F.deriv α x₀).deriv β (splitFinRight z)‖ +
            ‖(F.deriv α x₀).deriv β (splitFinRight z) - (F.deriv α x₀).deriv β y₀‖ :=
          norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  periodic_deriv γ k z := by
    have hL : splitFinLeft (z + fun l ↦ (k l : ℝ)) =
        splitFinLeft z + fun i ↦ ((splitFinLeft k i : ℤ) : ℝ) := by ext i; rfl
    have hR : splitFinRight (z + fun l ↦ (k l : ℝ)) =
        splitFinRight z + fun j ↦ ((splitFinRight k j : ℤ) : ℝ) := by ext j; rfl
    rw [hL, hR, F.periodic_deriv (splitFinLeft γ) (splitFinLeft k) (splitFinLeft z)]
    exact (F.deriv (splitFinLeft γ) (splitFinLeft z)).periodic_deriv (splitFinRight γ)
      (splitFinRight k) (splitFinRight z)
  hasPartialDeriv γ k z := by
    let α := splitFinLeft γ
    let β := splitFinRight γ
    let x := splitFinLeft z
    let y := splitFinRight z
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · have hsplit_idx : splitFinLeft (γ + Pi.single (Fin.castAdd n i) 1) = α + Pi.single i 1 ∧
          splitFinRight (γ + Pi.single (Fin.castAdd n i) 1) = β := by
        constructor
        · ext i'; simp [α, Pi.single_apply]
        · ext j'; simp only [splitFinRight_apply, β, Pi.add_apply, Pi.single_apply]
          have hne : Fin.natAdd m j' ≠ Fin.castAdd n i := by
            intro h; have := congr_arg Fin.val h; simp at this; omega
          simp [hne]
      rw [hasRealPartialDerivAt_iff, hsplit_idx.1, hsplit_idx.2]
      have hF := F.hasPartialDeriv α i x
      let ev : VectorTorusSmooth n ℂ →L[ℂ] ℂ :=
        ContinuousLinearMap.mk
          { toFun := fun G ↦ G.deriv β y
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
          (WithSeminorms.continuous_of_isBounded VectorTorusSmooth.withSeminorms
            (norm_withSeminorms ℂ ℂ) _ fun _ ↦ by
            refine ⟨{(⟨normSeminorm ℂ ℂ, continuous_norm⟩, β)}, 1,
              Seminorm.le_def.mpr fun G ↦ ?_⟩
            simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply,
              VectorTorusSmooth.seminormFamily_apply, coe_normSeminorm,
              LinearMap.coe_mk, AddHom.coe_mk]
            exact VectorTorusSmooth.le_seminorm (normSeminorm ℂ ℂ) continuous_norm β G y)
      refine ((ev.continuous.tendsto _).comp hF).congr fun t ↦ ?_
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
      rw [hstep.1, hstep.2, VectorTorusSmooth.deriv_smul_real, VectorTorusSmooth.deriv_sub]
    · have hsplit_idx : splitFinLeft (γ + Pi.single (Fin.natAdd m j) 1) = α ∧
          splitFinRight (γ + Pi.single (Fin.natAdd m j) 1) = β + Pi.single j 1 := by
        constructor
        · ext i'; simp only [splitFinLeft_apply, α, Pi.add_apply, Pi.single_apply]
          have hne : Fin.castAdd n i' ≠ Fin.natAdd m j := by
            intro h; have := congr_arg Fin.val h; simp at this; omega
          simp [hne]
        · ext j'; simp [β, Pi.single_apply]
      rw [hasRealPartialDerivAt_iff, hsplit_idx.1, hsplit_idx.2]
      refine ((F.deriv α x).hasPartialDeriv β j y).congr fun t ↦ ?_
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

/-- **Theorem C.5.1.30(4) for `𝕋ᵐ × 𝕋ⁿ`**: canonical topological `ℂ`-linear isomorphism
`VectorTorusSmooth (m + n) ℂ ≃L[ℂ] VectorTorusSmooth m (VectorTorusSmooth n ℂ)`. -/
noncomputable def VectorTorusSmooth.curryCLE (m n : ℕ) :
    VectorTorusSmooth (m + n) ℂ ≃L[ℂ] VectorTorusSmooth m (VectorTorusSmooth n ℂ) where
  toFun := VectorTorusSmooth.curryFun
  invFun := VectorTorusSmooth.uncurryFun
  map_add' _ _ := VectorTorusSmooth.ext_deriv (funext fun _ ↦ funext fun _ ↦
    VectorTorusSmooth.ext_deriv rfl)
  map_smul' _ _ := VectorTorusSmooth.ext_deriv (funext fun _ ↦ funext fun _ ↦
    VectorTorusSmooth.ext_deriv rfl)
  left_inv f := VectorTorusSmooth.ext_deriv (funext fun γ ↦ funext fun z ↦ by
    change f.deriv (joinFin (splitFinLeft γ) (splitFinRight γ))
        (joinFin (splitFinLeft z) (splitFinRight z)) = f.deriv γ z
    rw [joinFin_splitFin, joinFin_splitFin])
  right_inv F := VectorTorusSmooth.ext_deriv (funext fun α ↦ funext fun x ↦
    VectorTorusSmooth.ext_deriv (funext fun β ↦ funext fun y ↦ by
      change (F.deriv (splitFinLeft (joinFin α β)) (splitFinLeft (joinFin x y))).deriv
          (splitFinRight (joinFin α β)) (splitFinRight (joinFin x y)) = (F.deriv α x).deriv β y
      rw [splitFinLeft_joinFin, splitFinRight_joinFin,
        splitFinLeft_joinFin, splitFinRight_joinFin]))
  continuous_toFun := by
    have hws_src := VectorTorusSmooth.withSeminorms_of_withSeminorms (d := m + n)
      (p := fun _ : Unit ↦ normSeminorm ℂ ℂ) (norm_withSeminorms ℂ ℂ)
    have hws_n := VectorTorusSmooth.withSeminorms_of_withSeminorms (d := n)
      (p := fun _ : Unit ↦ normSeminorm ℂ ℂ) (norm_withSeminorms ℂ ℂ)
    have hws_dst := VectorTorusSmooth.withSeminorms_of_withSeminorms (d := m) hws_n
    let L : VectorTorusSmooth (m + n) ℂ →ₗ[ℂ] VectorTorusSmooth m (VectorTorusSmooth n ℂ) :=
      { toFun := VectorTorusSmooth.curryFun
        map_add' := fun _ _ ↦ VectorTorusSmooth.ext_deriv (funext fun _ ↦ funext fun _ ↦
          VectorTorusSmooth.ext_deriv rfl)
        map_smul' := fun _ _ ↦ VectorTorusSmooth.ext_deriv (funext fun _ ↦ funext fun _ ↦
          VectorTorusSmooth.ext_deriv rfl) }
    refine WithSeminorms.continuous_of_isBounded hws_src hws_dst L fun ⟨⟨⟨⟩, β⟩, α⟩ ↦ ?_
    refine ⟨{(⟨⟩, joinFin α β)}, 1, Seminorm.le_def.mpr fun f ↦ ?_⟩
    simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply]
    refine (VectorTorusSmooth.seminorm_le_iff _ _ α (L f)).mpr fun x ↦ ?_
    exact VectorTorusSmooth.seminorm_sliceAt_le f α β x
  continuous_invFun := by
    have hws_dst := VectorTorusSmooth.withSeminorms_of_withSeminorms (d := m + n)
      (p := fun _ : Unit ↦ normSeminorm ℂ ℂ) (norm_withSeminorms ℂ ℂ)
    have hws_n := VectorTorusSmooth.withSeminorms_of_withSeminorms (d := n)
      (p := fun _ : Unit ↦ normSeminorm ℂ ℂ) (norm_withSeminorms ℂ ℂ)
    have hws_src := VectorTorusSmooth.withSeminorms_of_withSeminorms (d := m) hws_n
    let Linv : VectorTorusSmooth m (VectorTorusSmooth n ℂ) →ₗ[ℂ] VectorTorusSmooth (m + n) ℂ :=
      { toFun := VectorTorusSmooth.uncurryFun
        map_add' := fun _ _ ↦ VectorTorusSmooth.ext_deriv rfl
        map_smul' := fun _ _ ↦ VectorTorusSmooth.ext_deriv rfl }
    refine WithSeminorms.continuous_of_isBounded hws_src hws_dst Linv fun ⟨⟨⟩, γ⟩ ↦ ?_
    refine ⟨{((⟨⟩, splitFinRight γ), splitFinLeft γ)}, 1, Seminorm.le_def.mpr fun F ↦ ?_⟩
    simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply]
    refine (VectorTorusSmooth.seminorm_le_iff _ _ γ (Linv F)).mpr fun z ↦ ?_
    change ‖(F.deriv (splitFinLeft γ) (splitFinLeft z)).deriv (splitFinRight γ)
        (splitFinRight z)‖ ≤ _
    exact (VectorTorusSmooth.le_seminorm (normSeminorm ℂ ℂ) continuous_norm
        (splitFinRight γ) _ _).trans
      (VectorTorusSmooth.le_seminorm _ _ (splitFinLeft γ) F (splitFinLeft z))

@[simp] theorem VectorTorusSmooth.curryCLE_deriv {m n : ℕ} (f : VectorTorusSmooth (m + n) ℂ)
    (α : Fin m → ℕ) (x : Fin m → ℝ) (β : Fin n → ℕ) (y : Fin n → ℝ) :
    ((VectorTorusSmooth.curryCLE m n f).deriv α x).deriv β y =
      f.deriv (joinFin α β) (joinFin x y) := rfl

end VectorTorusSmoothCurry

/-! ### Discrete lattice currying: `𝒮(ℤᵐ⁺ⁿ, ℂ) ≃L[ℂ] 𝒮(ℤᵐ, 𝒮(ℤⁿ, ℂ))` -/

section RapidDecayLatticeCurry

/-- Slice of `f : RapidDecayLattice (m + n) ℂ` at fixed `a : Fin m → ℤ`. -/
noncomputable def RapidDecayLattice.sliceAt {m n : ℕ} (f : RapidDecayLattice (m + n) ℂ)
    (a : Fin m → ℤ) : RapidDecayLattice n ℂ where
  toFun b := f (joinFin a b)
  decay q hq k := by
    obtain ⟨C, hC⟩ := f.decay (normSeminorm ℂ ℂ) continuous_norm k
    refine ⟨q 1 * max C 0, fun b ↦ ?_⟩
    have hq_eq : ∀ w : ℂ, q w = ‖w‖ * q 1 := fun w ↦ by
      have : w = w • (1 : ℂ) := by simp
      conv_lhs => rw [this, map_smul_eq_mul]
    rw [hq_eq]
    have h1 : (1 + ‖b‖) ^ k * ‖f (joinFin a b)‖ ≤ C := by
      have hb : (1 + ‖b‖) ^ k ≤ (1 + ‖joinFin a b‖) ^ k :=
        pow_le_pow_left₀ (by positivity) (one_add_norm_right_le_joinFin a b) k
      exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans (hC (joinFin a b))
    have h2 : (1 + ‖b‖) ^ k * (‖f (joinFin a b)‖ * q 1) =
        q 1 * ((1 + ‖b‖) ^ k * ‖f (joinFin a b)‖) := by ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left (h1.trans (le_max_left C 0)) (apply_nonneg q 1)

theorem RapidDecayLattice.seminorm_sliceAt_le {m n : ℕ} (f : RapidDecayLattice (m + n) ℂ)
    (k₁ k₂ : ℕ) (a : Fin m → ℤ) :
    (1 + ‖a‖) ^ k₁ *
      RapidDecayLattice.seminorm (normSeminorm ℂ ℂ) continuous_norm k₂ (f.sliceAt a) ≤
      RapidDecayLattice.seminorm (normSeminorm ℂ ℂ) continuous_norm (k₁ + k₂) f := by
  have ha_pos : 0 < (1 + ‖a‖) ^ k₁ := by positivity
  rw [mul_comm, ← le_div_iff₀ ha_pos]
  refine (RapidDecayLattice.seminorm_le_iff (normSeminorm ℂ ℂ) continuous_norm k₂
    (f.sliceAt a)).mpr fun b ↦ ?_
  rw [le_div_iff₀ ha_pos]
  have h1 : (1 + ‖b‖) ^ k₂ * (1 + ‖a‖) ^ k₁ ≤ (1 + ‖joinFin a b‖) ^ (k₁ + k₂) := by
    rw [pow_add, mul_comm]
    exact mul_le_mul
      (pow_le_pow_left₀ (by positivity) (one_add_norm_left_le_joinFin a b) k₁)
      (pow_le_pow_left₀ (by positivity) (one_add_norm_right_le_joinFin a b) k₂)
      (by positivity) (by positivity)
  calc (1 + ‖b‖) ^ k₂ * ‖f (joinFin a b)‖ * (1 + ‖a‖) ^ k₁
      = ((1 + ‖b‖) ^ k₂ * (1 + ‖a‖) ^ k₁) * ‖f (joinFin a b)‖ := by ring
    _ ≤ (1 + ‖joinFin a b‖) ^ (k₁ + k₂) * ‖f (joinFin a b)‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ ≤ RapidDecayLattice.seminorm (normSeminorm ℂ ℂ) continuous_norm (k₁ + k₂) f :=
        RapidDecayLattice.le_seminorm (normSeminorm ℂ ℂ) continuous_norm (k₁ + k₂) f (joinFin a b)

/-- Currying `f : RapidDecayLattice (m + n) ℂ` to `RapidDecayLattice m (RapidDecayLattice n ℂ)`. -/
noncomputable def RapidDecayLattice.curryFun {m n : ℕ} (f : RapidDecayLattice (m + n) ℂ) :
    RapidDecayLattice m (RapidDecayLattice n ℂ) where
  toFun a := f.sliceAt a
  decay q hq k := by
    have hws_n := RapidDecayLattice.withSeminorms_of_withSeminorms (d := n)
      (p := fun _ : Unit ↦ normSeminorm ℂ ℂ) (norm_withSeminorms ℂ ℂ)
    obtain ⟨s, C, _, hs⟩ := Seminorm.bound_of_continuous hws_n q hq
    let M : ℝ := (C : ℝ) * ∑ j ∈ s,
      RapidDecayLattice.seminorm (normSeminorm ℂ ℂ) continuous_norm (k + j.2) f
    refine ⟨M, fun a ↦ ?_⟩
    have hq_le : q (f.sliceAt a) ≤
        (C : ℝ) * ∑ j ∈ s,
          RapidDecayLattice.seminorm (normSeminorm ℂ ℂ) continuous_norm j.2 (f.sliceAt a) := by
      refine (hs (f.sliceAt a)).trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
      refine Seminorm.finset_sup_apply_le (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _)
        fun j hj ↦ Finset.single_le_sum
          (f := fun j : Unit × ℕ ↦
            RapidDecayLattice.seminorm (normSeminorm ℂ ℂ) continuous_norm j.2 (f.sliceAt a))
          (fun _ _ ↦ apply_nonneg _ _) hj
    calc (1 + ‖a‖) ^ k * q (f.sliceAt a)
        ≤ (1 + ‖a‖) ^ k * ((C : ℝ) * ∑ j ∈ s,
            RapidDecayLattice.seminorm (normSeminorm ℂ ℂ) continuous_norm j.2 (f.sliceAt a)) :=
          mul_le_mul_of_nonneg_left hq_le (by positivity)
      _ = (C : ℝ) * ∑ j ∈ s, ((1 + ‖a‖) ^ k *
            RapidDecayLattice.seminorm (normSeminorm ℂ ℂ) continuous_norm j.2 (f.sliceAt a)) := by
          rw [mul_left_comm, Finset.mul_sum]
      _ ≤ (C : ℝ) * ∑ j ∈ s,
            RapidDecayLattice.seminorm (normSeminorm ℂ ℂ) continuous_norm (k + j.2) f := by
          gcongr with j _
          exact RapidDecayLattice.seminorm_sliceAt_le f k j.2 a

/-- Uncurrying `F : RapidDecayLattice m (RapidDecayLattice n ℂ)` to
`RapidDecayLattice (m + n) ℂ`. -/
noncomputable def RapidDecayLattice.uncurryFun {m n : ℕ}
    (F : RapidDecayLattice m (RapidDecayLattice n ℂ)) : RapidDecayLattice (m + n) ℂ where
  toFun c := F (splitFinLeft c) (splitFinRight c)
  decay q hq k := by
    let qn := RapidDecayLattice.seminorm (d := n) (normSeminorm ℂ ℂ) continuous_norm k
    have hqn_cont : Continuous qn :=
      RapidDecayLattice.withSeminorms.continuous_seminorm (⟨normSeminorm ℂ ℂ, continuous_norm⟩, k)
    obtain ⟨C, hC⟩ := F.decay qn hqn_cont k
    refine ⟨q 1 * max C 0, fun c ↦ ?_⟩
    have hq_eq : ∀ w : ℂ, q w = ‖w‖ * q 1 := fun w ↦ by
      have : w = w • (1 : ℂ) := by simp
      conv_lhs => rw [this, map_smul_eq_mul]
    rw [hq_eq]
    have hc_pow : (1 + ‖c‖) ^ k ≤ (1 + ‖splitFinLeft c‖) ^ k * (1 + ‖splitFinRight c‖) ^ k := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ k
      simpa [joinFin_splitFin] using one_add_norm_joinFin_le_mul (splitFinLeft c) (splitFinRight c)
    have h1 : (1 + ‖c‖) ^ k * ‖F (splitFinLeft c) (splitFinRight c)‖ ≤ C := by
      calc (1 + ‖c‖) ^ k * ‖F (splitFinLeft c) (splitFinRight c)‖
          ≤ ((1 + ‖splitFinLeft c‖) ^ k * (1 + ‖splitFinRight c‖) ^ k) *
              ‖F (splitFinLeft c) (splitFinRight c)‖ :=
            mul_le_mul_of_nonneg_right hc_pow (norm_nonneg _)
        _ = (1 + ‖splitFinLeft c‖) ^ k *
              ((1 + ‖splitFinRight c‖) ^ k * ‖F (splitFinLeft c) (splitFinRight c)‖) := by ring
        _ ≤ (1 + ‖splitFinLeft c‖) ^ k * qn (F (splitFinLeft c)) :=
            mul_le_mul_of_nonneg_left
              (RapidDecayLattice.le_seminorm (normSeminorm ℂ ℂ) continuous_norm k _ _)
              (by positivity)
        _ ≤ C := hC (splitFinLeft c)
    have h2 : (1 + ‖c‖) ^ k * (‖F (splitFinLeft c) (splitFinRight c)‖ * q 1) =
        q 1 * ((1 + ‖c‖) ^ k * ‖F (splitFinLeft c) (splitFinRight c)‖) := by ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left (h1.trans (le_max_left C 0)) (apply_nonneg q 1)

/-- **Theorem C.5.1.30(4) for `ℤᵐ × ℤⁿ`**: canonical topological `ℂ`-linear isomorphism
`RapidDecayLattice (m + n) ℂ ≃L[ℂ] RapidDecayLattice m (RapidDecayLattice n ℂ)`. -/
noncomputable def RapidDecayLattice.curryCLE (m n : ℕ) :
    RapidDecayLattice (m + n) ℂ ≃L[ℂ] RapidDecayLattice m (RapidDecayLattice n ℂ) where
  toFun := RapidDecayLattice.curryFun
  invFun := RapidDecayLattice.uncurryFun
  map_add' _ _ := RapidDecayLattice.ext fun _ ↦ RapidDecayLattice.ext fun _ ↦ rfl
  map_smul' _ _ := RapidDecayLattice.ext fun _ ↦ RapidDecayLattice.ext fun _ ↦ rfl
  left_inv f := RapidDecayLattice.ext fun c ↦ by
    change f (joinFin (splitFinLeft c) (splitFinRight c)) = f c
    rw [joinFin_splitFin]
  right_inv F := RapidDecayLattice.ext fun a ↦ RapidDecayLattice.ext fun b ↦ by
    change F (splitFinLeft (joinFin a b)) (splitFinRight (joinFin a b)) = F a b
    rw [splitFinLeft_joinFin, splitFinRight_joinFin]
  continuous_toFun := by
    have hws_src := RapidDecayLattice.withSeminorms_of_withSeminorms (d := m + n)
      (p := fun _ : Unit ↦ normSeminorm ℂ ℂ) (norm_withSeminorms ℂ ℂ)
    have hws_n := RapidDecayLattice.withSeminorms_of_withSeminorms (d := n)
      (p := fun _ : Unit ↦ normSeminorm ℂ ℂ) (norm_withSeminorms ℂ ℂ)
    have hws_dst := RapidDecayLattice.withSeminorms_of_withSeminorms (d := m) hws_n
    let L : RapidDecayLattice (m + n) ℂ →ₗ[ℂ] RapidDecayLattice m (RapidDecayLattice n ℂ) :=
      { toFun := RapidDecayLattice.curryFun
        map_add' := fun _ _ ↦ RapidDecayLattice.ext fun _ ↦ RapidDecayLattice.ext fun _ ↦ rfl
        map_smul' := fun _ _ ↦ RapidDecayLattice.ext fun _ ↦ RapidDecayLattice.ext fun _ ↦ rfl }
    refine WithSeminorms.continuous_of_isBounded hws_src hws_dst L fun ⟨⟨⟨⟩, k₂⟩, k₁⟩ ↦ ?_
    refine ⟨{(⟨⟩, k₁ + k₂)}, 1, Seminorm.le_def.mpr fun f ↦ ?_⟩
    simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply]
    refine (RapidDecayLattice.seminorm_le_iff _ _ k₁ (L f)).mpr fun a ↦ ?_
    exact RapidDecayLattice.seminorm_sliceAt_le f k₁ k₂ a
  continuous_invFun := by
    have hws_dst := RapidDecayLattice.withSeminorms_of_withSeminorms (d := m + n)
      (p := fun _ : Unit ↦ normSeminorm ℂ ℂ) (norm_withSeminorms ℂ ℂ)
    have hws_n := RapidDecayLattice.withSeminorms_of_withSeminorms (d := n)
      (p := fun _ : Unit ↦ normSeminorm ℂ ℂ) (norm_withSeminorms ℂ ℂ)
    have hws_src := RapidDecayLattice.withSeminorms_of_withSeminorms (d := m) hws_n
    let Linv : RapidDecayLattice m (RapidDecayLattice n ℂ) →ₗ[ℂ] RapidDecayLattice (m + n) ℂ :=
      { toFun := RapidDecayLattice.uncurryFun
        map_add' := fun _ _ ↦ RapidDecayLattice.ext fun _ ↦ rfl
        map_smul' := fun _ _ ↦ RapidDecayLattice.ext fun _ ↦ rfl }
    refine WithSeminorms.continuous_of_isBounded hws_src hws_dst Linv fun ⟨⟨⟩, k⟩ ↦ ?_
    refine ⟨{((⟨⟩, k), k)}, 1, Seminorm.le_def.mpr fun F ↦ ?_⟩
    simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply]
    refine (RapidDecayLattice.seminorm_le_iff _ _ k (Linv F)).mpr fun c ↦ ?_
    change (1 + ‖c‖) ^ k * ‖F (splitFinLeft c) (splitFinRight c)‖ ≤ _
    have hc_pow : (1 + ‖c‖) ^ k ≤ (1 + ‖splitFinLeft c‖) ^ k * (1 + ‖splitFinRight c‖) ^ k := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ k
      simpa [joinFin_splitFin] using one_add_norm_joinFin_le_mul (splitFinLeft c) (splitFinRight c)
    calc (1 + ‖c‖) ^ k * ‖F (splitFinLeft c) (splitFinRight c)‖
        ≤ ((1 + ‖splitFinLeft c‖) ^ k * (1 + ‖splitFinRight c‖) ^ k) *
            ‖F (splitFinLeft c) (splitFinRight c)‖ :=
          mul_le_mul_of_nonneg_right hc_pow (norm_nonneg _)
      _ = (1 + ‖splitFinLeft c‖) ^ k *
            ((1 + ‖splitFinRight c‖) ^ k * ‖F (splitFinLeft c) (splitFinRight c)‖) := by ring
      _ ≤ (1 + ‖splitFinLeft c‖) ^ k *
            RapidDecayLattice.seminorm (normSeminorm ℂ ℂ) continuous_norm k (F (splitFinLeft c)) :=
          mul_le_mul_of_nonneg_left
            (RapidDecayLattice.le_seminorm (normSeminorm ℂ ℂ) continuous_norm k _ _) (by positivity)
      _ ≤ _ := RapidDecayLattice.le_seminorm _ _ k F (splitFinLeft c)

@[simp] theorem RapidDecayLattice.curryCLE_apply {m n : ℕ} (f : RapidDecayLattice (m + n) ℂ)
    (a : Fin m → ℤ) (b : Fin n → ℤ) :
    RapidDecayLattice.curryCLE m n f a b = f (joinFin a b) := rfl

end RapidDecayLatticeCurry

end LocallyConvex
