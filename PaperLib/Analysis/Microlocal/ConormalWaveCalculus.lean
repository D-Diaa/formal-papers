/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Microlocal.ConormalDistribution
public import PaperLib.Analysis.Wave.SemilinearWellPosedness

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Sobolev.Wkp.SmoothMultiplication
import Mathlib.Tactic.Push

/-!
# Transversal Conormal Geometry, Forward Null Cones, and Oscillatory Pairing

This module extends `PaperLib.Analysis.Microlocal.ConormalDistribution` and
`PaperLib.Analysis.Wave.SemilinearWellPosedness` with transversal conormal geometry,
forward light-cone submanifold charts, Sobolev-to-distribution oscillatory pairing estimates,
and critical-order sharpness lemmas:

1. **Transversal Clean Submanifolds and Paired Bi-Order Matching (standard Lean axioms only)**:
   `PaperLib.Microlocal.AreTransversalSubmanifolds`, symmetry, conormal-sum inclusion into
   `PaperLib.Microlocal.conormalBundleOn Ω (Y₁ ∩ Y₂)`, exact matching of Melrose–Uhlmann paired
   bi-orders `pairedSymbolOrders (r₁ + r₂ - n) (n - r₁) (n - r₂) m₁ (m₂ + n / 4)` with
   `(conormalSymbolOrder r₁ (n - r₁) m₁, conormalSymbolOrder r₂ (n - r₂) m₂)`, orthogonal
   hyperplane base case, self-intersection non-transversality, and constant-symbol sharpness
   excluding `l = -1 / 2` on `ℝ²`.
2. **Spacetime Open Cylinders, Forward Null Cone Submanifold, and Interior Morrey / `L²` Pairing
   Bounds (standard Lean axioms only)**:
   `PaperLib.Microlocal.slabOpens`, `PaperLib.Microlocal.obsCylinderOpens`,
   `PaperLib.Microlocal.innerObsCylinderOpens`, `PaperLib.Microlocal.forwardConeAmbientOpens`,
   `PaperLib.Microlocal.forwardNullConeSet` with standard Lean axioms smooth straightening chart
   (`PaperLib.Microlocal.isCleanSubmanifold_forwardNullConeSet`) and null-ray conormal membership
   (`PaperLib.Microlocal.mem_conormalBundleOn_forwardNullConeSet`), distributional lift
   `PaperLib.Microlocal.SpacetimeSobolev.toComplexDist`, interior spatial-ball Morrey `L^∞`
   estimate `PaperLib.Microlocal.exists_interior_morrey_bound_spatialBallOpens`, `L^∞ × L¹` and
   `L² × L²` oscillatory pairing bounds, and the dispersion phase-shift limit
   `PaperLib.Microlocal.tendsto_dispersion_phase_shift_half` alongside the `H^s(Spacetime3)`
   critical-order divergence
   `PaperLib.Microlocal.not_integrableOn_spacetime_conic_hs_at_critical`.

## Main declarations

* `PaperLib.Microlocal.AreTransversalSubmanifolds`,
  `PaperLib.Microlocal.add_mem_conormalBundleOn_inter`,
  `PaperLib.Microlocal.pairedSymbolOrders_transversal`,
  `PaperLib.Microlocal.areTransversalSubmanifolds_orthogonal_hyperplanes`,
  `PaperLib.Microlocal.not_areTransversalSubmanifolds_self`,
  `PaperLib.Microlocal.isPairedConormalAmplitude_const_half`,
  `PaperLib.Microlocal.not_isPairedConormalAmplitude_const_neg_half`
* `PaperLib.Microlocal.slabOpens`, `PaperLib.Microlocal.obsCylinderOpens`,
  `PaperLib.Microlocal.innerObsCylinderOpens`, `PaperLib.Microlocal.forwardConeAmbientOpens`,
  `PaperLib.Microlocal.forwardNullConeSet`, `PaperLib.Microlocal.finrank_spacetime3`,
  `PaperLib.Microlocal.isCleanSubmanifold_forwardNullConeSet`,
  `PaperLib.Microlocal.mem_conormalBundleOn_forwardNullConeSet`
* `PaperLib.Microlocal.SpacetimeSobolev.toComplexDist`,
  `PaperLib.Microlocal.exists_interior_morrey_bound_spatialBallOpens`,
  `PaperLib.Microlocal.norm_complexPairing_toComplexDist_phaseCutoff_le_of_tsupport`,
  `PaperLib.Microlocal.norm_sq_complexPairing_toComplexDist_phaseCutoff_le`,
  `PaperLib.Microlocal.tendsto_dispersion_phase_shift_half`,
  `PaperLib.Microlocal.not_integrableOn_spacetime_conic_hs_at_critical`

## References

* R. B. Melrose and G. A. Uhlmann, *Lagrangian Intersection and the Cauchy Problem*, Comm. Pure
  Appl. Math. **32** (1979), no. 4, 483–519, doi:10.1002/cpa.3160320403.
* A. Greenleaf and G. Uhlmann, *Recovering singularities of a potential from singularities of
  scattering data*, Comm. Math. Phys. **157** (1993), no. 3, 549–572, doi:10.1007/BF02096882.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer (2007),
  §18.2, doi:10.1007/978-3-540-49938-1.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TopologicalSpace TestFunction Distribution WithLp
open scoped ContDiff Distributions InnerProductSpace Pointwise Topology

namespace PaperLib.Microlocal

/-! ### 1. Transversal Clean Submanifolds and Paired Bi-Order Matching (standard Lean axioms only)
-/

section TransversalSubmanifolds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two clean submanifolds `Y₁, Y₂` of dimensions `r₁, r₂` in `Ω ⊆ E` intersect **transversally**
when `dim E ≤ r₁ + r₂`, `Y₁ ∩ Y₂` is a clean `(r₁ + r₂ - dim E)`-dimensional submanifold of `Ω`,
and no nonzero conormal covectors `(y, ξ₁) ∈ N^*_Ω Y₁` and `(y, ξ₂) ∈ N^*_Ω Y₂` at a common point
`y ∈ Ω ∩ (Y₁ ∩ Y₂)` sum to zero. -/
@[expose] def AreTransversalSubmanifolds (Ω : Opens E) (Y₁ Y₂ : Set E) (r₁ r₂ : ℕ) : Prop :=
  IsCleanSubmanifold Ω Y₁ r₁ ∧
  IsCleanSubmanifold Ω Y₂ r₂ ∧
  Module.finrank ℝ E ≤ r₁ + r₂ ∧
  IsCleanSubmanifold Ω (Y₁ ∩ Y₂) (r₁ + r₂ - Module.finrank ℝ E) ∧
  ∀ y ∈ (Ω : Set E) ∩ (Y₁ ∩ Y₂), ∀ ξ₁ ξ₂ : E,
    (y, ξ₁) ∈ conormalBundleOn Ω Y₁ → (y, ξ₂) ∈ conormalBundleOn Ω Y₂ → ξ₁ + ξ₂ ≠ 0

theorem areTransversalSubmanifolds_def (Ω : Opens E) (Y₁ Y₂ : Set E) (r₁ r₂ : ℕ) :
    AreTransversalSubmanifolds Ω Y₁ Y₂ r₁ r₂ =
      (IsCleanSubmanifold Ω Y₁ r₁ ∧
      IsCleanSubmanifold Ω Y₂ r₂ ∧
      Module.finrank ℝ E ≤ r₁ + r₂ ∧
      IsCleanSubmanifold Ω (Y₁ ∩ Y₂) (r₁ + r₂ - Module.finrank ℝ E) ∧
      ∀ y ∈ (Ω : Set E) ∩ (Y₁ ∩ Y₂), ∀ ξ₁ ξ₂ : E,
        (y, ξ₁) ∈ conormalBundleOn Ω Y₁ → (y, ξ₂) ∈ conormalBundleOn Ω Y₂ → ξ₁ + ξ₂ ≠ 0) := rfl

/-- Symmetry of `AreTransversalSubmanifolds` in `(Y₁, r₁)` and `(Y₂, r₂)`. -/
theorem AreTransversalSubmanifolds.symm {Ω : Opens E} {Y₁ Y₂ : Set E} {r₁ r₂ : ℕ}
    (h : AreTransversalSubmanifolds Ω Y₁ Y₂ r₁ r₂) :
    AreTransversalSubmanifolds Ω Y₂ Y₁ r₂ r₁ := by
  rcases h with ⟨h₁, h₂, hdim, hinter, hsum⟩
  refine ⟨h₂, h₁, by omega, ?_, fun y hy ξ₂ ξ₁ hξ₂ hξ₁ ↦ ?_⟩
  · rwa [inter_comm, Nat.add_comm r₂ r₁]
  · rw [add_comm]
    exact hsum y ⟨hy.1, hy.2.2, hy.2.1⟩ ξ₁ ξ₂ hξ₁ hξ₂

/-- Non-canceling sums of conormal covectors to `Y₁` and `Y₂` at `y ∈ Ω ∩ (Y₁ ∩ Y₂)` lie in the
punctured conormal bundle `conormalBundleOn Ω (Y₁ ∩ Y₂)`. -/
theorem add_mem_conormalBundleOn_inter {Ω : Opens E} {Y₁ Y₂ : Set E} {y ξ₁ ξ₂ : E}
    (h₁ : (y, ξ₁) ∈ conormalBundleOn Ω Y₁) (h₂ : (y, ξ₂) ∈ conormalBundleOn Ω Y₂)
    (hne : ξ₁ + ξ₂ ≠ 0) :
    (y, ξ₁ + ξ₂) ∈ conormalBundleOn Ω (Y₁ ∩ Y₂) := by
  refine ⟨⟨h₁.1.1, h₁.1.2, h₂.1.2⟩, hne, fun γ hγ hγ0 hγY ↦ ?_⟩
  have hY₁ : ∀ᶠ t in 𝓝 0, γ t ∈ Y₁ := hγY.mono fun _ ht ↦ ht.1
  have hY₂ : ∀ᶠ t in 𝓝 0, γ t ∈ Y₂ := hγY.mono fun _ ht ↦ ht.2
  rw [inner_add_left, h₁.2.2 γ hγ hγ0 hY₁, h₂.2.2 γ hγ hγ0 hY₂, add_zero]

/-- Exact bi-order matching for Greenleaf–Uhlmann transversal products: for `r₁, r₂ ≤ n` and
`n ≤ r₁ + r₂`, Melrose–Uhlmann's paired symbol orders at `(p, l) = (m₁, m₂ + n / 4)` equal the pair
of single-submanifold conormal symbol orders `(M₁, M₂)`. -/
@[simp, grind =]
theorem pairedSymbolOrders_transversal {n r₁ r₂ : ℕ} (hr₁ : r₁ ≤ n) (hr₂ : r₂ ≤ n)
    (hsum : n ≤ r₁ + r₂) (m₁ m₂ : ℝ) :
    pairedSymbolOrders (r₁ + r₂ - n) (n - r₁) (n - r₂) m₁ (m₂ + (n : ℝ) / 4) =
      (conormalSymbolOrder r₁ (n - r₁) m₁, conormalSymbolOrder r₂ (n - r₂) m₂) := by
  rw [pairedSymbolOrders_def, conormalSymbolOrder_def, conormalSymbolOrder_def]
  have hd : ((r₁ + r₂ - n : ℕ) : ℝ) = (r₁ : ℝ) + (r₂ : ℝ) - (n : ℝ) := by
    rw [Nat.cast_sub hsum, Nat.cast_add]
  have hk₁ : ((n - r₁ : ℕ) : ℝ) = (n : ℝ) - (r₁ : ℝ) := Nat.cast_sub hr₁
  have hk₂ : ((n - r₂ : ℕ) : ℝ) = (n : ℝ) - (r₂ : ℝ) := Nat.cast_sub hr₂
  refine Prod.ext ?_ ?_
  · dsimp only; rw [hk₁, hk₂, hd]; ring
  · dsimp only; rw [hk₂]; ring

/-- **Self-intersection sharpness**: no submanifold `Y` possessing a point `(y, ξ)` in
`conormalBundleOn Ω Y` can intersect itself transversally. -/
theorem not_areTransversalSubmanifolds_self {Ω : Opens E} {Y : Set E} {r : ℕ} {y ξ : E}
    (h : (y, ξ) ∈ conormalBundleOn Ω Y) :
    ¬ AreTransversalSubmanifolds Ω Y Y r r := by
  intro htr
  have hneg : (y, -ξ) ∈ conormalBundleOn Ω Y := by
    simpa using smul_mem_conormalBundleOn h (neg_ne_zero.mpr one_ne_zero)
  exact htr.2.2.2.2 y ⟨h.1.1, h.1.2, h.1.2⟩ ξ (-ξ) h hneg (add_neg_cancel ξ)

/-- **Orthogonal hyperplane base case**: in any finite-dimensional real inner product space `E` of
dimension `n ≥ 2`, the orthogonal complements `(ℝ ∙ u₁)ᗮ` and `(ℝ ∙ u₂)ᗮ` of two orthonormal
vectors `u₁, u₂ : E` form transversal clean `(n - 1)`-dimensional submanifolds of `Ω`. -/
theorem areTransversalSubmanifolds_orthogonal_hyperplanes [FiniteDimensional ℝ E] (Ω : Opens E)
    {u₁ u₂ : E} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (horth : ⟪u₁, u₂⟫_ℝ = 0) :
    AreTransversalSubmanifolds Ω (((ℝ ∙ u₁)ᗮ : Submodule ℝ E) : Set E)
      (((ℝ ∙ u₂)ᗮ : Submodule ℝ E) : Set E)
      (Module.finrank ℝ E - 1) (Module.finrank ℝ E - 1) := by
  let n := Module.finrank ℝ E
  let S₁ : Submodule ℝ E := ℝ ∙ u₁
  let S₂ : Submodule ℝ E := ℝ ∙ u₂
  have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ by simp [h0] at hu₁
  have hu₂_ne : u₂ ≠ 0 := fun h0 ↦ by simp [h0] at hu₂
  have hfin₁ : Module.finrank ℝ S₁ = 1 := finrank_span_singleton hu₁_ne
  have hfin₂ : Module.finrank ℝ S₂ = 1 := finrank_span_singleton hu₂_ne
  have horth₁ : Module.finrank ℝ S₁ᗮ = n - 1 := by
    have := Submodule.finrank_add_finrank_orthogonal S₁; omega
  have horth₂ : Module.finrank ℝ S₂ᗮ = n - 1 := by
    have := Submodule.finrank_add_finrank_orthogonal S₂; omega
  have hdisj : Disjoint S₁ S₂ := by
    rw [Submodule.disjoint_def]
    intro x hx₁ hx₂
    obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hx₁
    obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp hx₂
    have h0 : ⟪c₁ • u₁, u₁⟫_ℝ = ⟪c₂ • u₂, u₁⟫_ℝ := by rw [hc₂]
    rw [inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hu₁, one_pow, mul_one, real_inner_comm u₁ u₂, horth,
      mul_zero] at h0
    rw [h0, zero_smul]
  have hfin_sup : Module.finrank ℝ (S₁ ⊔ S₂ : Submodule ℝ E) = 2 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq S₁ S₂
    rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, hfin₁, hfin₂] at h
    exact h
  have hn_ge_two : 2 ≤ n := by
    dsimp [n]
    linarith [Submodule.finrank_le (S₁ ⊔ S₂ : Submodule ℝ E)]
  have hinter_eq : ((S₁ᗮ : Submodule ℝ E) : Set E) ∩ ((S₂ᗮ : Submodule ℝ E) : Set E) =
      (((S₁ ⊔ S₂)ᗮ : Submodule ℝ E) : Set E) := by
    ext x
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Submodule.mem_orthogonal]
    refine ⟨fun ⟨h₁, h₂⟩ z hz ↦ ?_, fun h ↦
      ⟨fun z hz ↦ h z (Submodule.mem_sup_left hz), fun z hz ↦ h z (Submodule.mem_sup_right hz)⟩⟩
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hz
    rw [inner_add_left, h₁ y₁ hy₁, h₂ y₂ hy₂, add_zero]
  have horth_sup : Module.finrank ℝ (S₁ ⊔ S₂)ᗮ = (n - 1) + (n - 1) - n := by
    have := Submodule.finrank_add_finrank_orthogonal (S₁ ⊔ S₂); omega
  refine ⟨horth₁ ▸ isCleanSubmanifold_submodule Ω S₁ᗮ,
    horth₂ ▸ isCleanSubmanifold_submodule Ω S₂ᗮ, by omega,
    by rw [hinter_eq, ← horth_sup]; exact isCleanSubmanifold_submodule Ω (S₁ ⊔ S₂)ᗮ,
    fun y _ ξ₁ ξ₂ hξ₁ hξ₂ hsum0 ↦ ?_⟩
  rw [conormalBundleOn_submodule] at hξ₁ hξ₂
  have h₁ : ξ₁ ∈ S₁ := by simpa [S₁.orthogonal_orthogonal] using hξ₁.2.1
  have h₂ : ξ₂ ∈ S₂ := by simpa [S₂.orthogonal_orthogonal] using hξ₂.2.1
  obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp h₁
  obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp h₂
  have hc₁_ne : c₁ ≠ 0 := fun hc0 ↦ hξ₁.2.2 (by simp [hc0])
  have hinner := congrArg (fun w ↦ ⟪w, u₁⟫_ℝ) hsum0
  rw [inner_zero_left, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu₁, one_pow, mul_one,
    real_inner_comm u₁ u₂, horth, mul_zero, add_zero] at hinner
  exact hc₁_ne hinner

/-- Constant amplitude `(x''', ξ'', ξ') ↦ c` on `ℝ^0 × ℝ^1 × ℝ^1` belongs to
`IsPairedConormalAmplitude 0 1 1 0 (1 / 2)` (matching `l = m₂ + 2 / 4 = 1 / 2` for `m₂ = 0`). -/
theorem isPairedConormalAmplitude_const_half (c : ℂ) :
    IsPairedConormalAmplitude 0 1 1 0 (1 / 2)
      (fun _ : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1) ×
        EuclideanSpace ℝ (Fin 1) ↦ c) := by
  refine ⟨contDiff_const, fun _ _ α β γ ↦ ⟨‖c‖, norm_nonneg c, fun _ _ _ _ _ _ _ ↦ ?_⟩⟩
  rcases Nat.eq_zero_or_pos ((α + β) + γ) with h0 | hpos
  · have hαβ : α + β = 0 := Nat.eq_zero_of_add_eq_zero_right h0
    have hα : α = 0 := Nat.eq_zero_of_add_eq_zero_right hαβ
    have hβ : β = 0 := Nat.eq_zero_of_add_eq_zero_left hαβ
    have hγ : γ = 0 := Nat.eq_zero_of_add_eq_zero_left h0
    subst hα; subst hβ; subst hγ
    have hp : pairedSymbolOrders 0 1 1 0 (1 / 2) = (0, 0) := by
      rw [pairedSymbolOrders_def]; ext <;> norm_num
    rw [hp]; simp [iteratedFDeriv_zero_apply]
  · rw [iteratedFDeriv_const_of_ne hpos.ne']
    simp only [Pi.zero_apply, zero_apply, norm_zero]; positivity

/-- **Paired bi-order sharpness (`l = -1 / 2` vs `l = 1 / 2`)**: no nonzero constant `c ≠ 0` on
`ℝ^0 × ℝ^1 × ℝ^1` (nor even along the cone `‖ξ''‖ = ‖ξ'‖`) belongs to the prototype class
`IsPairedConormalAmplitude 0 1 1 0 (-1 / 2)`. -/
theorem not_isPairedConormalAmplitude_const_neg_half {c : ℂ} (hc : c ≠ 0) :
    ¬ IsPairedConormalAmplitude 0 1 1 0 (-1 / 2)
      (fun _ : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1) ×
        EuclideanSpace ℝ (Fin 1) ↦ c) := by
  intro hb
  obtain ⟨C, hC, hbound⟩ := hb.2 {0} isCompact_singleton 0 0 0
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.2 hc
  let R : ℝ := 2 * (C + 1) / ‖c‖
  have hR_pos : 0 < R := div_pos (by linarith) hc_pos
  let ξ : EuclideanSpace ℝ (Fin 1) := R • EuclideanSpace.single 0 1
  have hξ_norm : ‖ξ‖ = R := by simp [ξ, norm_smul, Real.norm_of_nonneg hR_pos.le]
  have hval := hbound 0 rfl ξ ξ Fin.elim0 Fin.elim0 Fin.elim0
  have hp : pairedSymbolOrders 0 1 1 0 (-1 / 2) = (0, -1) := by
    rw [pairedSymbolOrders_def]; ext <;> norm_num
  rw [hp] at hval
  simp only [Nat.add_zero, iteratedFDeriv_zero_apply, CharP.cast_eq_zero, sub_zero, zero_div,
    Real.rpow_zero, mul_one, Finset.univ_eq_empty, Finset.prod_empty] at hval
  have hbase_pos : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  have hrpow_le : (1 + ‖ξ‖ ^ 2) ^ ((-1 : ℝ) / 2) ≤ R⁻¹ := by
    rw [show (-1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hbase_pos.le,
      inv_le_inv₀ (Real.rpow_pos_of_pos hbase_pos _) hR_pos, ← Real.sqrt_eq_rpow]
    calc R = Real.sqrt (R ^ 2) := (Real.sqrt_sq hR_pos.le).symm
      _ ≤ Real.sqrt (1 + ‖ξ‖ ^ 2) := Real.sqrt_le_sqrt (by rw [hξ_norm]; linarith)
  have hlt : C * (1 + ‖ξ‖ ^ 2) ^ ((-1 : ℝ) / 2) < ‖c‖ := by
    calc C * (1 + ‖ξ‖ ^ 2) ^ ((-1 : ℝ) / 2)
        ≤ (C + 1) * R⁻¹ := mul_le_mul (by linarith) hrpow_le (by positivity) (by positivity)
      _ = ‖c‖ / 2 := by dsimp [R]; field_simp
      _ < ‖c‖ := half_lt_self hc_pos
  exact hlt.not_ge hval

end TransversalSubmanifolds

/-! ### 2. Forward Null Cone Submanifold, Spacetime Sobolev Distributional Pairing, and
Sharpness Lemmas -/

section SpacetimeMicrolocalCarriers

open TauCeti

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The open spacetime time-slab `(0, T) × ℝ³` as an `Opens Spacetime3`. -/
def slabOpens (T : ℝ) : Opens Spacetime3 where
  carrier := {p : Spacetime3 | 0 < p.snd ∧ p.snd < T}
  is_open' :=
    (isOpen_lt continuous_const (WithLp.sndL 2 ℝ E3 ℝ).continuous).inter
      (isOpen_lt (WithLp.sndL 2 ℝ E3 ℝ).continuous continuous_const)

@[simp, grind =]
theorem coe_slabOpens (T : ℝ) :
    (slabOpens T : Set Spacetime3) = {p : Spacetime3 | 0 < p.snd ∧ p.snd < T} := (rfl)

/-- The open observation cylinder `obsCylinder T ρ` as an `Opens Spacetime3`. -/
def obsCylinderOpens (T ρ : ℝ) : Opens Spacetime3 where
  carrier := obsCylinder T ρ
  is_open' := by
    rw [obsCylinder_def]
    exact (isOpen_lt continuous_const (WithLp.sndL 2 ℝ E3 ℝ).continuous).inter
      ((isOpen_lt (WithLp.sndL 2 ℝ E3 ℝ).continuous continuous_const).inter
        (isOpen_lt (WithLp.fstL 2 ℝ E3 ℝ).continuous.norm continuous_const))

@[simp, grind =]
theorem coe_obsCylinderOpens (T ρ : ℝ) :
    (obsCylinderOpens T ρ : Set Spacetime3) = obsCylinder T ρ := (rfl)

/-- The shrunk open observation cylinder `innerObsCylinder T t₁ ρ₁` as an `Opens Spacetime3`. -/
def innerObsCylinderOpens (T t₁ ρ₁ : ℝ) : Opens Spacetime3 where
  carrier := innerObsCylinder T t₁ ρ₁
  is_open' := by
    rw [innerObsCylinder_def]
    exact (isOpen_lt continuous_const (WithLp.sndL 2 ℝ E3 ℝ).continuous).inter
      ((isOpen_lt (WithLp.sndL 2 ℝ E3 ℝ).continuous continuous_const).inter
        (isOpen_lt (WithLp.fstL 2 ℝ E3 ℝ).continuous.norm continuous_const))

@[simp, grind =]
theorem coe_innerObsCylinderOpens (T t₁ ρ₁ : ℝ) :
    (innerObsCylinderOpens T t₁ ρ₁ : Set Spacetime3) = innerObsCylinder T t₁ ρ₁ := (rfl)

/-- Open punctured future slab
`{p : Spacetime3 | max 0 x₀.snd < p.snd ∧ p.snd < T ∧ p.fst ≠ x₀.fst}` away from the spatial axis
of the cone vertex `x₀`. -/
def forwardConeAmbientOpens (T : ℝ) (x₀ : Spacetime3) : Opens Spacetime3 where
  carrier := {p : Spacetime3 | max 0 x₀.snd < p.snd ∧ p.snd < T ∧ p.fst ≠ x₀.fst}
  is_open' :=
    (isOpen_lt continuous_const (WithLp.sndL 2 ℝ E3 ℝ).continuous).inter
      ((isOpen_lt (WithLp.sndL 2 ℝ E3 ℝ).continuous continuous_const).inter
        (isOpen_ne_fun (WithLp.fstL 2 ℝ E3 ℝ).continuous continuous_const))

@[simp, grind =]
theorem coe_forwardConeAmbientOpens (T : ℝ) (x₀ : Spacetime3) :
    (forwardConeAmbientOpens T x₀ : Set Spacetime3) =
      {p : Spacetime3 | max 0 x₀.snd < p.snd ∧ p.snd < T ∧ p.fst ≠ x₀.fst} := (rfl)

/-- The forward Minkowski light cone
`{p : Spacetime3 | x₀.snd < p.snd ∧ ‖p.fst - x₀.fst‖ = p.snd - x₀.snd}` emanating from
`x₀ : Spacetime3`. -/
@[expose] def forwardNullConeSet (x₀ : Spacetime3) : Set Spacetime3 :=
  {p : Spacetime3 | x₀.snd < p.snd ∧ ‖p.fst - x₀.fst‖ = p.snd - x₀.snd}

theorem forwardNullConeSet_def (x₀ : Spacetime3) :
    forwardNullConeSet x₀ =
      {p : Spacetime3 | x₀.snd < p.snd ∧ ‖p.fst - x₀.fst‖ = p.snd - x₀.snd} := (rfl)

/-- Dimension of `Spacetime3` over `ℝ` is `4`. -/
@[simp, grind =]
theorem finrank_spacetime3 : Module.finrank ℝ Spacetime3 = 4 := by
  rw [show Module.finrank ℝ Spacetime3 =
      Module.finrank ℝ (E3 × ℝ) from
      (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).toLinearEquiv.finrank_eq]
  simp

/-- Away from its vertex (`forwardConeAmbientOpens T x₀`), the forward light cone
`forwardNullConeSet x₀` is a clean `3`-dimensional smooth hypersurface. -/
theorem isCleanSubmanifold_forwardNullConeSet (T : ℝ) (x₀ : Spacetime3) :
    IsCleanSubmanifold (forwardConeAmbientOpens T x₀) (forwardNullConeSet x₀) 3 := by
  let Ω := forwardConeAmbientOpens T x₀
  have hdim_le : 3 ≤ Module.finrank ℝ Spacetime3 := by simp
  have hsub_dim : Module.finrank ℝ Spacetime3 - 3 = 1 := by simp
  have hdiff_open : IsOpen ((Ω : Set Spacetime3) \ forwardNullConeSet x₀) := by
    have heq : (Ω : Set Spacetime3) \ forwardNullConeSet x₀ =
        (Ω : Set Spacetime3) ∩
          {p : Spacetime3 | ‖p.fst - x₀.fst‖ ≠ p.snd - x₀.snd} := by
      ext p
      change (p ∈ (Ω : Set Spacetime3) ∧ p ∉ forwardNullConeSet x₀) ↔
        p ∈ (Ω : Set Spacetime3) ∧ ‖p.fst - x₀.fst‖ ≠ p.snd - x₀.snd
      rw [coe_forwardConeAmbientOpens, forwardNullConeSet_def]
      refine ⟨fun ⟨hp, hnot⟩ ↦ ⟨hp, fun heq ↦ hnot ⟨(le_max_right 0 x₀.snd).trans_lt hp.1, heq⟩⟩,
        fun ⟨hp, hne⟩ ↦ ⟨hp, fun hc ↦ hne hc.2⟩⟩
    rw [heq]
    exact Ω.isOpen.inter (isOpen_ne_fun
      ((WithLp.fstL 2 ℝ E3 ℝ).continuous.sub continuous_const).norm
      ((WithLp.sndL 2 ℝ E3 ℝ).continuous.sub continuous_const))
  refine ⟨hdim_le, hdiff_open, fun x hx ↦ ?_⟩
  rw [hsub_dim]
  let U : Set Spacetime3 := (Ω : Set Spacetime3)
  let singL : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      ((WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ (1 : ℝ))
  have hsingL_ofLp : ∀ (c : ℝ) (i : Fin 1), (singL c).ofLp i = c := fun c i ↦ by
    change (c • ((WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ (1 : ℝ))).ofLp i = c
    simp
  let κ : Spacetime3 → E3 × EuclideanSpace ℝ (Fin 1) := fun p ↦
    (p.fst - x₀.fst, singL (‖p.fst - x₀.fst‖ - (p.snd - x₀.snd)))
  let κ_inv : E3 × EuclideanSpace ℝ (Fin 1) → Spacetime3 := fun q ↦
    mkSpacetime (x₀.snd + ‖q.1‖ - q.2.ofLp 0) (x₀.fst + q.1)
  let W_nz : Set (E3 × EuclideanSpace ℝ (Fin 1)) := {q | q.1 ≠ 0}
  have hW_open : IsOpen W_nz := isOpen_ne_fun continuous_fst continuous_const
  have hκ_sm : ContDiffOn ℝ ∞ κ U := by
    intro p hp
    have hp_ne : p.fst - x₀.fst ≠ 0 := sub_ne_zero.mpr hp.2.2
    have h1 : ContDiffAt ℝ ∞ (fun y : Spacetime3 ↦ y.fst - x₀.fst) p :=
      (WithLp.fstL 2 ℝ E3 ℝ).contDiff.contDiffAt.sub contDiffAt_const
    have hnorm : ContDiffAt ℝ ∞ (fun y : Spacetime3 ↦ ‖y.fst - x₀.fst‖) p :=
      (contDiffAt_norm ℝ hp_ne).comp p h1
    have h2 : ContDiffAt ℝ ∞
        (fun y : Spacetime3 ↦ singL (‖y.fst - x₀.fst‖ - (y.snd - x₀.snd))) p :=
      singL.contDiff.contDiffAt.comp p
        (hnorm.sub ((WithLp.sndL 2 ℝ E3 ℝ).contDiff.contDiffAt.sub contDiffAt_const))
    exact (h1.prodMk h2).contDiffWithinAt
  have hκinv_sm_W : ContDiffOn ℝ ∞ κ_inv W_nz := by
    intro q hq
    have hq_ne : q.1 ≠ 0 := hq
    have hnorm : ContDiffAt ℝ ∞ (fun z : E3 × EuclideanSpace ℝ (Fin 1) ↦ ‖z.1‖) q :=
      (contDiffAt_norm ℝ hq_ne).comp q contDiff_fst.contDiffAt
    have proj0 : ContDiff ℝ ∞ (fun z : E3 × EuclideanSpace ℝ (Fin 1) ↦ z.2.ofLp 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_snd
    have ht : ContDiffAt ℝ ∞
        (fun z : E3 × EuclideanSpace ℝ (Fin 1) ↦ x₀.snd + ‖z.1‖ - z.2.ofLp 0) q :=
      (contDiffAt_const.add hnorm).sub proj0.contDiffAt
    have hx_part : ContDiffAt ℝ ∞ (fun z : E3 × EuclideanSpace ℝ (Fin 1) ↦ x₀.fst + z.1) q :=
      contDiffAt_const.add contDiff_fst.contDiffAt
    have hmk : κ_inv = fun z ↦
        (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm
          (x₀.fst + z.1, x₀.snd + ‖z.1‖ - z.2.ofLp 0) :=
      funext fun z ↦ mkSpacetime_def _ _
    rw [hmk]
    exact ((WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.contDiff.contDiffAt.comp q
      (hx_part.prodMk ht)).contDiffWithinAt
  let V : Set (E3 × EuclideanSpace ℝ (Fin 1)) :=
    {q ∈ W_nz | max 0 x₀.snd < x₀.snd + ‖q.1‖ - q.2.ofLp 0 ∧
      x₀.snd + ‖q.1‖ - q.2.ofLp 0 < T}
  have hV_open : IsOpen V := by
    have hcont_t : Continuous (fun q : E3 × EuclideanSpace ℝ (Fin 1) ↦
        x₀.snd + ‖q.1‖ - q.2.ofLp 0) :=
      (continuous_const.add continuous_fst.norm).sub
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp continuous_snd)
    exact hW_open.inter ((isOpen_lt continuous_const hcont_t).inter
      (isOpen_lt hcont_t continuous_const))
  have hV_sub_W : V ⊆ W_nz := fun _ hq ↦ hq.1
  refine ⟨U, V, κ, κ_inv, by simp, Ω.isOpen, subset_rfl, hx.1, hV_open, hκ_sm,
    hκinv_sm_W.mono hV_sub_W, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    refine ⟨sub_ne_zero.mpr hp.2.2, ?_, ?_⟩ <;>
      · dsimp only [κ]
        rw [hsingL_ofLp]
        linarith [hp.1, hp.2.1]
  · intro q hq
    change max 0 x₀.snd < (κ_inv q).snd ∧ (κ_inv q).snd < T ∧ (κ_inv q).fst ≠ x₀.fst
    dsimp only [κ_inv]
    rw [mkSpacetime_snd, mkSpacetime_fst]
    refine ⟨hq.2.1, hq.2.2, fun heq ↦ hq.1 ?_⟩
    have hsub := congrArg (· - x₀.fst) heq
    simpa [add_sub_cancel_left] using hsub
  · intro p _
    dsimp only [κ, κ_inv]
    rw [hsingL_ofLp]
    refine (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).injective (Prod.ext ?_ ?_)
    · change (mkSpacetime _ _).fst = p.fst
      rw [mkSpacetime_fst]; abel
    · change (mkSpacetime _ _).snd = p.snd
      rw [mkSpacetime_snd]; ring
  · intro q _
    dsimp only [κ, κ_inv]
    rw [mkSpacetime_fst, mkSpacetime_snd, add_sub_cancel_left]
    refine Prod.ext rfl ?_
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [hsingL_ofLp]
    ring
  · intro p hp
    dsimp only [κ, forwardNullConeSet]
    have ht_gt : x₀.snd < p.snd := (le_max_right 0 x₀.snd).trans_lt hp.1
    change (x₀.snd < p.snd ∧ ‖p.fst - x₀.fst‖ = p.snd - x₀.snd) ↔
      singL (‖p.fst - x₀.fst‖ - (p.snd - x₀.snd)) = 0
    refine ⟨fun ⟨_, heq⟩ ↦ by rw [heq, sub_self, map_zero], fun h0 ↦ ⟨ht_gt, ?_⟩⟩
    have h0_val := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h0
    rw [hsingL_ofLp] at h0_val
    have h0_rhs : (0 : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 0 := rfl
    rw [h0_rhs] at h0_val
    linarith

/-- Along any future-pointing unit-speed null ray
`z = mkSpacetime (x₀.snd + σ) (x₀.fst + σ • v_dir)` (`0 ≤ x₀.snd`, `0 < σ`, `x₀.snd + σ < T`,
`‖v_dir‖ = 1`) and any nonzero scale `c_ξ ≠ 0`, the null covector `c_ξ • mkSpacetime (-1) v_dir`
lies in `conormalBundleOn (forwardConeAmbientOpens T x₀) (forwardNullConeSet x₀)`. -/
theorem mem_conormalBundleOn_forwardNullConeSet {T σ c_ξ : ℝ} {x₀ : Spacetime3} {v_dir : E3}
    (hx₀_nonneg : 0 ≤ x₀.snd) (hσ_pos : 0 < σ) (hσ_lt : x₀.snd + σ < T)
    (hv : ‖v_dir‖ = 1) (hc_ξ : c_ξ ≠ 0) :
    (mkSpacetime (x₀.snd + σ) (x₀.fst + σ • v_dir), c_ξ • mkSpacetime (-1) v_dir) ∈
      conormalBundleOn (forwardConeAmbientOpens T x₀) (forwardNullConeSet x₀) := by
  let z := mkSpacetime (x₀.snd + σ) (x₀.fst + σ • v_dir)
  have hσv_ne : σ • v_dir ≠ 0 := smul_ne_zero hσ_pos.ne' (by intro h0; simp [h0] at hv)
  have hz_Ω : z ∈ forwardConeAmbientOpens T x₀ := by
    change max 0 x₀.snd < z.snd ∧ z.snd < T ∧ z.fst ≠ x₀.fst
    dsimp only [z]
    rw [mkSpacetime_snd, mkSpacetime_fst, max_eq_right hx₀_nonneg]
    refine ⟨by linarith, hσ_lt, fun heq ↦ hσv_ne ?_⟩
    have hsub := congrArg (· - x₀.fst) heq
    simpa [add_sub_cancel_left] using hsub
  have hz_cone : z ∈ forwardNullConeSet x₀ := by
    change x₀.snd < z.snd ∧ ‖z.fst - x₀.fst‖ = z.snd - x₀.snd
    dsimp only [z]
    rw [mkSpacetime_snd, mkSpacetime_fst, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hσ_pos.le, hv, mul_one]
    exact ⟨by linarith, by ring⟩
  refine smul_mem_conormalBundleOn ⟨⟨hz_Ω, hz_cone⟩, ?_, fun γ hγ hγ0 hγY ↦ ?_⟩ hc_ξ
  · intro h0
    have hsnd := congrArg WithLp.snd h0
    simp at hsnd
  · let g : ℝ → E3 := fun t ↦ (γ t).fst - x₀.fst
    have hg0 : g 0 = σ • v_dir := by
      dsimp only [g, z] at *
      rw [hγ0, mkSpacetime_fst, add_sub_cancel_left]
    have hg_ne : g 0 ≠ 0 := by rw [hg0]; exact hσv_ne
    have hg_diff : HasDerivAt g (deriv γ 0).fst 0 :=
      (((WithLp.fstL 2 ℝ E3 ℝ).hasFDerivAt.comp_hasDerivAt 0 hγ.hasDerivAt).sub_const x₀.fst)
    have hnorm_diff : HasDerivAt (fun t ↦ ‖g t‖)
        (⟪g 0, (deriv γ 0).fst⟫_ℝ / ‖g 0‖) 0 := by
      have hsq : HasDerivAt (fun t ↦ ‖g t‖ ^ 2) (2 * ⟪g 0, (deriv γ 0).fst⟫_ℝ) 0 :=
        hg_diff.norm_sq
      have hpos : 0 < ‖g 0‖ := norm_pos_iff.mpr hg_ne
      have hrt := (Real.hasDerivAt_sqrt (sq_pos_of_pos hpos).ne').comp 0 hsq
      have hfn : (Real.sqrt ∘ fun t ↦ ‖g t‖ ^ 2) = fun t ↦ ‖g t‖ :=
        funext fun t ↦ Real.sqrt_sq (norm_nonneg _)
      rw [hfn, Real.sqrt_sq hpos.le] at hrt
      convert hrt using 1
      field_simp [hpos.ne']
    have ht_diff : HasDerivAt (fun t ↦ (γ t).snd - x₀.snd) (deriv γ 0).snd 0 :=
      (((WithLp.sndL 2 ℝ E3 ℝ).hasFDerivAt.comp_hasDerivAt 0 hγ.hasDerivAt).sub_const x₀.snd)
    have hdiff_zero : (fun t ↦ ‖g t‖ - ((γ t).snd - x₀.snd)) =ᶠ[𝓝 0] 0 := by
      filter_upwards [hγY] with t ht
      exact sub_eq_zero.mpr ht.2
    have hd_eq : ⟪g 0, (deriv γ 0).fst⟫_ℝ / ‖g 0‖ - (deriv γ 0).snd = 0 :=
      (hnorm_diff.sub ht_diff).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        hdiff_zero)
    have hg0_norm : ‖g 0‖ = σ := by
      rw [hg0, norm_smul, Real.norm_of_nonneg hσ_pos.le, hv, mul_one]
    rw [hg0_norm, hg0, inner_smul_left, RCLike.conj_to_real,
      mul_div_cancel_left₀ _ hσ_pos.ne'] at hd_eq
    rw [WithLp.prod_inner_apply]
    change ⟪(mkSpacetime (-1) v_dir).fst, (deriv γ 0).fst⟫_ℝ +
      ⟪(mkSpacetime (-1) v_dir).snd, (deriv γ 0).snd⟫_ℝ = 0
    rw [mkSpacetime_fst, mkSpacetime_snd, RCLike.inner_apply, RCLike.conj_to_real]
    linarith

namespace SpacetimeSobolev

/-- Canonical complex distribution on `Ω : Opens Spacetime3` induced by the continuous
representative `u.continuousRep hs` (`2 ≤ s`) of `u : TauCeti.SpacetimeSobolev ⊤ s T`. -/
def toComplexDist (Ω : Opens Spacetime3) {s : ℕ} {T : ℝ} (hs : 2 ≤ s)
    (u : TauCeti.SpacetimeSobolev ⊤ s T) : 𝓓'(Ω, ℂ) :=
  Distribution.ofFun Ω (fun p ↦ ((u.continuousRep hs p : ℝ) : ℂ)) volume ⊤

theorem toComplexDist_def (Ω : Opens Spacetime3) {s : ℕ} {T : ℝ} (hs : 2 ≤ s)
    (u : TauCeti.SpacetimeSobolev ⊤ s T) :
    toComplexDist Ω hs u =
      Distribution.ofFun Ω (fun p ↦ ((u.continuousRep hs p : ℝ) : ℂ)) volume ⊤ := (rfl)

/-- Complex pairing of `SpacetimeSobolev.toComplexDist Ω hs u` against any complex test function
`φ : 𝓓(Ω, ℂ)` is spacetime Lebesgue integration against `u.continuousRep hs`. -/
theorem complexPairing_toComplexDist (Ω : Opens Spacetime3) {s : ℕ} {T : ℝ} (hs : 2 ≤ s)
    (u : TauCeti.SpacetimeSobolev ⊤ s T) (φ : 𝓓(Ω, ℂ)) :
    (toComplexDist Ω hs u).complexPairing φ =
      ∫ p : Spacetime3, φ p * ((u.continuousRep hs p : ℝ) : ℂ) := by
  have hcont : Continuous (fun p : Spacetime3 ↦ ((u.continuousRep hs p : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (u.continuous_continuousRep hs)
  exact Distribution.complexPairing_ofFun (hcont.locallyIntegrable.locallyIntegrableOn Ω) φ

@[simp]
theorem toComplexDist_zero (Ω : Opens Spacetime3) {s : ℕ} {T : ℝ} (hs : 2 ≤ s) :
    toComplexDist Ω hs (0 : TauCeti.SpacetimeSobolev ⊤ s T) = 0 := by
  ext φ
  have h := complexPairing_toComplexDist Ω hs (0 : TauCeti.SpacetimeSobolev ⊤ s T)
    (postcompCLM (𝕜 := ℝ) ofRealCLM φ)
  rw [complexPairing_postcompCLM_ofRealCLM] at h
  simpa [TauCeti.SpacetimeSobolev.zero_continuousRep] using h

theorem toComplexDist_add (Ω : Opens Spacetime3) {s : ℕ} {T : ℝ} (hs : 2 ≤ s)
    (u v : TauCeti.SpacetimeSobolev ⊤ s T) :
    toComplexDist Ω hs (u + v) = toComplexDist Ω hs u + toComplexDist Ω hs v := by
  ext φ
  have h₁ := complexPairing_toComplexDist Ω hs (u + v) (postcompCLM (𝕜 := ℝ) ofRealCLM φ)
  have h₂ := complexPairing_toComplexDist Ω hs u (postcompCLM (𝕜 := ℝ) ofRealCLM φ)
  have h₃ := complexPairing_toComplexDist Ω hs v (postcompCLM (𝕜 := ℝ) ofRealCLM φ)
  rw [complexPairing_postcompCLM_ofRealCLM] at h₁ h₂ h₃
  change (toComplexDist Ω hs (u + v)) φ = (toComplexDist Ω hs u) φ + (toComplexDist Ω hs v) φ
  rw [h₁, h₂, h₃]
  have hint_u : Integrable (fun p : Spacetime3 ↦
      ((φ p : ℝ) : ℂ) * ((u.continuousRep hs p : ℝ) : ℂ)) volume :=
    (Complex.continuous_ofReal.comp φ.continuous).mul
      (Complex.continuous_ofReal.comp (u.continuous_continuousRep hs))
      |>.integrable_of_hasCompactSupport (φ.hasCompactSupport.comp_left ofReal_zero |>.mul_right)
  have hint_v : Integrable (fun p : Spacetime3 ↦
      ((φ p : ℝ) : ℂ) * ((v.continuousRep hs p : ℝ) : ℂ)) volume :=
    (Complex.continuous_ofReal.comp φ.continuous).mul
      (Complex.continuous_ofReal.comp (v.continuous_continuousRep hs))
      |>.integrable_of_hasCompactSupport (φ.hasCompactSupport.comp_left ofReal_zero |>.mul_right)
  simp only [postcompCLM_apply, Function.comp_apply, ofRealCLM_apply,
    TauCeti.SpacetimeSobolev.add_continuousRep, Pi.add_apply, ofReal_add, mul_add]
  exact integral_add hint_u hint_v

theorem toComplexDist_sub (Ω : Opens Spacetime3) {s : ℕ} {T : ℝ} (hs : 2 ≤ s)
    (u v : TauCeti.SpacetimeSobolev ⊤ s T) :
    toComplexDist Ω hs (u - v) = toComplexDist Ω hs u - toComplexDist Ω hs v := by
  apply eq_sub_of_add_eq
  rw [← toComplexDist_add, sub_add_cancel]

end SpacetimeSobolev

/-- **Interior spatial-ball Morrey estimate**: for `0 < r_sub < ρ` and `2 ≤ s`, there exists
`C_morrey > 0` depending only on `(ρ, r_sub)` such that every `u : TauCeti.SpacetimeSobolev ⊤ s T`
obeys `|u.continuousRep hs p| ≤ C_morrey * ‖restrictSpatial (spatialBallOpens ρ ≤ ⊤) u‖` at all
points `p : Spacetime3` with `‖p.fst‖ ≤ r_sub`. -/
theorem exists_interior_morrey_bound_spatialBallOpens {ρ r_sub : ℝ} (h_pos : 0 < r_sub)
    (h_lt : r_sub < ρ) :
    ∃ C_morrey : ℝ, 0 < C_morrey ∧
      ∀ {s : ℕ} {T : ℝ} (hs : 2 ≤ s) (u : TauCeti.SpacetimeSobolev ⊤ s T) (p : Spacetime3),
        ‖p.fst‖ ≤ r_sub →
        |u.continuousRep hs p| ≤
          C_morrey * ‖TauCeti.SpacetimeSobolev.restrictSpatial
            (le_top : spatialBallOpens ρ ≤ ⊤) u‖ := by
  let r₁ : ℝ := (2 * r_sub + ρ) / 3
  let r₂ : ℝ := (r_sub + 2 * ρ) / 3
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
  have hr₁_lt_r₂ : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  have hr₂_lt_ρ : r₂ < ρ := by dsimp [r₂]; linarith
  let ζ : ContDiffBump (0 : E3) := ⟨r₁, r₂, hr₁_pos, hr₁_lt_r₂⟩
  have hcl_compact : IsCompact (closure (spatialBallOpens ρ : Set E3)) :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E3) ρ) isClosed_closure
      (by rw [coe_spatialBallOpens]; exact Metric.closure_ball_subset_closedBall)
  let M_ζ : Wkp (volume : Measure E3) (spatialBallOpens ρ) 2 2 →L[ℝ]
      Wkp (volume : Measure E3) (spatialBallOpens ρ) 2 2 :=
    Wkp.contDiffOnSMulL uniqueDiffOn_univ hcl_compact (subset_univ _) 2 ζ.contDiff.contDiffOn
  let emb := Wkp.toZeroAtInfty (E := E3) (k := 2) TauCeti.SpacetimeSobolev.finrank_E3_lt_four
  let C_morrey : ℝ := ‖emb‖ * ‖M_ζ‖ + 1
  refine ⟨C_morrey, by positivity, fun {s T} hs u p hp ↦ ?_⟩
  let u_loc := TauCeti.SpacetimeSobolev.restrictSpatial (le_top : spatialBallOpens ρ ≤ ⊤) u
  let v₂ : Wkp (volume : Measure E3) (spatialBallOpens ρ) 2 2 :=
    Wkp.lowerOrderIter hs (u_loc.evalTime p.snd)
  let w₂ := M_ζ v₂
  let f_const : TauCeti.SpacetimeSobolev (spatialBallOpens ρ) 2 1 :=
    TauCeti.SpacetimeSobolev.const (T := 1) w₂
  have hK_sub : Metric.closedBall (0 : E3) r₂ ⊆ (spatialBallOpens ρ : Set E3) := by
    rw [coe_spatialBallOpens]; exact Metric.closedBall_subset_ball hr₂_lt_ρ
  have htsupp_ζ : tsupport (ζ : E3 → ℝ) = Metric.closedBall (0 : E3) r₂ := ζ.tsupport_eq
  have hw₂_ae : (Wkp.value 2 w₂ : E3 → ℝ) =ᵐ[(volume : Measure E3).restrict
      (spatialBallOpens ρ : Set E3)]
      fun x ↦ (ζ : E3 → ℝ) x * Wkp.value 2 v₂ x :=
    Wkp.value_contDiffOnSMulL_ae uniqueDiffOn_univ hcl_compact (subset_univ _) 2
      ζ.contDiff.contDiffOn v₂
  have hsupp : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ᵐ x ∂(volume : Measure E3).restrict (spatialBallOpens ρ : Set E3),
        x ∉ Metric.closedBall (0 : E3) r₂ → Wkp.value 2 (f_const.evalTime t) x = 0 := by
    intro t _
    filter_upwards [hw₂_ae] with x hx hx_not
    rw [TauCeti.SpacetimeSobolev.const_evalTime, hx]
    rw [← htsupp_ζ] at hx_not
    rw [image_eq_zero_of_notMem_tsupport hx_not, zero_mul]
  let f_ext : TauCeti.SpacetimeSobolev ⊤ 2 1 :=
    f_const.extendByZeroSpatial zero_lt_one (le_top : spatialBallOpens ρ ≤ ⊤)
      (isCompact_closedBall (0 : E3) r₂) hK_sub hsupp
  have hv₂_ae : (Wkp.value 2 v₂ : E3 → ℝ) =ᵐ[(volume : Measure E3).restrict
      (spatialBallOpens ρ : Set E3)]
      fun x ↦ u.continuousRep hs (mkSpacetime p.snd x) := by
    dsimp only [v₂, u_loc]
    rw [Wkp.value_lowerOrderIter, TauCeti.SpacetimeSobolev.restrictSpatial_evalTime]
    exact (Wkp.value_restrictL_ae (le_top : spatialBallOpens ρ ≤ ⊤) s (u.evalTime p.snd)).trans
      (ae_restrict_of_ae (u.evalTime_ae_eq_continuousRep hs p.snd))
  have hval_ext := TauCeti.SpacetimeSobolev.value_evalTime_extendByZeroSpatial zero_lt_one
    (le_top : spatialBallOpens ρ ≤ ⊤) (isCompact_closedBall (0 : E3) r₂) hK_sub f_const hsupp
    (1 / 2)
  have hae_prod : (Wkp.value 2 (f_ext.evalTime (1 / 2)) : E3 → ℝ) =ᵐ[volume]
      fun x ↦ (ζ : E3 → ℝ) x * u.continuousRep hs (mkSpacetime p.snd x) := by
    have h1 := coeFn_extendByZeroLpₗᵢ ℝ (μ := volume)
      (spatialBallOpens ρ).isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (le_top : spatialBallOpens ρ ≤ ⊤))
      (Wkp.value 2 (f_const.evalTime (1 / 2)))
    have h1' : (extendByZeroLpₗᵢ ℝ volume
        (spatialBallOpens ρ).isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr (le_top : spatialBallOpens ρ ≤ ⊤))
        (Wkp.value 2 (f_const.evalTime (1 / 2))) : E3 → ℝ) =ᵐ[volume]
        (spatialBallOpens ρ : Set E3).indicator
          (Wkp.value 2 (f_const.evalTime (1 / 2)) : E3 → ℝ) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using h1
    have h_on_ball : (Wkp.value 2 (f_const.evalTime (1 / 2)) : E3 → ℝ) =ᵐ[(volume :
        Measure E3).restrict (spatialBallOpens ρ : Set E3)]
        fun x ↦ (ζ : E3 → ℝ) x * u.continuousRep hs (mkSpacetime p.snd x) := by
      filter_upwards [hw₂_ae, hv₂_ae] with x hx₁ hx₂
      rw [TauCeti.SpacetimeSobolev.const_evalTime, hx₁, hx₂]
    have hind := (ae_eq_restrict_iff_indicator_ae_eq
      (spatialBallOpens ρ).isOpen.measurableSet).mp h_on_ball
    rw [hval_ext]
    refine h1'.trans (hind.trans (.of_eq ?_))
    ext x
    by_cases hxB : x ∈ (spatialBallOpens ρ : Set E3)
    · exact Set.indicator_of_mem hxB _
    · simp only [Set.indicator_of_notMem hxB]
      have hx_not : x ∉ tsupport (ζ : E3 → ℝ) := fun hm ↦ hxB (hK_sub (htsupp_ζ ▸ hm))
      rw [image_eq_zero_of_notMem_tsupport hx_not, zero_mul]
  have hmk_cont : ∀ t₀ : ℝ, Continuous (fun x : E3 ↦ mkSpacetime t₀ x) := fun t₀ ↦ by
    have hmk : (fun x : E3 ↦ mkSpacetime t₀ x) =
        fun x ↦ (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm (x, t₀) :=
      funext fun x ↦ mkSpacetime_def t₀ x
    rw [hmk]
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hcont_lhs : Continuous (fun x : E3 ↦ f_ext.continuousRep le_rfl (mkSpacetime (1 / 2) x)) :=
    (f_ext.continuous_continuousRep le_rfl).comp (hmk_cont (1 / 2))
  have hcont_rhs : Continuous (fun x : E3 ↦
      (ζ : E3 → ℝ) x * u.continuousRep hs (mkSpacetime p.snd x)) :=
    (ζ.contDiff (n := (1 : ℕ∞))).continuous.mul
      ((u.continuous_continuousRep hs).comp (hmk_cont p.snd))
  have heq_all : (fun x : E3 ↦ f_ext.continuousRep le_rfl (mkSpacetime (1 / 2) x)) =
      fun x ↦ (ζ : E3 → ℝ) x * u.continuousRep hs (mkSpacetime p.snd x) :=
    (hcont_lhs.ae_eq_iff_eq volume hcont_rhs).mp
      ((f_ext.evalTime_ae_eq_continuousRep le_rfl (1 / 2)).symm.trans hae_prod)
  have heval := congrFun heq_all p.fst
  have hζ_one : (ζ : E3 → ℝ) p.fst = 1 :=
    ζ.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right]
      dsimp [ζ, r₁]
      linarith)
  rw [hζ_one, one_mul, mkSpacetime_snd_fst] at heval
  rw [← heval]
  have hrep := f_ext.abs_continuousRep_le le_rfl (mkSpacetime (1 / 2) p.fst)
  have hf_norm : ‖f_ext‖ ≤ ‖M_ζ‖ * ‖u_loc‖ := by
    rw [TauCeti.SpacetimeSobolev.norm_extendByZeroSpatial, TauCeti.SpacetimeSobolev.norm_const]
    exact (M_ζ.le_opNorm v₂).trans (mul_le_mul_of_nonneg_left
      ((Wkp.norm_lowerOrderIter_le hs _).trans (u_loc.norm_evalTime_le p.snd)) (norm_nonneg M_ζ))
  calc |f_ext.continuousRep le_rfl (mkSpacetime (1 / 2) p.fst)|
      ≤ ‖emb‖ * ‖f_ext‖ := hrep
    _ ≤ ‖emb‖ * (‖M_ζ‖ * ‖u_loc‖) := mul_le_mul_of_nonneg_left hf_norm (norm_nonneg emb)
    _ ≤ C_morrey * ‖u_loc‖ := by
        dsimp [C_morrey]
        nlinarith [norm_nonneg u_loc]

/-- **`L^∞ × L¹` oscillatory pairing bound**: if `|u.continuousRep hs p| ≤ B` on `tsupport ϕ`,
then `‖⟨SpacetimeSobolev.toComplexDist Ω hs u, ϕ e^{-i ψ / τ}⟩‖ ≤ B * ∫ p, ‖ϕ p‖`. -/
theorem norm_complexPairing_toComplexDist_phaseCutoff_le_of_tsupport
    {Ω : Opens Spacetime3} {s : ℕ} {T B : ℝ} (hs : 2 ≤ s)
    (u : TauCeti.SpacetimeSobolev ⊤ s T) (ϕ : 𝓓(Ω, ℂ)) {ψ : Spacetime3 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hbnd : ∀ p ∈ tsupport (ϕ : Spacetime3 → ℂ), |u.continuousRep hs p| ≤ B) (τ : ℝ) :
    ‖(SpacetimeSobolev.toComplexDist Ω hs u).complexPairing (conormalPhaseCutoff ϕ hψ τ)‖ ≤
      B * ∫ p : Spacetime3, ‖(ϕ : Spacetime3 → ℂ) p‖ := by
  rw [SpacetimeSobolev.complexPairing_toComplexDist, ← integral_const_mul]
  have hint_ϕ : Integrable (fun p : Spacetime3 ↦ ‖(ϕ : Spacetime3 → ℂ) p‖) volume :=
    ϕ.continuous.norm.integrable_of_hasCompactSupport ϕ.hasCompactSupport.norm
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hint_ϕ.const_mul B) (Eventually.of_forall fun p ↦ ?_))
  dsimp only
  rw [conormalPhaseCutoff_apply, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs]
  have hexp : ‖Complex.exp (-Complex.I * ((ψ p / τ : ℝ) : ℂ))‖ = 1 := by
    rw [show -Complex.I * ((ψ p / τ : ℝ) : ℂ) = ((-(ψ p / τ) : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hexp, mul_one]
  by_cases hp : p ∈ tsupport (ϕ : Spacetime3 → ℂ)
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hbnd p hp) (norm_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport hp, norm_zero, zero_mul, mul_zero]

/-- **`L² × L²` Cauchy–Schwarz oscillatory pairing bound**: for any measurable subset
`S ⊆ Spacetime3` containing `tsupport ϕ` on which `(u.continuousRep hs)^2` is integrable,
`‖⟨SpacetimeSobolev.toComplexDist Ω hs u, ϕ e^{-i ψ / τ}⟩‖ ^ 2 ≤
  (∫ p, ‖ϕ p‖ ^ 2) * ∫ p in S, (u.continuousRep hs p) ^ 2`. -/
theorem norm_sq_complexPairing_toComplexDist_phaseCutoff_le
    {Ω : Opens Spacetime3} {s : ℕ} {T : ℝ} (hs : 2 ≤ s) (u : TauCeti.SpacetimeSobolev ⊤ s T)
    (ϕ : 𝓓(Ω, ℂ)) {ψ : Spacetime3 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {S : Set Spacetime3} (hS : MeasurableSet S)
    (hsupp : tsupport (ϕ : Spacetime3 → ℂ) ⊆ S)
    (hu_sq : IntegrableOn (fun p ↦ (u.continuousRep hs p) ^ 2) S volume) (τ : ℝ) :
    ‖(SpacetimeSobolev.toComplexDist Ω hs u).complexPairing (conormalPhaseCutoff ϕ hψ τ)‖ ^ 2 ≤
      (∫ p : Spacetime3, ‖(ϕ : Spacetime3 → ℂ) p‖ ^ 2) *
        ∫ p in S, (u.continuousRep hs p) ^ 2 := by
  let fϕ : Spacetime3 → ℝ := fun p ↦ ‖(ϕ : Spacetime3 → ℂ) p‖
  let fu : Spacetime3 → ℝ := fun p ↦ |u.continuousRep hs p|
  have hfϕ_int : Integrable (fun p ↦ fϕ p ^ 2) volume :=
    (ϕ.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (ϕ.hasCompactSupport.norm.comp_left (zero_pow two_ne_zero))
  have hprod_int : Integrable (fun p ↦ fϕ p * fu p) volume :=
    (ϕ.continuous.norm.mul (u.continuous_continuousRep hs).abs).integrable_of_hasCompactSupport
      (ϕ.hasCompactSupport.norm.mul_right)
  have hpair_le : ‖(SpacetimeSobolev.toComplexDist Ω hs u).complexPairing
      (conormalPhaseCutoff ϕ hψ τ)‖ ≤ ∫ p, fϕ p * fu p := by
    rw [SpacetimeSobolev.complexPairing_toComplexDist]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae
      (Eventually.of_forall fun p ↦ ?_)))
    dsimp only [fϕ, fu]
    rw [conormalPhaseCutoff_apply, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, show -Complex.I * ((ψ p / τ : ℝ) : ℂ) =
        ((-(ψ p / τ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  let J : ℝ := ∫ p in S, fϕ p * fu p
  have hJ_eq : ∫ p, fϕ p * fu p = J := by
    dsimp only [J]
    rw [← integral_indicator hS]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ S
    · simp [hp]
    · simp only [Set.indicator_of_notMem hp]
      have hp_not : p ∉ tsupport (ϕ : Spacetime3 → ℂ) := fun hm ↦ hp (hsupp hm)
      dsimp [fϕ]
      rw [image_eq_zero_of_notMem_tsupport hp_not, norm_zero, zero_mul]
  let Iϕ : ℝ := ∫ p : Spacetime3, fϕ p ^ 2
  let Iu : ℝ := ∫ p in S, (u.continuousRep hs p) ^ 2
  have hIϕ_nonneg : 0 ≤ Iϕ := integral_nonneg fun _ ↦ sq_nonneg _
  have hIu_nonneg : 0 ≤ Iu := integral_nonneg fun _ ↦ sq_nonneg _
  have hJ_nonneg : 0 ≤ J := integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (abs_nonneg _)
  have hIϕ_sub : ∫ p in S, fϕ p ^ 2 ≤ Iϕ := by
    dsimp [Iϕ]
    rw [← integral_indicator hS]
    exact integral_mono (hfϕ_int.indicator hS) hfϕ_int fun p ↦ by
      by_cases hp : p ∈ S <;> simp [hp, sq_nonneg]
  have hquad : ∀ lam : ℝ, 0 < lam → 2 * lam * J ≤ lam ^ 2 * Iϕ + Iu := by
    intro lam _hlam
    have hpt : ∀ p : Spacetime3,
        2 * lam * (fϕ p * fu p) ≤ lam ^ 2 * fϕ p ^ 2 + (u.continuousRep hs p) ^ 2 := fun p ↦ by
      have habs : fu p ^ 2 = (u.continuousRep hs p) ^ 2 := sq_abs _
      nlinarith [sq_nonneg (lam * fϕ p - fu p)]
    have hint1 : IntegrableOn (fun p ↦ 2 * lam * (fϕ p * fu p)) S volume :=
      (hprod_int.const_mul (2 * lam)).integrableOn
    have hint2 : IntegrableOn (fun p ↦ lam ^ 2 * fϕ p ^ 2 + (u.continuousRep hs p) ^ 2)
        S volume := (hfϕ_int.const_mul (lam ^ 2)).integrableOn.add hu_sq
    have hint_le := setIntegral_mono hint1 hint2 hpt
    rw [integral_const_mul, integral_add (hfϕ_int.const_mul (lam ^ 2)).integrableOn hu_sq,
      integral_const_mul] at hint_le
    exact hint_le.trans (add_le_add_left (mul_le_mul_of_nonneg_left hIϕ_sub (sq_nonneg lam)) Iu)
  have hJ_sq : J ^ 2 ≤ Iϕ * Iu := by
    rcases eq_or_lt_of_le hIϕ_nonneg with hIϕ0 | hIϕ_pos
    · have hJ0 : J ≤ 0 := by
        by_contra hJ_pos
        push Not at hJ_pos
        have hq := hquad (Iu / J + 1) (by positivity)
        rw [← hIϕ0, mul_zero, zero_add] at hq
        have hgt : Iu < 2 * (Iu / J + 1) * J := by
          have : (Iu / J + 1) * J = Iu + J := by field_simp [hJ_pos.ne']
          nlinarith
        linarith
      have hJ_zero : J = 0 := le_antisymm hJ0 hJ_nonneg
      rw [hJ_zero, ← hIϕ0]; simp
    · rcases eq_or_lt_of_le hIu_nonneg with hIu0 | hIu_pos
      · have hJ0 : J ≤ 0 := by
          by_contra hJ_pos
          push Not at hJ_pos
          have hq := hquad (J / Iϕ) (div_pos hJ_pos hIϕ_pos)
          rw [← hIu0, add_zero] at hq
          have heq1 : 2 * (J / Iϕ) * J = 2 * (J ^ 2 / Iϕ) := by ring
          have heq2 : (J / Iϕ) ^ 2 * Iϕ = J ^ 2 / Iϕ := by field_simp [hIϕ_pos.ne']
          have hpos_div : 0 < J ^ 2 / Iϕ := div_pos (sq_pos_of_pos hJ_pos) hIϕ_pos
          linarith
        have hJ_zero : J = 0 := le_antisymm hJ0 hJ_nonneg
        rw [hJ_zero, ← hIu0]; simp
      · let lam := Real.sqrt (Iu / Iϕ)
        have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (div_pos hIu_pos hIϕ_pos)
        have hq := hquad lam hlam_pos
        have hlam_sq : lam ^ 2 * Iϕ = Iu := by
          dsimp [lam]
          rw [Real.sq_sqrt (div_nonneg hIu_pos.le hIϕ_pos.le), div_mul_cancel₀ _ hIϕ_pos.ne']
        rw [hlam_sq] at hq
        have hmul_sq : (2 * lam * J) ^ 2 ≤ (2 * Iu) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        have hlam2 : (2 * lam * J) ^ 2 = 4 * (Iu / Iϕ) * J ^ 2 := by
          calc (2 * lam * J) ^ 2 = 4 * lam ^ 2 * J ^ 2 := by ring
            _ = 4 * (Iu / Iϕ) * J ^ 2 := by
                dsimp [lam]; rw [Real.sq_sqrt (div_nonneg hIu_pos.le hIϕ_pos.le)]
        rw [hlam2] at hmul_sq
        have hmul_Iϕ := mul_le_mul_of_nonneg_left hmul_sq hIϕ_pos.le
        have hsimp : Iϕ * (4 * (Iu / Iϕ) * J ^ 2) = 4 * Iu * J ^ 2 := by
          field_simp [hIϕ_pos.ne']
        rw [hsimp] at hmul_Iϕ
        nlinarith [show 0 < 4 * Iu by positivity]
  have hnorm_le_J : ‖(SpacetimeSobolev.toComplexDist Ω hs u).complexPairing
      (conormalPhaseCutoff ϕ hψ τ)‖ ≤ J := hpair_le.trans_eq hJ_eq
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le_J 2).trans hJ_sq

/-- **Dispersion phase-shift benchmark (standard Lean axioms only)**: for `(∂_t^2 - Δ + V₀) u = 0`
on constant potential `V₀ : ℝ`, the exact high-frequency phase-shift coefficient
`lim_{ω → +∞} ω * (√(ω ^ 2 + V₀) - ω)` equals `V₀ / 2` (accounting for the Hamiltonian factor
`1 / 2` from `H_{σ[□]} = 2 ∂_σ`). -/
theorem tendsto_dispersion_phase_shift_half (V₀ : ℝ) :
    Tendsto (fun k : ℝ ↦ k * (Real.sqrt (k ^ 2 + V₀) - k)) atTop (𝓝 (V₀ / 2)) := by
  have hlim_denom : Tendsto (fun k : ℝ ↦ 1 + Real.sqrt (1 + V₀ / k ^ 2)) atTop (𝓝 (2 : ℝ)) := by
    have hdiv : Tendsto (fun k : ℝ ↦ V₀ / k ^ 2) atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    have h1 : Tendsto (fun k : ℝ ↦ 1 + V₀ / k ^ 2) atTop (𝓝 (1 : ℝ)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hdiv
    have hsqrt : Tendsto (fun k : ℝ ↦ Real.sqrt (1 + V₀ / k ^ 2)) atTop (𝓝 (1 : ℝ)) := by
      simpa only [Real.sqrt_one, Function.comp_def] using
        (Real.continuous_sqrt.tendsto 1).comp h1
    simpa only [one_add_one_eq_two] using (tendsto_const_nhds (x := (1 : ℝ))).add hsqrt
  have hlim :
      Tendsto (fun k : ℝ ↦ V₀ / (1 + Real.sqrt (1 + V₀ / k ^ 2))) atTop (𝓝 (V₀ / 2)) :=
    tendsto_const_nhds.div hlim_denom (two_ne_zero : (2 : ℝ) ≠ 0)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (max 1 |V₀|)] with k hk
  have hk_gt1 : 1 < k := lt_of_le_of_lt (le_max_left 1 |V₀|) hk
  have hk_pos : 0 < k := zero_lt_one.trans hk_gt1
  have hk_gt_abs : |V₀| < k := lt_of_le_of_lt (le_max_right 1 |V₀|) hk
  have hk2_add_pos : 0 ≤ k ^ 2 + V₀ := by
    nlinarith [hk_gt1, hk_gt_abs, abs_nonneg V₀, neg_abs_le V₀]
  have hsqrt_pull : Real.sqrt (k ^ 2 + V₀) = k * Real.sqrt (1 + V₀ / k ^ 2) := by
    rw [show k ^ 2 + V₀ = k ^ 2 * (1 + V₀ / k ^ 2) by field_simp [hk_pos.ne'],
      Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk_pos.le]
  have hconj : (Real.sqrt (k ^ 2 + V₀) - k) * (Real.sqrt (k ^ 2 + V₀) + k) = V₀ := by
    nlinarith [Real.sq_sqrt hk2_add_pos]
  have hpos_sum : 0 < 1 + Real.sqrt (1 + V₀ / k ^ 2) := by positivity
  have hsum_eq : Real.sqrt (k ^ 2 + V₀) + k = k * (1 + Real.sqrt (1 + V₀ / k ^ 2)) := by
    rw [hsqrt_pull]; ring
  calc V₀ / (1 + Real.sqrt (1 + V₀ / k ^ 2))
      = k * V₀ / (k * (1 + Real.sqrt (1 + V₀ / k ^ 2))) := by
        rw [mul_div_mul_left _ _ hk_pos.ne']
    _ = k * ((Real.sqrt (k ^ 2 + V₀) - k) * (Real.sqrt (k ^ 2 + V₀) + k)) /
          (Real.sqrt (k ^ 2 + V₀) + k) := by rw [hconj, hsum_eq]
    _ = k * (Real.sqrt (k ^ 2 + V₀) - k) := by
        have hden_ne : Real.sqrt (k ^ 2 + V₀) + k ≠ 0 := by
          rw [hsum_eq]; exact mul_ne_zero hk_pos.ne' hpos_sum.ne'
        field_simp [hden_ne]

/-- **Critical Sobolev-conormal divergence on `Spacetime3` (`μ = -s - 3 / 2`, standard Lean
axioms)**: at `μ = -(s : ℝ) - 3 / 2`, a point-conormal amplitude of Hörmander symbol order
`conormalSymbolOrder 0 4 (μ + 3 / 2) = -(s : ℝ) - 1` has radial representative
`a(ζ) = (1 + ‖ζ‖ ^ 2) ^ ((-(s : ℝ) - 1) / 2)`, whose `H^s(Spacetime3)` Fourier integrand
`(1 + ‖ζ‖ ^ 2) ^ s * (a ζ) ^ 2 = (1 + ‖ζ‖ ^ 2)⁻¹` fails to be integrable on `Spacetime3`. -/
theorem not_integrableOn_spacetime_conic_hs_at_critical (s : ℕ) :
    ¬ Integrable
      (fun ζ : Spacetime3 ↦
        (1 + ‖ζ‖ ^ 2) ^ (s : ℝ) *
          ((1 + ‖ζ‖ ^ 2) ^
            ((conormalSymbolOrder 0 4 ((-(s : ℝ) - 3 / 2) + 3 / 2)) / 2)) ^ 2)
      volume := by
  have hord : conormalSymbolOrder 0 4 ((-(s : ℝ) - 3 / 2) + 3 / 2) = -(s : ℝ) - 1 := by
    rw [conormalSymbolOrder_def]; push_cast; ring
  rw [hord]
  intro hint
  have hfun_eq : (fun ζ : Spacetime3 ↦
      (1 + ‖ζ‖ ^ 2) ^ (s : ℝ) * ((1 + ‖ζ‖ ^ 2) ^ ((-(s : ℝ) - 1) / 2)) ^ 2) =
      fun ζ : Spacetime3 ↦ (1 + ‖ζ‖ ^ 2)⁻¹ := by
    ext ζ
    have hpos : 0 < 1 + ‖ζ‖ ^ 2 := by positivity
    rw [sq ((1 + ‖ζ‖ ^ 2) ^ ((-(s : ℝ) - 1) / 2)), ← Real.rpow_add hpos, ← Real.rpow_add hpos,
      show (s : ℝ) + (((-(s : ℝ) - 1) / 2) + ((-(s : ℝ) - 1) / 2)) = -1 by ring,
      Real.rpow_neg_one]
  rw [hfun_eq] at hint
  let B := ∫ ζ : Spacetime3, (1 + ‖ζ‖ ^ 2)⁻¹
  have hv1_pos : 0 < (volume (Metric.ball (0 : Spacetime3) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Spacetime3) zero_lt_one).ne'
      measure_ball_lt_top.ne
  let v₁ : ℝ := (volume (Metric.ball (0 : Spacetime3) 1)).toReal
  let R : ℝ := max 2 (2 * (max B 0 + 1) / v₁ + 2)
  have hR_ge2 : 2 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  have hvol_R : (volume (Metric.ball (0 : Spacetime3) R)).toReal = R ^ 4 * v₁ := by
    have hhaar := Measure.addHaar_ball (μ := (volume : Measure Spacetime3)) (0 : Spacetime3)
      hR_pos.le
    rw [finrank_spacetime3] at hhaar
    rw [hhaar, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hshell_meas : MeasurableSet
      (Metric.ball (0 : Spacetime3) R \ Metric.ball (0 : Spacetime3) 1) :=
    measurableSet_ball.diff measurableSet_ball
  have hshell_le_B :
      ∫ ζ in Metric.ball (0 : Spacetime3) R \ Metric.ball (0 : Spacetime3) 1,
        (1 + ‖ζ‖ ^ 2)⁻¹ ≤ B := by
    dsimp [B]
    rw [← integral_indicator hshell_meas]
    exact integral_mono (hint.indicator hshell_meas) hint fun ζ ↦ by
      by_cases hζ : ζ ∈ Metric.ball (0 : Spacetime3) R \ Metric.ball (0 : Spacetime3) 1
      · simp [hζ]
      · simp only [Set.indicator_of_notMem hζ]; positivity
  have hshell_ge :
      (2 * R ^ 2)⁻¹ * ((R ^ 4 - 1) * v₁) ≤
        ∫ ζ in Metric.ball (0 : Spacetime3) R \ Metric.ball (0 : Spacetime3) 1,
          (1 + ‖ζ‖ ^ 2)⁻¹ := by
    have hpt : ∀ ζ ∈ Metric.ball (0 : Spacetime3) R \ Metric.ball (0 : Spacetime3) 1,
        (2 * R ^ 2)⁻¹ ≤ (1 + ‖ζ‖ ^ 2)⁻¹ := by
      intro ζ ⟨hζR, hζ1⟩
      rw [mem_ball_zero_iff] at hζR hζ1
      push Not at hζ1
      refine inv_anti₀ (by positivity) ?_
      nlinarith [hR_ge2]
    have hconst_int : IntegrableOn (fun _ : Spacetime3 ↦ (2 * R ^ 2)⁻¹)
        (Metric.ball (0 : Spacetime3) R \ Metric.ball (0 : Spacetime3) 1) volume :=
      integrableOn_const (measure_mono sdiff_subset |>.trans_lt measure_ball_lt_top).ne
    have hmono := setIntegral_mono_on hconst_int hint.integrableOn hshell_meas hpt
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hmono
    have hsub_ball : Metric.ball (0 : Spacetime3) 1 ⊆ Metric.ball (0 : Spacetime3) R :=
      Metric.ball_subset_ball (by linarith)
    have hvol_diff : (volume (Metric.ball (0 : Spacetime3) R \
        Metric.ball (0 : Spacetime3) 1)).toReal = (R ^ 4 - 1) * v₁ := by
      rw [measure_sdiff hsub_ball measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
        ENNReal.toReal_sub_of_le (measure_mono hsub_ball) measure_ball_lt_top.ne, hvol_R]
      dsimp [v₁]; ring
    rwa [Measure.real, hvol_diff] at hmono
  have hlow_R : (R ^ 2 / 4) * v₁ ≤ (2 * R ^ 2)⁻¹ * ((R ^ 4 - 1) * v₁) := by
    have hR2_ge : 4 ≤ R ^ 2 := by nlinarith [hR_ge2]
    have hR4_ge : 16 ≤ R ^ 4 := by
      have : 16 ≤ (R ^ 2) ^ 2 := by nlinarith [hR2_ge]
      linarith
    have hR4 : R ^ 2 / 4 ≤ (2 * R ^ 2)⁻¹ * (R ^ 4 - 1) := by
      rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hR4_ge]
    exact (mul_le_mul_of_nonneg_right hR4 hv1_pos.le).trans_eq (mul_assoc _ _ _)
  have hgt_B : B < (R ^ 2 / 4) * v₁ := by
    have hR_gt : 2 * (max B 0 + 1) / v₁ < R := by
      have hle : 2 * (max B 0 + 1) / v₁ + 2 ≤ R := le_max_right _ _
      linarith
    have hmul_lt : 2 * (max B 0 + 1) < R * v₁ := (div_lt_iff₀ hv1_pos).mp hR_gt
    have hR2_ge : 2 * R ≤ R ^ 2 := by nlinarith [hR_ge2]
    have hmul1 : (R / 2) * v₁ ≤ (R ^ 2 / 4) * v₁ :=
      mul_le_mul_of_nonneg_right (by linarith) hv1_pos.le
    linarith [le_max_left B 0]
  linarith

end SpacetimeMicrolocalCarriers

end PaperLib.Microlocal

end
end
