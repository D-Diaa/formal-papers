/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.DyadicMuckenhouptWheeden.TruncatedOperators
public import PaperLib.Analysis.Sobolev.BesselKernel

import PaperLib.Analysis.NonlinearPotentialPDE.DyadicMuckenhouptWheeden.BesselKernelBounds

/-!
# Finite-Tree Dyadic Riesz and Dual Potentials on Shifted Dyadic Grids

This module defines the finite-tree dyadic Riesz potential `finiteDyadicRiesz` truncated to scales
`k ∈ [k₀ - M, k₀]`, its density form `finiteDyadicRieszFn`, and the iterated finite-tree dual
potential `finiteDyadicDualPotential` on `EuclideanSpace ℝ (Fin N)`, and establishes the core
potential-theoretic toolkit needed for the finite-tree dyadic Bessel capacity theory:

1. **Definitions, algebraic API, measurability, and limit**: `_def` lemmas, zero/scalar/sum/monotone
   laws, constancy on leaf cubes (`k₀ - M`), measurability, and monotone convergence as `M → ∞` to
   `dyadicRieszPotential e p (2 ^ k₀)`.
2. **Self-adjointness**: Tonelli symmetry `lintegral_finiteDyadicRieszFn_eq` between
   `finiteDyadicRieszFn` and `finiteDyadicRiesz`.
3. **Finite forest covering and finiteness**: finite top-scale cube coverings of bounded sets,
   `L^{s'}(dx)` finiteness for compactly supported finite measures, and `HasCompactSupport` of
   `(finiteDyadicRiesz e p k₀ M ν x).toReal ^ α`.
4. **Pointwise Bessel-kernel domination**: `finiteDyadicRieszFn_le_besselKernel_convolution`
   bounding `finiteDyadicRieszFn` uniformly in `M` and `2 ^ k₀ ≤ R₀` by convolution with
   `TauCeti.besselKernel p`.
5. **Dyadic Maria maximum principle**: `finiteDyadicDualPotential_le_of_support_bound` bounding
   `finiteDyadicDualPotential` everywhere by `(2 ^ p / (2 ^ p - 1)) * L` from its bound `L` on a
   full-measure set `S`.
6. **Active non-vacuity witness**: `finiteDyadicDualPotential_witness_fin3` on
   `EuclideanSpace ℝ (Fin 3)`.

## Main declarations

* `TauCeti.PDE.finiteDyadicRiesz`, `TauCeti.PDE.finiteDyadicRieszFn`,
  `TauCeti.PDE.finiteDyadicDualPotential`: finite-tree dyadic Riesz and dual potentials.
* `TauCeti.PDE.lintegral_finiteDyadicRieszFn_eq`: Tonelli self-adjointness of `finiteDyadicRieszFn`.
* `TauCeti.PDE.exists_finset_topCubes_cover`,
  `TauCeti.PDE.lintegral_finiteDyadicRiesz_rpow_lt_top`,
  `TauCeti.PDE.hasCompactSupport_finiteDyadicRiesz_toReal`: finite top-cube forest covers,
  `L^{s'}` finiteness, and compact support.
* `TauCeti.PDE.finiteDyadicRieszFn_le_besselKernel_convolution`: pointwise domination by
  `TauCeti.besselKernel p` convolution uniformly in `M`.
* `TauCeti.PDE.finiteDyadicDualPotential_le_of_support_bound`: dyadic Maria maximum principle.
* `TauCeti.PDE.finiteDyadicDualPotential_witness_fin3`: active non-vacuity witness on `ℝ³`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace TauCeti.PDE

/-! ### 1. Finite-Tree Dyadic Riesz and Dual Potentials -/

section Definitions

/-- Finite-tree dyadic Riesz potential truncated to scales `k ∈ [k₀ - M, k₀]`:
`∑ k ∈ [k₀ - M, k₀], (2 ^ k) ^ (p - N) * ν(Q^e_k(x))`. -/
def finiteDyadicRiesz {N : ℕ} (e : Fin N → Fin 3) (p : ℝ) (k₀ : ℤ) (M : ℕ)
    (ν : Measure (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) : ℝ≥0∞ :=
  ∑ k ∈ Finset.Icc (k₀ - (M : ℤ)) k₀,
    ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
      ν (shiftedDyadicCube e k (shiftedDyadicIndex e k x))

/-- Definitional unfolding of `finiteDyadicRiesz`. -/
theorem finiteDyadicRiesz_def {N : ℕ} (e : Fin N → Fin 3) (p : ℝ) (k₀ : ℤ) (M : ℕ)
    (ν : Measure (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) :
    finiteDyadicRiesz e p k₀ M ν x =
      ∑ k ∈ Finset.Icc (k₀ - (M : ℤ)) k₀,
        ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
          ν (shiftedDyadicCube e k (shiftedDyadicIndex e k x)) :=
  (rfl)

/-- Finite-tree dyadic Riesz potential acting on a density `g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞`
via `volume.withDensity g`. -/
def finiteDyadicRieszFn {N : ℕ} (e : Fin N → Fin 3) (p : ℝ) (k₀ : ℤ) (M : ℕ)
    (g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞) (x : EuclideanSpace ℝ (Fin N)) : ℝ≥0∞ :=
  finiteDyadicRiesz e p k₀ M (volume.withDensity g) x

/-- Definitional unfolding of `finiteDyadicRieszFn`. -/
theorem finiteDyadicRieszFn_def {N : ℕ} (e : Fin N → Fin 3) (p : ℝ) (k₀ : ℤ) (M : ℕ)
    (g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞) (x : EuclideanSpace ℝ (Fin N)) :
    finiteDyadicRieszFn e p k₀ M g x =
      finiteDyadicRiesz e p k₀ M (volume.withDensity g) x :=
  (rfl)

/-- Finite-tree iterated dual potential
`finiteDyadicRieszFn e p k₀ M (fun y ↦ finiteDyadicRiesz e p k₀ M ν y ^ (s' - 1)) x`. -/
def finiteDyadicDualPotential {N : ℕ} (e : Fin N → Fin 3) (p s' : ℝ) (k₀ : ℤ) (M : ℕ)
    (ν : Measure (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) : ℝ≥0∞ :=
  finiteDyadicRieszFn e p k₀ M (fun y ↦ finiteDyadicRiesz e p k₀ M ν y ^ (s' - 1)) x

/-- Definitional unfolding of `finiteDyadicDualPotential`. -/
theorem finiteDyadicDualPotential_def {N : ℕ} (e : Fin N → Fin 3) (p s' : ℝ) (k₀ : ℤ) (M : ℕ)
    (ν : Measure (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) :
    finiteDyadicDualPotential e p s' k₀ M ν x =
      finiteDyadicRieszFn e p k₀ M (fun y ↦ finiteDyadicRiesz e p k₀ M ν y ^ (s' - 1)) x :=
  (rfl)

end Definitions

section BasicAPI

variable {N : ℕ} (e : Fin N → Fin 3) (p s' : ℝ) (k₀ : ℤ) (M : ℕ)

/-- Vanishing of `finiteDyadicRiesz` at the zero measure. -/
@[simp]
theorem finiteDyadicRiesz_zero (x : EuclideanSpace ℝ (Fin N)) :
    finiteDyadicRiesz e p k₀ M (0 : Measure (EuclideanSpace ℝ (Fin N))) x = 0 := by
  simp [finiteDyadicRiesz_def]

/-- Vanishing of `finiteDyadicRieszFn` at the zero density. -/
@[simp]
theorem finiteDyadicRieszFn_zero (x : EuclideanSpace ℝ (Fin N)) :
    finiteDyadicRieszFn e p k₀ M 0 x = 0 := by
  rw [finiteDyadicRieszFn_def, withDensity_zero, finiteDyadicRiesz_zero]

/-- Vanishing of `finiteDyadicDualPotential` at the zero measure for `1 < s'`. -/
theorem finiteDyadicDualPotential_zero {s' : ℝ} (hs' : 1 < s')
    (x : EuclideanSpace ℝ (Fin N)) :
    finiteDyadicDualPotential e p s' k₀ M (0 : Measure (EuclideanSpace ℝ (Fin N))) x = 0 := by
  have hs1 : 0 < s' - 1 := sub_pos.mpr hs'
  have hfn : (fun y : EuclideanSpace ℝ (Fin N) ↦
      finiteDyadicRiesz e p k₀ M (0 : Measure (EuclideanSpace ℝ (Fin N))) y ^ (s' - 1)) = 0 := by
    ext y
    simp [ENNReal.zero_rpow_of_pos hs1]
  rw [finiteDyadicDualPotential_def, hfn, finiteDyadicRieszFn_zero]

/-- Positive homogeneity of `finiteDyadicRiesz` in the measure. -/
theorem finiteDyadicRiesz_smul (c : ℝ≥0∞) (ν : Measure (EuclideanSpace ℝ (Fin N)))
    (x : EuclideanSpace ℝ (Fin N)) :
    finiteDyadicRiesz e p k₀ M (c • ν) x = c * finiteDyadicRiesz e p k₀ M ν x := by
  simp only [finiteDyadicRiesz_def, smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Additivity of `finiteDyadicRiesz` in the measure. -/
theorem finiteDyadicRiesz_add (μ ν : Measure (EuclideanSpace ℝ (Fin N)))
    (x : EuclideanSpace ℝ (Fin N)) :
    finiteDyadicRiesz e p k₀ M (μ + ν) x =
      finiteDyadicRiesz e p k₀ M μ x + finiteDyadicRiesz e p k₀ M ν x := by
  simp only [finiteDyadicRiesz_def, add_apply, mul_add, Finset.sum_add_distrib]

/-- Monotonicity of `finiteDyadicRiesz` in the measure. -/
theorem finiteDyadicRiesz_mono_measure {μ ν : Measure (EuclideanSpace ℝ (Fin N))} (hμν : μ ≤ ν)
    (x : EuclideanSpace ℝ (Fin N)) :
    finiteDyadicRiesz e p k₀ M μ x ≤ finiteDyadicRiesz e p k₀ M ν x := by
  refine Finset.sum_le_sum fun k _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (hμν _) zero_le

/-- Monotonicity of `finiteDyadicRiesz` in the tree depth `M`. -/
theorem finiteDyadicRiesz_mono_M (ν : Measure (EuclideanSpace ℝ (Fin N))) {M₁ M₂ : ℕ}
    (hM : M₁ ≤ M₂) (x : EuclideanSpace ℝ (Fin N)) :
    finiteDyadicRiesz e p k₀ M₁ ν x ≤ finiteDyadicRiesz e p k₀ M₂ ν x := by
  refine Finset.sum_le_sum_of_subset ?_
  exact Finset.Icc_subset_Icc (by omega) le_rfl

/-- Monotonicity of `finiteDyadicRieszFn` in the density `g`. -/
theorem finiteDyadicRieszFn_mono {g₁ g₂ : EuclideanSpace ℝ (Fin N) → ℝ≥0∞} (hg : g₁ ≤ g₂)
    (x : EuclideanSpace ℝ (Fin N)) :
    finiteDyadicRieszFn e p k₀ M g₁ x ≤ finiteDyadicRieszFn e p k₀ M g₂ x :=
  finiteDyadicRiesz_mono_measure e p k₀ M (withDensity_mono (.of_forall hg)) x

private lemma measurable_cubeMeasure {N : ℕ} (e : Fin N → Fin 3) (k : ℤ)
    (ν : Measure (EuclideanSpace ℝ (Fin N))) :
    Measurable fun x ↦ ν (shiftedDyadicCube e k (shiftedDyadicIndex e k x)) := by
  have heq : (fun x ↦ ν (shiftedDyadicCube e k (shiftedDyadicIndex e k x))) =
      fun x ↦ ∑' m : Fin N → ℤ,
        (shiftedDyadicCube e k m).indicator (fun _ ↦ ν (shiftedDyadicCube e k m)) x := by
    ext x
    symm
    refine (tsum_eq_single (shiftedDyadicIndex e k x) fun m hm ↦
      indicator_of_notMem (fun hx ↦ hm (mem_shiftedDyadicCube.1 hx).symm) _).trans ?_
    exact indicator_of_mem (mem_shiftedDyadicCube_self e k x) _
  rw [heq]
  have hsup : (fun x ↦ ∑' m : Fin N → ℤ,
      (shiftedDyadicCube e k m).indicator (fun _ ↦ ν (shiftedDyadicCube e k m)) x) =
      fun x ↦ ⨆ s : Finset (Fin N → ℤ), ∑ m ∈ s,
        (shiftedDyadicCube e k m).indicator (fun _ ↦ ν (shiftedDyadicCube e k m)) x := by
    ext x
    exact tsum_eq_iSup_sum
  rw [hsup]
  exact Measurable.iSup fun s ↦ Finset.measurable_sum s fun m _ ↦
    measurable_const.indicator (measurableSet_shiftedDyadicCube e k m)

/-- Measurability of `finiteDyadicRiesz e p k₀ M ν`. -/
theorem measurable_finiteDyadicRiesz (ν : Measure (EuclideanSpace ℝ (Fin N))) :
    Measurable (finiteDyadicRiesz e p k₀ M ν) := by
  have heq : finiteDyadicRiesz e p k₀ M ν = fun x ↦
      ∑ k ∈ Finset.Icc (k₀ - (M : ℤ)) k₀,
        ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
          ν (shiftedDyadicCube e k (shiftedDyadicIndex e k x)) :=
    funext fun x ↦ finiteDyadicRiesz_def e p k₀ M ν x
  rw [heq]
  exact Finset.measurable_sum _ fun k _ ↦
    measurable_const.mul (measurable_cubeMeasure e k ν)

/-- Measurability of `finiteDyadicRieszFn e p k₀ M g`. -/
theorem measurable_finiteDyadicRieszFn (g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞) :
    Measurable (finiteDyadicRieszFn e p k₀ M g) :=
  measurable_finiteDyadicRiesz e p k₀ M (volume.withDensity g)

/-- Measurability of `finiteDyadicDualPotential e p s' k₀ M ν`. -/
theorem measurable_finiteDyadicDualPotential (ν : Measure (EuclideanSpace ℝ (Fin N))) :
    Measurable (finiteDyadicDualPotential e p s' k₀ M ν) :=
  measurable_finiteDyadicRieszFn e p k₀ M _

/-- Homogeneity of `finiteDyadicDualPotential` under scaling the measure (`1 < s'`). -/
theorem finiteDyadicDualPotential_smul {s' : ℝ} (hs' : 1 < s') (c : ℝ≥0∞)
    (ν : Measure (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) :
    finiteDyadicDualPotential e p s' k₀ M (c • ν) x =
      c ^ (s' - 1) * finiteDyadicDualPotential e p s' k₀ M ν x := by
  have hs1 : 0 ≤ s' - 1 := (sub_pos.mpr hs').le
  have hf_eq : (fun y ↦ finiteDyadicRiesz e p k₀ M (c • ν) y ^ (s' - 1)) =
      fun y ↦ c ^ (s' - 1) * (finiteDyadicRiesz e p k₀ M ν y ^ (s' - 1)) := by
    ext y
    rw [finiteDyadicRiesz_smul, ENNReal.mul_rpow_of_nonneg _ _ hs1]
  have hwd : volume.withDensity (fun y ↦ c ^ (s' - 1) *
      (finiteDyadicRiesz e p k₀ M ν y ^ (s' - 1))) =
      c ^ (s' - 1) • volume.withDensity (fun y ↦ finiteDyadicRiesz e p k₀ M ν y ^ (s' - 1)) := by
    ext s hs
    rw [withDensity_apply _ hs, smul_apply, smul_eq_mul, withDensity_apply _ hs,
      lintegral_const_mul _ ((measurable_finiteDyadicRiesz e p k₀ M ν).pow_const _)]
  rw [finiteDyadicDualPotential_def, finiteDyadicRieszFn_def, hf_eq, hwd,
    finiteDyadicRiesz_smul, ← finiteDyadicRieszFn_def, ← finiteDyadicDualPotential_def]

/-- Constancy of `finiteDyadicRiesz` on any leaf cube at scale `k₀ - M`. -/
theorem finiteDyadicRiesz_eq_of_mem_leaf {e : Fin N → Fin 3} {p : ℝ} {k₀ : ℤ} {M : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin N))) {m : Fin N → ℤ}
    {x y : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ shiftedDyadicCube e (k₀ - (M : ℤ)) m)
    (hy : y ∈ shiftedDyadicCube e (k₀ - (M : ℤ)) m) :
    finiteDyadicRiesz e p k₀ M ν x = finiteDyadicRiesz e p k₀ M ν y := by
  simp only [finiteDyadicRiesz_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k₀ - (M : ℤ) ≤ k := (Finset.mem_Icc.mp hk).1
  have hsuby := shiftedDyadicCube_subset_of_le hle hy
  have hx_in_y : x ∈ shiftedDyadicCube e k (shiftedDyadicIndex e k y) := hsuby hx
  have hidx : shiftedDyadicIndex e k x = shiftedDyadicIndex e k y :=
    mem_shiftedDyadicCube.mp hx_in_y
  rw [hidx]

/-- Constancy of `finiteDyadicRieszFn` on any leaf cube at scale `k₀ - M`. -/
theorem finiteDyadicRieszFn_eq_of_mem_leaf {e : Fin N → Fin 3} {p : ℝ} {k₀ : ℤ} {M : ℕ}
    (g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞) {m : Fin N → ℤ}
    {x y : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ shiftedDyadicCube e (k₀ - (M : ℤ)) m)
    (hy : y ∈ shiftedDyadicCube e (k₀ - (M : ℤ)) m) :
    finiteDyadicRieszFn e p k₀ M g x = finiteDyadicRieszFn e p k₀ M g y :=
  finiteDyadicRiesz_eq_of_mem_leaf (volume.withDensity g) hx hy

/-- Monotone convergence of `finiteDyadicRiesz e p k₀ M ν x` as `M → ∞` to the full truncated
dyadic Riesz potential `dyadicRieszPotential e p ((2 : ℝ) ^ k₀) ν x`. -/
theorem tendsto_finiteDyadicRiesz_dyadicRieszPotential
    (ν : Measure (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) :
    Tendsto (fun M : ℕ ↦ finiteDyadicRiesz e p k₀ M ν x) atTop
      (𝓝 (dyadicRieszPotential e p ((2 : ℝ) ^ k₀) ν x)) := by
  let a : ℤ → ℝ≥0∞ := fun k ↦
    ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
      ν (shiftedDyadicCube e k (shiftedDyadicIndex e k x))
  have hdyadic : dyadicRieszPotential e p ((2 : ℝ) ^ k₀) ν x =
      ∑' n : ℕ, a (k₀ - (n : ℤ)) := by
    rw [dyadicRieszPotential_def]
    have hiff : ∀ k : ℤ,
        (if (2 : ℝ) ^ k ≤ (2 : ℝ) ^ k₀ then a k else 0) =
          ({k : ℤ | k ≤ k₀}).indicator a k := by
      intro k
      have hk : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ k₀ ↔ k ≤ k₀ :=
        zpow_le_zpow_iff_right₀ one_lt_two
      by_cases h : k ≤ k₀
      · rw [ite_eq_left_iff.mpr fun h' ↦ (h' (hk.mpr h)).elim,
          Set.indicator_of_mem (show k ∈ {k : ℤ | k ≤ k₀} from h)]
      · have hn : ¬ (2 : ℝ) ^ k ≤ (2 : ℝ) ^ k₀ := fun h' ↦ h (hk.mp h')
        rw [ite_eq_right_iff.mpr fun h' ↦ (hn h').elim,
          Set.indicator_of_notMem (show k ∉ {k : ℤ | k ≤ k₀} from h)]
    have hfun : (fun k : ℤ ↦ if (2 : ℝ) ^ k ≤ (2 : ℝ) ^ k₀ then
        ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
          ν (shiftedDyadicCube e k (shiftedDyadicIndex e k x)) else 0) =
        ({k : ℤ | k ≤ k₀}).indicator a := funext hiff
    rw [hfun, ← tsum_subtype {k : ℤ | k ≤ k₀} a]
    let φ : ℕ ≃ {k : ℤ | k ≤ k₀} :=
      { toFun := fun n ↦ ⟨k₀ - (n : ℤ), by simp⟩
        invFun := fun k ↦ (k₀ - k.1).toNat
        left_inv := fun n ↦ by simp
        right_inv := fun k ↦ by
          ext; dsimp
          have hk : k.1 ≤ k₀ := k.2
          omega }
    exact (φ.tsum_eq fun k ↦ a k.1).symm
  have hpart : ∀ M : ℕ,
      finiteDyadicRiesz e p k₀ M ν x = ∑ n ∈ Finset.range (M + 1), a (k₀ - (n : ℤ)) := by
    intro M
    rw [finiteDyadicRiesz_def]
    symm
    refine Finset.sum_bij (fun n _ ↦ k₀ - (n : ℤ)) ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_range] at hn
      rw [Finset.mem_Icc]
      omega
    · intro n₁ _ n₂ _ h
      omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      refine ⟨(k₀ - k).toNat, Finset.mem_range.mpr ?_, ?_⟩
      · omega
      · omega
    · intro n _
      rfl
  simp_rw [hpart, hdyadic]
  exact (ENNReal.tendsto_nat_tsum _).comp (tendsto_add_atTop_nat 1)

end BasicAPI

/-! ### 2. Tonelli Self-Adjointness -/

section SelfAdjointness

/-- Tonelli self-adjointness of `finiteDyadicRieszFn` and `finiteDyadicRiesz`:
`∫ x, finiteDyadicRieszFn e p k₀ M g x dν = ∫ y, g y * finiteDyadicRiesz e p k₀ M ν y dy`. -/
theorem lintegral_finiteDyadicRieszFn_eq {N : ℕ} (e : Fin N → Fin 3) (p : ℝ) (k₀ : ℤ) (M : ℕ)
    (ν : Measure (EuclideanSpace ℝ (Fin N))) {g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ x, finiteDyadicRieszFn e p k₀ M g x ∂ν =
      ∫⁻ y, g y * finiteDyadicRiesz e p k₀ M ν y ∂volume := by
  have hterm : ∀ k : ℤ,
      (∫⁻ x, (volume.withDensity g) (shiftedDyadicCube e k (shiftedDyadicIndex e k x)) ∂ν) =
        ∫⁻ y, g y * ν (shiftedDyadicCube e k (shiftedDyadicIndex e k y)) ∂volume := fun k ↦ by
    have hdecomp₁ : (fun x : EuclideanSpace ℝ (Fin N) ↦
        (volume.withDensity g) (shiftedDyadicCube e k (shiftedDyadicIndex e k x))) =
        fun x ↦ ∑' m : Fin N → ℤ,
          (shiftedDyadicCube e k m).indicator
            (fun _ ↦ ∫⁻ y in shiftedDyadicCube e k m, g y ∂volume) x := by
      ext x
      symm
      refine (tsum_eq_single (shiftedDyadicIndex e k x) fun m hm ↦
        indicator_of_notMem (fun hx ↦ hm (mem_shiftedDyadicCube.1 hx).symm) _).trans ?_
      rw [indicator_of_mem (mem_shiftedDyadicCube_self e k x),
        withDensity_apply _ (measurableSet_shiftedDyadicCube e k _)]
    have hdecomp₂ : (fun y : EuclideanSpace ℝ (Fin N) ↦
        g y * ν (shiftedDyadicCube e k (shiftedDyadicIndex e k y))) =
        fun y ↦ ∑' m : Fin N → ℤ,
          (shiftedDyadicCube e k m).indicator
            (fun y ↦ g y * ν (shiftedDyadicCube e k m)) y := by
      ext y
      symm
      refine (tsum_eq_single (shiftedDyadicIndex e k y) fun m hm ↦
        indicator_of_notMem (fun hy ↦ hm (mem_shiftedDyadicCube.1 hy).symm) _).trans ?_
      rw [indicator_of_mem (mem_shiftedDyadicCube_self e k y)]
    calc ∫⁻ x, (volume.withDensity g) (shiftedDyadicCube e k (shiftedDyadicIndex e k x)) ∂ν
        = ∫⁻ x, ∑' m : Fin N → ℤ,
            (shiftedDyadicCube e k m).indicator
              (fun _ ↦ ∫⁻ y in shiftedDyadicCube e k m, g y ∂volume) x ∂ν := by
          rw [hdecomp₁]
      _ = ∑' m : Fin N → ℤ, ∫⁻ x,
            (shiftedDyadicCube e k m).indicator
              (fun _ ↦ ∫⁻ y in shiftedDyadicCube e k m, g y ∂volume) x ∂ν :=
          lintegral_tsum fun m ↦ (measurable_const.indicator
            (measurableSet_shiftedDyadicCube e k m)).aemeasurable
      _ = ∑' m : Fin N → ℤ, ∫⁻ y,
            (shiftedDyadicCube e k m).indicator
              (fun y ↦ g y * ν (shiftedDyadicCube e k m)) y ∂volume := by
          refine tsum_congr fun m ↦ ?_
          rw [lintegral_indicator (measurableSet_shiftedDyadicCube e k m), setLIntegral_const,
            lintegral_indicator (measurableSet_shiftedDyadicCube e k m),
            lintegral_mul_const _ hg, mul_comm]
      _ = ∫⁻ y, ∑' m : Fin N → ℤ,
            (shiftedDyadicCube e k m).indicator
              (fun y ↦ g y * ν (shiftedDyadicCube e k m)) y ∂volume :=
          (lintegral_tsum fun m ↦ ((hg.mul measurable_const).indicator
            (measurableSet_shiftedDyadicCube e k m)).aemeasurable).symm
      _ = ∫⁻ y, g y * ν (shiftedDyadicCube e k (shiftedDyadicIndex e k y)) ∂volume := by
          rw [hdecomp₂]
  simp only [finiteDyadicRieszFn_def, finiteDyadicRiesz_def]
  rw [lintegral_finsetSum (f := fun k x ↦ ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
        (volume.withDensity g) (shiftedDyadicCube e k (shiftedDyadicIndex e k x))) _ fun k _ ↦
      (measurable_const.mul (measurable_cubeMeasure e k (volume.withDensity g)))]
  simp_rw [Finset.mul_sum]
  rw [lintegral_finsetSum (f := fun k y ↦ g y *
        (ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
          ν (shiftedDyadicCube e k (shiftedDyadicIndex e k y)))) _ fun k _ ↦
      (hg.mul (measurable_const.mul (measurable_cubeMeasure e k ν)))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [lintegral_const_mul _ (measurable_cubeMeasure e k (volume.withDensity g)), hterm k,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y ↦ ?_
  ring

end SelfAdjointness

/-! ### 3. Finite Forest Covering, `L^{s'}` Finiteness, and Compact Support -/

section ForestCovering

/-- Every bounded set `K : Set (EuclideanSpace ℝ (Fin N))` is covered at scale `k` by a finite
collection of shifted dyadic cubes `shiftedDyadicCube e k m` (`m ∈ S`). -/
theorem exists_finset_topCubes_cover {N : ℕ} (e : Fin N → Fin 3) (k : ℤ)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : Bornology.IsBounded K) :
    ∃ S : Finset (Fin N → ℤ), K ⊆ ⋃ m ∈ S, shiftedDyadicCube e k m := by
  obtain ⟨R, hR⟩ := hK.subset_closedBall (0 : EuclideanSpace ℝ (Fin N))
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  let R₀ : ℝ := max R 0
  let a : ℤ := ⌊-R₀ / (2 : ℝ) ^ k - 1⌋
  let b : ℤ := ⌈R₀ / (2 : ℝ) ^ k⌉
  refine ⟨Fintype.piFinset fun _ : Fin N ↦ Finset.Icc a b, fun x hx ↦ ?_⟩
  refine Set.mem_iUnion₂.mpr ⟨shiftedDyadicIndex e k x, ?_, mem_shiftedDyadicCube_self e k x⟩
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc, shiftedDyadicIndex_apply]
  have hx_norm : ‖x‖ ≤ R₀ := by
    have hxb : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R := hR hx
    rw [Metric.mem_closedBall, dist_zero_right] at hxb
    exact hxb.trans (le_max_left R 0)
  have hxi_abs : |x i| ≤ R₀ := by
    have hle : |x i| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    exact hle.trans hx_norm
  have hxi : -R₀ ≤ x i ∧ x i ≤ R₀ := abs_le.mp hxi_abs
  have hs0 : 0 ≤ shiftFrac (e i) k := shiftFrac_nonneg (e i) k
  have hs1 : shiftFrac (e i) k < 1 := shiftFrac_lt_one (e i) k
  have hdiv1 : -R₀ / (2 : ℝ) ^ k ≤ x i / (2 : ℝ) ^ k :=
    div_le_div_of_nonneg_right hxi.1 h2k.le
  have hdiv2 : x i / (2 : ℝ) ^ k ≤ R₀ / (2 : ℝ) ^ k :=
    div_le_div_of_nonneg_right hxi.2 h2k.le
  refine ⟨?_, ?_⟩
  · exact Int.floor_mono (by linarith)
  · have hlt : x i / (2 : ℝ) ^ k - shiftFrac (e i) k ≤ R₀ / (2 : ℝ) ^ k := by linarith
    exact (Int.floor_le_ceil _).trans (Int.ceil_mono hlt)

private lemma finiteDyadicRiesz_eq_zero_of_notMem_topCover {N : ℕ} (e : Fin N → Fin 3) (p : ℝ)
    (k₀ : ℤ) (M : ℕ) {ν : Measure (EuclideanSpace ℝ (Fin N))}
    {K : Set (EuclideanSpace ℝ (Fin N))} (hsupp : ν Kᶜ = 0)
    {S : Finset (Fin N → ℤ)} (hcov : K ⊆ ⋃ m ∈ S, shiftedDyadicCube e k₀ m)
    {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∉ ⋃ m ∈ S, shiftedDyadicCube e k₀ m) :
    finiteDyadicRiesz e p k₀ M ν x = 0 := by
  rw [finiteDyadicRiesz_def]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk_le : k ≤ k₀ := (Finset.mem_Icc.mp hk).2
  have hsub : shiftedDyadicCube e k (shiftedDyadicIndex e k x) ⊆
      shiftedDyadicCube e k₀ (shiftedDyadicIndex e k₀ x) :=
    shiftedDyadicCube_subset_of_le hk_le (mem_shiftedDyadicCube_self e k x)
  have hdisj : shiftedDyadicCube e k₀ (shiftedDyadicIndex e k₀ x) ⊆ Kᶜ := by
    intro y hy hK
    obtain ⟨m, hmS, hym⟩ := Set.mem_iUnion₂.mp (hcov hK)
    have hidx : shiftedDyadicIndex e k₀ x = m := by
      have hx_eq : shiftedDyadicIndex e k₀ x = shiftedDyadicIndex e k₀ y :=
        (mem_shiftedDyadicCube.mp hy).symm
      rw [hx_eq, mem_shiftedDyadicCube.mp hym]
    apply hx
    refine Set.mem_iUnion₂.mpr ⟨m, hmS, ?_⟩
    rw [← hidx]
    exact mem_shiftedDyadicCube_self e k₀ x
  have hν0 : ν (shiftedDyadicCube e k (shiftedDyadicIndex e k x)) = 0 :=
    le_antisymm ((measure_mono (hsub.trans hdisj)).trans hsupp.le) zero_le
  rw [hν0, mul_zero]

/-- For any finite measure `ν` supported on a bounded set `K` (`ν Kᶜ = 0`) and any `s' > 0`,
`finiteDyadicRiesz e p k₀ M ν` belongs to `L^{s'}(dx)` on `EuclideanSpace ℝ (Fin N)`. -/
theorem lintegral_finiteDyadicRiesz_rpow_lt_top {N : ℕ} (e : Fin N → Fin 3) (p : ℝ) (k₀ : ℤ)
    (M : ℕ) {ν : Measure (EuclideanSpace ℝ (Fin N))} {K : Set (EuclideanSpace ℝ (Fin N))}
    (hsupp : ν Kᶜ = 0) (hK : Bornology.IsBounded K) (hν : ν Set.univ < ⊤)
    {s' : ℝ} (hs' : 0 < s') :
    ∫⁻ x, finiteDyadicRiesz e p k₀ M ν x ^ s' ∂volume < ⊤ := by
  obtain ⟨S, hcov⟩ := exists_finset_topCubes_cover e k₀ hK
  let U : Set (EuclideanSpace ℝ (Fin N)) := ⋃ m ∈ S, shiftedDyadicCube e k₀ m
  let C₀ : ℝ≥0∞ := ∑ k ∈ Finset.Icc (k₀ - (M : ℤ)) k₀,
    ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ)))
  let C : ℝ≥0∞ := C₀ * ν Set.univ
  have hC0_lt : C₀ < ⊤ := ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top
  have hC_lt : C < ⊤ := ENNReal.mul_lt_top hC0_lt hν
  have hpt : ∀ x, finiteDyadicRiesz e p k₀ M ν x ^ s' ≤ U.indicator (fun _ ↦ C ^ s') x := by
    intro x
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]
      refine ENNReal.rpow_le_rpow ?_ hs'.le
      rw [finiteDyadicRiesz_def]
      calc ∑ k ∈ Finset.Icc (k₀ - (M : ℤ)) k₀,
              ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
                ν (shiftedDyadicCube e k (shiftedDyadicIndex e k x))
          ≤ ∑ k ∈ Finset.Icc (k₀ - (M : ℤ)) k₀,
              ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) * ν Set.univ := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (measure_mono (Set.subset_univ _)) zero_le
        _ = C := (Finset.sum_mul _ _ _).symm
    · rw [Set.indicator_of_notMem hx,
        finiteDyadicRiesz_eq_zero_of_notMem_topCover e p k₀ M hsupp hcov hx,
        ENNReal.zero_rpow_of_pos hs']
  have hU_meas : MeasurableSet U :=
    Finset.measurableSet_biUnion S fun m _ ↦ measurableSet_shiftedDyadicCube e k₀ m
  have hU_vol : volume U < ⊤ := by
    refine (measure_biUnion_finset_le S (fun m ↦ shiftedDyadicCube e k₀ m)).trans_lt ?_
    exact ENNReal.sum_lt_top.mpr fun m _ ↦ (volume_shiftedDyadicCube_ne_top e k₀ m).lt_top
  calc ∫⁻ x, finiteDyadicRiesz e p k₀ M ν x ^ s' ∂volume
      ≤ ∫⁻ x, U.indicator (fun _ ↦ C ^ s') x ∂volume := lintegral_mono hpt
    _ = C ^ s' * volume U := by
        rw [lintegral_indicator hU_meas, setLIntegral_const]
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hs'.le hC_lt.ne) hU_vol

/-- For any measure `ν` supported on a bounded set `K` (`ν Kᶜ = 0`) and any `α > 0`, the real
function `x ↦ (finiteDyadicRiesz e p k₀ M ν x).toReal ^ α` has compact support. -/
theorem hasCompactSupport_finiteDyadicRiesz_toReal {N : ℕ} (e : Fin N → Fin 3) (p : ℝ) (k₀ : ℤ)
    (M : ℕ) {ν : Measure (EuclideanSpace ℝ (Fin N))} {K : Set (EuclideanSpace ℝ (Fin N))}
    (hsupp : ν Kᶜ = 0) (hK : Bornology.IsBounded K) {α : ℝ} (hα : 0 < α) :
    HasCompactSupport fun x ↦ (finiteDyadicRiesz e p k₀ M ν x).toReal ^ α := by
  obtain ⟨S, hcov⟩ := exists_finset_topCubes_cover e k₀ hK
  let U : Set (EuclideanSpace ℝ (Fin N)) := ⋃ m ∈ S, shiftedDyadicCube e k₀ m
  have hsupp_sub : Function.support (fun x ↦ (finiteDyadicRiesz e p k₀ M ν x).toReal ^ α) ⊆ U := by
    intro x hx
    by_contra hxU
    have h0 : finiteDyadicRiesz e p k₀ M ν x = 0 :=
      finiteDyadicRiesz_eq_zero_of_notMem_topCover e p k₀ M hsupp hcov hxU
    apply hx
    simp [h0, Real.zero_rpow hα.ne']
  have hU_bdd : Bornology.IsBounded U := by
    refine (Bornology.isBounded_biUnion S.finite_toSet).2 fun m _ ↦ ?_
    obtain ⟨y, hy⟩ := shiftedDyadicCube_nonempty e k₀ m
    exact Metric.isBounded_closedBall.subset (shiftedDyadicCube_subset_closedBall hy)
  exact HasCompactSupport.of_support_subset_isCompact hU_bdd.isCompact_closure
    (hsupp_sub.trans subset_closure)

end ForestCovering

/-! ### 4. Pointwise Kernel Domination by the Bessel Kernel -/

section BesselDomination

private lemma sum_zpow_rpow_le_of_le {a : ℝ} (ha : a < 0) (k_min k₀ : ℤ) :
    ∑ k ∈ Finset.Icc k_min k₀, ((2 : ℝ) ^ k) ^ a ≤
      ((2 : ℝ) ^ k_min) ^ a / (1 - (2 : ℝ) ^ a) := by
  have h2a_nn : 0 ≤ (2 : ℝ) ^ a := Real.rpow_nonneg zero_le_two a
  have h2a_lt1 : (2 : ℝ) ^ a < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two ha
  have hden_pos : 0 < 1 - (2 : ℝ) ^ a := sub_pos.mpr h2a_lt1
  by_cases hle : k_min ≤ k₀
  · let r : ℝ := (2 : ℝ) ^ a
    have hsum_eq : ∑ k ∈ Finset.Icc k_min k₀, ((2 : ℝ) ^ k) ^ a =
        ∑ i ∈ Finset.range (k₀ - k_min + 1).toNat, ((2 : ℝ) ^ k_min) ^ a * r ^ i := by
      refine Finset.sum_bij (fun k _ ↦ (k - k_min).toNat) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_range]
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        rw [Finset.mem_Icc] at hk₁ hk₂
        omega
      · intro i hi
        rw [Finset.mem_range] at hi
        refine ⟨k_min + (i : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have hkm : k = k_min + ((k - k_min).toNat : ℤ) := by omega
        conv_lhs => rw [hkm]
        rw [zpow_add₀ two_ne_zero, zpow_natCast,
          Real.mul_rpow (zpow_nonneg zero_le_two _) (pow_nonneg zero_le_two _),
          ← Real.rpow_natCast (2 : ℝ) _, ← Real.rpow_mul zero_le_two,
          mul_comm ((k - k_min).toNat : ℝ) a, Real.rpow_mul zero_le_two,
          Real.rpow_natCast]
    rw [hsum_eq, ← Finset.mul_sum, geom_sum_eq h2a_lt1.ne,
      ← neg_div_neg_eq (r ^ (k₀ - k_min + 1).toNat - 1) (r - 1), neg_sub, neg_sub,
      mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    calc ((2 : ℝ) ^ k_min) ^ a * (1 - r ^ (k₀ - k_min + 1).toNat)
        ≤ ((2 : ℝ) ^ k_min) ^ a * 1 := by
          gcongr
          linarith [pow_nonneg h2a_nn (k₀ - k_min + 1).toNat]
      _ = ((2 : ℝ) ^ k_min) ^ a := mul_one _
  · have hemp : Finset.Icc k_min k₀ = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity

/-- Pointwise domination of `finiteDyadicRieszFn e p k₀ M g x` by the convolution of `g` with
`TauCeti.besselKernel p`, with a constant independent of `e`, `k₀` (subject to `2 ^ k₀ ≤ R₀`),
`M`, `g`, and `x`. -/
theorem finiteDyadicRieszFn_le_besselKernel_convolution {N : ℕ} [NeZero N] {p R₀ : ℝ}
    (hp : 0 < p) (hpN : p < (N : ℝ)) (hR₀ : 0 < R₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : Fin N → Fin 3) (k₀ : ℤ), (2 : ℝ) ^ k₀ ≤ R₀ →
      ∀ (M : ℕ) {g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞}, Measurable g →
        ∀ x : EuclideanSpace ℝ (Fin N),
          finiteDyadicRieszFn e p k₀ M g x ≤
            ENNReal.ofReal C *
              ∫⁻ y, ENNReal.ofReal (TauCeti.besselKernel p (x - y)) * g y ∂volume := by
  have hN_pos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  have hR₁_pos : 0 < Real.sqrt N * R₀ := mul_pos hN_pos hR₀
  obtain ⟨c₀, hc₀, hlow⟩ :=
    besselKernel_lower_near_zero (E := EuclideanSpace ℝ (Fin N)) hp hR₁_pos
  have h2pn_lt1 : (2 : ℝ) ^ (p - (N : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hpN)
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (p - (N : ℝ)) := sub_pos.mpr h2pn_lt1
  let C : ℝ := c₀⁻¹ * (Real.sqrt N) ^ ((N : ℝ) - p) / (1 - (2 : ℝ) ^ (p - (N : ℝ)))
  have hC_pos : 0 < C := by positivity
  classical
  refine ⟨C, hC_pos, fun e k₀ hk₀ M g hg x ↦ ?_⟩
  let Q : ℤ → Set (EuclideanSpace ℝ (Fin N)) :=
    fun k ↦ shiftedDyadicCube e k (shiftedDyadicIndex e k x)
  have hQ_meas : ∀ k : ℤ, MeasurableSet (Q k) := fun k ↦ measurableSet_shiftedDyadicCube e k _
  have hrew : finiteDyadicRieszFn e p k₀ M g x =
      ∫⁻ y, (∑ k ∈ Finset.Icc (k₀ - (M : ℤ)) k₀,
        (Q k).indicator (fun _ ↦ ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ)))) y) *
          g y ∂volume := by
    rw [finiteDyadicRieszFn_def, finiteDyadicRiesz_def]
    have hterm : ∀ k : ℤ,
        ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) * (volume.withDensity g) (Q k) =
          ∫⁻ y, (Q k).indicator (fun _ ↦ ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ)))) y *
            g y ∂volume := fun k ↦ by
      rw [withDensity_apply _ (hQ_meas k), ← lintegral_indicator (hQ_meas k),
        ← lintegral_const_mul _ (hg.indicator (hQ_meas k))]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ Q k
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, mul_comm]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul, mul_zero]
    have hsum_eq : (∑ k ∈ Finset.Icc (k₀ - (M : ℤ)) k₀,
        ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) * (volume.withDensity g) (Q k)) =
        ∑ k ∈ Finset.Icc (k₀ - (M : ℤ)) k₀,
          ∫⁻ y, (Q k).indicator (fun _ ↦ ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ)))) y *
            g y ∂volume := Finset.sum_congr rfl fun k _ ↦ hterm k
    change (∑ k ∈ Finset.Icc (k₀ - (M : ℤ)) k₀,
        ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) * (volume.withDensity g) (Q k)) = _
    rw [hsum_eq, ← lintegral_finsetSum (f := fun k y ↦
        (Q k).indicator (fun _ ↦ ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ)))) y * g y)
      _ fun k _ ↦ ((measurable_const.indicator (hQ_meas k)).mul hg)]
    refine lintegral_congr fun y ↦ ?_
    rw [Finset.sum_mul]
  have hker_ae : ∀ᵐ y ∂volume,
      (∑ k ∈ Finset.Icc (k₀ - (M : ℤ)) k₀,
        (Q k).indicator (fun _ ↦ ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ)))) y) * g y ≤
        ENNReal.ofReal C * (ENNReal.ofReal (TauCeti.besselKernel p (x - y)) * g y) := by
    have hnt : Nontrivial (EuclideanSpace ℝ (Fin N)) := by
      refine ⟨⟨0, EuclideanSpace.single 0 1, fun h ↦ ?_⟩⟩
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v 0) h
    have hae : ∀ᵐ y ∂volume, y ≠ x := by
      rw [ae_iff, show {y : EuclideanSpace ℝ (Fin N) | ¬ y ≠ x} = {x} by ext; simp]
      exact measure_singleton x
    filter_upwards [hae] with y hyx
    rw [← mul_assoc]
    gcongr
    by_cases hy0 : y ∈ Q k₀
    · have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx.symm)
      have hnorm_le_k₀ : ‖x - y‖ ≤ Real.sqrt N * (2 : ℝ) ^ k₀ := by
        have hsub := shiftedDyadicCube_subset_closedBall (mem_shiftedDyadicCube_self e k₀ x) hy0
        rwa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hsub
      have hnorm_le_R₁ : ‖x - y‖ ≤ Real.sqrt N * R₀ :=
        hnorm_le_k₀.trans (mul_le_mul_of_nonneg_left hk₀ hN_pos.le)
      have hlow_y := hlow (x - y) hnorm_pos hnorm_le_R₁
      rw [finrank_euclideanSpace_fin] at hlow_y
      obtain ⟨j, hj⟩ := exists_mem_Ico_zpow (show 0 < ‖x - y‖ / Real.sqrt N by positivity)
        one_lt_two
      let k_min : ℤ := if (2 : ℝ) ^ j = ‖x - y‖ / Real.sqrt N then j else j + 1
      have hk_min_ge : ‖x - y‖ / Real.sqrt N ≤ (2 : ℝ) ^ k_min := by
        dsimp only [k_min]
        split_ifs with heq
        · exact heq.symm.le
        · exact hj.2.le
      have hk_ge : ∀ k ∈ Finset.Icc (k₀ - (M : ℤ)) k₀, y ∈ Q k → k_min ≤ k := fun k _ hyk ↦ by
        have hdist : ‖x - y‖ ≤ Real.sqrt N * (2 : ℝ) ^ k := by
          have hsub := shiftedDyadicCube_subset_closedBall (mem_shiftedDyadicCube_self e k x) hyk
          rwa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hsub
        have hdiv : ‖x - y‖ / Real.sqrt N ≤ (2 : ℝ) ^ k := (div_le_iff₀ hN_pos).mpr (by linarith)
        dsimp only [k_min]
        split_ifs with heq
        · exact (zpow_le_zpow_iff_right₀ one_lt_two).mp (heq ▸ hdiv)
        · have hlt : (2 : ℝ) ^ j < (2 : ℝ) ^ k :=
            lt_of_le_of_ne (hj.1.trans hdiv) fun h ↦ heq (le_antisymm hj.1 (h ▸ hdiv))
          have hjk : j < k := (zpow_lt_zpow_iff_right₀ one_lt_two).mp hlt
          omega
      have hreal_sum : ∑ k ∈ Finset.Icc (k₀ - (M : ℤ)) k₀,
          (if y ∈ Q k then ((2 : ℝ) ^ k) ^ (p - (N : ℝ)) else 0) ≤
          ((2 : ℝ) ^ k_min) ^ (p - (N : ℝ)) / (1 - (2 : ℝ) ^ (p - (N : ℝ))) := by
        have hsub_sum : ∑ k ∈ Finset.Icc (k₀ - (M : ℤ)) k₀,
            (if y ∈ Q k then ((2 : ℝ) ^ k) ^ (p - (N : ℝ)) else 0) ≤
            ∑ k ∈ Finset.Icc k_min k₀, ((2 : ℝ) ^ k) ^ (p - (N : ℝ)) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
          intro k hk
          rw [Finset.mem_filter, Finset.mem_Icc] at hk
          exact Finset.mem_Icc.mpr ⟨hk_ge k (Finset.mem_Icc.mpr hk.1) hk.2, hk.1.2⟩
        exact hsub_sum.trans (sum_zpow_rpow_le_of_le (sub_neg.mpr hpN) k_min k₀)
      have hk_min_rpow : ((2 : ℝ) ^ k_min) ^ (p - (N : ℝ)) ≤
          (Real.sqrt N) ^ ((N : ℝ) - p) * ‖x - y‖ ^ (p - (N : ℝ)) := by
        calc ((2 : ℝ) ^ k_min) ^ (p - (N : ℝ))
            ≤ (‖x - y‖ / Real.sqrt N) ^ (p - (N : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hk_min_ge (sub_neg.mpr hpN).le
          _ = (Real.sqrt N) ^ ((N : ℝ) - p) * ‖x - y‖ ^ (p - (N : ℝ)) := by
              rw [div_eq_mul_inv, mul_comm, Real.mul_rpow (by positivity) hnorm_pos.le,
                Real.inv_rpow hN_pos.le, ← Real.rpow_neg hN_pos.le, neg_sub]
      have hreal_bound : ∑ k ∈ Finset.Icc (k₀ - (M : ℤ)) k₀,
          (if y ∈ Q k then ((2 : ℝ) ^ k) ^ (p - (N : ℝ)) else 0) ≤
          C * TauCeti.besselKernel p (x - y) := by
        calc ∑ k ∈ Finset.Icc (k₀ - (M : ℤ)) k₀,
              (if y ∈ Q k then ((2 : ℝ) ^ k) ^ (p - (N : ℝ)) else 0)
            ≤ ((2 : ℝ) ^ k_min) ^ (p - (N : ℝ)) / (1 - (2 : ℝ) ^ (p - (N : ℝ))) := hreal_sum
          _ ≤ ((Real.sqrt N) ^ ((N : ℝ) - p) * ‖x - y‖ ^ (p - (N : ℝ))) /
                (1 - (2 : ℝ) ^ (p - (N : ℝ))) :=
              div_le_div_of_nonneg_right hk_min_rpow hden_pos.le
          _ ≤ ((Real.sqrt N) ^ ((N : ℝ) - p) * (c₀⁻¹ * TauCeti.besselKernel p (x - y))) /
                (1 - (2 : ℝ) ^ (p - (N : ℝ))) := by
              gcongr
              exact (le_inv_mul_iff₀ hc₀).mpr hlow_y
          _ = C * TauCeti.besselKernel p (x - y) := by
              dsimp only [C]; ring
      have heq_ofReal : (∑ k ∈ Finset.Icc (k₀ - (M : ℤ)) k₀,
          (Q k).indicator (fun _ ↦ ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ)))) y) =
          ENNReal.ofReal (∑ k ∈ Finset.Icc (k₀ - (M : ℤ)) k₀,
            if y ∈ Q k then ((2 : ℝ) ^ k) ^ (p - (N : ℝ)) else 0) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by split_ifs <;> positivity)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hyk : y ∈ Q k
        · rw [Set.indicator_of_mem hyk, ite_eq_left_iff.mpr fun h ↦ (h hyk).elim]
        · rw [Set.indicator_of_notMem hyk, ite_eq_right_iff.mpr fun h ↦ (hyk h).elim,
            ENNReal.ofReal_zero]
      rw [heq_ofReal, ← ENNReal.ofReal_mul hC_pos.le]
      exact ENNReal.ofReal_le_ofReal hreal_bound
    · have hzero : (∑ k ∈ Finset.Icc (k₀ - (M : ℤ)) k₀,
          (Q k).indicator (fun _ ↦ ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ)))) y) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hle : k ≤ k₀ := (Finset.mem_Icc.mp hk).2
        have hyk : y ∉ Q k := fun hyk ↦
          hy0 (shiftedDyadicCube_subset_of_le hle (mem_shiftedDyadicCube_self e k x) hyk)
        exact Set.indicator_of_notMem hyk _
      rw [hzero]
      exact zero_le
  calc finiteDyadicRieszFn e p k₀ M g x
      = ∫⁻ y, (∑ k ∈ Finset.Icc (k₀ - (M : ℤ)) k₀,
          (Q k).indicator (fun _ ↦ ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ)))) y) *
            g y ∂volume := hrew
    _ ≤ ∫⁻ y, ENNReal.ofReal C * (ENNReal.ofReal (TauCeti.besselKernel p (x - y)) * g y) ∂volume :=
        lintegral_mono_ae hker_ae
    _ = ENNReal.ofReal C *
          ∫⁻ y, ENNReal.ofReal (TauCeti.besselKernel p (x - y)) * g y ∂volume :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end BesselDomination

/-! ### 5. Dyadic Maria Maximum Principle -/

section MariaMaximumPrinciple

/-- **Dyadic Maria maximum principle** for the finite-tree iterated dual potential: if `μ` is
supported in `S` (`μ Sᶜ = 0`) and `finiteDyadicDualPotential e p s' k₀ M μ z ≤ L` for all
`z ∈ S`, then `finiteDyadicDualPotential e p s' k₀ M μ x ≤ (2 ^ p / (2 ^ p - 1)) * L` for all
`x : EuclideanSpace ℝ (Fin N)`. -/
theorem finiteDyadicDualPotential_le_of_support_bound {N : ℕ} (e : Fin N → Fin 3)
    {p s' : ℝ} (hp : 0 < p) (hs' : 1 < s') (k₀ : ℤ) (M : ℕ)
    {μ : Measure (EuclideanSpace ℝ (Fin N))} {S : Set (EuclideanSpace ℝ (Fin N))} {L : ℝ≥0∞}
    (hsupp : μ Sᶜ = 0)
    (hbound : ∀ z ∈ S, finiteDyadicDualPotential e p s' k₀ M μ z ≤ L)
    (x : EuclideanSpace ℝ (Fin N)) :
    finiteDyadicDualPotential e p s' k₀ M μ x ≤
      ENNReal.ofReal ((2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1)) * L := by
  let I : Finset ℤ := Finset.Icc (k₀ - (M : ℤ)) k₀
  let Q : ℤ → Set (EuclideanSpace ℝ (Fin N)) :=
    fun k ↦ shiftedDyadicCube e k (shiftedDyadicIndex e k x)
  let g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞ :=
    fun y ↦ finiteDyadicRiesz e p k₀ M μ y ^ (s' - 1)
  have hs1 : 0 < s' - 1 := sub_pos.mpr hs'
  classical
  let I_pos : Finset ℤ := I.filter fun k ↦ 0 < μ (Q k)
  by_cases hne : I_pos.Nonempty
  · let k₁ : ℤ := I_pos.min' hne
    have hk₁_mem : k₁ ∈ I_pos := I_pos.min'_mem hne
    have hk₁_I : k₁ ∈ I := (Finset.mem_filter.mp hk₁_mem).1
    have hk₁_lo : k₀ - (M : ℤ) ≤ k₁ := (Finset.mem_Icc.mp hk₁_I).1
    have hk₁_hi : k₁ ≤ k₀ := (Finset.mem_Icc.mp hk₁_I).2
    have hk₁_pos : 0 < μ (Q k₁) := (Finset.mem_filter.mp hk₁_mem).2
    have hmin : ∀ k ∈ I, k < k₁ → μ (Q k) = 0 := by
      intro k hkI hkk₁
      by_contra hne0
      have hpos : 0 < μ (Q k) := (pos_iff_ne_zero (a := μ (Q k))).mpr hne0
      have hk_mem : k ∈ I_pos := Finset.mem_filter.mpr ⟨hkI, hpos⟩
      exact absurd (I_pos.min'_le k hk_mem) (not_le_of_gt hkk₁)
    have hQS_nonempty : (Q k₁ ∩ S).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hsub : Q k₁ ⊆ Sᶜ := fun y hy hyS ↦ by
        have hmem : y ∈ (∅ : Set (EuclideanSpace ℝ (Fin N))) := hemp ▸ ⟨hy, hyS⟩
        exact hmem
      have h0 : μ (Q k₁) = 0 := le_antisymm ((measure_mono hsub).trans hsupp.le) zero_le
      exact hk₁_pos.ne' h0
    obtain ⟨z, hzQ, hzS⟩ := hQS_nonempty
    have hz_bound : finiteDyadicDualPotential e p s' k₀ M μ z ≤ L := hbound z hzS
    have hQ_eq_z : ∀ k : ℤ, k₁ ≤ k →
        shiftedDyadicCube e k (shiftedDyadicIndex e k z) = Q k := fun k hk ↦ by
      have hz_in : z ∈ Q k :=
        shiftedDyadicCube_subset_of_le hk (mem_shiftedDyadicCube_self e k₁ x) hzQ
      have hidx : shiftedDyadicIndex e k z = shiftedDyadicIndex e k x :=
        mem_shiftedDyadicCube.mp hz_in
      simp only [Q, hidx]
    have hhi_sum : ∑ k ∈ I.filter (fun k ↦ k₁ ≤ k),
        ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
          (volume.withDensity g) (Q k) ≤ L := by
      calc ∑ k ∈ I.filter (fun k ↦ k₁ ≤ k),
            ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
              (volume.withDensity g) (Q k)
          = ∑ k ∈ I.filter (fun k ↦ k₁ ≤ k),
              ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
                (volume.withDensity g) (shiftedDyadicCube e k (shiftedDyadicIndex e k z)) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [hQ_eq_z k (Finset.mem_filter.mp hk).2]
        _ ≤ ∑ k ∈ I,
              ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
                (volume.withDensity g) (shiftedDyadicCube e k (shiftedDyadicIndex e k z)) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = finiteDyadicDualPotential e p s' k₀ M μ z := by
            rw [finiteDyadicDualPotential_def, finiteDyadicRieszFn_def, finiteDyadicRiesz_def]
        _ ≤ L := hz_bound
    have hlo_sum : ∑ k ∈ I.filter (fun k ↦ k < k₁),
        ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
          (volume.withDensity g) (Q k) ≤
        ENNReal.ofReal (1 / ((2 : ℝ) ^ p - 1)) * L := by
      let T₁ : ℝ≥0∞ :=
        ENNReal.ofReal (((2 : ℝ) ^ k₁) ^ (p - (N : ℝ))) * (volume.withDensity g) (Q k₁)
      have hT₁_le : T₁ ≤ L := by
        calc T₁ ≤ finiteDyadicDualPotential e p s' k₀ M μ z := by
              rw [finiteDyadicDualPotential_def, finiteDyadicRieszFn_def, finiteDyadicRiesz_def]
              refine Finset.single_le_sum (f := fun k ↦
                ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
                  (volume.withDensity g) (shiftedDyadicCube e k (shiftedDyadicIndex e k z)))
                (fun _ _ ↦ zero_le) hk₁_I |>.trans_eq' ?_
              rw [hQ_eq_z k₁ le_rfl]
          _ ≤ L := hz_bound
      have hterm_le : ∀ k ∈ I.filter (fun k ↦ k < k₁),
          ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) * (volume.withDensity g) (Q k) ≤
            ENNReal.ofReal ((2 : ℝ) ^ (p * ((k : ℝ) - (k₁ : ℝ)))) * T₁ := fun k hk ↦ by
        have hkI : k ∈ I := (Finset.mem_filter.mp hk).1
        have hkk₁ : k < k₁ := (Finset.mem_filter.mp hk).2
        have hk_lo : k₀ - (M : ℤ) ≤ k := (Finset.mem_Icc.mp hkI).1
        have hk₁_sub : k₁ - 1 ∈ I := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hμ_prev : μ (Q (k₁ - 1)) = 0 := hmin (k₁ - 1) hk₁_sub (by omega)
        have hg_le : ∀ y ∈ Q k, ∀ w ∈ Q k₁, g y ≤ g w := fun y hy w hw ↦ by
          refine ENNReal.rpow_le_rpow ?_ hs1.le
          rw [finiteDyadicRiesz_def, finiteDyadicRiesz_def]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          by_cases hjk₁ : j < k₁
          · have hy_prev : y ∈ Q (k₁ - 1) :=
              shiftedDyadicCube_subset_of_le (by omega) (mem_shiftedDyadicCube_self e k x) hy
            have hj_sub : shiftedDyadicCube e j (shiftedDyadicIndex e j y) ⊆ Q (k₁ - 1) :=
              (shiftedDyadicCube_subset_of_le (k := k₁ - 1) (by omega)
                (mem_shiftedDyadicCube_self e j y)).trans
                (by rw [mem_shiftedDyadicCube.mp hy_prev])
            have hμ0 : μ (shiftedDyadicCube e j (shiftedDyadicIndex e j y)) = 0 :=
              le_antisymm ((measure_mono hj_sub).trans hμ_prev.le) zero_le
            rw [hμ0, mul_zero]
            exact zero_le
          · push Not at hjk₁
            have hy_j : y ∈ Q j :=
              shiftedDyadicCube_subset_of_le (by omega) (mem_shiftedDyadicCube_self e k x) hy
            have hw_j : w ∈ Q j :=
              shiftedDyadicCube_subset_of_le hjk₁ (mem_shiftedDyadicCube_self e k₁ x) hw
            have hy_eq : shiftedDyadicIndex e j y = shiftedDyadicIndex e j x :=
              mem_shiftedDyadicCube.mp hy_j
            have hw_eq : shiftedDyadicIndex e j w = shiftedDyadicIndex e j x :=
              mem_shiftedDyadicCube.mp hw_j
            rw [hy_eq, hw_eq]
        have hpt_y : ∀ y ∈ Q k,
            volume (Q k₁) * g y ≤ (volume.withDensity g) (Q k₁) := fun y hy ↦ by
          rw [withDensity_apply _ (measurableSet_shiftedDyadicCube e k₁ _), mul_comm,
            ← setLIntegral_const]
          exact setLIntegral_mono' (measurableSet_shiftedDyadicCube e k₁ _)
            fun w hw ↦ hg_le y hy w hw
        have hvol_mul : volume (Q k₁) * (volume.withDensity g) (Q k) ≤
            volume (Q k) * (volume.withDensity g) (Q k₁) := by
          rw [withDensity_apply _ (measurableSet_shiftedDyadicCube e k _),
            ← lintegral_const_mul _ (measurable_finiteDyadicRiesz e p k₀ M μ |>.pow_const _)]
          calc ∫⁻ y in Q k, volume (Q k₁) * g y ∂volume
              ≤ ∫⁻ _y in Q k, (volume.withDensity g) (Q k₁) ∂volume :=
                setLIntegral_mono' (measurableSet_shiftedDyadicCube e k _) hpt_y
            _ = (volume.withDensity g) (Q k₁) * volume (Q k) := setLIntegral_const _ _
            _ = volume (Q k) * (volume.withDensity g) (Q k₁) := mul_comm _ _
        have hvol₁_pos : volume (Q k₁) ≠ 0 :=
          (volume_shiftedDyadicCube_pos e k₁ _).ne'
        have hvol₁_top : volume (Q k₁) ≠ ⊤ := volume_shiftedDyadicCube_ne_top e k₁ _
        have hwd_k : (volume.withDensity g) (Q k) ≤
            (volume (Q k) / volume (Q k₁)) * (volume.withDensity g) (Q k₁) := by
          rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv]
          refine (ENNReal.le_div_iff_mul_le (Or.inl hvol₁_pos) (Or.inl hvol₁_top)).mpr ?_
          rw [mul_comm]
          exact hvol_mul
        have hvol_ratio :
            ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) * (volume (Q k) / volume (Q k₁)) =
              ENNReal.ofReal ((2 : ℝ) ^ (p * ((k : ℝ) - (k₁ : ℝ)))) *
                ENNReal.ofReal (((2 : ℝ) ^ k₁) ^ (p - (N : ℝ))) := by
          rw [volume_shiftedDyadicCube, volume_shiftedDyadicCube]
          have h2kN : (0 : ℝ) < ((2 : ℝ) ^ k) ^ N := pow_pos (zpow_pos two_pos k) N
          have h2k₁N : (0 : ℝ) < ((2 : ℝ) ^ k₁) ^ N := pow_pos (zpow_pos two_pos k₁) N
          rw [← ENNReal.ofReal_div_of_pos h2k₁N,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (zpow_nonneg zero_le_two k) _),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]
          congr 1
          have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
          have h2k₁_pos : (0 : ℝ) < (2 : ℝ) ^ k₁ := zpow_pos two_pos k₁
          have hr1 : ((2 : ℝ) ^ k) ^ (p - (N : ℝ)) * (((2 : ℝ) ^ k) ^ N / ((2 : ℝ) ^ k₁) ^ N) =
              (2 : ℝ) ^ (p * (k : ℝ)) / (2 : ℝ) ^ ((N : ℝ) * (k₁ : ℝ)) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ k) N, ← Real.rpow_natCast ((2 : ℝ) ^ k₁) N,
              mul_div_assoc', ← Real.rpow_add h2k_pos, sub_add_cancel,
              ← Real.rpow_intCast (2 : ℝ) k, ← Real.rpow_intCast (2 : ℝ) k₁,
              ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two,
              mul_comm (k : ℝ) p, mul_comm (k₁ : ℝ) (N : ℝ)]
          have hr2 : (2 : ℝ) ^ (p * ((k : ℝ) - (k₁ : ℝ))) * ((2 : ℝ) ^ k₁) ^ (p - (N : ℝ)) =
              (2 : ℝ) ^ (p * (k : ℝ)) / (2 : ℝ) ^ ((N : ℝ) * (k₁ : ℝ)) := by
            rw [← Real.rpow_intCast (2 : ℝ) k₁, ← Real.rpow_mul zero_le_two,
              ← Real.rpow_add zero_lt_two,
              show p * ((k : ℝ) - (k₁ : ℝ)) + (k₁ : ℝ) * (p - (N : ℝ)) =
                p * (k : ℝ) - (N : ℝ) * (k₁ : ℝ) by ring,
              Real.rpow_sub zero_lt_two]
          rw [hr1, hr2]
        calc ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) * (volume.withDensity g) (Q k)
            ≤ ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
                ((volume (Q k) / volume (Q k₁)) * (volume.withDensity g) (Q k₁)) :=
              mul_le_mul_of_nonneg_left hwd_k zero_le
          _ = (ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) * (volume (Q k) / volume (Q k₁))) *
                (volume.withDensity g) (Q k₁) := by rw [mul_assoc]
          _ = ENNReal.ofReal ((2 : ℝ) ^ (p * ((k : ℝ) - (k₁ : ℝ)))) * T₁ := by
              rw [hvol_ratio, mul_assoc]
      have hgeom : ∑ k ∈ I.filter (fun k ↦ k < k₁),
          ENNReal.ofReal ((2 : ℝ) ^ (p * ((k : ℝ) - (k₁ : ℝ)))) ≤
          ENNReal.ofReal (1 / ((2 : ℝ) ^ p - 1)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.rpow_nonneg zero_le_two _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hreidx : ∑ k ∈ I.filter (fun k ↦ k < k₁),
              (2 : ℝ) ^ (p * ((k : ℝ) - (k₁ : ℝ))) ≤
              ∑ m ∈ Finset.Icc (1 : ℤ) (k₁ - (k₀ - (M : ℤ))), ((2 : ℝ) ^ m) ^ (-p) := by
          refine (Finset.sum_bij_ne_zero (fun k _ _ ↦ k₁ - k) ?_ ?_ ?_ ?_).le
          · intro k hk _
            rw [Finset.mem_filter, Finset.mem_Icc] at hk
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro k₁' _ _ k₂' _ _ h
            omega
          · intro m hm _
            rw [Finset.mem_Icc] at hm
            refine ⟨k₁ - m, Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩,
              (Real.rpow_pos_of_pos zero_lt_two _).ne', by omega⟩
          · intro k _ _
            rw [← Real.rpow_intCast (2 : ℝ) (k₁ - k), ← Real.rpow_mul zero_le_two]
            congr 1
            push_cast
            ring
        have hsum_bd := sum_zpow_rpow_le_of_le (neg_lt_zero.mpr hp) 1 (k₁ - (k₀ - (M : ℤ)))
        have h2p1 : 1 < (2 : ℝ) ^ p := Real.one_lt_rpow one_lt_two hp
        have hden1 : 0 < (2 : ℝ) ^ p - 1 := sub_pos.mpr h2p1
        have hfrac : ((2 : ℝ) ^ (1 : ℤ)) ^ (-p) / (1 - (2 : ℝ) ^ (-p)) =
            1 / ((2 : ℝ) ^ p - 1) := by
          rw [zpow_one, Real.rpow_neg zero_le_two]
          have h2p_ne : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two p).ne'
          field_simp [h2p_ne, hden1.ne']
        exact hreidx.trans (hsum_bd.trans_eq hfrac)
      calc ∑ k ∈ I.filter (fun k ↦ k < k₁),
              ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) * (volume.withDensity g) (Q k)
          ≤ ∑ k ∈ I.filter (fun k ↦ k < k₁),
              ENNReal.ofReal ((2 : ℝ) ^ (p * ((k : ℝ) - (k₁ : ℝ)))) * T₁ :=
            Finset.sum_le_sum hterm_le
        _ = (∑ k ∈ I.filter (fun k ↦ k < k₁),
              ENNReal.ofReal ((2 : ℝ) ^ (p * ((k : ℝ) - (k₁ : ℝ))))) * T₁ :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ ENNReal.ofReal (1 / ((2 : ℝ) ^ p - 1)) * L := mul_le_mul' hgeom hT₁_le
    calc finiteDyadicDualPotential e p s' k₀ M μ x
        = (∑ k ∈ I.filter (fun k ↦ k < k₁),
              ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) * (volume.withDensity g) (Q k)) +
            (∑ k ∈ I.filter (fun k ↦ k₁ ≤ k),
              ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) * (volume.withDensity g) (Q k)) := by
          rw [finiteDyadicDualPotential_def, finiteDyadicRieszFn_def, finiteDyadicRiesz_def]
          simpa only [not_lt] using
            (Finset.sum_filter_add_sum_filter_not I (fun k ↦ k < k₁) _).symm
      _ ≤ ENNReal.ofReal (1 / ((2 : ℝ) ^ p - 1)) * L + L := add_le_add hlo_sum hhi_sum
      _ = ENNReal.ofReal ((2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1)) * L := by
          have h2p1 : 1 < (2 : ℝ) ^ p := Real.one_lt_rpow one_lt_two hp
          have hden : 0 < (2 : ℝ) ^ p - 1 := sub_pos.mpr h2p1
          have heq : 1 / ((2 : ℝ) ^ p - 1) + 1 = (2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1) := by
            field_simp [hden.ne']; ring
          rw [← heq, ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one, add_mul,
            one_mul]
  · push Not at hne
    have hzero_k₀ : μ (Q k₀) = 0 := by
      by_contra hne0
      have hk₀_I : k₀ ∈ I := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      have hk₀_mem : k₀ ∈ I_pos :=
        Finset.mem_filter.mpr ⟨hk₀_I, (pos_iff_ne_zero (a := μ (Q k₀))).mpr hne0⟩
      rw [hne] at hk₀_mem
      exact Finset.notMem_empty _ hk₀_mem
    have hg_zero : ∀ y ∈ Q k₀, g y = 0 := fun y hy ↦ by
      have hriesz0 : finiteDyadicRiesz e p k₀ M μ y = 0 := by
        rw [finiteDyadicRiesz_def]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj_le : j ≤ k₀ := (Finset.mem_Icc.mp hj).2
        have hsub : shiftedDyadicCube e j (shiftedDyadicIndex e j y) ⊆ Q k₀ :=
          (shiftedDyadicCube_subset_of_le hj_le (mem_shiftedDyadicCube_self e j y)).trans
            (by rw [mem_shiftedDyadicCube.mp hy])
        have hμ0 : μ (shiftedDyadicCube e j (shiftedDyadicIndex e j y)) = 0 :=
          le_antisymm ((measure_mono hsub).trans hzero_k₀.le) zero_le
        rw [hμ0, mul_zero]
      dsimp only [g]
      rw [hriesz0, ENNReal.zero_rpow_of_pos hs1]
    have hpot0 : finiteDyadicDualPotential e p s' k₀ M μ x = 0 := by
      rw [finiteDyadicDualPotential_def, finiteDyadicRieszFn_def, finiteDyadicRiesz_def]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_le : k ≤ k₀ := (Finset.mem_Icc.mp hk).2
      have hsub : Q k ⊆ Q k₀ :=
        shiftedDyadicCube_subset_of_le hk_le (mem_shiftedDyadicCube_self e k x)
      have hwd0 : (volume.withDensity g) (Q k) = 0 := by
        rw [withDensity_apply _ (measurableSet_shiftedDyadicCube e k _)]
        refine (lintegral_eq_zero_iff'
          ((measurable_finiteDyadicRiesz e p k₀ M μ |>.pow_const _).aemeasurable)).mpr ?_
        filter_upwards [ae_restrict_mem (measurableSet_shiftedDyadicCube e k _)] with y hy
        exact hg_zero y (hsub hy)
      rw [hwd0, mul_zero]
    rw [hpot0]
    exact zero_le

end MariaMaximumPrinciple

/-! ### 6. Active Non-Vacuity Witness on `ℝ³` -/

section Witness

/-- Active non-vacuity witness on `EuclideanSpace ℝ (Fin 3)` for `μ = Measure.dirac 0`, `p = 2`,
`s' = 2`, `k₀ = 0`, `M = 2`: `0 < finiteDyadicDualPotential 0 2 2 0 2 (Measure.dirac 0) 0 < ⊤`. -/
theorem finiteDyadicDualPotential_witness_fin3 :
    0 < finiteDyadicDualPotential (0 : Fin 3 → Fin 3) 2 2 0 2 (Measure.dirac 0) 0 ∧
      finiteDyadicDualPotential (0 : Fin 3 → Fin 3) 2 2 0 2 (Measure.dirac 0) 0 < ⊤ := by
  let Q0 : Set (EuclideanSpace ℝ (Fin 3)) :=
    shiftedDyadicCube (0 : Fin 3 → Fin 3) 0 (shiftedDyadicIndex (0 : Fin 3 → Fin 3) 0 0)
  have h0_mem : ∀ y ∈ Q0, (0 : EuclideanSpace ℝ (Fin 3)) ∈
      shiftedDyadicCube (0 : Fin 3 → Fin 3) 0 (shiftedDyadicIndex (0 : Fin 3 → Fin 3) 0 y) := by
    intro y hy
    rw [mem_shiftedDyadicCube.mp hy]
    exact mem_shiftedDyadicCube_self (0 : Fin 3 → Fin 3) 0 0
  have hpos : 0 < finiteDyadicDualPotential (0 : Fin 3 → Fin 3) 2 2 0 2 (Measure.dirac 0) 0 := by
    rw [finiteDyadicDualPotential_def, finiteDyadicRieszFn_def, finiteDyadicRiesz_def]
    have h0_in_Icc : (0 : ℤ) ∈ Finset.Icc ((0 : ℤ) - (2 : ℕ)) 0 :=
      Finset.mem_Icc.mpr ⟨by norm_num, le_rfl⟩
    have hpow0 : ENNReal.ofReal (((2 : ℝ) ^ (0 : ℤ)) ^ ((2 : ℝ) - ((3 : ℕ) : ℝ))) = 1 := by
      simp
    have hterm_ge : 1 ≤ ENNReal.ofReal (((2 : ℝ) ^ (0 : ℤ)) ^ ((2 : ℝ) - ((3 : ℕ) : ℝ))) *
        (volume.withDensity fun y ↦
          finiteDyadicRiesz (0 : Fin 3 → Fin 3) 2 0 2 (Measure.dirac 0) y ^ ((2 : ℝ) - 1)) Q0 := by
      rw [hpow0, one_mul, withDensity_apply _ (measurableSet_shiftedDyadicCube _ _ _)]
      have hpt : ∀ y ∈ Q0, (1 : ℝ≥0∞) ≤
          finiteDyadicRiesz (0 : Fin 3 → Fin 3) 2 0 2 (Measure.dirac 0) y ^ ((2 : ℝ) - 1) := by
        intro y hy
        rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one, finiteDyadicRiesz_def]
        refine le_trans ?_ (Finset.single_le_sum (f := fun k ↦
          ENNReal.ofReal (((2 : ℝ) ^ k) ^ ((2 : ℝ) - ((3 : ℕ) : ℝ))) *
            (Measure.dirac 0) (shiftedDyadicCube (0 : Fin 3 → Fin 3) k
              (shiftedDyadicIndex (0 : Fin 3 → Fin 3) k y)))
          (fun _ _ ↦ zero_le) h0_in_Icc)
        rw [hpow0, one_mul, Measure.dirac_apply' _ (measurableSet_shiftedDyadicCube _ _ _)]
        simp [h0_mem y hy]
      calc (1 : ℝ≥0∞) = volume Q0 := by
            rw [volume_shiftedDyadicCube]
            simp
        _ = ∫⁻ _y in Q0, (1 : ℝ≥0∞) ∂volume := (setLIntegral_one Q0).symm
        _ ≤ ∫⁻ y in Q0,
              finiteDyadicRiesz (0 : Fin 3 → Fin 3) 2 0 2 (Measure.dirac 0) y ^ ((2 : ℝ) - 1)
              ∂volume := setLIntegral_mono' (measurableSet_shiftedDyadicCube _ _ _) hpt
    dsimp only [Q0] at hterm_ge
    exact lt_of_lt_of_le zero_lt_one (hterm_ge.trans (Finset.single_le_sum (f := fun k : ℤ ↦
      ENNReal.ofReal (((2 : ℝ) ^ k) ^ ((2 : ℝ) - ((3 : ℕ) : ℝ))) *
        (volume.withDensity fun y ↦
          finiteDyadicRiesz (0 : Fin 3 → Fin 3) 2 0 2 (Measure.dirac 0) y ^ ((2 : ℝ) - 1))
          (shiftedDyadicCube (0 : Fin 3 → Fin 3) k
            (shiftedDyadicIndex (0 : Fin 3 → Fin 3) k 0)))
      (fun _ _ ↦ zero_le) h0_in_Icc))
  have hlt : finiteDyadicDualPotential (0 : Fin 3 → Fin 3) 2 2 0 2 (Measure.dirac 0) 0 < ⊤ := by
    rw [finiteDyadicDualPotential_def, finiteDyadicRieszFn_def, finiteDyadicRiesz_def]
    refine ENNReal.sum_lt_top.mpr fun k _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    rw [withDensity_apply _ (measurableSet_shiftedDyadicCube _ _ _)]
    have hpt : ∀ y : EuclideanSpace ℝ (Fin 3),
        finiteDyadicRiesz (0 : Fin 3 → Fin 3) 2 0 2 (Measure.dirac 0) y ^ ((2 : ℝ) - 1) ≤
          ∑ j ∈ Finset.Icc ((0 : ℤ) - (2 : ℕ)) 0,
            ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((2 : ℝ) - (3 : ℝ))) := fun y ↦ by
      rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one, finiteDyadicRiesz_def]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hdirac : (Measure.dirac (0 : EuclideanSpace ℝ (Fin 3)))
          (shiftedDyadicCube (0 : Fin 3 → Fin 3) j (shiftedDyadicIndex (0 : Fin 3 → Fin 3) j y)) ≤
          1 := (measure_mono (Set.subset_univ _)).trans (by simp)
      exact (mul_le_mul_of_nonneg_left hdirac zero_le).trans_eq (mul_one _)
    calc ∫⁻ y in shiftedDyadicCube (0 : Fin 3 → Fin 3) k
            (shiftedDyadicIndex (0 : Fin 3 → Fin 3) k 0),
            finiteDyadicRiesz (0 : Fin 3 → Fin 3) 2 0 2 (Measure.dirac 0) y ^ ((2 : ℝ) - 1)
            ∂volume
        ≤ ∫⁻ _y in shiftedDyadicCube (0 : Fin 3 → Fin 3) k
            (shiftedDyadicIndex (0 : Fin 3 → Fin 3) k 0),
            ∑ j ∈ Finset.Icc ((0 : ℤ) - (2 : ℕ)) 0,
              ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((2 : ℝ) - (3 : ℝ))) ∂volume :=
          setLIntegral_mono' (measurableSet_shiftedDyadicCube _ _ _) fun y _ ↦ hpt y
      _ = (∑ j ∈ Finset.Icc ((0 : ℤ) - (2 : ℕ)) 0,
            ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((2 : ℝ) - (3 : ℝ)))) *
            volume (shiftedDyadicCube (0 : Fin 3 → Fin 3) k
              (shiftedDyadicIndex (0 : Fin 3 → Fin 3) k 0)) := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top)
          (volume_shiftedDyadicCube_ne_top _ _ _).lt_top
  exact ⟨hpos, hlt⟩

end Witness

end TauCeti.PDE
