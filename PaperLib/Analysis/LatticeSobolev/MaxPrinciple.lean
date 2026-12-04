/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LatticeSobolev.Green
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Discrete Maximum Principles and Screened Poisson Solvers on $\mathbb{Z}^d$

This module develops discrete maximum principles and unique screened Poisson solvers for the
elliptic operators $\Delta - f$ ($f > 0$) and $\Delta - K$ ($K > 0$) on the $d$-dimensional integer
lattice $\mathbb{Z}^d$ (`Fin d → ℤ`), building on the vertex boundary geometry and discrete
Laplacian API in `PaperLib.Analysis.LatticeSobolev.Green`.

## Main declarations

* **Finite-domain maximum principle**:
  `DiscreteBox.lattice_maxPrinciple_fin`, `DiscreteBox.lattice_maxPrinciple_fin_eq_zero`.
* **General subset, exterior, and whole-space maximum principles**:
  `DiscreteBox.lattice_maxPrinciple_subset`, `DiscreteBox.lattice_maxPrinciple_univ`,
  `DiscreteBox.tendsto_cofinite_zero_of_memℓp`, `DiscreteBox.tendsto_zero_of_memℓp`,
  `DiscreteBox.lattice_maxPrinciple_memℓp_two`, `DiscreteBox.lattice_maxPrinciple_exterior`.
* **Finite-domain screened Poisson solver**:
  `DiscreteBox.existsUnique_screenedPoisson_fin`, `DiscreteBox.screenedPoissonFin`,
  `DiscreteBox.screenedPoissonFin_eq_on`, `DiscreteBox.screenedPoissonFin_eq_zero_of_notMem`,
  `DiscreteBox.screenedPoissonFin_eq_zero_on_boundary`, `DiscreteBox.screenedPoissonFin_unique`,
  `DiscreteBox.screenedPoissonFin_le_zero_of_nonneg`,
  `DiscreteBox.screenedPoissonFin_nonneg_of_nonpos`.
* **Whole-space $\ell^2(\mathbb{Z}^d)$ screened Poisson solver**:
  `DiscreteBox.existsUnique_screenedPoisson_l2`,
  `DiscreteBox.screenedPoissonL2_unique_of_tendsto_zero`, `DiscreteBox.screenedPoissonL2`,
  `DiscreteBox.screenedPoissonL2_memℓp`, `DiscreteBox.screenedPoissonL2_eq`,
  `DiscreteBox.screenedPoissonL2_tendsto_zero`, `DiscreteBox.screenedPoissonL2_unique`,
  `DiscreteBox.screenedPoissonL2_le_zero_of_nonneg`,
  `DiscreteBox.screenedPoissonL2_nonneg_of_nonpos`.
* **Concrete witness**:
  `DiscreteBox.witness_screenedPoissonFin_singleton_zero`.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal

namespace DiscreteBox

open PaperLib.DiscreteBox

/-! ### Finite-domain discrete maximum principle -/

section FiniteMaxPrinciple

/-- **Finite-domain discrete maximum principle** for `Δ - f` with strictly positive potential `f`:
if `f > 0` and `Δ v - f * v ≥ 0` on a finite lattice domain `Ω`, and `v ≤ 0` on
`latticeVertexBoundary Ω`, then `v ≤ 0` everywhere on `latticeClosure Ω`. -/
theorem lattice_maxPrinciple_fin {d : ℕ} (Ω : Finset (Fin d → ℤ))
    {f v : (Fin d → ℤ) → ℝ}
    (hf : ∀ x ∈ Ω, 0 < f x)
    (hsub : ∀ x ∈ Ω, discreteLaplacian v x - f x * v x ≥ 0)
    (hbdry : ∀ x ∈ latticeVertexBoundary Ω, v x ≤ 0) :
    ∀ x ∈ latticeClosure Ω, v x ≤ 0 := by
  intro x hx
  have hne : (latticeClosure Ω).Nonempty := ⟨x, hx⟩
  obtain ⟨xm, hxm, hmax⟩ := (latticeClosure Ω).exists_max_image v hne
  suffices hM : v xm ≤ 0 from (hmax x hx).trans hM
  by_contra hM
  push Not at hM
  have hxmΩ : xm ∈ Ω := by
    rcases mem_latticeClosure.mp hxm with hΩ | hbd
    · exact hΩ
    · exact False.elim (not_le.mpr hM (hbdry xm hbd))
  have hlap : discreteLaplacian v xm ≤ 0 := by
    rw [discreteLaplacian_eq_sum_intLatticeNeighbors]
    refine Finset.sum_nonpos fun y hy ↦ ?_
    have hycl : y ∈ latticeClosure Ω :=
      neighbor_mem_latticeClosure_of_mem hxmΩ (SimpleGraph.mem_intLatticeNeighbors.mp hy)
    linarith [hmax y hycl]
  have hpos : 0 < f xm * v xm := mul_pos (hf xm hxmΩ) hM
  linarith [hsub xm hxmΩ]

/-- **Finite-domain uniqueness for `Δ - f`**: if `f > 0` and `Δ v - f * v = 0` on a finite
lattice domain `Ω`, and `v = 0` on `latticeVertexBoundary Ω`, then `v = 0` on
`latticeClosure Ω`. -/
theorem lattice_maxPrinciple_fin_eq_zero {d : ℕ} (Ω : Finset (Fin d → ℤ))
    {f v : (Fin d → ℤ) → ℝ}
    (hf : ∀ x ∈ Ω, 0 < f x)
    (heq : ∀ x ∈ Ω, discreteLaplacian v x - f x * v x = 0)
    (hbdry : ∀ x ∈ latticeVertexBoundary Ω, v x = 0) :
    ∀ x ∈ latticeClosure Ω, v x = 0 := by
  have hle : ∀ x ∈ latticeClosure Ω, v x ≤ 0 :=
    lattice_maxPrinciple_fin Ω hf (fun x hx ↦ (heq x hx).ge) (fun x hx ↦ (hbdry x hx).le)
  have hge : ∀ x ∈ latticeClosure Ω, (-v) x ≤ 0 := by
    refine lattice_maxPrinciple_fin Ω hf (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · simp only [discreteLaplacian_neg, Pi.neg_apply]
      linarith [heq x hx]
    · simp [hbdry x hx]
  intro x hx
  have h1 := hle x hx
  have h2 := hge x hx
  simp only [Pi.neg_apply] at h2
  linarith

end FiniteMaxPrinciple

/-! ### Subset, exterior, and whole-space maximum principles -/

section InfiniteMaxPrinciple

/-- **General subset discrete maximum principle** on `ℤ^d`: if `f > 0` and `Δ v - f * v ≥ 0` on
`S`, `v ≤ 0` on `Sᶜ`, and `limsup_{‖x‖₁ → ∞} v x ≤ 0`, then `v ≤ 0` everywhere on `ℤ^d`. -/
theorem lattice_maxPrinciple_subset {d : ℕ} (S : Set (Fin d → ℤ))
    {f v : (Fin d → ℤ) → ℝ}
    (hf : ∀ x ∈ S, 0 < f x)
    (hsub : ∀ x ∈ S, discreteLaplacian v x - f x * v x ≥ 0)
    (hcomp : ∀ x, x ∉ S → v x ≤ 0)
    (hinf : ∀ ε > 0, ∃ R : ℕ, ∀ x : Fin d → ℤ, R ≤ Combinatorics.Grid.intL1Norm x → v x ≤ ε) :
    ∀ x : Fin d → ℤ, v x ≤ 0 := by
  intro x₀
  by_contra hx₀
  push Not at hx₀
  obtain ⟨R, hR⟩ := hinf (v x₀ / 2) (half_pos hx₀)
  let N : ℕ := max R (Combinatorics.Grid.intL1Norm x₀)
  let B : Finset (Fin d → ℤ) := Combinatorics.Grid.intL1Ball (0 : Fin d → ℤ) N
  have hx₀B : x₀ ∈ B := by
    rw [Combinatorics.Grid.mem_intL1Ball, Combinatorics.Grid.intL1Dist_zero_left]
    exact le_max_right R _
  obtain ⟨xm, hxmB, hmaxB⟩ := B.exists_max_image v ⟨x₀, hx₀B⟩
  have hvxm_ge : v x₀ ≤ v xm := hmaxB x₀ hx₀B
  have hvxm_pos : 0 < v xm := hx₀.trans_le hvxm_ge
  have hxmS : xm ∈ S := by
    by_contra hnotS
    exact not_le.mpr hvxm_pos (hcomp xm hnotS)
  have hglobal : ∀ y : Fin d → ℤ, v y ≤ v xm := by
    intro y
    by_cases hyB : y ∈ B
    · exact hmaxB y hyB
    · rw [Combinatorics.Grid.mem_intL1Ball, Combinatorics.Grid.intL1Dist_zero_left, not_le] at hyB
      have hRy : R ≤ Combinatorics.Grid.intL1Norm y := (le_max_left R _).trans hyB.le
      linarith [hR y hRy]
  have hlap : discreteLaplacian v xm ≤ 0 := by
    rw [discreteLaplacian_eq_sum_intLatticeNeighbors]
    exact Finset.sum_nonpos fun y _ ↦ sub_nonpos.mpr (hglobal y)
  have hpos : 0 < f xm * v xm := mul_pos (hf xm hxmS) hvxm_pos
  linarith [hsub xm hxmS]

/-- **Whole-space discrete maximum principle** on `ℤ^d`: specialization of
`lattice_maxPrinciple_subset` to `S = Set.univ`. -/
theorem lattice_maxPrinciple_univ {d : ℕ}
    {f v : (Fin d → ℤ) → ℝ}
    (hf : ∀ x : Fin d → ℤ, 0 < f x)
    (hsub : ∀ x : Fin d → ℤ, discreteLaplacian v x - f x * v x ≥ 0)
    (hinf : ∀ ε > 0, ∃ R : ℕ, ∀ x : Fin d → ℤ, R ≤ Combinatorics.Grid.intL1Norm x → v x ≤ ε) :
    ∀ x : Fin d → ℤ, v x ≤ 0 :=
  lattice_maxPrinciple_subset Set.univ (fun x _ ↦ hf x) (fun x _ ↦ hsub x)
    (fun _ hx ↦ False.elim (hx (Set.mem_univ _))) hinf

/-- Every function `v ∈ ℓ^p(ℤ^d)` with `0 < p < ∞` tends to `0` along `Filter.cofinite`. -/
theorem tendsto_cofinite_zero_of_memℓp {d : ℕ} {p : ℝ≥0∞} (hp0 : 0 < p) (hp : p ≠ ∞)
    {v : (Fin d → ℤ) → ℝ} (hv : Memℓp v p) :
    Filter.Tendsto v Filter.cofinite (nhds 0) := by
  have hpR : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp
  have hsum : Summable fun x : Fin d → ℤ ↦ |v x| ^ p.toReal := by
    simpa only [Real.norm_eq_abs] using hv.summable hpR
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlt : ∀ᶠ x : Fin d → ℤ in Filter.cofinite, |v x| ^ p.toReal < ε ^ p.toReal :=
    hsum.tendsto_cofinite_zero.eventually (gt_mem_nhds (Real.rpow_pos_of_pos hε p.toReal))
  refine hlt.mono fun x hx ↦ ?_
  rw [Real.dist_eq, sub_zero]
  by_contra hge
  push Not at hge
  exact not_le.mpr hx (Real.rpow_le_rpow hε.le hge hpR.le)

/-- Every function `v ∈ ℓ^p(ℤ^d)` with `0 < p < ∞` decays to `0` as `intL1Norm x → ∞`: for every
`ε > 0`, there exists `R : ℕ` such that `|v x| ≤ ε` whenever `R ≤ intL1Norm x`. -/
theorem tendsto_zero_of_memℓp {d : ℕ} {p : ℝ≥0∞} (hp0 : 0 < p) (hp : p ≠ ∞)
    {v : (Fin d → ℤ) → ℝ} (hv : Memℓp v p) :
    ∀ ε > 0, ∃ R : ℕ, ∀ x : Fin d → ℤ, R ≤ Combinatorics.Grid.intL1Norm x → |v x| ≤ ε := by
  intro ε hε
  have hev : ∀ᶠ x : Fin d → ℤ in Filter.cofinite, dist (v x) 0 < ε :=
    (Metric.tendsto_nhds.mp (tendsto_cofinite_zero_of_memℓp hp0 hp hv)) ε hε
  have hfin : ({x : Fin d → ℤ | ¬ dist (v x) 0 < ε}).Finite :=
    Filter.mem_cofinite.mp hev
  let F : Finset (Fin d → ℤ) := hfin.toFinset
  refine ⟨F.sup Combinatorics.Grid.intL1Norm + 1, fun x hx ↦ ?_⟩
  have hxF : x ∉ F := by
    intro hmem
    have hle : Combinatorics.Grid.intL1Norm x ≤ F.sup Combinatorics.Grid.intL1Norm :=
      Finset.le_sup (f := Combinatorics.Grid.intL1Norm) hmem
    omega
  have hlt : dist (v x) 0 < ε := by
    by_contra hnot
    exact hxF (hfin.mem_toFinset.mpr hnot)
  rw [Real.dist_eq, sub_zero] at hlt
  exact hlt.le

/-- **Whole-space $\ell^2(\mathbb{Z}^d)$ discrete maximum principle**: if `f > 0`,
`Δ v - f * v ≥ 0` on all of `ℤ^d`, and `v ∈ ℓ^2(ℤ^d)`, then `v ≤ 0` everywhere on `ℤ^d`. -/
theorem lattice_maxPrinciple_memℓp_two {d : ℕ}
    {f v : (Fin d → ℤ) → ℝ}
    (hf : ∀ x : Fin d → ℤ, 0 < f x)
    (hsub : ∀ x : Fin d → ℤ, discreteLaplacian v x - f x * v x ≥ 0)
    (hv : Memℓp v 2) :
    ∀ x : Fin d → ℤ, v x ≤ 0 := by
  refine lattice_maxPrinciple_univ hf hsub fun ε hε ↦ ?_
  obtain ⟨R, hR⟩ := tendsto_zero_of_memℓp (by norm_num : (0 : ℝ≥0∞) < 2) (by norm_num) hv ε hε
  exact ⟨R, fun x hx ↦ (le_abs_self (v x)).trans (hR x hx)⟩

/-- **Exterior-domain discrete maximum principle** on `{x : Fin d → ℤ | R < intL1Norm x}`:
if `f > 0` and `Δ v - f * v ≥ 0` for `R < intL1Norm x`, `v ≤ 0` for `intL1Norm x ≤ R`, and
`limsup_{‖x‖₁ → ∞} v x ≤ 0`, then `v ≤ 0` everywhere on `ℤ^d`. -/
theorem lattice_maxPrinciple_exterior {d : ℕ} (R : ℕ)
    {f v : (Fin d → ℤ) → ℝ}
    (hf : ∀ x : Fin d → ℤ, R < Combinatorics.Grid.intL1Norm x → 0 < f x)
    (hsub : ∀ x : Fin d → ℤ, R < Combinatorics.Grid.intL1Norm x →
      discreteLaplacian v x - f x * v x ≥ 0)
    (hball : ∀ x : Fin d → ℤ, Combinatorics.Grid.intL1Norm x ≤ R → v x ≤ 0)
    (hinf : ∀ ε > 0, ∃ R' : ℕ, ∀ x : Fin d → ℤ, R' ≤ Combinatorics.Grid.intL1Norm x → v x ≤ ε) :
    ∀ x : Fin d → ℤ, v x ≤ 0 :=
  lattice_maxPrinciple_subset {x : Fin d → ℤ | R < Combinatorics.Grid.intL1Norm x}
    (fun x hx ↦ hf x hx) (fun x hx ↦ hsub x hx)
    (fun x hx ↦ hball x (not_lt.mp hx)) hinf

end InfiniteMaxPrinciple

/-! ### Finite-domain screened Poisson solver -/

section ScreenedPoissonFin

private def extendFinsetZero {d : ℕ} (Ω : Finset (Fin d → ℤ)) (u : Ω → ℝ) (x : Fin d → ℤ) : ℝ :=
  if h : x ∈ Ω then u ⟨x, h⟩ else 0

private lemma extendFinsetZero_mem {d : ℕ} (Ω : Finset (Fin d → ℤ)) (u : Ω → ℝ)
    {x : Fin d → ℤ} (hx : x ∈ Ω) :
    extendFinsetZero Ω u x = u ⟨x, hx⟩ := by
  simp [extendFinsetZero, hx]

private lemma extendFinsetZero_notMem {d : ℕ} (Ω : Finset (Fin d → ℤ)) (u : Ω → ℝ)
    {x : Fin d → ℤ} (hx : x ∉ Ω) :
    extendFinsetZero Ω u x = 0 := by
  simp [extendFinsetZero, hx]

private lemma extendFinsetZero_add {d : ℕ} (Ω : Finset (Fin d → ℤ)) (u v : Ω → ℝ) :
    extendFinsetZero Ω (u + v) = extendFinsetZero Ω u + extendFinsetZero Ω v := by
  ext x
  by_cases hx : x ∈ Ω <;> simp [extendFinsetZero, hx]

private lemma extendFinsetZero_smul {d : ℕ} (Ω : Finset (Fin d → ℤ)) (c : ℝ) (u : Ω → ℝ) :
    extendFinsetZero Ω (c • u) = c • extendFinsetZero Ω u := by
  ext x
  by_cases hx : x ∈ Ω <;> simp [extendFinsetZero, hx]

private def screenedPoissonFinOp {d : ℕ} (Ω : Finset (Fin d → ℤ)) (K : ℝ) :
    (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) where
  toFun u x := discreteLaplacian (extendFinsetZero Ω u) x.1 - K * u x
  map_add' u v := by
    ext x
    simp only [extendFinsetZero_add, discreteLaplacian_add, Pi.add_apply]
    ring
  map_smul' c u := by
    ext x
    simp only [extendFinsetZero_smul, discreteLaplacian_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring

private lemma screenedPoissonFinOp_injective {d : ℕ} (Ω : Finset (Fin d → ℤ))
    {K : ℝ} (hK : 0 < K) :
    Function.Injective (screenedPoissonFinOp Ω K) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have heq : ∀ x ∈ Ω,
      discreteLaplacian (extendFinsetZero Ω u) x - K * extendFinsetZero Ω u x = 0 := by
    intro x hx
    have h0 := congr_fun hu ⟨x, hx⟩
    simpa only [screenedPoissonFinOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
      extendFinsetZero_mem Ω u hx] using h0
  have hbdry : ∀ x ∈ latticeVertexBoundary Ω, extendFinsetZero Ω u x = 0 :=
    fun x hx ↦ extendFinsetZero_notMem Ω u (mem_latticeVertexBoundary.mp hx).1
  have hzero := lattice_maxPrinciple_fin_eq_zero Ω (f := fun _ ↦ K) (fun _ _ ↦ hK) heq hbdry
  ext ⟨x, hx⟩
  have := hzero x (subset_latticeClosure Ω hx)
  simpa only [extendFinsetZero_mem Ω u hx, Pi.zero_apply] using this

private lemma screenedPoissonFinOp_bijective {d : ℕ} (Ω : Finset (Fin d → ℤ))
    {K : ℝ} (hK : 0 < K) :
    Function.Bijective (screenedPoissonFinOp Ω K) := by
  have hinj := screenedPoissonFinOp_injective Ω hK
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- **Unique solvability of the finite-domain screened Poisson equation**: for any finite
`Ω : Finset (Fin d → ℤ)`, `K > 0`, and `h : (Fin d → ℤ) → ℝ`, there exists a unique function
`u : (Fin d → ℤ) → ℝ` satisfying `(Δ u)(x) - K * u x = h x` on `Ω` and `u = 0` outside `Ω`. -/
theorem existsUnique_screenedPoisson_fin {d : ℕ} (Ω : Finset (Fin d → ℤ))
    {K : ℝ} (hK : 0 < K) (h : (Fin d → ℤ) → ℝ) :
    ∃! u : (Fin d → ℤ) → ℝ,
      (∀ x ∈ Ω, discreteLaplacian u x - K * u x = h x) ∧
      (∀ x, x ∉ Ω → u x = 0) := by
  obtain ⟨w, hw⟩ := (screenedPoissonFinOp_bijective Ω hK).2 (fun x : Ω ↦ h x.1)
  refine ⟨extendFinsetZero Ω w, ⟨?_, fun x hx ↦ extendFinsetZero_notMem Ω w hx⟩, ?_⟩
  · intro x hx
    have hx' := congr_fun hw ⟨x, hx⟩
    simpa only [screenedPoissonFinOp, LinearMap.coe_mk, AddHom.coe_mk,
      extendFinsetZero_mem Ω w hx] using hx'
  · intro u ⟨hu_eq, hu_out⟩
    have hdiff_eq : ∀ x ∈ Ω,
        discreteLaplacian (u - extendFinsetZero Ω w) x -
          K * (u - extendFinsetZero Ω w) x = 0 := by
      intro x hx
      have hx' := congr_fun hw ⟨x, hx⟩
      simp only [screenedPoissonFinOp, LinearMap.coe_mk, AddHom.coe_mk] at hx'
      rw [discreteLaplacian_sub, Pi.sub_apply, extendFinsetZero_mem Ω w hx]
      linarith [hu_eq x hx]
    have hdiff_bdry : ∀ x ∈ latticeVertexBoundary Ω, (u - extendFinsetZero Ω w) x = 0 := by
      intro x hx
      have hxΩ : x ∉ Ω := (mem_latticeVertexBoundary.mp hx).1
      simp [Pi.sub_apply, hu_out x hxΩ, extendFinsetZero_notMem Ω w hxΩ]
    have hcl := lattice_maxPrinciple_fin_eq_zero Ω (f := fun _ ↦ K) (fun _ _ ↦ hK)
      hdiff_eq hdiff_bdry
    ext x
    by_cases hx : x ∈ Ω
    · have h0 := hcl x (subset_latticeClosure Ω hx)
      simp only [Pi.sub_apply] at h0
      linarith
    · rw [hu_out x hx, extendFinsetZero_notMem Ω w hx]

/-- The unique solution `u : (Fin d → ℤ) → ℝ` of `(Δ - K) u = h` on a finite lattice domain `Ω`
vanishing outside `Ω` (for `K > 0`). -/
noncomputable def screenedPoissonFin {d : ℕ} (Ω : Finset (Fin d → ℤ))
    (K : ℝ) (hK : 0 < K) (h : (Fin d → ℤ) → ℝ) : (Fin d → ℤ) → ℝ :=
  (existsUnique_screenedPoisson_fin Ω hK h).choose

/-- Definitional characterization of `DiscreteBox.screenedPoissonFin`. -/
lemma screenedPoissonFin_def {d : ℕ} (Ω : Finset (Fin d → ℤ))
    (K : ℝ) (hK : 0 < K) (h : (Fin d → ℤ) → ℝ) :
    screenedPoissonFin Ω K hK h = (existsUnique_screenedPoisson_fin Ω hK h).choose :=
  rfl

/-- `screenedPoissonFin Ω K hK h` solves `(Δ - K) u = h` at every point of `Ω`. -/
lemma screenedPoissonFin_eq_on {d : ℕ} (Ω : Finset (Fin d → ℤ))
    (K : ℝ) (hK : 0 < K) (h : (Fin d → ℤ) → ℝ) {x : Fin d → ℤ} (hx : x ∈ Ω) :
    discreteLaplacian (screenedPoissonFin Ω K hK h) x - K * screenedPoissonFin Ω K hK h x = h x :=
  (existsUnique_screenedPoisson_fin Ω hK h).choose_spec.1.1 x hx

/-- `screenedPoissonFin Ω K hK h` vanishes at every lattice point outside `Ω`. -/
@[simp]
lemma screenedPoissonFin_eq_zero_of_notMem {d : ℕ} (Ω : Finset (Fin d → ℤ))
    (K : ℝ) (hK : 0 < K) (h : (Fin d → ℤ) → ℝ) {x : Fin d → ℤ} (hx : x ∉ Ω) :
    screenedPoissonFin Ω K hK h x = 0 :=
  (existsUnique_screenedPoisson_fin Ω hK h).choose_spec.1.2 x hx

/-- `screenedPoissonFin Ω K hK h` vanishes on `latticeVertexBoundary Ω`. -/
lemma screenedPoissonFin_eq_zero_on_boundary {d : ℕ} (Ω : Finset (Fin d → ℤ))
    (K : ℝ) (hK : 0 < K) (h : (Fin d → ℤ) → ℝ) {x : Fin d → ℤ}
    (hx : x ∈ latticeVertexBoundary Ω) :
    screenedPoissonFin Ω K hK h x = 0 :=
  screenedPoissonFin_eq_zero_of_notMem Ω K hK h (mem_latticeVertexBoundary.mp hx).1

/-- Uniqueness of `DiscreteBox.screenedPoissonFin`: any function solving `(Δ - K) u = h` on `Ω`
and vanishing outside `Ω` coincides with `screenedPoissonFin Ω K hK h`. -/
lemma screenedPoissonFin_unique {d : ℕ} (Ω : Finset (Fin d → ℤ))
    (K : ℝ) (hK : 0 < K) (h : (Fin d → ℤ) → ℝ) {u : (Fin d → ℤ) → ℝ}
    (hu_eq : ∀ x ∈ Ω, discreteLaplacian u x - K * u x = h x)
    (hu_out : ∀ x, x ∉ Ω → u x = 0) :
    u = screenedPoissonFin Ω K hK h :=
  (existsUnique_screenedPoisson_fin Ω hK h).choose_spec.2 u ⟨hu_eq, hu_out⟩

/-- Sign preservation for `DiscreteBox.screenedPoissonFin`: if `h ≥ 0` on `Ω`, then
`screenedPoissonFin Ω K hK h ≤ 0` everywhere on `ℤ^d`. -/
lemma screenedPoissonFin_le_zero_of_nonneg {d : ℕ} (Ω : Finset (Fin d → ℤ))
    (K : ℝ) (hK : 0 < K) {h : (Fin d → ℤ) → ℝ} (hh : ∀ x ∈ Ω, 0 ≤ h x)
    (x : Fin d → ℤ) :
    screenedPoissonFin Ω K hK h x ≤ 0 := by
  by_cases hx : x ∈ Ω
  · have hcl : ∀ z ∈ latticeClosure Ω, screenedPoissonFin Ω K hK h z ≤ 0 :=
      lattice_maxPrinciple_fin Ω (f := fun _ ↦ K) (fun _ _ ↦ hK)
        (fun z hz ↦ by rw [screenedPoissonFin_eq_on Ω K hK h hz]; exact hh z hz)
        (fun z hz ↦ (screenedPoissonFin_eq_zero_on_boundary Ω K hK h hz).le)
    exact hcl x (subset_latticeClosure Ω hx)
  · rw [screenedPoissonFin_eq_zero_of_notMem Ω K hK h hx]

/-- Sign preservation for `DiscreteBox.screenedPoissonFin`: if `h ≤ 0` on `Ω`, then
`0 ≤ screenedPoissonFin Ω K hK h` everywhere on `ℤ^d`. -/
lemma screenedPoissonFin_nonneg_of_nonpos {d : ℕ} (Ω : Finset (Fin d → ℤ))
    (K : ℝ) (hK : 0 < K) {h : (Fin d → ℤ) → ℝ} (hh : ∀ x ∈ Ω, h x ≤ 0)
    (x : Fin d → ℤ) :
    0 ≤ screenedPoissonFin Ω K hK h x := by
  have hneg : -screenedPoissonFin Ω K hK h = screenedPoissonFin Ω K hK (-h) := by
    refine screenedPoissonFin_unique Ω K hK (-h) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    · simp only [discreteLaplacian_neg, Pi.neg_apply]
      linarith [screenedPoissonFin_eq_on Ω K hK h hz]
    · simp [screenedPoissonFin_eq_zero_of_notMem Ω K hK h hz]
  have hle := screenedPoissonFin_le_zero_of_nonneg Ω K hK (h := -h)
    (fun z hz ↦ neg_nonneg.mpr (hh z hz)) x
  rw [← hneg] at hle
  simp only [Pi.neg_apply, neg_nonpos] at hle
  exact hle

end ScreenedPoissonFin

/-! ### Whole-space $\ell^2(\mathbb{Z}^d)$ screened Poisson solver -/

section ScreenedPoissonL2

private lemma memℓp_comp_equiv {α β : Type*} {p : ℝ≥0∞} (e : α ≃ β)
    {v : β → ℝ} (hv : Memℓp v p) :
    Memℓp (v ∘ e) p := by
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [memℓp_zero_iff] at hv ⊢
    exact hv.preimage e.injective.injOn
  · rcases eq_or_ne p ∞ with rfl | hp_top
    · rw [memℓp_infty_iff] at hv ⊢
      obtain ⟨C, hC⟩ := hv
      refine ⟨C, ?_⟩
      rintro _ ⟨a, rfl⟩
      exact hC ⟨e a, rfl⟩
    · have hpR : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
      rw [memℓp_gen_iff hpR] at hv ⊢
      exact (e.summable_iff (f := fun b ↦ ‖v b‖ ^ p.toReal)).mpr hv

private noncomputable def shiftLp {d : ℕ} (t : Fin d → ℤ)
    (v : lp (fun _ : Fin d → ℤ ↦ ℝ) 2) : lp (fun _ : Fin d → ℤ ↦ ℝ) 2 :=
  ⟨fun x ↦ v (x + t), memℓp_comp_equiv (Equiv.addRight t) (lp.memℓp v)⟩

private lemma shiftLp_apply {d : ℕ} (t : Fin d → ℤ)
    (v : lp (fun _ : Fin d → ℤ ↦ ℝ) 2) (x : Fin d → ℤ) :
    shiftLp t v x = v (x + t) :=
  rfl

private lemma norm_shiftLp {d : ℕ} (t : Fin d → ℤ) (v : lp (fun _ : Fin d → ℤ ↦ ℝ) 2) :
    ‖shiftLp t v‖ = ‖v‖ := by
  have hpR : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow hpR, lp.norm_eq_tsum_rpow hpR]
  congr 1
  exact (Equiv.addRight t).tsum_eq (fun y ↦ ‖v y‖ ^ (2 : ℝ≥0∞).toReal)

private noncomputable def neighborSumLp {d : ℕ} (v : lp (fun _ : Fin d → ℤ ↦ ℝ) 2) :
    lp (fun _ : Fin d → ℤ ↦ ℝ) 2 :=
  ∑ i : Fin d, (shiftLp (Pi.single i (1 : ℤ)) v + shiftLp (-Pi.single i (1 : ℤ)) v)

private lemma neighborSumLp_apply {d : ℕ} (v : lp (fun _ : Fin d → ℤ ↦ ℝ) 2) (x : Fin d → ℤ) :
    neighborSumLp v x = ∑ y ∈ SimpleGraph.intLatticeNeighbors x, v y := by
  have hcoe := congr_fun
    (lp.coeFn_sum
      (fun i : Fin d ↦ shiftLp (Pi.single i (1 : ℤ)) v + shiftLp (-Pi.single i (1 : ℤ)) v)
      Finset.univ) x
  rw [neighborSumLp, hcoe, Finset.sum_apply, sum_intLatticeNeighbors]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [lp.coeFn_add, Pi.add_apply, shiftLp_apply, sub_eq_add_neg]

private lemma neighborSumLp_sub {d : ℕ} (v₁ v₂ : lp (fun _ : Fin d → ℤ ↦ ℝ) 2) :
    neighborSumLp v₁ - neighborSumLp v₂ = neighborSumLp (v₁ - v₂) := by
  apply lp.ext
  ext x
  simp only [lp.coeFn_sub, Pi.sub_apply, neighborSumLp_apply, Finset.sum_sub_distrib]

private lemma norm_neighborSumLp_le {d : ℕ} (v : lp (fun _ : Fin d → ℤ ↦ ℝ) 2) :
    ‖neighborSumLp v‖ ≤ 2 * (d : ℝ) * ‖v‖ := by
  calc
    ‖neighborSumLp v‖
      ≤ ∑ i : Fin d, ‖shiftLp (Pi.single i (1 : ℤ)) v + shiftLp (-Pi.single i (1 : ℤ)) v‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i : Fin d,
          (‖shiftLp (Pi.single i (1 : ℤ)) v‖ + ‖shiftLp (-Pi.single i (1 : ℤ)) v‖) :=
        Finset.sum_le_sum fun i _ ↦ norm_add_le _ _
    _ = ∑ _i : Fin d, (2 * ‖v‖) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_shiftLp, norm_shiftLp, two_mul]
    _ = 2 * (d : ℝ) * ‖v‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private noncomputable def screenedPoissonL2Map {d : ℕ} (K : ℝ)
    (h : lp (fun _ : Fin d → ℤ ↦ ℝ) 2) (v : lp (fun _ : Fin d → ℤ ↦ ℝ) 2) :
    lp (fun _ : Fin d → ℤ ↦ ℝ) 2 :=
  (1 / (2 * (d : ℝ) + K)) • (neighborSumLp v - h)

private lemma screenedPoissonL2Map_apply {d : ℕ} (K : ℝ)
    (h v : lp (fun _ : Fin d → ℤ ↦ ℝ) 2) (x : Fin d → ℤ) :
    screenedPoissonL2Map K h v x =
      (1 / (2 * (d : ℝ) + K)) * ((∑ y ∈ SimpleGraph.intLatticeNeighbors x, v y) - h x) := by
  simp only [screenedPoissonL2Map, lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, neighborSumLp_apply]

private lemma screenedPoissonL2Map_contractingWith {d : ℕ} {K : ℝ} (hK : 0 < K)
    (h : lp (fun _ : Fin d → ℤ ↦ ℝ) 2) :
    let q : ℝ≥0 := ⟨(2 * (d : ℝ)) / (2 * (d : ℝ) + K), by positivity⟩
    ContractingWith q (screenedPoissonL2Map K h) := by
  have hden : 0 < 2 * (d : ℝ) + K := by positivity
  refine ⟨?_, ?_⟩
  · change (2 * (d : ℝ)) / (2 * (d : ℝ) + K) < 1
    rw [div_lt_one hden]
    linarith
  · refine LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_
    change dist (screenedPoissonL2Map K h v₁) (screenedPoissonL2Map K h v₂) ≤
      (2 * (d : ℝ)) / (2 * (d : ℝ) + K) * dist v₁ v₂
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : screenedPoissonL2Map K h v₁ - screenedPoissonL2Map K h v₂ =
        (1 / (2 * (d : ℝ) + K)) • neighborSumLp (v₁ - v₂) := by
      simp only [screenedPoissonL2Map, ← smul_sub, sub_sub_sub_cancel_right, neighborSumLp_sub]
    rw [hdiff, lp.norm_const_smul (by norm_num : (2 : ℝ≥0∞) ≠ 0), Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr hden)]
    calc
      (1 / (2 * (d : ℝ) + K)) * ‖neighborSumLp (v₁ - v₂)‖
        ≤ (1 / (2 * (d : ℝ) + K)) * (2 * (d : ℝ) * ‖v₁ - v₂‖) :=
          mul_le_mul_of_nonneg_left (norm_neighborSumLp_le (v₁ - v₂)) (one_div_pos.mpr hden).le
      _ = (2 * (d : ℝ)) / (2 * (d : ℝ) + K) * ‖v₁ - v₂‖ := by ring

private lemma isFixedPt_screenedPoissonL2Map_iff {d : ℕ} {K : ℝ} (hK : 0 < K)
    (h u : lp (fun _ : Fin d → ℤ ↦ ℝ) 2) :
    Function.IsFixedPt (screenedPoissonL2Map K h) u ↔
      ∀ x : Fin d → ℤ, discreteLaplacian (⇑u) x - K * u x = h x := by
  have hden : 2 * (d : ℝ) + K ≠ 0 := by positivity
  constructor
  · intro hfix x
    have hx : screenedPoissonL2Map K h u x = u x := by rw [hfix.eq]
    rw [screenedPoissonL2Map_apply] at hx
    have hmul : (2 * (d : ℝ) + K) * u x = (∑ y ∈ SimpleGraph.intLatticeNeighbors x, u y) - h x := by
      calc
        (2 * (d : ℝ) + K) * u x
          = (2 * (d : ℝ) + K) *
              ((1 / (2 * (d : ℝ) + K)) *
                ((∑ y ∈ SimpleGraph.intLatticeNeighbors x, u y) - h x)) := by rw [hx]
        _ = (∑ y ∈ SimpleGraph.intLatticeNeighbors x, u y) - h x := by field_simp [hden]
    rw [discreteLaplacian_eq_sum_neighbors_sub]
    linarith
  · intro heq
    apply lp.ext
    ext x
    rw [screenedPoissonL2Map_apply]
    have hx := heq x
    rw [discreteLaplacian_eq_sum_neighbors_sub] at hx
    have hmul : (∑ y ∈ SimpleGraph.intLatticeNeighbors x, u y) - h x =
        (2 * (d : ℝ) + K) * u x := by linarith
    rw [hmul]
    field_simp [hden]

/-- **Unique solvability of the whole-space $\ell^2(\mathbb{Z}^d)$ screened Poisson equation**:
for `K > 0` and `h ∈ ℓ^2(ℤ^d)`, there exists a unique `u ∈ ℓ^2(ℤ^d)` satisfying
`(Δ u)(x) - K * u x = h x` for all `x : Fin d → ℤ`. -/
theorem existsUnique_screenedPoisson_l2 {d : ℕ} {K : ℝ} (hK : 0 < K)
    {h : (Fin d → ℤ) → ℝ} (hh : Memℓp h 2) :
    ∃! u : (Fin d → ℤ) → ℝ,
      Memℓp u 2 ∧ (∀ x : Fin d → ℤ, discreteLaplacian u x - K * u x = h x) := by
  let hLp : lp (fun _ : Fin d → ℤ ↦ ℝ) 2 := ⟨h, hh⟩
  have hcontr := screenedPoissonL2Map_contractingWith (d := d) hK hLp
  let uLp : lp (fun _ : Fin d → ℤ ↦ ℝ) 2 := hcontr.fixedPoint (screenedPoissonL2Map K hLp)
  have hfix : Function.IsFixedPt (screenedPoissonL2Map K hLp) uLp := hcontr.fixedPoint_isFixedPt
  refine ⟨⇑uLp, ⟨lp.memℓp uLp, (isFixedPt_screenedPoissonL2Map_iff hK hLp uLp).mp hfix⟩, ?_⟩
  rintro v ⟨hv_mem, hv_eq⟩
  let vLp : lp (fun _ : Fin d → ℤ ↦ ℝ) 2 := ⟨v, hv_mem⟩
  have hv_fix : Function.IsFixedPt (screenedPoissonL2Map K hLp) vLp :=
    (isFixedPt_screenedPoissonL2Map_iff hK hLp vLp).mpr hv_eq
  exact congrArg Subtype.val (hcontr.fixedPoint_unique hv_fix)

/-- The unique $\ell^2(\mathbb{Z}^d)$ solution of `(Δ - K) u = h` on `ℤ^d` for `K > 0` and
`h ∈ ℓ^2(ℤ^d)`. -/
noncomputable def screenedPoissonL2 {d : ℕ} (K : ℝ) (hK : 0 < K)
    (h : (Fin d → ℤ) → ℝ) (hh : Memℓp h 2) : (Fin d → ℤ) → ℝ :=
  (existsUnique_screenedPoisson_l2 hK hh).choose

/-- Definitional characterization of `DiscreteBox.screenedPoissonL2`. -/
lemma screenedPoissonL2_def {d : ℕ} (K : ℝ) (hK : 0 < K)
    (h : (Fin d → ℤ) → ℝ) (hh : Memℓp h 2) :
    screenedPoissonL2 K hK h hh = (existsUnique_screenedPoisson_l2 hK hh).choose :=
  rfl

/-- `screenedPoissonL2 K hK h hh` belongs to `ℓ^2(ℤ^d)`. -/
lemma screenedPoissonL2_memℓp {d : ℕ} (K : ℝ) (hK : 0 < K)
    (h : (Fin d → ℤ) → ℝ) (hh : Memℓp h 2) :
    Memℓp (screenedPoissonL2 K hK h hh) 2 :=
  (existsUnique_screenedPoisson_l2 hK hh).choose_spec.1.1

/-- `screenedPoissonL2 K hK h hh` solves `(Δ - K) u = h` everywhere on `ℤ^d`. -/
lemma screenedPoissonL2_eq {d : ℕ} (K : ℝ) (hK : 0 < K)
    (h : (Fin d → ℤ) → ℝ) (hh : Memℓp h 2) (x : Fin d → ℤ) :
    discreteLaplacian (screenedPoissonL2 K hK h hh) x -
      K * screenedPoissonL2 K hK h hh x = h x :=
  (existsUnique_screenedPoisson_l2 hK hh).choose_spec.1.2 x

/-- `screenedPoissonL2 K hK h hh` vanishes at infinity in the $\ell^1$ norm on `ℤ^d`. -/
lemma screenedPoissonL2_tendsto_zero {d : ℕ} (K : ℝ) (hK : 0 < K)
    (h : (Fin d → ℤ) → ℝ) (hh : Memℓp h 2) :
    ∀ ε > 0, ∃ R : ℕ, ∀ x : Fin d → ℤ,
      R ≤ Combinatorics.Grid.intL1Norm x → |screenedPoissonL2 K hK h hh x| ≤ ε :=
  tendsto_zero_of_memℓp (by norm_num : (0 : ℝ≥0∞) < 2) (by norm_num)
    (screenedPoissonL2_memℓp K hK h hh)

/-- Uniqueness of `DiscreteBox.screenedPoissonL2` within `ℓ^2(ℤ^d)`. -/
lemma screenedPoissonL2_unique {d : ℕ} (K : ℝ) (hK : 0 < K)
    (h : (Fin d → ℤ) → ℝ) (hh : Memℓp h 2) {u : (Fin d → ℤ) → ℝ}
    (hu_mem : Memℓp u 2) (hu_eq : ∀ x : Fin d → ℤ, discreteLaplacian u x - K * u x = h x) :
    u = screenedPoissonL2 K hK h hh :=
  (existsUnique_screenedPoisson_l2 hK hh).choose_spec.2 u ⟨hu_mem, hu_eq⟩

/-- **Strong uniqueness of `screenedPoissonL2` among all solutions vanishing at infinity**:
any `u : (Fin d → ℤ) → ℝ` solving `(Δ - K) u = h` everywhere on `ℤ^d` with
`lim_{‖x‖₁ → ∞} |u x| = 0` coincides with `screenedPoissonL2 K hK h hh`. -/
theorem screenedPoissonL2_unique_of_tendsto_zero {d : ℕ} (K : ℝ) (hK : 0 < K)
    (h : (Fin d → ℤ) → ℝ) (hh : Memℓp h 2) {u : (Fin d → ℤ) → ℝ}
    (hu_eq : ∀ x : Fin d → ℤ, discreteLaplacian u x - K * u x = h x)
    (hu_inf : ∀ ε > 0, ∃ R : ℕ, ∀ x : Fin d → ℤ,
      R ≤ Combinatorics.Grid.intL1Norm x → |u x| ≤ ε) :
    u = screenedPoissonL2 K hK h hh := by
  let w : (Fin d → ℤ) → ℝ := u - screenedPoissonL2 K hK h hh
  have hw_eq : ∀ x : Fin d → ℤ, discreteLaplacian w x - K * w x = 0 := by
    intro x
    simp only [w, discreteLaplacian_sub, Pi.sub_apply]
    linarith [hu_eq x, screenedPoissonL2_eq K hK h hh x]
  have hw_inf : ∀ ε > 0, ∃ R : ℕ, ∀ x : Fin d → ℤ,
      R ≤ Combinatorics.Grid.intL1Norm x → |w x| ≤ ε := by
    intro ε hε
    obtain ⟨R₁, hR₁⟩ := hu_inf (ε / 2) (half_pos hε)
    obtain ⟨R₂, hR₂⟩ := screenedPoissonL2_tendsto_zero K hK h hh (ε / 2) (half_pos hε)
    refine ⟨max R₁ R₂, fun x hx ↦ ?_⟩
    have h1 := hR₁ x ((le_max_left R₁ R₂).trans hx)
    have h2 := hR₂ x ((le_max_right R₁ R₂).trans hx)
    have htri : |u x - screenedPoissonL2 K hK h hh x| ≤
        |u x| + |screenedPoissonL2 K hK h hh x| := abs_sub _ _
    simp only [w, Pi.sub_apply]
    linarith
  have hw_le : ∀ x : Fin d → ℤ, w x ≤ 0 :=
    lattice_maxPrinciple_univ (f := fun _ ↦ K) (fun _ ↦ hK) (fun x ↦ (hw_eq x).ge)
      fun ε hε ↦ by
        obtain ⟨R, hR⟩ := hw_inf ε hε
        exact ⟨R, fun x hx ↦ (le_abs_self (w x)).trans (hR x hx)⟩
  have hw_ge : ∀ x : Fin d → ℤ, (-w) x ≤ 0 :=
    lattice_maxPrinciple_univ (f := fun _ ↦ K) (fun _ ↦ hK)
      (fun x ↦ by simp only [discreteLaplacian_neg, Pi.neg_apply]; linarith [hw_eq x])
      fun ε hε ↦ by
        obtain ⟨R, hR⟩ := hw_inf ε hε
        exact ⟨R, fun x hx ↦ by
          simp only [Pi.neg_apply]
          exact (neg_le_abs (w x)).trans (hR x hx)⟩
  ext x
  have h1 := hw_le x
  have h2 := hw_ge x
  simp only [w, Pi.sub_apply, Pi.neg_apply] at h1 h2
  linarith

/-- Sign preservation for `DiscreteBox.screenedPoissonL2`: if `h ≥ 0` everywhere on `ℤ^d`, then
`screenedPoissonL2 K hK h hh ≤ 0` everywhere on `ℤ^d`. -/
lemma screenedPoissonL2_le_zero_of_nonneg {d : ℕ} (K : ℝ) (hK : 0 < K)
    {h : (Fin d → ℤ) → ℝ} (hh : Memℓp h 2) (hh_nonneg : ∀ x : Fin d → ℤ, 0 ≤ h x)
    (x : Fin d → ℤ) :
    screenedPoissonL2 K hK h hh x ≤ 0 :=
  lattice_maxPrinciple_memℓp_two (f := fun _ ↦ K) (fun _ ↦ hK)
    (fun z ↦ by rw [screenedPoissonL2_eq K hK h hh z]; exact hh_nonneg z)
    (screenedPoissonL2_memℓp K hK h hh) x

/-- Sign preservation for `DiscreteBox.screenedPoissonL2`: if `h ≤ 0` everywhere on `ℤ^d`, then
`0 ≤ screenedPoissonL2 K hK h hh` everywhere on `ℤ^d`. -/
lemma screenedPoissonL2_nonneg_of_nonpos {d : ℕ} (K : ℝ) (hK : 0 < K)
    {h : (Fin d → ℤ) → ℝ} (hh : Memℓp h 2) (hh_nonpos : ∀ x : Fin d → ℤ, h x ≤ 0)
    (x : Fin d → ℤ) :
    0 ≤ screenedPoissonL2 K hK h hh x := by
  have hle : (-screenedPoissonL2 K hK h hh) x ≤ 0 :=
    lattice_maxPrinciple_memℓp_two (f := fun _ ↦ K) (fun _ ↦ hK)
      (fun z ↦ by
        simp only [discreteLaplacian_neg, Pi.neg_apply]
        linarith [screenedPoissonL2_eq K hK h hh z, hh_nonpos z])
      (screenedPoissonL2_memℓp K hK h hh).neg x
  simp only [Pi.neg_apply, neg_nonpos] at hle
  exact hle

end ScreenedPoissonL2

/-! ### Concrete positive witness on $\mathbb{Z}^2$ -/

section ConcreteWitness

/-- Concrete witness on `ℤ²` at `Ω = {0}`, `K = 3`, and `h = 4 * π * δ_0`:
the unique finite-domain screened Poisson solution satisfies
`screenedPoissonFin {0} 3 _ h 0 = -4 * π / 7`. -/
lemma witness_screenedPoissonFin_singleton_zero :
    let Ω : Finset (Fin 2 → ℤ) := {(0 : Fin 2 → ℤ)}
    let h : (Fin 2 → ℤ) → ℝ := fun x ↦ if x = 0 then 4 * Real.pi else 0
    screenedPoissonFin Ω 3 (by norm_num) h (0 : Fin 2 → ℤ) = -(4 * Real.pi) / 7 := by
  intro Ω h
  let u : (Fin 2 → ℤ) → ℝ := fun x ↦ if x = 0 then -(4 * Real.pi) / 7 else 0
  have hu_eq : ∀ x ∈ Ω, discreteLaplacian u x - 3 * u x = h x := by
    intro x hx
    have hx0 : x = (0 : Fin 2 → ℤ) := Finset.mem_singleton.mp hx
    subst hx0
    rw [discreteLaplacian_eq_sum_intLatticeNeighbors]
    have hnb : ∀ y ∈ SimpleGraph.intLatticeNeighbors (0 : Fin 2 → ℤ),
        u y - u (0 : Fin 2 → ℤ) = (4 * Real.pi) / 7 := by
      intro y hy
      have hy0 : y ≠ (0 : Fin 2 → ℤ) :=
        ((SimpleGraph.intLatticeGraph 2).ne_of_adj
          (SimpleGraph.mem_intLatticeNeighbors.mp hy)).symm
      simp only [u, hy0, ↓reduceIte]
      ring
    rw [Finset.sum_congr rfl hnb, Finset.sum_const, SimpleGraph.card_intLatticeNeighbors]
    simp only [u, h, ↓reduceIte, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hu_out : ∀ x : Fin 2 → ℤ, x ∉ Ω → u x = 0 := by
    intro x hx
    have hx0 : x ≠ (0 : Fin 2 → ℤ) := fun hEq ↦ hx (Finset.mem_singleton.mpr hEq)
    simp [u, hx0]
  have huniq := screenedPoissonFin_unique Ω 3 (by norm_num) h hu_eq hu_out
  rw [← huniq]
  simp [u]

end ConcreteWitness

end DiscreteBox
