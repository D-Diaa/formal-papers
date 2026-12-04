/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteElement.MixedCEM.CartesianRT0
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Spatial Realizations and Bochner $L^2$ Bridge for Cartesian $\mathrm{RT}_0$–$\mathbb{P}_0$

Constructs the spatial embeddings `P0Space.toFun` ($Q_h \to L^2(\Omega)$) and `RT0Space.toField`
($V_h \to H(\mathrm{div}; \Omega)$) on two-level nested 2D rectangular partitions (`NestedGrid2D`),
establishes almost-everywhere decomposition of the open domain $\Omega$ into pairwise disjoint open
fine cells together with exact planar Lebesgue measure formulas, and proves that the discrete
algebraic forms `darcyFormOn`, `l2FluxFormOn`, `l2PressureFormOn`, `bFormOn`, and `sFormOn` equal
the exact two-dimensional Lebesgue–Bochner set integrals of their spatial realizations over both
arbitrary cell unions and the full domain $\Omega$. All declarations are proved under standard Lean
axioms.

## Main declarations

* `FiniteElement.MixedCEM.P0Space.toFun`, `FiniteElement.MixedCEM.RT0Space.toField`: spatial
  piecewise-constant and piecewise-affine Raviart–Thomas realizations on $\mathbb{R}^2$.
* `FiniteElement.MixedCEM.RT0Space.norm_sq_toField_le_of_mem_fineCellSet`: cellwise convex
  combination bound on the Euclidean norm squared of `RT0Space.toField`.
* `FiniteElement.MixedCEM.NestedGrid2D.domain_ae_eq_iUnion_fineCellSet`,
  `FiniteElement.MixedCEM.NestedGrid2D.volume_real_fineCellSet`,
  `FiniteElement.MixedCEM.NestedGrid2D.volume_real_biUnion_fineCellSet`,
  `FiniteElement.MixedCEM.NestedGrid2D.volume_real_domain`: almost-everywhere cell partition of
  $\Omega$ and exact planar Lebesgue measure identities.
* `FiniteElement.MixedCEM.darcyFormOn_subset_eq_setIntegral`,
  `FiniteElement.MixedCEM.l2FluxFormOn_subset_eq_setIntegral`,
  `FiniteElement.MixedCEM.l2PressureFormOn_subset_eq_setIntegral`,
  `FiniteElement.MixedCEM.bFormOn_subset_eq_setIntegral`,
  `FiniteElement.MixedCEM.sFormOn_subset_eq_setIntegral`: exact Bochner set-integral identities
  over arbitrary unions of open fine cells.
* `FiniteElement.MixedCEM.darcyFormOn_eq_setIntegral`,
  `FiniteElement.MixedCEM.l2FluxFormOn_eq_setIntegral`,
  `FiniteElement.MixedCEM.l2PressureFormOn_eq_setIntegral`,
  `FiniteElement.MixedCEM.bFormOn_eq_setIntegral`,
  `FiniteElement.MixedCEM.sFormOn_eq_setIntegral`: exact Bochner $L^2(\Omega)$ set-integral
  representations on `G.fullCells`.
-/

public section

noncomputable section

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace FiniteElement.MixedCEM

/-! ### 1. Spatial Realizations of $\mathbb{P}_0$ Scalars and $\mathrm{RT}_0$ Flux Fields -/

/-- Open fine cells of `G` are pairwise disjoint in $\mathbb{R}^2$. -/
lemma NestedGrid2D.fineCellSet_pairwise_disjoint (G : NestedGrid2D) :
    Pairwise (Function.onFun Disjoint fun p : Fin G.fineN1 × Fin G.fineN2 ↦
      G.fineCellSet p.1 p.2) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  rw [G.mem_fineCellSet_iff] at hx₁ hx₂
  by_cases hi : i₁ = i₂
  · have hj : j₁ ≠ j₂ := fun h ↦ hne (Prod.ext hi h)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
    · have hle : (j₁.succ : Fin (G.fineN2 + 1)) ≤ j₂.castSucc := Nat.succ_le_of_lt hlt
      have hmono := G.fineNode2_strictMono.monotone hle
      linarith [hx₁.2.2, hx₂.2.1]
    · have hle : (j₂.succ : Fin (G.fineN2 + 1)) ≤ j₁.castSucc := Nat.succ_le_of_lt hgt
      have hmono := G.fineNode2_strictMono.monotone hle
      linarith [hx₂.2.2, hx₁.2.1]
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
    · have hle : (i₁.succ : Fin (G.fineN1 + 1)) ≤ i₂.castSucc := Nat.succ_le_of_lt hlt
      have hmono := G.fineNode1_strictMono.monotone hle
      linarith [hx₁.1.2, hx₂.1.1]
    · have hle : (i₂.succ : Fin (G.fineN1 + 1)) ≤ i₁.castSucc := Nat.succ_le_of_lt hgt
      have hmono := G.fineNode1_strictMono.monotone hle
      linarith [hx₂.1.2, hx₁.1.1]

/-- Every open fine cell `G.fineCellSet i j` is Lebesgue/Borel measurable. -/
lemma NestedGrid2D.measurableSet_fineCellSet (G : NestedGrid2D) (i : Fin G.fineN1)
    (j : Fin G.fineN2) : MeasurableSet (G.fineCellSet i j) := by
  rw [G.fineCellSet_def]
  exact ((isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)).measurableSet

/-- The open computational domain `G.domain` is Borel measurable. -/
lemma NestedGrid2D.measurableSet_domain (G : NestedGrid2D) : MeasurableSet G.domain := by
  rw [G.domain_def]
  exact ((isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)).measurableSet

/-- Spatial realization $Q_h \to L^2(\Omega)$ of a `P0Space` scalar function. -/
def P0Space.toFun (G : NestedGrid2D) (q : P0Space G.fineN1 G.fineN2)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ p : Fin G.fineN1 × Fin G.fineN2, (G.fineCellSet p.1 p.2).indicator (fun _ ↦ q p.1 p.2) x

/-- Unapplied function definition of `P0Space.toFun`. -/
lemma P0Space.toFun_def (G : NestedGrid2D) (q : P0Space G.fineN1 G.fineN2) :
    P0Space.toFun G q = fun x ↦ ∑ p : Fin G.fineN1 × Fin G.fineN2,
      (G.fineCellSet p.1 p.2).indicator (fun _ ↦ q p.1 p.2) x := by rfl

/-- Pointwise sum formula for `P0Space.toFun`. -/
lemma P0Space.toFun_apply (G : NestedGrid2D) (q : P0Space G.fineN1 G.fineN2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    P0Space.toFun G q x = ∑ p : Fin G.fineN1 × Fin G.fineN2,
      (G.fineCellSet p.1 p.2).indicator (fun _ ↦ q p.1 p.2) x := by rfl

/-- Pointwise evaluation of `P0Space.toFun` inside open fine cell `(i, j)`. -/
lemma P0Space.toFun_of_mem_fineCellSet (G : NestedGrid2D) (q : P0Space G.fineN1 G.fineN2)
    {i : Fin G.fineN1} {j : Fin G.fineN2} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ G.fineCellSet i j) : P0Space.toFun G q x = q i j := by
  rw [P0Space.toFun_apply, Finset.sum_eq_single (i, j)]
  · exact Set.indicator_of_mem hx _
  · intro p _ hp
    exact Set.indicator_of_notMem
      (Set.disjoint_left.1 (G.fineCellSet_pairwise_disjoint hp.symm) hx) _
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Vanishing of `P0Space.toFun` outside the union of open fine cells. -/
lemma P0Space.toFun_of_notMem_iUnion (G : NestedGrid2D) (q : P0Space G.fineN1 G.fineN2)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ ⋃ p : Fin G.fineN1 × Fin G.fineN2, G.fineCellSet p.1 p.2) :
    P0Space.toFun G q x = 0 := by
  rw [P0Space.toFun_apply]
  exact Finset.sum_eq_zero fun p _ ↦
    Set.indicator_of_notMem (fun hm ↦ hx (Set.mem_iUnion.2 ⟨p, hm⟩)) _

/-- `P0Space.toFun` maps the zero discrete pressure field to zero. -/
@[simp, grind =] lemma P0Space.toFun_zero (G : NestedGrid2D) (x : EuclideanSpace ℝ (Fin 2)) :
    P0Space.toFun G 0 x = 0 := by
  simp [P0Space.toFun_apply]

/-- Additivity of `P0Space.toFun` in the discrete scalar argument. -/
lemma P0Space.toFun_add (G : NestedGrid2D) (p q : P0Space G.fineN1 G.fineN2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    P0Space.toFun G (p + q) x = P0Space.toFun G p x + P0Space.toFun G q x := by
  rw [P0Space.toFun_apply, P0Space.toFun_apply, P0Space.toFun_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hx : x ∈ G.fineCellSet c.1 c.2 <;> simp [hx]

/-- Subtraction compatibility of `P0Space.toFun`. -/
lemma P0Space.toFun_sub (G : NestedGrid2D) (p q : P0Space G.fineN1 G.fineN2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    P0Space.toFun G (p - q) x = P0Space.toFun G p x - P0Space.toFun G q x := by
  rw [P0Space.toFun_apply, P0Space.toFun_apply, P0Space.toFun_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hx : x ∈ G.fineCellSet c.1 c.2 <;> simp [hx]

/-- Homogeneity of `P0Space.toFun` under real scalar multiplication. -/
lemma P0Space.toFun_smul (G : NestedGrid2D) (a : ℝ) (q : P0Space G.fineN1 G.fineN2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    P0Space.toFun G (a • q) x = a * P0Space.toFun G q x := by
  rw [P0Space.toFun_apply, P0Space.toFun_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hx : x ∈ G.fineCellSet c.1 c.2 <;> simp [hx]

/-- Borel measurability of the spatial realization `P0Space.toFun G q`. -/
lemma P0Space.measurable_toFun (G : NestedGrid2D) (q : P0Space G.fineN1 G.fineN2) :
    Measurable (P0Space.toFun G q) := by
  rw [P0Space.toFun_def]
  exact Finset.measurable_sum Finset.univ fun p _ ↦
    measurable_const.indicator (G.measurableSet_fineCellSet p.1 p.2)

/-- Local affine $\mathrm{RT}_0$ vector field inside cell `(i, j)`. -/
private def localRT0Field (G : NestedGrid2D) (u : RT0Space G.fineN1 G.fineN2)
    (i : Fin G.fineN1) (j : Fin G.fineN2) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm fun k ↦ match k with
    | ⟨0, _⟩ => ((G.fineNode1 i.succ - x 0) * u.xFlux i.castSucc j +
        (x 0 - G.fineNode1 i.castSucc) * u.xFlux i.succ j) / G.fineWidth1 i
    | ⟨1, _⟩ => ((G.fineNode2 j.succ - x 1) * u.yFlux i j.castSucc +
        (x 1 - G.fineNode2 j.castSucc) * u.yFlux i j.succ) / G.fineWidth2 j

private lemma localRT0Field_zero (G : NestedGrid2D) (u : RT0Space G.fineN1 G.fineN2)
    (i : Fin G.fineN1) (j : Fin G.fineN2) (x : EuclideanSpace ℝ (Fin 2)) :
    localRT0Field G u i j x 0 =
      ((G.fineNode1 i.succ - x 0) * u.xFlux i.castSucc j +
        (x 0 - G.fineNode1 i.castSucc) * u.xFlux i.succ j) / G.fineWidth1 i := rfl

private lemma localRT0Field_one (G : NestedGrid2D) (u : RT0Space G.fineN1 G.fineN2)
    (i : Fin G.fineN1) (j : Fin G.fineN2) (x : EuclideanSpace ℝ (Fin 2)) :
    localRT0Field G u i j x 1 =
      ((G.fineNode2 j.succ - x 1) * u.yFlux i j.castSucc +
        (x 1 - G.fineNode2 j.castSucc) * u.yFlux i j.succ) / G.fineWidth2 j := rfl

private lemma continuous_localRT0Field (G : NestedGrid2D) (u : RT0Space G.fineN1 G.fineN2)
    (i : Fin G.fineN1) (j : Fin G.fineN2) : Continuous (localRT0Field G u i j) := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun k ↦ ?_)
  fin_cases k
  · dsimp only
    have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
      PiLp.continuous_apply 2 _ (0 : Fin 2)
    fun_prop
  · dsimp only
    have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
      PiLp.continuous_apply 2 _ (1 : Fin 2)
    fun_prop

/-- Spatial realization $V_h \to H(\mathrm{div}; \Omega)$ of an `RT0Space` vector field. -/
def RT0Space.toField (G : NestedGrid2D) (u : RT0Space G.fineN1 G.fineN2)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ∑ p : Fin G.fineN1 × Fin G.fineN2,
    (G.fineCellSet p.1 p.2).indicator (localRT0Field G u p.1 p.2) x

/-- Pointwise indicator-sum formula for `RT0Space.toField` on each cell. -/
private lemma toField_eq_localRT0Field (G : NestedGrid2D) (u : RT0Space G.fineN1 G.fineN2)
    {i : Fin G.fineN1} {j : Fin G.fineN2} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ G.fineCellSet i j) : RT0Space.toField G u x = localRT0Field G u i j x := by
  change (∑ p : Fin G.fineN1 × Fin G.fineN2,
    (G.fineCellSet p.1 p.2).indicator (localRT0Field G u p.1 p.2) x) = _
  rw [Finset.sum_eq_single (i, j)]
  · exact Set.indicator_of_mem hx _
  · intro p _ hp
    exact Set.indicator_of_notMem
      (Set.disjoint_left.1 (G.fineCellSet_pairwise_disjoint hp.symm) hx) _
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Horizontal component of `RT0Space.toField` inside open fine cell `(i, j)`. -/
lemma RT0Space.toField_apply_zero_of_mem_fineCellSet (G : NestedGrid2D)
    (u : RT0Space G.fineN1 G.fineN2) {i : Fin G.fineN1} {j : Fin G.fineN2}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ G.fineCellSet i j) :
    RT0Space.toField G u x 0 =
      ((G.fineNode1 i.succ - x 0) * u.xFlux i.castSucc j +
        (x 0 - G.fineNode1 i.castSucc) * u.xFlux i.succ j) / G.fineWidth1 i := by
  rw [toField_eq_localRT0Field G u hx]; rfl

/-- Vertical component of `RT0Space.toField` inside open fine cell `(i, j)`. -/
lemma RT0Space.toField_apply_one_of_mem_fineCellSet (G : NestedGrid2D)
    (u : RT0Space G.fineN1 G.fineN2) {i : Fin G.fineN1} {j : Fin G.fineN2}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ G.fineCellSet i j) :
    RT0Space.toField G u x 1 =
      ((G.fineNode2 j.succ - x 1) * u.yFlux i j.castSucc +
        (x 1 - G.fineNode2 j.castSucc) * u.yFlux i j.succ) / G.fineWidth2 j := by
  rw [toField_eq_localRT0Field G u hx]; rfl

/-- Vanishing of `RT0Space.toField` outside the union of open fine cells. -/
lemma RT0Space.toField_of_notMem_iUnion (G : NestedGrid2D) (u : RT0Space G.fineN1 G.fineN2)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ ⋃ p : Fin G.fineN1 × Fin G.fineN2, G.fineCellSet p.1 p.2) :
    RT0Space.toField G u x = 0 := by
  change (∑ p : Fin G.fineN1 × Fin G.fineN2,
    (G.fineCellSet p.1 p.2).indicator (localRT0Field G u p.1 p.2) x) = 0
  exact Finset.sum_eq_zero fun p _ ↦
    Set.indicator_of_notMem (fun hm ↦ hx (Set.mem_iUnion.2 ⟨p, hm⟩)) _

/-- `RT0Space.toField` maps the zero flux field to zero. -/
@[simp, grind =] lemma RT0Space.toField_zero (G : NestedGrid2D) (x : EuclideanSpace ℝ (Fin 2)) :
    RT0Space.toField G 0 x = 0 := by
  by_cases hx : x ∈ ⋃ p : Fin G.fineN1 × Fin G.fineN2, G.fineCellSet p.1 p.2
  · obtain ⟨⟨i, j⟩, hij⟩ := Set.mem_iUnion.1 hx
    ext k; fin_cases k
    · simp [RT0Space.toField_apply_zero_of_mem_fineCellSet G 0 hij]
    · simp [RT0Space.toField_apply_one_of_mem_fineCellSet G 0 hij]
  · exact RT0Space.toField_of_notMem_iUnion G 0 hx

/-- Additivity of `RT0Space.toField` in the discrete flux argument. -/
lemma RT0Space.toField_add (G : NestedGrid2D) (u v : RT0Space G.fineN1 G.fineN2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    RT0Space.toField G (u + v) x = RT0Space.toField G u x + RT0Space.toField G v x := by
  by_cases hx : x ∈ ⋃ p : Fin G.fineN1 × Fin G.fineN2, G.fineCellSet p.1 p.2
  · obtain ⟨⟨i, j⟩, hij⟩ := Set.mem_iUnion.1 hx
    ext k; fin_cases k
    · simp only [Fin.zero_eta, PiLp.add_apply,
        RT0Space.toField_apply_zero_of_mem_fineCellSet G _ hij, RT0Space.add_xFlux]; ring
    · simp only [Fin.mk_one, PiLp.add_apply,
        RT0Space.toField_apply_one_of_mem_fineCellSet G _ hij, RT0Space.add_yFlux]; ring
  · simp [RT0Space.toField_of_notMem_iUnion G _ hx]

/-- Subtraction compatibility of `RT0Space.toField`. -/
lemma RT0Space.toField_sub (G : NestedGrid2D) (u v : RT0Space G.fineN1 G.fineN2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    RT0Space.toField G (u - v) x = RT0Space.toField G u x - RT0Space.toField G v x := by
  by_cases hx : x ∈ ⋃ p : Fin G.fineN1 × Fin G.fineN2, G.fineCellSet p.1 p.2
  · obtain ⟨⟨i, j⟩, hij⟩ := Set.mem_iUnion.1 hx
    ext k; fin_cases k
    · simp only [Fin.zero_eta, PiLp.sub_apply,
        RT0Space.toField_apply_zero_of_mem_fineCellSet G _ hij, RT0Space.sub_xFlux]; ring
    · simp only [Fin.mk_one, PiLp.sub_apply,
        RT0Space.toField_apply_one_of_mem_fineCellSet G _ hij, RT0Space.sub_yFlux]; ring
  · simp [RT0Space.toField_of_notMem_iUnion G _ hx]

/-- Homogeneity of `RT0Space.toField` under real scalar multiplication. -/
lemma RT0Space.toField_smul (G : NestedGrid2D) (c : ℝ) (u : RT0Space G.fineN1 G.fineN2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    RT0Space.toField G (c • u) x = c • RT0Space.toField G u x := by
  by_cases hx : x ∈ ⋃ p : Fin G.fineN1 × Fin G.fineN2, G.fineCellSet p.1 p.2
  · obtain ⟨⟨i, j⟩, hij⟩ := Set.mem_iUnion.1 hx
    ext k; fin_cases k
    · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul,
        RT0Space.toField_apply_zero_of_mem_fineCellSet G _ hij, RT0Space.smul_xFlux]; ring
    · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul,
        RT0Space.toField_apply_one_of_mem_fineCellSet G _ hij, RT0Space.smul_yFlux]; ring
  · simp [RT0Space.toField_of_notMem_iUnion G _ hx]

/-- Borel measurability of the spatial vector field `RT0Space.toField G u`. -/
lemma RT0Space.measurable_toField (G : NestedGrid2D) (u : RT0Space G.fineN1 G.fineN2) :
    Measurable (RT0Space.toField G u) := by
  change Measurable (fun x ↦ ∑ p : Fin G.fineN1 × Fin G.fineN2,
    (G.fineCellSet p.1 p.2).indicator (localRT0Field G u p.1 p.2) x)
  exact Finset.measurable_sum Finset.univ fun p _ ↦
    (continuous_localRT0Field G u p.1 p.2).measurable.indicator
      (G.measurableSet_fineCellSet p.1 p.2)

/-- Pointwise Euclidean norm bound for `RT0Space.toField` inside fine cell `(i, j)`. -/
lemma RT0Space.norm_sq_toField_le_of_mem_fineCellSet (G : NestedGrid2D)
    (u : RT0Space G.fineN1 G.fineN2) {i : Fin G.fineN1} {j : Fin G.fineN2}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ G.fineCellSet i j) :
    ‖RT0Space.toField G u x‖ ^ 2 ≤
      max (u.xFlux i.castSucc j ^ 2) (u.xFlux i.succ j ^ 2) +
        max (u.yFlux i j.castSucc ^ 2) (u.yFlux i j.succ ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, RT0Space.toField_apply_zero_of_mem_fineCellSet G u hx,
    RT0Space.toField_apply_one_of_mem_fineCellSet G u hx]
  rw [G.mem_fineCellSet_iff] at hx
  have hw1 : G.fineWidth1 i = G.fineNode1 i.succ - G.fineNode1 i.castSucc := by
    linarith [G.fineNode1_succ i]
  have hw2 : G.fineWidth2 j = G.fineNode2 j.succ - G.fineNode2 j.castSucc := by
    linarith [G.fineNode2_succ j]
  have hconv (a b t A B : ℝ) (ha : a < t) (hb : t < b) :
      (((b - t) * A + (t - a) * B) / (b - a)) ^ 2 ≤ max (A ^ 2) (B ^ 2) := by
    have hba : 0 < b - a := by linarith
    set θ := (t - a) / (b - a)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hba.le
    have hθ1 : 0 ≤ 1 - θ := by
      have : 1 - θ = (b - t) / (b - a) := by simp only [θ]; field_simp; ring
      rw [this]; exact div_nonneg (by linarith) hba.le
    have hid : ((b - t) * A + (t - a) * B) / (b - a) = (1 - θ) * A + θ * B := by
      simp only [θ]; field_simp; ring
    rw [hid]
    have hcx : ((1 - θ) * A + θ * B) ^ 2 ≤ (1 - θ) * A ^ 2 + θ * B ^ 2 := by
      nlinarith [mul_nonneg hθ0 hθ1, sq_nonneg (A - B)]
    exact hcx.trans (by
      calc (1 - θ) * A ^ 2 + θ * B ^ 2
        _ ≤ (1 - θ) * max (A ^ 2) (B ^ 2) + θ * max (A ^ 2) (B ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hθ1)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hθ0)
        _ = max (A ^ 2) (B ^ 2) := by ring)
  exact add_le_add (hw1 ▸ hconv _ _ _ _ _ hx.1.1 hx.1.2)
    (hw2 ▸ hconv _ _ _ _ _ hx.2.1 hx.2.2)

/-! ### 2. Planar Measure Preservation, Domain Partition, and Cell Quadrature -/

private def planarEquiv : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma planarEquiv_measurePreserving :
    MeasurePreserving planarEquiv (volume.prod volume) volume :=
  (@PiLp.volume_preserving_toLp (Fin 2) _).comp (volume_preserving_finTwoArrow ℝ).symm

private lemma planarEquiv_apply (z : ℝ × ℝ) :
    planarEquiv z 0 = z.1 ∧ planarEquiv z 1 = z.2 := ⟨rfl, rfl⟩

private lemma fineCellSet_preimage (G : NestedGrid2D) (i : Fin G.fineN1) (j : Fin G.fineN2) :
    planarEquiv ⁻¹' G.fineCellSet i j =
      Ioo (G.fineNode1 i.castSucc) (G.fineNode1 i.succ) ×ˢ
        Ioo (G.fineNode2 j.castSucc) (G.fineNode2 j.succ) := by
  ext ⟨a, b⟩; simp [planarEquiv_apply]

/-- Almost-everywhere equality between the open domain `G.domain` and the union of all open fine
cells `G.fineCellSet i j` with respect to planar Lebesgue measure. -/
theorem NestedGrid2D.domain_ae_eq_iUnion_fineCellSet (G : NestedGrid2D) :
    G.domain =ᵐ[volume] ⋃ p : Fin G.fineN1 × Fin G.fineN2, G.fineCellSet p.1 p.2 := by
  have hsub : (⋃ p : Fin G.fineN1 × Fin G.fineN2, G.fineCellSet p.1 p.2) ⊆ G.domain := by
    refine iUnion_subset fun (p : Fin G.fineN1 × Fin G.fineN2) x hx ↦ ?_
    rw [G.mem_fineCellSet_iff] at hx
    rw [G.mem_domain_iff, ← G.fineNode1_last, ← G.fineNode2_last]
    refine ⟨?_, ?_⟩
    · have h0 : 0 ≤ G.fineNode1 p.1.castSucc :=
        G.fineNode1_zero ▸ G.fineNode1_strictMono.monotone (Fin.zero_le p.1.castSucc)
      exact ⟨h0.trans_lt hx.1.1,
        hx.1.2.trans_le (G.fineNode1_strictMono.monotone (Fin.le_last _))⟩
    · have h0 : 0 ≤ G.fineNode2 p.2.castSucc :=
        G.fineNode2_zero ▸ G.fineNode2_strictMono.monotone (Fin.zero_le p.2.castSucc)
      exact ⟨h0.trans_lt hx.2.1,
        hx.2.2.trans_le (G.fineNode2_strictMono.monotone (Fin.le_last _))⟩
  have hdiff_sub :
      G.domain \ (⋃ p : Fin G.fineN1 × Fin G.fineN2, G.fineCellSet p.1 p.2) ⊆
      (⋃ i : Fin (G.fineN1 + 1), {x : EuclideanSpace ℝ (Fin 2) | x 0 = G.fineNode1 i}) ∪
      (⋃ j : Fin (G.fineN2 + 1), {x : EuclideanSpace ℝ (Fin 2) | x 1 = G.fineNode2 j}) := by
    intro x hx
    have hdom := hx.1
    rw [G.mem_domain_iff, ← G.fineNode1_last, ← G.fineNode2_last] at hdom
    have hnot := hx.2
    have hunt : ∀ {M : ℕ} (node : Fin (M + 1) → ℝ) {r : ℝ},
        node 0 < r → r < node (Fin.last M) →
        (∃ i : Fin M, r ∈ Ioo (node i.castSucc) (node i.succ)) ∨
          (∃ i : Fin (M + 1), r = node i) := by
      intro M node r hr0 hrM
      by_cases hex : ∃ i : Fin (M + 1), r = node i
      · exact Or.inr hex
      · left
        have hind : ∀ k (hk : k ≤ M), r < node ⟨k, Nat.lt_succ_of_le hk⟩ →
            ∃ i : Fin M, i.1 < k ∧ r ∈ Ioo (node i.castSucc) (node i.succ) := by
          intro k
          induction k with
          | zero =>
            intro _ hrk
            change r < node 0 at hrk
            linarith [hr0, hrk]
          | succ k ih =>
            intro hk hrk
            have hne : r ≠ node ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ :=
              fun h ↦ hex ⟨⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩, h⟩
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · obtain ⟨i, hi, him⟩ := ih (Nat.le_of_succ_le hk) hlt
              exact ⟨i, Nat.lt_succ_of_lt hi, him⟩
            · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, hgt, hrk⟩
        obtain ⟨i, _, him⟩ := hind M le_rfl hrM
        exact ⟨i, him⟩
    rcases hunt G.fineNode1 (G.fineNode1_zero ▸ hdom.1.1) hdom.1.2 with ⟨i, hi⟩ | ⟨i, hi⟩
    · rcases hunt G.fineNode2 (G.fineNode2_zero ▸ hdom.2.1) hdom.2.2 with ⟨j, hj⟩ | ⟨j, hj⟩
      · have hmem : x ∈ G.fineCellSet i j := G.mem_fineCellSet_iff.2 ⟨hi, hj⟩
        exact absurd (Set.mem_iUnion.2 ⟨(i, j), hmem⟩) hnot
      · exact Or.inr (mem_iUnion.2 ⟨j, hj⟩)
    · exact Or.inl (mem_iUnion.2 ⟨i, hi⟩)
  have hnull0 (c : ℝ) : volume {x : EuclideanSpace ℝ (Fin 2) | x 0 = c} = 0 := by
    have hm : NullMeasurableSet {x : EuclideanSpace ℝ (Fin 2) | x 0 = c} volume :=
      (isClosed_eq (PiLp.continuous_apply 2 _ (0 : Fin 2)) continuous_const).nullMeasurableSet
    rw [← planarEquiv_measurePreserving.measure_preimage hm]
    have hpre : planarEquiv ⁻¹' {x : EuclideanSpace ℝ (Fin 2) | x 0 = c} = {c} ×ˢ univ := by
      ext ⟨a, b⟩; simp [planarEquiv_apply]
    rw [hpre, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hnull1 (c : ℝ) : volume {x : EuclideanSpace ℝ (Fin 2) | x 1 = c} = 0 := by
    have hm : NullMeasurableSet {x : EuclideanSpace ℝ (Fin 2) | x 1 = c} volume :=
      (isClosed_eq (PiLp.continuous_apply 2 _ (1 : Fin 2)) continuous_const).nullMeasurableSet
    rw [← planarEquiv_measurePreserving.measure_preimage hm]
    have hpre : planarEquiv ⁻¹' {x : EuclideanSpace ℝ (Fin 2) | x 1 = c} = univ ×ˢ {c} := by
      ext ⟨a, b⟩; simp [planarEquiv_apply]
    rw [hpre, Measure.prod_prod, Real.volume_singleton, mul_zero]
  refine ae_eq_set.2 ⟨measure_mono_null hdiff_sub (measure_union_null
    (measure_iUnion_null fun i ↦ hnull0 _) (measure_iUnion_null fun j ↦ hnull1 _)),
    by rw [sdiff_eq_empty.2 hsub, measure_empty]⟩

private lemma indicator_biUnion_finset_apply {α ι : Type*} (T : Finset ι) (s : ι → Set α)
    (hdisj : Set.PairwiseDisjoint (T : Set ι) s) (f : α → ℝ) (x : α) :
    (⋃ i ∈ T, s i).indicator f x = ∑ i ∈ T, (s i).indicator f x := by
  by_cases hx : x ∈ ⋃ i ∈ T, s i
  · obtain ⟨i₀, hi₀T, hi₀⟩ := Set.mem_iUnion₂.1 hx
    rw [Set.indicator_of_mem hx, Finset.sum_eq_single i₀]
    · exact (Set.indicator_of_mem hi₀ f).symm
    · intro i hiT hne
      have hnot : x ∉ s i :=
        Set.disjoint_left.1 (hdisj hi₀T hiT hne.symm) hi₀
      exact Set.indicator_of_notMem hnot f
    · intro h; exact absurd hi₀T h
  · rw [Set.indicator_of_notMem hx, Finset.sum_eq_zero]
    intro i hiT
    exact Set.indicator_of_notMem (fun hi ↦ hx (Set.mem_iUnion₂.2 ⟨i, hiT, hi⟩)) f

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {g : ι → α → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, g i x) μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ Finset.cons a s ha, g i x) =
        fun x ↦ g a x + ∑ i ∈ s, g i x := funext fun x ↦ Finset.sum_cons _
    rw [h1]
    exact (hg a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {g : ι → α → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ x, (∑ i ∈ s, g i x) ∂μ = ∑ i ∈ s, ∫ x, g i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hrest : Integrable (fun x ↦ ∑ i ∈ s, g i x) μ :=
      integrable_finset_sum_real s fun i hi ↦ hg i (Finset.mem_cons_of_mem hi)
    have h1 : (fun x ↦ ∑ i ∈ Finset.cons a s ha, g i x) =
        fun x ↦ g a x + ∑ i ∈ s, g i x := funext fun x ↦ Finset.sum_cons _
    rw [h1, Finset.sum_cons, integral_add (hg a (Finset.mem_cons_self a s)) hrest,
      ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi)]

private lemma setIntegral_biUnion_finset {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (T : Finset ι) (s : ι → Set α) (hs : ∀ i ∈ T, MeasurableSet (s i))
    (hdisj : Set.PairwiseDisjoint (T : Set ι) s) (f : α → ℝ)
    (hf : ∀ i ∈ T, IntegrableOn f (s i) μ) :
    ∫ x in ⋃ i ∈ T, s i, f x ∂μ = ∑ i ∈ T, ∫ x in s i, f x ∂μ := by
  have hU : MeasurableSet (⋃ i ∈ T, s i) := Finset.measurableSet_biUnion T hs
  rw [← integral_indicator hU]
  have hind : (⋃ i ∈ T, s i).indicator f = fun x ↦ ∑ i ∈ T, (s i).indicator f x :=
    funext (indicator_biUnion_finset_apply T s hdisj f)
  rw [hind, integral_finset_sum_real T fun i hi ↦
    (integrable_indicator_iff (hs i hi)).2 (hf i hi)]
  exact Finset.sum_congr rfl fun i hi ↦ integral_indicator (hs i hi)

private lemma setIntegral_cellUnion_eq_sum (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf : ∀ c ∈ T, IntegrableOn f (G.fineCellSet c.1 c.2) volume) :
    ∫ x in ⋃ c ∈ T, G.fineCellSet c.1 c.2, f x =
      ∑ c ∈ T, ∫ x in G.fineCellSet c.1 c.2, f x :=
  setIntegral_biUnion_finset volume T (fun c ↦ G.fineCellSet c.1 c.2)
    (fun c _ ↦ G.measurableSet_fineCellSet c.1 c.2)
    (fun _ _ _ _ hne ↦ G.fineCellSet_pairwise_disjoint hne) f hf

private lemma setIntegral_domain_eq_cellUnion_fullCells (G : NestedGrid2D)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ x in G.domain, f x = ∫ x in ⋃ c ∈ G.fullCells, G.fineCellSet c.1 c.2, f x := by
  have hU : (⋃ c ∈ G.fullCells, G.fineCellSet c.1 c.2) =
      ⋃ c : Fin G.fineN1 × Fin G.fineN2, G.fineCellSet c.1 c.2 := by
    simp
  rw [hU]
  exact setIntegral_congr_set G.domain_ae_eq_iUnion_fineCellSet

private lemma intervalIntegral_affine_prod (a b A₀ A₁ B₀ B₁ : ℝ) (hab : a < b) :
    ∫ t in a..b, (((b - t) * A₀ + (t - a) * A₁) / (b - a)) *
        (((b - t) * B₀ + (t - a) * B₁) / (b - a)) =
      (b - a) * ((2 * A₀ * B₀ + A₀ * B₁ + A₁ * B₀ + 2 * A₁ * B₁) / 6) := by
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
  set α₀ := (b * A₀ - a * A₁) / (b - a); set α₁ := (A₁ - A₀) / (b - a)
  set β₀ := (b * B₀ - a * B₁) / (b - a); set β₁ := (B₁ - B₀) / (b - a)
  have hid (t : ℝ) : (((b - t) * A₀ + (t - a) * A₁) / (b - a)) *
        (((b - t) * B₀ + (t - a) * B₁) / (b - a)) =
      α₀ * β₀ + (α₀ * β₁ + α₁ * β₀) * t + (α₁ * β₁) * t ^ 2 := by
    simp only [α₀, α₁, β₀, β₁]; field_simp; ring
  simp_rw [hid]
  let F : ℝ → ℝ := fun t ↦
    (α₀ * β₀) * t + (α₀ * β₁ + α₁ * β₀) / 2 * t ^ 2 + (α₁ * β₁) / 3 * t ^ 3
  have hderiv (t : ℝ) (_ : t ∈ uIcc a b) : HasDerivAt F
      (α₀ * β₀ + (α₀ * β₁ + α₁ * β₀) * t + (α₁ * β₁) * t ^ 2) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (α₀ * β₀) * s) (α₀ * β₀) t := by
      simpa using HasDerivAt.const_mul (α₀ * β₀) (hasDerivAt_id t)
    have h2 : HasDerivAt (fun s : ℝ ↦ (α₀ * β₁ + α₁ * β₀) / 2 * s ^ 2)
        ((α₀ * β₁ + α₁ * β₀) * t) t := by
      convert HasDerivAt.const_mul ((α₀ * β₁ + α₁ * β₀) / 2) (hasDerivAt_pow 2 t) using 1; ring
    have h3 : HasDerivAt (fun s : ℝ ↦ (α₁ * β₁) / 3 * s ^ 3) ((α₁ * β₁) * t ^ 2) t := by
      convert HasDerivAt.const_mul ((α₁ * β₁) / 3) (hasDerivAt_pow 3 t) using 1; ring
    exact (h1.add h2).add h3
  have hcont : Continuous fun t : ℝ ↦
      α₀ * β₀ + (α₀ * β₁ + α₁ * β₀) * t + (α₁ * β₁) * t ^ 2 := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)]
  simp only [F, α₀, α₁, β₀, β₁]; field_simp; ring

private lemma setIntegral_Ioo_affine_prod (a b A₀ A₁ B₀ B₁ : ℝ) (hab : a < b) :
    ∫ t in Ioo a b, (((b - t) * A₀ + (t - a) * A₁) / (b - a)) *
        (((b - t) * B₀ + (t - a) * B₁) / (b - a)) =
      (b - a) * ((2 * A₀ * B₀ + A₀ * B₁ + A₁ * B₀ + 2 * A₁ * B₁) / 6) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
    intervalIntegral_affine_prod a b A₀ A₁ B₀ B₁ hab]

private lemma setIntegral_Ioo_const (a b c : ℝ) (hab : a < b) :
    ∫ _ in Ioo a b, c = (b - a) * c := by
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hab.le]

private lemma cellIntegral_inner_eq (G : NestedGrid2D) (u v : RT0Space G.fineN1 G.fineN2)
    (i : Fin G.fineN1) (j : Fin G.fineN2) :
    ∫ x in G.fineCellSet i j, ⟪localRT0Field G u i j x, localRT0Field G v i j x⟫ =
      cellFluxInner G i j u v := by
  rw [← planarEquiv_measurePreserving.setIntegral_preimage_emb planarEquiv.measurableEmbedding,
    fineCellSet_preimage]
  set a₁ := G.fineNode1 i.castSucc; set b₁ := G.fineNode1 i.succ
  set a₂ := G.fineNode2 j.castSucc; set b₂ := G.fineNode2 j.succ
  have h1 : a₁ < b₁ := G.fineNode1_strictMono (Fin.castSucc_lt_succ (i := i))
  have h2 : a₂ < b₂ := G.fineNode2_strictMono (Fin.castSucc_lt_succ (i := j))
  have hw1 : G.fineWidth1 i = b₁ - a₁ := by linarith [G.fineNode1_succ i]
  have hw2 : G.fineWidth2 j = b₂ - a₂ := by linarith [G.fineNode2_succ j]
  let fx : ℝ → ℝ := fun s ↦
    (((b₁ - s) * u.xFlux i.castSucc j + (s - a₁) * u.xFlux i.succ j) / (b₁ - a₁)) *
    (((b₁ - s) * v.xFlux i.castSucc j + (s - a₁) * v.xFlux i.succ j) / (b₁ - a₁))
  let fy : ℝ → ℝ := fun t ↦
    (((b₂ - t) * u.yFlux i j.castSucc + (t - a₂) * u.yFlux i j.succ) / (b₂ - a₂)) *
    (((b₂ - t) * v.yFlux i j.castSucc + (t - a₂) * v.yFlux i j.succ) / (b₂ - a₂))
  have hinner (z : ℝ × ℝ) :
      ⟪localRT0Field G u i j (planarEquiv z), localRT0Field G v i j (planarEquiv z)⟫ =
        fx z.1 + fy z.2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, localRT0Field_zero, localRT0Field_one,
      planarEquiv_apply, ← hw1, ← hw2, fx, fy]; ring
  simp_rw [hinner]
  have hcx : Continuous (fun z : ℝ × ℝ ↦ fx z.1) := by dsimp [fx]; fun_prop
  have hcy : Continuous (fun z : ℝ × ℝ ↦ fy z.2) := by dsimp [fy]; fun_prop
  have hint_x : IntegrableOn (fun z : ℝ × ℝ ↦ fx z.1) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂)
      (volume.prod volume) :=
    (hcx.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hint_y : IntegrableOn (fun z : ℝ × ℝ ↦ fy z.2) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂)
      (volume.prod volume) :=
    (hcy.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [integral_add hint_x hint_y, setIntegral_prod _ hint_x, setIntegral_prod _ hint_y]
  have hy_inner : ∫ y in Ioo a₂ b₂, fy y =
      (b₂ - a₂) * ((2 * u.yFlux i j.castSucc * v.yFlux i j.castSucc +
        u.yFlux i j.castSucc * v.yFlux i j.succ +
        u.yFlux i j.succ * v.yFlux i j.castSucc +
        2 * u.yFlux i j.succ * v.yFlux i j.succ) / 6) :=
    setIntegral_Ioo_affine_prod a₂ b₂ _ _ _ _ h2
  have hx_int : (∫ x in Ioo a₁ b₁, ∫ _ in Ioo a₂ b₂, fx x) =
      (b₂ - a₂) * ((b₁ - a₁) * ((2 * u.xFlux i.castSucc j * v.xFlux i.castSucc j +
        u.xFlux i.castSucc j * v.xFlux i.succ j +
        u.xFlux i.succ j * v.xFlux i.castSucc j +
        2 * u.xFlux i.succ j * v.xFlux i.succ j) / 6)) := by
    simp_rw [setIntegral_Ioo_const a₂ b₂ _ h2]
    rw [integral_const_mul, setIntegral_Ioo_affine_prod a₁ b₁ _ _ _ _ h1]
  have hy_int : (∫ _ in Ioo a₁ b₁, ∫ y in Ioo a₂ b₂, fy y) =
      (b₁ - a₁) * ((b₂ - a₂) * ((2 * u.yFlux i j.castSucc * v.yFlux i j.castSucc +
        u.yFlux i j.castSucc * v.yFlux i j.succ +
        u.yFlux i j.succ * v.yFlux i j.castSucc +
        2 * u.yFlux i j.succ * v.yFlux i j.succ) / 6)) := by
    simp_rw [hy_inner, setIntegral_Ioo_const a₁ b₁ _ h1]
  change (∫ x in Ioo a₁ b₁, ∫ _ in Ioo a₂ b₂, fx x) +
      (∫ _ in Ioo a₁ b₁, ∫ y in Ioo a₂ b₂, fy y) = cellFluxInner G i j u v
  rw [hx_int, hy_int]
  simp only [cellFluxInner_def, G.cellArea_def, hw1, hw2]; ring

/-- Planar Lebesgue measure of open fine cell `G.fineCellSet i j` equals `G.cellArea i j`. -/
theorem NestedGrid2D.volume_real_fineCellSet (G : NestedGrid2D) (i : Fin G.fineN1)
    (j : Fin G.fineN2) : volume.real (G.fineCellSet i j) = G.cellArea i j := by
  have h1 : G.fineNode1 i.castSucc < G.fineNode1 i.succ :=
    G.fineNode1_strictMono (Fin.castSucc_lt_succ (i := i))
  have h2 : G.fineNode2 j.castSucc < G.fineNode2 j.succ :=
    G.fineNode2_strictMono (Fin.castSucc_lt_succ (i := j))
  have hw1 : G.fineWidth1 i = G.fineNode1 i.succ - G.fineNode1 i.castSucc := by
    linarith [G.fineNode1_succ i]
  have hw2 : G.fineWidth2 j = G.fineNode2 j.succ - G.fineNode2 j.castSucc := by
    linarith [G.fineNode2_succ j]
  rw [Measure.real,
    ← planarEquiv_measurePreserving.measure_preimage
      (G.measurableSet_fineCellSet i j).nullMeasurableSet,
    fineCellSet_preimage, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (by linarith), G.cellArea_def, hw1, hw2]

private lemma cellIntegral_const_eq (G : NestedGrid2D) (i : Fin G.fineN1) (j : Fin G.fineN2)
    (c : ℝ) : ∫ _ in G.fineCellSet i j, c = G.cellArea i j * c := by
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, G.volume_real_fineCellSet i j]

private lemma integrableOn_fineCellSet_of_comp (G : NestedGrid2D) (i : Fin G.fineN1)
    (j : Fin G.fineN2) {g f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : Continuous (g ∘ planarEquiv)) (heq : EqOn g f (G.fineCellSet i j)) :
    IntegrableOn f (G.fineCellSet i j) volume := by
  have hpre : IntegrableOn (g ∘ planarEquiv) (planarEquiv ⁻¹' G.fineCellSet i j)
      (volume.prod volume) := by
    rw [fineCellSet_preimage]
    exact (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  exact ((planarEquiv_measurePreserving.integrableOn_comp_preimage
    planarEquiv.measurableEmbedding).1 hpre).congr_fun heq (G.measurableSet_fineCellSet i j)

/-- Planar Lebesgue measure of the union of open fine cells indexed by `T` equals the sum of
their discrete cell areas. -/
theorem NestedGrid2D.volume_real_biUnion_fineCellSet (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) :
    volume.real (⋃ c ∈ T, G.fineCellSet c.1 c.2) = ∑ c ∈ T, G.cellArea c.1 c.2 := by
  have hint (c : Fin G.fineN1 × Fin G.fineN2) (_ : c ∈ T) :
      IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) (G.fineCellSet c.1 c.2) volume :=
    integrableOn_fineCellSet_of_comp G c.1 c.2 continuous_const fun _ _ ↦ rfl
  have h := setIntegral_cellUnion_eq_sum G T (fun _ ↦ (1 : ℝ)) hint
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one] at h
  rw [h]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [cellIntegral_const_eq, mul_one]

/-- Planar Lebesgue measure of the open computational domain `G.domain` equals the total fine-cell
area sum, and coincides with `G.length1 * G.length2`. -/
theorem NestedGrid2D.volume_real_domain (G : NestedGrid2D) :
    volume.real G.domain = G.length1 * G.length2 := by
  have hdom_pre : planarEquiv ⁻¹' G.domain = Ioo (0 : ℝ) G.length1 ×ˢ Ioo (0 : ℝ) G.length2 := by
    ext ⟨a, b⟩; simp [planarEquiv_apply]
  rw [Measure.real,
    ← planarEquiv_measurePreserving.measure_preimage G.measurableSet_domain.nullMeasurableSet,
    hdom_pre, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo, sub_zero, sub_zero,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal G.length1_pos.le,
    ENNReal.toReal_ofReal G.length2_pos.le]

/-! ### 3. Exact Bochner $L^2$ Set-Integral Representations of Discrete Bilinear Forms -/

/-- Exact Bochner set-integral representation of `darcyFormOn` over the union of open fine cells
in `T`. -/
theorem darcyFormOn_subset_eq_setIntegral (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (κ : P0Space G.fineN1 G.fineN2)
    (u v : RT0Space G.fineN1 G.fineN2) :
    ∫ x in ⋃ c ∈ T, G.fineCellSet c.1 c.2,
        (P0Space.toFun G κ x)⁻¹ * ⟪RT0Space.toField G u x, RT0Space.toField G v x⟫ =
      darcyFormOn G T κ u v := by
  have heq (p : Fin G.fineN1 × Fin G.fineN2) :
      EqOn (fun x ↦ (κ p.1 p.2)⁻¹ * ⟪localRT0Field G u p.1 p.2 x, localRT0Field G v p.1 p.2 x⟫)
        (fun x ↦ (P0Space.toFun G κ x)⁻¹ * ⟪RT0Space.toField G u x, RT0Space.toField G v x⟫)
        (G.fineCellSet p.1 p.2) := fun x hx ↦ by
    dsimp only
    rw [P0Space.toFun_of_mem_fineCellSet G κ hx, toField_eq_localRT0Field G u hx,
      toField_eq_localRT0Field G v hx]
  have hint (p : Fin G.fineN1 × Fin G.fineN2) (_ : p ∈ T) : IntegrableOn
      (fun x ↦ (P0Space.toFun G κ x)⁻¹ * ⟪RT0Space.toField G u x, RT0Space.toField G v x⟫)
      (G.fineCellSet p.1 p.2) volume := by
    refine integrableOn_fineCellSet_of_comp G p.1 p.2 ?_ (heq p)
    change Continuous (fun z : ℝ × ℝ ↦ (κ p.1 p.2)⁻¹ *
      ⟪localRT0Field G u p.1 p.2 (planarEquiv z),
        localRT0Field G v p.1 p.2 (planarEquiv z)⟫)
    simp_rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, localRT0Field_zero, localRT0Field_one,
      planarEquiv_apply]; fun_prop
  rw [setIntegral_cellUnion_eq_sum G T _ hint, darcyFormOn_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [setIntegral_congr_fun (G.measurableSet_fineCellSet p.1 p.2) (heq p).symm,
    integral_const_mul, cellIntegral_inner_eq]

/-- Exact Bochner $L^2(\Omega)$ set-integral representation of `darcyFormOn` on `G.fullCells`. -/
theorem darcyFormOn_eq_setIntegral (G : NestedGrid2D) (κ : P0Space G.fineN1 G.fineN2)
    (u v : RT0Space G.fineN1 G.fineN2) :
    ∫ x in G.domain,
        (P0Space.toFun G κ x)⁻¹ * ⟪RT0Space.toField G u x, RT0Space.toField G v x⟫ =
      darcyFormOn G G.fullCells κ u v := by
  rw [setIntegral_domain_eq_cellUnion_fullCells, darcyFormOn_subset_eq_setIntegral]

/-- Exact Bochner set-integral representation of `l2FluxFormOn` over the union of open fine cells
in `T`. -/
theorem l2FluxFormOn_subset_eq_setIntegral (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (u v : RT0Space G.fineN1 G.fineN2) :
    ∫ x in ⋃ c ∈ T, G.fineCellSet c.1 c.2,
        ⟪RT0Space.toField G u x, RT0Space.toField G v x⟫ =
      l2FluxFormOn G T u v := by
  have heq (p : Fin G.fineN1 × Fin G.fineN2) :
      EqOn (fun x ↦ ⟪localRT0Field G u p.1 p.2 x, localRT0Field G v p.1 p.2 x⟫)
        (fun x ↦ ⟪RT0Space.toField G u x, RT0Space.toField G v x⟫)
        (G.fineCellSet p.1 p.2) := fun x hx ↦ by
    dsimp only; rw [toField_eq_localRT0Field G u hx, toField_eq_localRT0Field G v hx]
  have hint (p : Fin G.fineN1 × Fin G.fineN2) (_ : p ∈ T) : IntegrableOn
      (fun x ↦ ⟪RT0Space.toField G u x, RT0Space.toField G v x⟫)
      (G.fineCellSet p.1 p.2) volume := by
    refine integrableOn_fineCellSet_of_comp G p.1 p.2 ?_ (heq p)
    change Continuous (fun z : ℝ × ℝ ↦
      ⟪localRT0Field G u p.1 p.2 (planarEquiv z),
        localRT0Field G v p.1 p.2 (planarEquiv z)⟫)
    simp_rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, localRT0Field_zero, localRT0Field_one,
      planarEquiv_apply]; fun_prop
  rw [setIntegral_cellUnion_eq_sum G T _ hint, l2FluxFormOn_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [setIntegral_congr_fun (G.measurableSet_fineCellSet p.1 p.2) (heq p).symm,
    cellIntegral_inner_eq]

/-- Exact Bochner $L^2(\Omega)$ set-integral representation of `l2FluxFormOn` on `G.fullCells`. -/
theorem l2FluxFormOn_eq_setIntegral (G : NestedGrid2D) (u v : RT0Space G.fineN1 G.fineN2) :
    ∫ x in G.domain, ⟪RT0Space.toField G u x, RT0Space.toField G v x⟫ =
      l2FluxFormOn G G.fullCells u v := by
  rw [setIntegral_domain_eq_cellUnion_fullCells, l2FluxFormOn_subset_eq_setIntegral]

/-- Exact Bochner set-integral representation of `l2FluxNormSqOn` over the union of open fine cells
in `T`. -/
theorem l2FluxNormSqOn_subset_eq_setIntegral (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (u : RT0Space G.fineN1 G.fineN2) :
    ∫ x in ⋃ c ∈ T, G.fineCellSet c.1 c.2, ‖RT0Space.toField G u x‖ ^ 2 =
      l2FluxNormSqOn G T u := by
  simp_rw [← real_inner_self_eq_norm_sq]
  rw [l2FluxNormSqOn_eq]
  exact l2FluxFormOn_subset_eq_setIntegral G T u u

/-- Exact Bochner $L^2(\Omega)$ norm-squared representation of `l2FluxNormSqOn` on
`G.fullCells`. -/
theorem l2FluxNormSqOn_eq_setIntegral (G : NestedGrid2D) (u : RT0Space G.fineN1 G.fineN2) :
    ∫ x in G.domain, ‖RT0Space.toField G u x‖ ^ 2 =
      l2FluxNormSqOn G G.fullCells u := by
  rw [setIntegral_domain_eq_cellUnion_fullCells, l2FluxNormSqOn_subset_eq_setIntegral]

/-- Exact Bochner set-integral representation of `l2PressureFormOn` over the union of open fine
cells in `T`. -/
theorem l2PressureFormOn_subset_eq_setIntegral (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (p q : P0Space G.fineN1 G.fineN2) :
    ∫ x in ⋃ c ∈ T, G.fineCellSet c.1 c.2, P0Space.toFun G p x * P0Space.toFun G q x =
      l2PressureFormOn G T p q := by
  have heq (c : Fin G.fineN1 × Fin G.fineN2) :
      EqOn (fun _ ↦ p c.1 c.2 * q c.1 c.2)
        (fun x ↦ P0Space.toFun G p x * P0Space.toFun G q x)
        (G.fineCellSet c.1 c.2) := fun x hx ↦ by
    dsimp only
    rw [P0Space.toFun_of_mem_fineCellSet G p hx, P0Space.toFun_of_mem_fineCellSet G q hx]
  have hint (c : Fin G.fineN1 × Fin G.fineN2) (_ : c ∈ T) : IntegrableOn
      (fun x ↦ P0Space.toFun G p x * P0Space.toFun G q x) (G.fineCellSet c.1 c.2) volume :=
    integrableOn_fineCellSet_of_comp G c.1 c.2 continuous_const (heq c)
  rw [setIntegral_cellUnion_eq_sum G T _ hint, l2PressureFormOn_def]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [setIntegral_congr_fun (G.measurableSet_fineCellSet c.1 c.2) (heq c).symm,
    cellIntegral_const_eq, mul_assoc]

/-- Exact Bochner $L^2(\Omega)$ set-integral representation of `l2PressureFormOn`
on `G.fullCells`. -/
theorem l2PressureFormOn_eq_setIntegral (G : NestedGrid2D)
    (p q : P0Space G.fineN1 G.fineN2) :
    ∫ x in G.domain, P0Space.toFun G p x * P0Space.toFun G q x =
      l2PressureFormOn G G.fullCells p q := by
  rw [setIntegral_domain_eq_cellUnion_fullCells, l2PressureFormOn_subset_eq_setIntegral]

/-- Exact Bochner set-integral representation of the squared $L^2$ pressure seminorm over the union
of open fine cells in `T`. -/
theorem l2PressureNormOn_sq_subset_eq_setIntegral (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (q : P0Space G.fineN1 G.fineN2) :
    ∫ x in ⋃ c ∈ T, G.fineCellSet c.1 c.2, P0Space.toFun G q x ^ 2 =
      l2PressureFormOn G T q q := by
  simp_rw [sq]
  exact l2PressureFormOn_subset_eq_setIntegral G T q q

/-- Exact Bochner $L^2(\Omega)$ set-integral representation of the squared $L^2$ pressure norm on
`G.fullCells`. -/
theorem l2PressureNormOn_sq_eq_setIntegral (G : NestedGrid2D) (q : P0Space G.fineN1 G.fineN2) :
    ∫ x in G.domain, P0Space.toFun G q x ^ 2 =
      l2PressureFormOn G G.fullCells q q := by
  rw [setIntegral_domain_eq_cellUnion_fullCells, l2PressureNormOn_sq_subset_eq_setIntegral]

/-- Exact Bochner set-integral representation of `bFormOn` over the union of open fine cells
in `T`. -/
theorem bFormOn_subset_eq_setIntegral (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (u : RT0Space G.fineN1 G.fineN2)
    (q : P0Space G.fineN1 G.fineN2) :
    ∫ x in ⋃ c ∈ T, G.fineCellSet c.1 c.2,
        P0Space.toFun G (RT0Space.divOp G u) x * P0Space.toFun G q x =
      bFormOn G T u q := by
  rw [l2PressureFormOn_subset_eq_setIntegral, l2PressureFormOn_def, bFormOn_def]

/-- Exact Bochner $L^2(\Omega)$ set-integral representation of `bFormOn` on `G.fullCells`. -/
theorem bFormOn_eq_setIntegral (G : NestedGrid2D) (u : RT0Space G.fineN1 G.fineN2)
    (q : P0Space G.fineN1 G.fineN2) :
    ∫ x in G.domain, P0Space.toFun G (RT0Space.divOp G u) x * P0Space.toFun G q x =
      bFormOn G G.fullCells u q := by
  rw [setIntegral_domain_eq_cellUnion_fullCells, bFormOn_subset_eq_setIntegral]

/-- Exact Bochner set-integral representation of `sFormOn` over the union of open fine cells
in `T`. -/
theorem sFormOn_subset_eq_setIntegral (G : NestedGrid2D) (w : P0Space G.fineN1 G.fineN2)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (p q : P0Space G.fineN1 G.fineN2) :
    ∫ x in ⋃ c ∈ T, G.fineCellSet c.1 c.2,
        P0Space.toFun G w x * P0Space.toFun G p x * P0Space.toFun G q x =
      sFormOn G w T p q := by
  have heq (c : Fin G.fineN1 × Fin G.fineN2) :
      EqOn (fun _ ↦ w c.1 c.2 * p c.1 c.2 * q c.1 c.2)
        (fun x ↦ P0Space.toFun G w x * P0Space.toFun G p x * P0Space.toFun G q x)
        (G.fineCellSet c.1 c.2) := fun x hx ↦ by
    dsimp only
    rw [P0Space.toFun_of_mem_fineCellSet G w hx, P0Space.toFun_of_mem_fineCellSet G p hx,
      P0Space.toFun_of_mem_fineCellSet G q hx]
  have hint (c : Fin G.fineN1 × Fin G.fineN2) (_ : c ∈ T) : IntegrableOn
      (fun x ↦ P0Space.toFun G w x * P0Space.toFun G p x * P0Space.toFun G q x)
      (G.fineCellSet c.1 c.2) volume :=
    integrableOn_fineCellSet_of_comp G c.1 c.2 continuous_const (heq c)
  rw [setIntegral_cellUnion_eq_sum G T _ hint, sFormOn_def]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [setIntegral_congr_fun (G.measurableSet_fineCellSet c.1 c.2) (heq c).symm,
    cellIntegral_const_eq]; ring

/-- Exact Bochner $L^2(\Omega)$ set-integral representation of `sFormOn` on `G.fullCells`. -/
theorem sFormOn_eq_setIntegral (G : NestedGrid2D) (w p q : P0Space G.fineN1 G.fineN2) :
    ∫ x in G.domain, P0Space.toFun G w x * P0Space.toFun G p x * P0Space.toFun G q x =
      sFormOn G w G.fullCells p q := by
  rw [setIntegral_domain_eq_cellUnion_fullCells, sFormOn_subset_eq_setIntegral]

end FiniteElement.MixedCEM
