/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteElement.MixedCEM.CartesianRT0
public import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Local Row–Column Divergence Right-Inverse and Mixed Darcy Stability

Constructs local piecewise-constant pressure subspaces (`rectPressureSubmodule`), cellwise
integrals and means (`rectIntegral`, `rectMean`), zero-mean pressure subspaces and projections
(`zeroMeanSubmodule`, `zeroMeanProj`), an explicit mesh-independent row–column divergence
right-inverse (`rightInverseOp`) into the zero-flux Raviart–Thomas patch bubble space on arbitrary
non-uniform Cartesian sub-rectangles, discrete Ladyzhenskaya–Babuška–Brezzi inf-sup bounds, and
finite-dimensional mixed Darcy saddle-point existence, uniqueness, constrained energy
minimization, and explicit permeability-weighted stability estimates (`mixedDarcyMap`,
`mixedDarcyVel`, `mixedDarcyPress`). All declarations are proved under standard Lean axioms.

## Main declarations

* `FiniteElement.MixedCEM.rectPressureSubmodule`, `FiniteElement.MixedCEM.restrictPressure`,
  `FiniteElement.MixedCEM.rectArea`, `FiniteElement.MixedCEM.rectIntegral`,
  `FiniteElement.MixedCEM.rectMean`, `FiniteElement.MixedCEM.zeroMeanSubmodule`,
  `FiniteElement.MixedCEM.zeroMeanProj`.
* `FiniteElement.MixedCEM.colAvg`, `FiniteElement.MixedCEM.rowRem`,
  `FiniteElement.MixedCEM.rightInverseOp`.
* `FiniteElement.MixedCEM.rightInverseOp_mem_patchBubble`,
  `FiniteElement.MixedCEM.divOp_rightInverseOp_of_zeroMean`,
  `FiniteElement.MixedCEM.bFormOn_rightInverseOp_of_zeroMean`,
  `FiniteElement.MixedCEM.l2FluxNormSqOn_rightInverseOp_le`,
  `FiniteElement.MixedCEM.l2FluxNormOn_rightInverseOp_le`,
  `FiniteElement.MixedCEM.darcyNormOn_rightInverseOp_le`.
* `FiniteElement.MixedCEM.RT0Space.equivProd`,
  `FiniteElement.MixedCEM.RT0Space.instFiniteDimensional`,
  `FiniteElement.MixedCEM.mixedDarcyMap`, `FiniteElement.MixedCEM.ker_mixedDarcyMap_eq_bot`.
* `FiniteElement.MixedCEM.mixedDarcyVel`, `FiniteElement.MixedCEM.mixedDarcyPress`,
  `FiniteElement.MixedCEM.darcyFormOn_mixedDarcyVel_eq`,
  `FiniteElement.MixedCEM.bFormOn_mixedDarcyVel_eq_of_zeroMean`,
  `FiniteElement.MixedCEM.eq_mixedDarcy_of_equations`,
  `FiniteElement.MixedCEM.darcyNormOn_mixedDarcyVel_le_of_bFormOn_eq`,
  `FiniteElement.MixedCEM.darcyNormOn_mixedDarcyVel_le`,
  `FiniteElement.MixedCEM.l2PressureNormOn_mixedDarcyPress_le`.
-/

public section

noncomputable section

namespace FiniteElement.MixedCEM

/-! ### 1. Local Pressure Subspaces, Cellwise Integrals, and Zero-Mean Projections -/

/-- Subspace $Q_h(S)$ of piecewise-constant pressures supported on the cells of `S`. -/
def rectPressureSubmodule (G : NestedGrid2D) (S : FineSubRect G) :
    Submodule ℝ (P0Space G.fineN1 G.fineN2) where
  carrier := {q | ∀ i j, (i, j) ∉ S.cells → q i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' {p q} hp hq i j h := by simp [hp i j h, hq i j h]
  smul_mem' c {q} hq i j h := by simp [hq i j h]

@[simp, grind =] lemma mem_rectPressureSubmodule_iff {G : NestedGrid2D} {S : FineSubRect G}
    {q : P0Space G.fineN1 G.fineN2} :
    q ∈ rectPressureSubmodule G S ↔ ∀ i j, (i, j) ∉ S.cells → q i j = 0 := by rfl

lemma rectPressureSubmodule_mono {G : NestedGrid2D} {S₁ S₂ : FineSubRect G}
    (hx0 : S₂.i0 ≤ S₁.i0) (hx1 : S₁.i1 ≤ S₂.i1) (hy0 : S₂.j0 ≤ S₁.j0) (hy1 : S₁.j1 ≤ S₂.j1) :
    rectPressureSubmodule G S₁ ≤ rectPressureSubmodule G S₂ :=
  fun _ hq i j hij ↦ hq i j fun hmem ↦ hij (S₁.cells_mono hx0 hx1 hy0 hy1 hmem)

@[simp] lemma rectPressureSubmodule_fullRect (G : NestedGrid2D) :
    rectPressureSubmodule G G.fullRect = ⊤ := by
  ext q
  simp only [Submodule.mem_top, iff_true, mem_rectPressureSubmodule_iff]
  intro i j h
  exact absurd (by simp) h

/-- Extension-by-zero restriction operator projecting `P0Space` onto `S.cells`. -/
def restrictPressure (G : NestedGrid2D) (S : FineSubRect G) :
    P0Space G.fineN1 G.fineN2 →ₗ[ℝ] P0Space G.fineN1 G.fineN2 where
  toFun q i j := if (i, j) ∈ S.cells then q i j else 0
  map_add' p q := by ext i j; dsimp; split_ifs <;> simp
  map_smul' c q := by ext i j; dsimp; split_ifs <;> simp

@[simp, grind =] lemma restrictPressure_apply (G : NestedGrid2D) (S : FineSubRect G)
    (q : P0Space G.fineN1 G.fineN2) (i : Fin G.fineN1) (j : Fin G.fineN2) :
    restrictPressure G S q i j = if (i, j) ∈ S.cells then q i j else 0 := by rfl

lemma restrictPressure_mem (G : NestedGrid2D) (S : FineSubRect G)
    (q : P0Space G.fineN1 G.fineN2) :
    restrictPressure G S q ∈ rectPressureSubmodule G S := by
  intro i j h; rw [restrictPressure_apply]; split_ifs; rfl

@[simp] lemma restrictPressure_eq_self {G : NestedGrid2D} {S : FineSubRect G}
    {q : P0Space G.fineN1 G.fineN2} (hq : q ∈ rectPressureSubmodule G S) :
    restrictPressure G S q = q := by
  ext i j; rw [restrictPressure_apply]; split_ifs with hm
  · rfl
  · exact (hq i j hm).symm

@[simp] lemma restrictPressure_idem (G : NestedGrid2D) (S : FineSubRect G)
    (q : P0Space G.fineN1 G.fineN2) :
    restrictPressure G S (restrictPressure G S q) = restrictPressure G S q :=
  restrictPressure_eq_self (restrictPressure_mem G S q)

@[simp] lemma l2PressureFormOn_restrictPressure_left (G : NestedGrid2D) (S : FineSubRect G)
    (p q : P0Space G.fineN1 G.fineN2) :
    l2PressureFormOn G S.cells (restrictPressure G S p) q = l2PressureFormOn G S.cells p q := by
  simp only [l2PressureFormOn_def]
  exact Finset.sum_congr rfl fun c hc ↦ by simp [hc]

@[simp] lemma l2PressureFormOn_restrictPressure_right (G : NestedGrid2D) (S : FineSubRect G)
    (p q : P0Space G.fineN1 G.fineN2) :
    l2PressureFormOn G S.cells p (restrictPressure G S q) = l2PressureFormOn G S.cells p q := by
  simp only [l2PressureFormOn_def]
  exact Finset.sum_congr rfl fun c hc ↦ by simp [hc]

@[simp] lemma bFormOn_restrictPressure (G : NestedGrid2D) (S : FineSubRect G)
    (u : RT0Space G.fineN1 G.fineN2) (q : P0Space G.fineN1 G.fineN2) :
    bFormOn G S.cells u (restrictPressure G S q) = bFormOn G S.cells u q := by
  simp only [bFormOn_def]
  exact Finset.sum_congr rfl fun c hc ↦ by simp [hc]

lemma l2PressureFormOn_eq_zero_iff_of_mem_rectPressure {G : NestedGrid2D} {S : FineSubRect G}
    {q : P0Space G.fineN1 G.fineN2} (hq : q ∈ rectPressureSubmodule G S) :
    l2PressureFormOn G S.cells q q = 0 ↔ q = 0 := by
  constructor
  · intro hz
    have hnn : ∀ c ∈ S.cells, 0 ≤ G.cellArea c.1 c.2 * q c.1 c.2 * q c.1 c.2 := fun c _ ↦ by
      have : G.cellArea c.1 c.2 * q c.1 c.2 * q c.1 c.2 =
          G.cellArea c.1 c.2 * (q c.1 c.2) ^ 2 := by ring
      rw [this]; exact mul_nonneg (G.cellArea_pos c.1 c.2).le (sq_nonneg _)
    rw [l2PressureFormOn_def, Finset.sum_eq_zero_iff_of_nonneg hnn] at hz
    ext i j
    by_cases hij : (i, j) ∈ S.cells
    · have h0 := hz (i, j) hij
      have hpos : (G.cellArea i j) ≠ 0 := (G.cellArea_pos i j).ne'
      have hsq : (q i j) ^ 2 = 0 := by nlinarith [G.cellArea_pos i j]
      exact pow_eq_zero_iff two_ne_zero |>.1 hsq
    · exact hq i j hij
  · rintro rfl; exact l2PressureFormOn_zero_left G S.cells 0

/-- Euclidean area $|S| = (B_1 - A_1)(B_2 - A_2)$ of sub-rectangle `S`. -/
def rectArea (G : NestedGrid2D) (S : FineSubRect G) : ℝ := S.xWidth * S.yWidth

lemma rectArea_def (G : NestedGrid2D) (S : FineSubRect G) :
    rectArea G S = S.xWidth * S.yWidth := by rfl

lemma rectArea_pos (G : NestedGrid2D) (S : FineSubRect G) : 0 < rectArea G S :=
  mul_pos S.xWidth_pos S.yWidth_pos

lemma sum_cells_cellArea (G : NestedGrid2D) (S : FineSubRect G) :
    ∑ p ∈ S.cells, G.cellArea p.1 p.2 = S.xWidth * S.yWidth := by
  let Ix := Finset.univ.filter (fun i : Fin G.fineN1 ↦ S.i0 ≤ i.1 ∧ i.1 < S.i1)
  let Jy := Finset.univ.filter (fun j : Fin G.fineN2 ↦ S.j0 ≤ j.1 ∧ j.1 < S.j1)
  have hcells : S.cells = Ix ×ˢ Jy := by ext ⟨i, j⟩; simp [Ix, Jy, and_assoc]
  rw [hcells, Finset.sum_product]
  simp only [G.cellArea_def, FineSubRect.xWidth_def, FineSubRect.yWidth_def]
  exact (Finset.sum_mul_sum Ix Jy G.fineWidth1 G.fineWidth2).symm

/-- Cellwise integral $\int_S q\,\mathrm{d}x = \sum_{(i,j) \in S} |K^h_{i,j}|\,q_{i,j}$. -/
def rectIntegral (G : NestedGrid2D) (S : FineSubRect G) (q : P0Space G.fineN1 G.fineN2) : ℝ :=
  ∑ p ∈ S.cells, G.cellArea p.1 p.2 * q p.1 p.2

lemma rectIntegral_def (G : NestedGrid2D) (S : FineSubRect G) (q : P0Space G.fineN1 G.fineN2) :
    rectIntegral G S q = ∑ p ∈ S.cells, G.cellArea p.1 p.2 * q p.1 p.2 := by rfl

lemma rectIntegral_eq_l2PressureFormOn_const (G : NestedGrid2D) (S : FineSubRect G)
    (q : P0Space G.fineN1 G.fineN2) :
    rectIntegral G S q = l2PressureFormOn G S.cells q (fun _ _ ↦ 1) := by
  simp [rectIntegral_def, l2PressureFormOn_def]

@[simp] lemma rectIntegral_zero (G : NestedGrid2D) (S : FineSubRect G) :
    rectIntegral G S 0 = 0 := by simp [rectIntegral_def]

lemma rectIntegral_add (G : NestedGrid2D) (S : FineSubRect G)
    (p q : P0Space G.fineN1 G.fineN2) :
    rectIntegral G S (p + q) = rectIntegral G S p + rectIntegral G S q := by
  simp only [rectIntegral_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma rectIntegral_smul (G : NestedGrid2D) (S : FineSubRect G) (c : ℝ)
    (q : P0Space G.fineN1 G.fineN2) :
    rectIntegral G S (c • q) = c * rectIntegral G S q := by
  simp only [rectIntegral_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma rectIntegral_sub (G : NestedGrid2D) (S : FineSubRect G)
    (p q : P0Space G.fineN1 G.fineN2) :
    rectIntegral G S (p - q) = rectIntegral G S p - rectIntegral G S q := by
  simp only [rectIntegral_def, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

@[simp] lemma rectIntegral_const (G : NestedGrid2D) (S : FineSubRect G) (c : ℝ) :
    rectIntegral G S (fun _ _ ↦ c) = S.xWidth * S.yWidth * c := by
  rw [rectIntegral_def, ← Finset.sum_mul, sum_cells_cellArea]

@[simp] lemma rectIntegral_restrictPressure (G : NestedGrid2D) (S : FineSubRect G)
    (q : P0Space G.fineN1 G.fineN2) :
    rectIntegral G S (restrictPressure G S q) = rectIntegral G S q := by
  simp only [rectIntegral_def]
  exact Finset.sum_congr rfl fun p hp ↦ by simp [hp]

/-- Mean value $|S|^{-1}\int_S q\,\mathrm{d}x$ of `q` over sub-rectangle `S`. -/
def rectMean (G : NestedGrid2D) (S : FineSubRect G) (q : P0Space G.fineN1 G.fineN2) : ℝ :=
  rectIntegral G S q / rectArea G S

lemma rectMean_def (G : NestedGrid2D) (S : FineSubRect G) (q : P0Space G.fineN1 G.fineN2) :
    rectMean G S q = rectIntegral G S q / rectArea G S := by rfl

@[simp] lemma rectMean_zero (G : NestedGrid2D) (S : FineSubRect G) :
    rectMean G S 0 = 0 := by simp [rectMean_def]

lemma rectMean_add (G : NestedGrid2D) (S : FineSubRect G) (p q : P0Space G.fineN1 G.fineN2) :
    rectMean G S (p + q) = rectMean G S p + rectMean G S q := by
  simp only [rectMean_def, rectIntegral_add, add_div]

lemma rectMean_smul (G : NestedGrid2D) (S : FineSubRect G) (c : ℝ)
    (q : P0Space G.fineN1 G.fineN2) :
    rectMean G S (c • q) = c * rectMean G S q := by
  simp only [rectMean_def, rectIntegral_smul, mul_div_assoc]

/-- Zero-mean local pressure subspace $Q_{h,0}(S) = \{q \in Q_h(S) : \int_S q = 0\}$. -/
def zeroMeanSubmodule (G : NestedGrid2D) (S : FineSubRect G) :
    Submodule ℝ (P0Space G.fineN1 G.fineN2) where
  carrier := {q | q ∈ rectPressureSubmodule G S ∧ rectIntegral G S q = 0}
  zero_mem' := ⟨(rectPressureSubmodule G S).zero_mem, rectIntegral_zero G S⟩
  add_mem' {p q} hp hq := ⟨(rectPressureSubmodule G S).add_mem hp.1 hq.1,
    by rw [rectIntegral_add, hp.2, hq.2, add_zero]⟩
  smul_mem' c {q} hq := ⟨(rectPressureSubmodule G S).smul_mem c hq.1,
    by rw [rectIntegral_smul, hq.2, mul_zero]⟩

@[simp, grind =] lemma mem_zeroMeanSubmodule_iff {G : NestedGrid2D} {S : FineSubRect G}
    {q : P0Space G.fineN1 G.fineN2} :
    q ∈ zeroMeanSubmodule G S ↔ q ∈ rectPressureSubmodule G S ∧ rectIntegral G S q = 0 := by rfl

lemma zeroMeanSubmodule_le_rectPressureSubmodule (G : NestedGrid2D) (S : FineSubRect G) :
    zeroMeanSubmodule G S ≤ rectPressureSubmodule G S := fun _ hq ↦ hq.1

/-- Orthogonal projection `q ↦ 1_S (q - rectMean G S q)` onto `zeroMeanSubmodule G S`. -/
def zeroMeanProj (G : NestedGrid2D) (S : FineSubRect G) :
    P0Space G.fineN1 G.fineN2 →ₗ[ℝ] P0Space G.fineN1 G.fineN2 where
  toFun q := restrictPressure G S (q - rectMean G S q • 1)
  map_add' p q := by
    rw [rectMean_add, add_smul, add_sub_add_comm, map_add]
  map_smul' c q := by
    rw [rectMean_smul, mul_smul, ← smul_sub, map_smul, RingHom.id_apply]

lemma zeroMeanProj_eq_restrictPressure_sub (G : NestedGrid2D) (S : FineSubRect G)
    (q : P0Space G.fineN1 G.fineN2) :
    zeroMeanProj G S q = restrictPressure G S (q - rectMean G S q • 1) := by rfl

@[simp, grind =] lemma zeroMeanProj_apply (G : NestedGrid2D) (S : FineSubRect G)
    (q : P0Space G.fineN1 G.fineN2) (i : Fin G.fineN1) (j : Fin G.fineN2) :
    zeroMeanProj G S q i j = if (i, j) ∈ S.cells then q i j - rectMean G S q else 0 := by
  simp [zeroMeanProj_eq_restrictPressure_sub]

/-- `zeroMeanProj G S q` lies in `zeroMeanSubmodule G S` for every pressure `q`. -/
theorem zeroMeanProj_mem (G : NestedGrid2D) (S : FineSubRect G)
    (q : P0Space G.fineN1 G.fineN2) :
    zeroMeanProj G S q ∈ zeroMeanSubmodule G S := by
  refine ⟨restrictPressure_mem G S _, ?_⟩
  rw [zeroMeanProj_eq_restrictPressure_sub, rectIntegral_restrictPressure, rectIntegral_sub]
  have h1 : (rectMean G S q • (1 : P0Space G.fineN1 G.fineN2)) = fun _ _ ↦ rectMean G S q := by
    ext; simp
  rw [h1, rectIntegral_const, rectMean_def, rectArea_def]
  exact sub_eq_zero.2 (mul_div_cancel₀ _ (rectArea_pos G S).ne').symm

@[simp] lemma zeroMeanProj_eq_self {G : NestedGrid2D} {S : FineSubRect G}
    {q : P0Space G.fineN1 G.fineN2} (hq : q ∈ zeroMeanSubmodule G S) :
    zeroMeanProj G S q = q := by
  rw [zeroMeanProj_eq_restrictPressure_sub, rectMean_def, hq.2, zero_div, zero_smul, sub_zero,
    restrictPressure_eq_self hq.1]

/-- `zeroMeanProj G S` is idempotent. -/
@[simp] theorem zeroMeanProj_idem (G : NestedGrid2D) (S : FineSubRect G)
    (q : P0Space G.fineN1 G.fineN2) :
    zeroMeanProj G S (zeroMeanProj G S q) = zeroMeanProj G S q :=
  zeroMeanProj_eq_self (zeroMeanProj_mem G S q)

/-- Pairing against any bubble flux in `patchBubbleSubmodule G S` is invariant under
`zeroMeanProj G S`. -/
theorem bFormOn_zeroMeanProj_of_mem_patchBubble {G : NestedGrid2D} {S : FineSubRect G}
    {v : RT0Space G.fineN1 G.fineN2} (hv : v ∈ patchBubbleSubmodule G S)
    (q : P0Space G.fineN1 G.fineN2) :
    bFormOn G S.cells v (zeroMeanProj G S q) = bFormOn G S.cells v q := by
  rw [zeroMeanProj_eq_restrictPressure_sub, bFormOn_restrictPressure, bFormOn_sub_right]
  have h1 : (rectMean G S q • (1 : P0Space G.fineN1 G.fineN2)) = fun _ _ ↦ rectMean G S q := by
    ext; simp
  rw [h1, bFormOn_const_eq_zero_of_mem_patchBubble hv, sub_zero]

/-- Pairing against a zero-mean source `F` on `S` is invariant under `zeroMeanProj G S`. -/
theorem l2PressureFormOn_zeroMeanProj_right_of_zeroMean {G : NestedGrid2D} {S : FineSubRect G}
    {F : P0Space G.fineN1 G.fineN2} (hF : rectIntegral G S F = 0)
    (q : P0Space G.fineN1 G.fineN2) :
    l2PressureFormOn G S.cells F (zeroMeanProj G S q) = l2PressureFormOn G S.cells F q := by
  rw [zeroMeanProj_eq_restrictPressure_sub, l2PressureFormOn_restrictPressure_right,
    l2PressureFormOn_sub_right, l2PressureFormOn_smul_right]
  have h1 : (1 : P0Space G.fineN1 G.fineN2) = fun _ _ ↦ 1 := rfl
  rw [h1, ← rectIntegral_eq_l2PressureFormOn_const, hF, mul_zero, sub_zero]

/-- $L^2(S)$ norm contractivity of `zeroMeanProj G S`. -/
theorem l2PressureNormOn_zeroMeanProj_le (G : NestedGrid2D) (S : FineSubRect G)
    (q : P0Space G.fineN1 G.fineN2) :
    l2PressureNormOn G S.cells (zeroMeanProj G S q) ≤ l2PressureNormOn G S.cells q := by
  let q₀ := zeroMeanProj G S q
  let qc := restrictPressure G S (rectMean G S q • 1)
  have hq₀ : rectIntegral G S q₀ = 0 := (zeroMeanProj_mem G S q).2
  have hdecomp : l2PressureFormOn G S.cells q q =
      l2PressureFormOn G S.cells q₀ q₀ + rectArea G S * rectMean G S q ^ 2 := by
    have hsplit : restrictPressure G S q = q₀ + qc := by
      dsimp [q₀, qc]; rw [zeroMeanProj_eq_restrictPressure_sub, ← map_add, sub_add_cancel]
    have horth : l2PressureFormOn G S.cells q₀ qc = 0 := by
      dsimp [qc]; rw [l2PressureFormOn_restrictPressure_right, l2PressureFormOn_smul_right]
      have h1 : (1 : P0Space G.fineN1 G.fineN2) = fun _ _ ↦ 1 := rfl
      rw [h1, ← rectIntegral_eq_l2PressureFormOn_const, hq₀, mul_zero]
    have hconst : l2PressureFormOn G S.cells qc qc = rectArea G S * rectMean G S q ^ 2 := by
      dsimp [qc]
      rw [l2PressureFormOn_restrictPressure_left, l2PressureFormOn_restrictPressure_right]
      simp only [l2PressureFormOn_def, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      have hterm (c : Fin G.fineN1 × Fin G.fineN2) :
          G.cellArea c.1 c.2 * rectMean G S q * rectMean G S q =
            G.cellArea c.1 c.2 * rectMean G S q ^ 2 := by ring
      simp_rw [hterm, ← Finset.sum_mul, sum_cells_cellArea, rectArea_def]
    calc l2PressureFormOn G S.cells q q
      _ = l2PressureFormOn G S.cells (restrictPressure G S q) (restrictPressure G S q) := by simp
      _ = l2PressureFormOn G S.cells (q₀ + qc) (q₀ + qc) := by rw [hsplit]
      _ = l2PressureFormOn G S.cells q₀ q₀ + rectArea G S * rectMean G S q ^ 2 := by
          rw [l2PressureFormOn_add_left, l2PressureFormOn_add_right, l2PressureFormOn_add_right,
            l2PressureFormOn_symm G S.cells qc q₀, horth, hconst]; ring
  rw [l2PressureNormOn_def, l2PressureNormOn_def]
  exact Real.sqrt_le_sqrt (by nlinarith [rectArea_pos G S, sq_nonneg (rectMean G S q)])

/-! ### 2. Explicit Row–Column Divergence Right-Inverse and Inf-Sup Bounds -/

/-- Vertical column average of `q` over `[j0, j1)` for `i ∈ [i0, i1)`, extended by zero. -/
def colAvg (G : NestedGrid2D) (S : FineSubRect G) (q : P0Space G.fineN1 G.fineN2)
    (i : Fin G.fineN1) : ℝ :=
  if S.i0 ≤ i.1 ∧ i.1 < S.i1 then
    (∑ j ∈ Finset.univ.filter (fun j : Fin G.fineN2 ↦ S.j0 ≤ j.1 ∧ j.1 < S.j1),
      G.fineWidth2 j * q i j) / S.yWidth
  else 0

lemma colAvg_def (G : NestedGrid2D) (S : FineSubRect G) (q : P0Space G.fineN1 G.fineN2)
    (i : Fin G.fineN1) :
    colAvg G S q i = if S.i0 ≤ i.1 ∧ i.1 < S.i1 then
      (∑ j ∈ Finset.univ.filter (fun j : Fin G.fineN2 ↦ S.j0 ≤ j.1 ∧ j.1 < S.j1),
        G.fineWidth2 j * q i j) / S.yWidth else 0 := by rfl

private lemma colAvg_add (G : NestedGrid2D) (S : FineSubRect G)
    (p q : P0Space G.fineN1 G.fineN2) (i : Fin G.fineN1) :
    colAvg G S (p + q) i = colAvg G S p i + colAvg G S q i := by
  simp only [colAvg_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  split_ifs <;> ring

private lemma colAvg_smul (G : NestedGrid2D) (S : FineSubRect G) (c : ℝ)
    (q : P0Space G.fineN1 G.fineN2) (i : Fin G.fineN1) :
    colAvg G S (c • q) i = c * colAvg G S q i := by
  simp only [colAvg_def, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · simp_rw [← mul_assoc, mul_comm (G.fineWidth2 _) c, mul_assoc, ← Finset.mul_sum, mul_div_assoc]
  · ring

/-- Zero-column-mean remainder `q - colAvg` on `S.cells`, extended by zero outside `S.cells`. -/
def rowRem (G : NestedGrid2D) (S : FineSubRect G) (q : P0Space G.fineN1 G.fineN2)
    (i : Fin G.fineN1) (j : Fin G.fineN2) : ℝ :=
  if (i, j) ∈ S.cells then q i j - colAvg G S q i else 0

lemma rowRem_def (G : NestedGrid2D) (S : FineSubRect G) (q : P0Space G.fineN1 G.fineN2)
    (i : Fin G.fineN1) (j : Fin G.fineN2) :
    rowRem G S q i j = if (i, j) ∈ S.cells then q i j - colAvg G S q i else 0 := by rfl

private lemma rowRem_add (G : NestedGrid2D) (S : FineSubRect G)
    (p q : P0Space G.fineN1 G.fineN2) (i : Fin G.fineN1) (j : Fin G.fineN2) :
    rowRem G S (p + q) i j = rowRem G S p i j + rowRem G S q i j := by
  simp only [rowRem_def, Pi.add_apply, colAvg_add]
  split_ifs <;> ring

private lemma rowRem_smul (G : NestedGrid2D) (S : FineSubRect G) (c : ℝ)
    (q : P0Space G.fineN1 G.fineN2) (i : Fin G.fineN1) (j : Fin G.fineN2) :
    rowRem G S (c • q) i j = c * rowRem G S q i j := by
  simp only [rowRem_def, Pi.smul_apply, smul_eq_mul, colAvg_smul]
  split_ifs <;> ring

/-- Explicit row–column cumulative-sum divergence right-inverse $R_S : Q_h \to V_{h,0}(S)$ on
sub-rectangle `S`, defined for arbitrary positive fine-grid cell widths. -/
def rightInverseOp (G : NestedGrid2D) (S : FineSubRect G) :
    P0Space G.fineN1 G.fineN2 →ₗ[ℝ] RT0Space G.fineN1 G.fineN2 where
  toFun q :=
    { xFlux := fun i j ↦
        if S.i0 < i.1 ∧ i.1 < S.i1 ∧ S.j0 ≤ j.1 ∧ j.1 < S.j1 then
          ∑ i' ∈ Finset.univ.filter (fun i' : Fin G.fineN1 ↦ S.i0 ≤ i'.1 ∧ i'.1 < i.1),
            G.fineWidth1 i' * colAvg G S q i'
        else 0
      yFlux := fun i j ↦
        if S.i0 ≤ i.1 ∧ i.1 < S.i1 ∧ S.j0 < j.1 ∧ j.1 < S.j1 then
          ∑ j' ∈ Finset.univ.filter (fun j' : Fin G.fineN2 ↦ S.j0 ≤ j'.1 ∧ j'.1 < j.1),
            G.fineWidth2 j' * rowRem G S q i j'
        else 0 }
  map_add' p q := by
    ext i j
    · dsimp
      split_ifs
      · simp_rw [colAvg_add, mul_add, Finset.sum_add_distrib]
      · simp
    · dsimp
      split_ifs
      · simp_rw [rowRem_add, mul_add, Finset.sum_add_distrib]
      · simp
  map_smul' c q := by
    ext i j
    · dsimp
      split_ifs
      · simp_rw [colAvg_smul, ← mul_assoc, mul_comm (G.fineWidth1 _) c, mul_assoc,
          ← Finset.mul_sum]
      · simp
    · dsimp
      split_ifs
      · simp_rw [rowRem_smul, ← mul_assoc, mul_comm (G.fineWidth2 _) c, mul_assoc,
          ← Finset.mul_sum]
      · simp

@[simp, grind =] lemma rightInverseOp_xFlux (G : NestedGrid2D) (S : FineSubRect G)
    (q : P0Space G.fineN1 G.fineN2) (i : Fin (G.fineN1 + 1)) (j : Fin G.fineN2) :
    (rightInverseOp G S q).xFlux i j =
      if S.i0 < i.1 ∧ i.1 < S.i1 ∧ S.j0 ≤ j.1 ∧ j.1 < S.j1 then
        ∑ i' ∈ Finset.univ.filter (fun i' : Fin G.fineN1 ↦ S.i0 ≤ i'.1 ∧ i'.1 < i.1),
          G.fineWidth1 i' * colAvg G S q i'
      else 0 := by rfl

@[simp, grind =] lemma rightInverseOp_yFlux (G : NestedGrid2D) (S : FineSubRect G)
    (q : P0Space G.fineN1 G.fineN2) (i : Fin G.fineN1) (j : Fin (G.fineN2 + 1)) :
    (rightInverseOp G S q).yFlux i j =
      if S.i0 ≤ i.1 ∧ i.1 < S.i1 ∧ S.j0 < j.1 ∧ j.1 < S.j1 then
        ∑ j' ∈ Finset.univ.filter (fun j' : Fin G.fineN2 ↦ S.j0 ≤ j'.1 ∧ j'.1 < j.1),
          G.fineWidth2 j' * rowRem G S q i j'
      else 0 := by rfl

/-- `rightInverseOp G S q` always belongs to the zero-flux bubble space `patchBubbleSubmodule G S`,
even before imposing the zero-mean hypothesis on `q`. -/
theorem rightInverseOp_mem_patchBubble (G : NestedGrid2D) (S : FineSubRect G)
    (q : P0Space G.fineN1 G.fineN2) :
    rightInverseOp G S q ∈ patchBubbleSubmodule G S := by
  rw [mem_patchBubbleSubmodule_iff]
  refine ⟨fun i j h ↦ ?_, fun i j h ↦ ?_⟩
  · simp only [rightInverseOp_xFlux] at h
    split_ifs at h with hc
    · exact hc
    · exact absurd rfl h
  · simp only [rightInverseOp_yFlux] at h
    split_ifs at h with hc
    · exact hc
    · exact absurd rfl h

private lemma sum_colAvg_eq_rectIntegral_div (G : NestedGrid2D) (S : FineSubRect G)
    (q : P0Space G.fineN1 G.fineN2) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin G.fineN1 ↦ S.i0 ≤ i.1 ∧ i.1 < S.i1),
      G.fineWidth1 i * colAvg G S q i = rectIntegral G S q / S.yWidth := by
  let Ix := Finset.univ.filter (fun i : Fin G.fineN1 ↦ S.i0 ≤ i.1 ∧ i.1 < S.i1)
  let Jy := Finset.univ.filter (fun j : Fin G.fineN2 ↦ S.j0 ≤ j.1 ∧ j.1 < S.j1)
  have hcells : S.cells = Ix ×ˢ Jy := by ext ⟨i, j⟩; simp [Ix, Jy, and_assoc]
  rw [rectIntegral_def, hcells, Finset.sum_product, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : S.i0 ≤ i.1 ∧ i.1 < S.i1 := (Finset.mem_filter.1 hi).2
  simp only [colAvg_def, hi', and_self, ↓reduceIte, ← mul_div_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [G.cellArea_def]; ring

private lemma sum_rowRem_eq_zero (G : NestedGrid2D) (S : FineSubRect G)
    (q : P0Space G.fineN1 G.fineN2) (i : Fin G.fineN1) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin G.fineN2 ↦ S.j0 ≤ j.1 ∧ j.1 < S.j1),
      G.fineWidth2 j * rowRem G S q i j = 0 := by
  let Jy := Finset.univ.filter (fun j : Fin G.fineN2 ↦ S.j0 ≤ j.1 ∧ j.1 < S.j1)
  by_cases hi : S.i0 ≤ i.1 ∧ i.1 < S.i1
  · have hcongr : ∑ j ∈ Jy, G.fineWidth2 j * rowRem G S q i j =
        ∑ j ∈ Jy, (G.fineWidth2 j * q i j - G.fineWidth2 j * colAvg G S q i) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := (Finset.mem_filter.1 hj).2
      have hmem : (i, j) ∈ S.cells := by simp [hi.1, hi.2, hj'.1, hj'.2]
      simp only [rowRem_def, hmem, ↓reduceIte]; ring
    rw [hcongr, Finset.sum_sub_distrib, ← Finset.sum_mul, ← FineSubRect.yWidth_def]
    simp only [colAvg_def, hi, and_self, ↓reduceIte]
    have hy : S.yWidth ≠ 0 := S.yWidth_pos.ne'
    field_simp; ring
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hnot : (i, j) ∉ S.cells := by simp only [FineSubRect.mem_cells_iff]; tauto
    simp [rowRem_def, hnot]

/-- Exact $L^2(S)$ orthogonality between the vertical column average `colAvg` and the horizontal
remainder `rowRem`. -/
theorem l2PressureFormOn_colAvg_rowRem_eq_zero (G : NestedGrid2D) (S : FineSubRect G)
    (q : P0Space G.fineN1 G.fineN2) :
    l2PressureFormOn G S.cells (fun i _ ↦ colAvg G S q i) (rowRem G S q) = 0 := by
  let Ix := Finset.univ.filter (fun i : Fin G.fineN1 ↦ S.i0 ≤ i.1 ∧ i.1 < S.i1)
  let Jy := Finset.univ.filter (fun j : Fin G.fineN2 ↦ S.j0 ≤ j.1 ∧ j.1 < S.j1)
  have hcells : S.cells = Ix ×ˢ Jy := by ext ⟨i, j⟩; simp [Ix, Jy, and_assoc]
  rw [l2PressureFormOn_def, hcells, Finset.sum_product]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hfactor : ∑ j ∈ Jy, G.cellArea i j * colAvg G S q i * rowRem G S q i j =
      G.fineWidth1 i * colAvg G S q i * ∑ j ∈ Jy, G.fineWidth2 j * rowRem G S q i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [G.cellArea_def]; ring
  rw [hfactor, sum_rowRem_eq_zero, mul_zero]

/-- Pythagorean $L^2(S)$ norm decomposition of `q` into `colAvg` and `rowRem`. -/
theorem l2PressureFormOn_colAvg_add_rowRem (G : NestedGrid2D) (S : FineSubRect G)
    (q : P0Space G.fineN1 G.fineN2) :
    l2PressureFormOn G S.cells (fun i _ ↦ colAvg G S q i) (fun i _ ↦ colAvg G S q i) +
      l2PressureFormOn G S.cells (rowRem G S q) (rowRem G S q) =
      l2PressureFormOn G S.cells q q := by
  let c : P0Space G.fineN1 G.fineN2 := fun i _ ↦ colAvg G S q i
  let r : P0Space G.fineN1 G.fineN2 := rowRem G S q
  have hqr : l2PressureFormOn G S.cells q q = l2PressureFormOn G S.cells (c + r) (c + r) := by
    simp only [l2PressureFormOn_def]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp [c, r, rowRem_def, hp]
  rw [hqr, l2PressureFormOn_add_left, l2PressureFormOn_add_right, l2PressureFormOn_add_right,
    l2PressureFormOn_symm G S.cells r c, l2PressureFormOn_colAvg_rowRem_eq_zero]
  ring

private lemma xFlux_rightInverseOp_eq_cumSum {G : NestedGrid2D} {S : FineSubRect G}
    {q : P0Space G.fineN1 G.fineN2} (hq : rectIntegral G S q = 0)
    {m : Fin (G.fineN1 + 1)} (hm0 : S.i0 ≤ m.1) (hm1 : m.1 ≤ S.i1)
    {j : Fin G.fineN2} (hj0 : S.j0 ≤ j.1) (hj1 : j.1 < S.j1) :
    (rightInverseOp G S q).xFlux m j =
      ∑ i' ∈ Finset.univ.filter (fun i' : Fin G.fineN1 ↦ S.i0 ≤ i'.1 ∧ i'.1 < m.1),
        G.fineWidth1 i' * colAvg G S q i' := by
  rw [rightInverseOp_xFlux]
  rcases eq_or_lt_of_le hm0 with hm_eq0 | hm_gt0
  · split_ifs with hc
    · omega
    · symm
      refine Finset.sum_eq_zero fun i' hi' ↦ ?_
      have := (Finset.mem_filter.1 hi').2; omega
  · rcases lt_or_eq_of_le hm1 with hm_lt1 | hm_eq1
    · split_ifs with hc
      · rfl
      · exfalso; exact hc ⟨hm_gt0, hm_lt1, hj0, hj1⟩
    · split_ifs with hc
      · omega
      · rw [hm_eq1, sum_colAvg_eq_rectIntegral_div, hq, zero_div]

private lemma yFlux_rightInverseOp_eq_cumSum (G : NestedGrid2D) (S : FineSubRect G)
    (q : P0Space G.fineN1 G.fineN2)
    {i : Fin G.fineN1} (hi0 : S.i0 ≤ i.1) (hi1 : i.1 < S.i1)
    {m : Fin (G.fineN2 + 1)} (hm0 : S.j0 ≤ m.1) (hm1 : m.1 ≤ S.j1) :
    (rightInverseOp G S q).yFlux i m =
      ∑ j' ∈ Finset.univ.filter (fun j' : Fin G.fineN2 ↦ S.j0 ≤ j'.1 ∧ j'.1 < m.1),
        G.fineWidth2 j' * rowRem G S q i j' := by
  rw [rightInverseOp_yFlux]
  rcases eq_or_lt_of_le hm0 with hm_eq0 | hm_gt0
  · split_ifs with hc
    · omega
    · symm
      refine Finset.sum_eq_zero fun j' hj' ↦ ?_
      have := (Finset.mem_filter.1 hj').2; omega
  · rcases lt_or_eq_of_le hm1 with hm_lt1 | hm_eq1
    · split_ifs with hc
      · rfl
      · exfalso; exact hc ⟨hi0, hi1, hm_gt0, hm_lt1⟩
    · split_ifs with hc
      · omega
      · rw [hm_eq1, sum_rowRem_eq_zero]

private lemma sum_filter_succ_sub_castSucc {M a : ℕ} (k : Fin M) (hak : a ≤ k.1)
    (g : Fin M → ℝ) :
    (∑ k' ∈ Finset.univ.filter (fun k' : Fin M ↦ a ≤ k'.1 ∧ k'.1 < k.1 + 1), g k') -
      (∑ k' ∈ Finset.univ.filter (fun k' : Fin M ↦ a ≤ k'.1 ∧ k'.1 < k.1), g k') = g k := by
  have hset : Finset.univ.filter (fun k' : Fin M ↦ a ≤ k'.1 ∧ k'.1 < k.1 + 1) =
      insert k (Finset.univ.filter (fun k' : Fin M ↦ a ≤ k'.1 ∧ k'.1 < k.1)) := by
    ext k'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]; omega
  have hnot : k ∉ Finset.univ.filter (fun k' : Fin M ↦ a ≤ k'.1 ∧ k'.1 < k.1) := by simp
  rw [hset, Finset.sum_insert hnot]; ring

/-- On every cell `(i, j) ∈ S.cells`, `rightInverseOp G S q` is an exact discrete divergence
right-inverse whenever `q` has zero integral on `S`. -/
theorem divOp_rightInverseOp_of_zeroMean {G : NestedGrid2D} {S : FineSubRect G}
    {q : P0Space G.fineN1 G.fineN2} (hq : rectIntegral G S q = 0)
    {i : Fin G.fineN1} {j : Fin G.fineN2} (hij : (i, j) ∈ S.cells) :
    RT0Space.divOp G (rightInverseOp G S q) i j = q i j := by
  obtain ⟨hi0, hi1, hj0, hj1⟩ := FineSubRect.mem_cells_iff.1 hij
  dsimp only at hi0 hi1 hj0 hj1
  rw [RT0Space.divOp_apply]
  have hxE := xFlux_rightInverseOp_eq_cumSum hq (m := i.succ)
    (by rw [Fin.val_succ]; omega) (by rw [Fin.val_succ]; omega) hj0 hj1
  have hxW := xFlux_rightInverseOp_eq_cumSum hq (m := i.castSucc)
    (by rw [Fin.val_castSucc]; exact hi0) (by rw [Fin.val_castSucc]; omega) hj0 hj1
  have hyN := yFlux_rightInverseOp_eq_cumSum G S q hi0 hi1 (m := j.succ)
    (by rw [Fin.val_succ]; omega) (by rw [Fin.val_succ]; omega)
  have hyS := yFlux_rightInverseOp_eq_cumSum G S q hi0 hi1 (m := j.castSucc)
    (by rw [Fin.val_castSucc]; exact hj0) (by rw [Fin.val_castSucc]; omega)
  rw [hxE, hxW, hyN, hyS]
  simp only [Fin.val_succ, Fin.val_castSucc]
  rw [sum_filter_succ_sub_castSucc i hi0, sum_filter_succ_sub_castSucc j hj0]
  have hw1 : G.fineWidth1 i ≠ 0 := (G.fineWidth1_pos i).ne'
  have hw2 : G.fineWidth2 j ≠ 0 := (G.fineWidth2_pos j).ne'
  rw [mul_div_cancel_left₀ _ hw1, mul_div_cancel_left₀ _ hw2, rowRem_def]
  split_ifs; ring

/-- Exact divergence-form right-inverse identity on `S.cells` for zero-mean `q`. -/
theorem bFormOn_rightInverseOp_of_zeroMean {G : NestedGrid2D} {S : FineSubRect G}
    {q : P0Space G.fineN1 G.fineN2} (hq : rectIntegral G S q = 0)
    (r : P0Space G.fineN1 G.fineN2) :
    bFormOn G S.cells (rightInverseOp G S q) r = l2PressureFormOn G S.cells q r := by
  rw [bFormOn_def, l2PressureFormOn_def]
  exact Finset.sum_congr rfl fun p hp ↦ by rw [divOp_rightInverseOp_of_zeroMean hq hp]

/-- If `q ∈ rectPressureSubmodule G S` has zero divergence pairing against every bubble flux in
`patchBubbleSubmodule G S`, then `zeroMeanProj G S q = 0` (so `q` is constant on `S`). -/
theorem zeroMeanProj_eq_zero_of_forall_bFormOn_eq_zero {G : NestedGrid2D} {S : FineSubRect G}
    {q : P0Space G.fineN1 G.fineN2}
    (hb : ∀ v ∈ patchBubbleSubmodule G S, bFormOn G S.cells v q = 0) :
    zeroMeanProj G S q = 0 := by
  let q₀ := zeroMeanProj G S q
  have hmem : q₀ ∈ zeroMeanSubmodule G S := zeroMeanProj_mem G S q
  have hv : rightInverseOp G S q₀ ∈ patchBubbleSubmodule G S :=
    rightInverseOp_mem_patchBubble G S q₀
  have h0 : l2PressureFormOn G S.cells q₀ q₀ = 0 := by
    rw [← bFormOn_rightInverseOp_of_zeroMean hmem.2 q₀, bFormOn_zeroMeanProj_of_mem_patchBubble hv,
      hb _ hv]
  exact (l2PressureFormOn_eq_zero_iff_of_mem_rectPressure hmem.1).1 h0

private lemma sq_sum_mul_le {ι : Type*} (s : Finset ι) (w a : ι → ℝ)
    (hw : ∀ k ∈ s, 0 ≤ w k) :
    (∑ k ∈ s, w k * a k) ^ 2 ≤ (∑ k ∈ s, w k) * (∑ k ∈ s, w k * a k ^ 2) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hxs ih =>
    have hw_x : 0 ≤ w x := hw x (Finset.mem_insert_self x s)
    have hw_s : ∀ k ∈ s, 0 ≤ w k := fun k hk ↦ hw k (Finset.mem_insert_of_mem hk)
    let W := ∑ k ∈ s, w k
    let A := ∑ k ∈ s, w k * a k
    let Q := ∑ k ∈ s, w k * a k ^ 2
    have hih : A ^ 2 ≤ W * Q := ih hw_s
    have hW : 0 ≤ W := Finset.sum_nonneg hw_s
    have hQ : 0 ≤ Q := Finset.sum_nonneg fun k hk ↦ mul_nonneg (hw_s k hk) (sq_nonneg _)
    rw [Finset.sum_insert hxs, Finset.sum_insert hxs, Finset.sum_insert hxs]
    change (w x * a x + A) ^ 2 ≤ (w x + W) * (w x * a x ^ 2 + Q)
    by_cases hW0 : W = 0
    · have hA0 : A = 0 := by nlinarith [sq_nonneg A]
      rw [hW0, hA0]
      nlinarith [mul_nonneg hw_x hQ]
    · have hWpos : 0 < W := lt_of_le_of_ne hW (Ne.symm hW0)
      have hId : W * ((w x + W) * (w x * a x ^ 2 + Q) - (w x * a x + A) ^ 2) =
          (W + w x) * (W * Q - A ^ 2) + w x * (A - W * a x) ^ 2 := by ring
      have hRHS : 0 ≤ (W + w x) * (W * Q - A ^ 2) + w x * (A - W * a x) ^ 2 :=
        add_nonneg (mul_nonneg (by linarith) (by linarith))
          (mul_nonneg hw_x (sq_nonneg _))
      nlinarith

private lemma xFlux_sq_rightInverseOp_le (G : NestedGrid2D) (S : FineSubRect G)
    (q : P0Space G.fineN1 G.fineN2) (m : Fin (G.fineN1 + 1)) (j : Fin G.fineN2) :
    ((rightInverseOp G S q).xFlux m j) ^ 2 ≤
      S.xWidth * ∑ i' ∈ Finset.univ.filter (fun i' : Fin G.fineN1 ↦ S.i0 ≤ i'.1 ∧ i'.1 < S.i1),
        G.fineWidth1 i' * (colAvg G S q i') ^ 2 := by
  let Ix := Finset.univ.filter (fun i' : Fin G.fineN1 ↦ S.i0 ≤ i'.1 ∧ i'.1 < S.i1)
  have hCnn : 0 ≤ ∑ i' ∈ Ix, G.fineWidth1 i' * (colAvg G S q i') ^ 2 :=
    Finset.sum_nonneg fun i' _ ↦ mul_nonneg (G.fineWidth1_pos i').le (sq_nonneg _)
  rw [rightInverseOp_xFlux]
  split_ifs with hc
  · let Ixm := Finset.univ.filter (fun i' : Fin G.fineN1 ↦ S.i0 ≤ i'.1 ∧ i'.1 < m.1)
    have hsub : Ixm ⊆ Ix := fun i' hi' ↦ by
      simp only [Ixm, Ix, Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
      exact ⟨hi'.1, hi'.2.trans hc.2.1⟩
    have hcs := sq_sum_mul_le Ixm G.fineWidth1 (colAvg G S q)
      (fun i' _ ↦ (G.fineWidth1_pos i').le)
    have hw_le : ∑ i' ∈ Ixm, G.fineWidth1 i' ≤ S.xWidth := by
      rw [FineSubRect.xWidth_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i' _ _ ↦ (G.fineWidth1_pos i').le
    have hq_le : ∑ i' ∈ Ixm, G.fineWidth1 i' * (colAvg G S q i') ^ 2 ≤
        ∑ i' ∈ Ix, G.fineWidth1 i' * (colAvg G S q i') ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun i' _ _ ↦
        mul_nonneg (G.fineWidth1_pos i').le (sq_nonneg _)
    exact hcs.trans (mul_le_mul hw_le hq_le
      (Finset.sum_nonneg fun i' _ ↦ mul_nonneg (G.fineWidth1_pos i').le (sq_nonneg _))
      S.xWidth_pos.le)
  · rw [sq, zero_mul]; exact mul_nonneg S.xWidth_pos.le hCnn

private lemma yFlux_sq_rightInverseOp_le (G : NestedGrid2D) (S : FineSubRect G)
    (q : P0Space G.fineN1 G.fineN2) (i : Fin G.fineN1) (m : Fin (G.fineN2 + 1)) :
    ((rightInverseOp G S q).yFlux i m) ^ 2 ≤
      S.yWidth * ∑ j' ∈ Finset.univ.filter (fun j' : Fin G.fineN2 ↦ S.j0 ≤ j'.1 ∧ j'.1 < S.j1),
        G.fineWidth2 j' * (rowRem G S q i j') ^ 2 := by
  let Jy := Finset.univ.filter (fun j' : Fin G.fineN2 ↦ S.j0 ≤ j'.1 ∧ j'.1 < S.j1)
  have hRnn : 0 ≤ ∑ j' ∈ Jy, G.fineWidth2 j' * (rowRem G S q i j') ^ 2 :=
    Finset.sum_nonneg fun j' _ ↦ mul_nonneg (G.fineWidth2_pos j').le (sq_nonneg _)
  rw [rightInverseOp_yFlux]
  split_ifs with hc
  · let Jym := Finset.univ.filter (fun j' : Fin G.fineN2 ↦ S.j0 ≤ j'.1 ∧ j'.1 < m.1)
    have hsub : Jym ⊆ Jy := fun j' hj' ↦ by
      simp only [Jym, Jy, Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
      exact ⟨hj'.1, hj'.2.trans hc.2.2.2⟩
    have hcs := sq_sum_mul_le Jym G.fineWidth2 (rowRem G S q i)
      (fun j' _ ↦ (G.fineWidth2_pos j').le)
    have hw_le : ∑ j' ∈ Jym, G.fineWidth2 j' ≤ S.yWidth := by
      rw [FineSubRect.yWidth_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun j' _ _ ↦ (G.fineWidth2_pos j').le
    have hq_le : ∑ j' ∈ Jym, G.fineWidth2 j' * (rowRem G S q i j') ^ 2 ≤
        ∑ j' ∈ Jy, G.fineWidth2 j' * (rowRem G S q i j') ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun j' _ _ ↦
        mul_nonneg (G.fineWidth2_pos j').le (sq_nonneg _)
    exact hcs.trans (mul_le_mul hw_le hq_le
      (Finset.sum_nonneg fun j' _ ↦ mul_nonneg (G.fineWidth2_pos j').le (sq_nonneg _))
      S.yWidth_pos.le)
  · rw [sq, zero_mul]; exact mul_nonneg S.yWidth_pos.le hRnn

/-- Sharp mesh-independent squared $L^2(S)$ bound
$\|R_S q\|_{L^2(S)}^2 \le \max(B_1 - A_1, B_2 - A_2)^2 \|q\|_{L^2(S)}^2$
for arbitrary non-uniform fine-grid widths. -/
theorem l2FluxNormSqOn_rightInverseOp_le (G : NestedGrid2D) (S : FineSubRect G)
    (q : P0Space G.fineN1 G.fineN2) :
    l2FluxNormSqOn G S.cells (rightInverseOp G S q) ≤
      max S.xWidth S.yWidth ^ 2 * l2PressureFormOn G S.cells q q := by
  let u := rightInverseOp G S q
  let Ix := Finset.univ.filter (fun i : Fin G.fineN1 ↦ S.i0 ≤ i.1 ∧ i.1 < S.i1)
  let Jy := Finset.univ.filter (fun j : Fin G.fineN2 ↦ S.j0 ≤ j.1 ∧ j.1 < S.j1)
  have hcells : S.cells = Ix ×ˢ Jy := by ext ⟨i, j⟩; simp [Ix, Jy, and_assoc]
  let Cx := ∑ i' ∈ Ix, G.fineWidth1 i' * (colAvg G S q i') ^ 2
  let Ry (i : Fin G.fineN1) := ∑ j' ∈ Jy, G.fineWidth2 j' * (rowRem G S q i j') ^ 2
  have hcell_le : ∀ p ∈ S.cells, cellFluxInner G p.1 p.2 u u ≤
      G.cellArea p.1 p.2 * (S.xWidth * Cx + S.yWidth * Ry p.1) := fun p _ ↦ by
    have htr := cellFluxInner_le_half_area_mul_edgeFluxSq G p.1 p.2 u
    have hxW := xFlux_sq_rightInverseOp_le G S q p.1.castSucc p.2
    have hxE := xFlux_sq_rightInverseOp_le G S q p.1.succ p.2
    have hyS := yFlux_sq_rightInverseOp_le G S q p.1 p.2.castSucc
    have hyN := yFlux_sq_rightInverseOp_le G S q p.1 p.2.succ
    have ha : 0 ≤ G.cellArea p.1 p.2 := (G.cellArea_pos p.1 p.2).le
    calc cellFluxInner G p.1 p.2 u u
      _ ≤ G.cellArea p.1 p.2 / 2 *
            (u.xFlux p.1.castSucc p.2 ^ 2 + u.xFlux p.1.succ p.2 ^ 2 +
              u.yFlux p.1 p.2.castSucc ^ 2 + u.yFlux p.1 p.2.succ ^ 2) := htr
      _ ≤ G.cellArea p.1 p.2 / 2 * (2 * (S.xWidth * Cx + S.yWidth * Ry p.1)) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg ha (by norm_num))
      _ = G.cellArea p.1 p.2 * (S.xWidth * Cx + S.yWidth * Ry p.1) := by ring
  have hsum_x : ∑ p ∈ S.cells, G.cellArea p.1 p.2 * (S.xWidth * Cx) =
      S.xWidth ^ 2 * l2PressureFormOn G S.cells (fun i _ ↦ colAvg G S q i)
        (fun i _ ↦ colAvg G S q i) := by
    rw [← Finset.sum_mul, sum_cells_cellArea, l2PressureFormOn_def, hcells, Finset.sum_product]
    have hcol : ∑ x ∈ Ix, ∑ y ∈ Jy, G.cellArea x y * colAvg G S q x * colAvg G S q x =
        S.yWidth * Cx := by
      calc ∑ x ∈ Ix, ∑ y ∈ Jy, G.cellArea x y * colAvg G S q x * colAvg G S q x
        _ = ∑ x ∈ Ix, (∑ y ∈ Jy, G.fineWidth2 y) *
              (G.fineWidth1 x * (colAvg G S q x) ^ 2) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            simp only [G.cellArea_def]; ring
        _ = S.yWidth * Cx := by rw [← FineSubRect.yWidth_def, ← Finset.mul_sum]
    rw [hcol]; ring
  have hsum_y : ∑ p ∈ S.cells, G.cellArea p.1 p.2 * (S.yWidth * Ry p.1) =
      S.yWidth ^ 2 * l2PressureFormOn G S.cells (rowRem G S q) (rowRem G S q) := by
    rw [l2PressureFormOn_def, hcells, Finset.sum_product, Finset.sum_product]
    have hrow1 : ∀ x ∈ Ix, ∑ y ∈ Jy, G.cellArea x y * (S.yWidth * Ry x) =
        G.fineWidth1 x * S.yWidth * Ry x * (∑ y ∈ Jy, G.fineWidth2 y) := fun x _ ↦ by
      rw [Finset.mul_sum Jy G.fineWidth2 (G.fineWidth1 x * S.yWidth * Ry x)]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [G.cellArea_def]; ring
    have hrow2 : ∀ x ∈ Ix, G.fineWidth1 x * Ry x =
        ∑ y ∈ Jy, G.cellArea x y * rowRem G S q x y * rowRem G S q x y := fun x _ ↦ by
      dsimp [Ry]
      rw [Finset.mul_sum Jy _ (G.fineWidth1 x)]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [G.cellArea_def]; ring
    calc ∑ x ∈ Ix, ∑ y ∈ Jy, G.cellArea x y * (S.yWidth * Ry x)
      _ = ∑ x ∈ Ix, G.fineWidth1 x * S.yWidth * Ry x * (∑ y ∈ Jy, G.fineWidth2 y) :=
          Finset.sum_congr rfl hrow1
      _ = S.yWidth ^ 2 * ∑ x ∈ Ix, G.fineWidth1 x * Ry x := by
          rw [← FineSubRect.yWidth_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ ↦ by ring
      _ = S.yWidth ^ 2 * ∑ x ∈ Ix, ∑ y ∈ Jy,
            G.cellArea x y * rowRem G S q x y * rowRem G S q x y := by
          rw [Finset.sum_congr rfl hrow2]
  have hx_le : S.xWidth ^ 2 ≤ max S.xWidth S.yWidth ^ 2 :=
    sq_le_sq' (by linarith [S.xWidth_pos, le_max_left S.xWidth S.yWidth])
      (le_max_left S.xWidth S.yWidth)
  have hy_le : S.yWidth ^ 2 ≤ max S.xWidth S.yWidth ^ 2 :=
    sq_le_sq' (by linarith [S.yWidth_pos, le_max_right S.xWidth S.yWidth])
      (le_max_right S.xWidth S.yWidth)
  have hnn_c := l2PressureFormOn_self_nonneg G S.cells (fun i _ ↦ colAvg G S q i)
  have hnn_r := l2PressureFormOn_self_nonneg G S.cells (rowRem G S q)
  rw [l2FluxNormSqOn_eq, l2FluxFormOn_def]
  calc ∑ p ∈ S.cells, cellFluxInner G p.1 p.2 u u
    _ ≤ ∑ p ∈ S.cells, G.cellArea p.1 p.2 * (S.xWidth * Cx + S.yWidth * Ry p.1) :=
        Finset.sum_le_sum hcell_le
    _ = (∑ p ∈ S.cells, G.cellArea p.1 p.2 * (S.xWidth * Cx)) +
          (∑ p ∈ S.cells, G.cellArea p.1 p.2 * (S.yWidth * Ry p.1)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
    _ = S.xWidth ^ 2 * l2PressureFormOn G S.cells (fun i _ ↦ colAvg G S q i)
          (fun i _ ↦ colAvg G S q i) +
          S.yWidth ^ 2 * l2PressureFormOn G S.cells (rowRem G S q) (rowRem G S q) := by
        rw [hsum_x, hsum_y]
    _ ≤ max S.xWidth S.yWidth ^ 2 *
          (l2PressureFormOn G S.cells (fun i _ ↦ colAvg G S q i) (fun i _ ↦ colAvg G S q i) +
            l2PressureFormOn G S.cells (rowRem G S q) (rowRem G S q)) := by nlinarith
    _ = max S.xWidth S.yWidth ^ 2 * l2PressureFormOn G S.cells q q := by
        rw [l2PressureFormOn_colAvg_add_rowRem]

/-- Mesh-independent $L^2(S)$ bound
$\|R_S q\|_{L^2(S)} \le \max(B_1 - A_1, B_2 - A_2)\,\|q\|_{L^2(S)}$. -/
theorem l2FluxNormOn_rightInverseOp_le (G : NestedGrid2D) (S : FineSubRect G)
    (q : P0Space G.fineN1 G.fineN2) :
    l2FluxNormOn G S.cells (rightInverseOp G S q) ≤
      max S.xWidth S.yWidth * l2PressureNormOn G S.cells q := by
  have hM : 0 ≤ max S.xWidth S.yWidth := le_trans S.xWidth_pos.le (le_max_left _ _)
  rw [l2FluxNormOn_def, l2PressureNormOn_def, ← Real.sqrt_sq hM,
    ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt (l2FluxNormSqOn_rightInverseOp_le G S q)

/-- $L^2(S)$ bound with factor $\sqrt{2}$:
$\|R_S q\|_{L^2(S)} \le \sqrt{2}\,\max(B_1 - A_1, B_2 - A_2)\,\|q\|_{L^2(S)}$. -/
theorem l2FluxNormOn_rightInverseOp_le_sqrt_two (G : NestedGrid2D) (S : FineSubRect G)
    (q : P0Space G.fineN1 G.fineN2) :
    l2FluxNormOn G S.cells (rightInverseOp G S q) ≤
      Real.sqrt 2 * max S.xWidth S.yWidth * l2PressureNormOn G S.cells q := by
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hnn : 0 ≤ max S.xWidth S.yWidth * l2PressureNormOn G S.cells q :=
    mul_nonneg (le_trans S.xWidth_pos.le (le_max_left _ _)) (l2PressureNormOn_nonneg G S.cells q)
  exact (l2FluxNormOn_rightInverseOp_le G S q).trans (by nlinarith)

private lemma darcyNormSqOn_le_inv_mul_l2FluxNormSqOn_of_cells (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) {κ : P0Space G.fineN1 G.fineN2} {κmin : ℝ}
    (hκmin_pos : 0 < κmin) (hκmin : ∀ p ∈ T, κmin ≤ κ p.1 p.2)
    (u : RT0Space G.fineN1 G.fineN2) :
    darcyNormSqOn G T κ u ≤ κmin⁻¹ * l2FluxNormSqOn G T u := by
  rw [darcyNormSqOn_eq, darcyFormOn_def, l2FluxNormSqOn_eq, l2FluxFormOn_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right ?_
    (cellFluxInner_self_nonneg G p.1 p.2 u)
  exact inv_anti₀ hκmin_pos (hκmin p hp)

/-- Darcy-norm bound on `S`:
$\|R_S q\|_{a(S)} \le \max(B_1 - A_1, B_2 - A_2)\,\kappa_{\min}^{-1/2}\,\|q\|_{L^2(S)}$. -/
theorem darcyNormOn_rightInverseOp_le (G : NestedGrid2D) (S : FineSubRect G)
    {κ : P0Space G.fineN1 G.fineN2} {κmin : ℝ} (hκmin_pos : 0 < κmin)
    (hκmin : ∀ p ∈ S.cells, κmin ≤ κ p.1 p.2) (q : P0Space G.fineN1 G.fineN2) :
    darcyNormOn G S.cells κ (rightInverseOp G S q) ≤
      max S.xWidth S.yWidth / Real.sqrt κmin * l2PressureNormOn G S.cells q := by
  have hsq : darcyNormSqOn G S.cells κ (rightInverseOp G S q) ≤
      (max S.xWidth S.yWidth / Real.sqrt κmin) ^ 2 * l2PressureFormOn G S.cells q q := by
    calc darcyNormSqOn G S.cells κ (rightInverseOp G S q)
      _ ≤ κmin⁻¹ * l2FluxNormSqOn G S.cells (rightInverseOp G S q) :=
          darcyNormSqOn_le_inv_mul_l2FluxNormSqOn_of_cells G S.cells hκmin_pos hκmin _
      _ ≤ κmin⁻¹ * (max S.xWidth S.yWidth ^ 2 * l2PressureFormOn G S.cells q q) :=
          mul_le_mul_of_nonneg_left (l2FluxNormSqOn_rightInverseOp_le G S q)
            (inv_nonneg.2 hκmin_pos.le)
      _ = (max S.xWidth S.yWidth / Real.sqrt κmin) ^ 2 * l2PressureFormOn G S.cells q q := by
          rw [div_pow, Real.sq_sqrt hκmin_pos.le]; ring
  have hc : 0 ≤ max S.xWidth S.yWidth / Real.sqrt κmin :=
    div_nonneg (le_trans S.xWidth_pos.le (le_max_left _ _)) (Real.sqrt_nonneg _)
  rw [darcyNormOn_def, l2PressureNormOn_def, ← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

/-- Coarse-block $L^2(K_{I,J})$ bound $\|R_{K_{I,J}} q\|_{L^2(K_{I,J})} \le H\,\|q\|_{L^2(K_{I,J})}$
with constant independent of fine-grid subdivisions. -/
theorem l2FluxNormOn_rightInverseOp_coarseRect_le (G : NestedGrid2D)
    (I : Fin G.coarseN1) (J : Fin G.coarseN2) (q : P0Space G.fineN1 G.fineN2) :
    l2FluxNormOn G (G.coarseRect I J).cells (rightInverseOp G (G.coarseRect I J) q) ≤
      G.coarseMeshSize * l2PressureNormOn G (G.coarseRect I J).cells q := by
  have hmax : max (G.coarseRect I J).xWidth (G.coarseRect I J).yWidth ≤ G.coarseMeshSize := by
    rw [G.coarseRect_xWidth, G.coarseRect_yWidth]
    exact max_le (G.coarseWidth1_le_coarseMeshSize I) (G.coarseWidth2_le_coarseMeshSize J)
  exact (l2FluxNormOn_rightInverseOp_le G (G.coarseRect I J) q).trans
    (mul_le_mul_of_nonneg_right hmax (l2PressureNormOn_nonneg _ _ _))

/-- Coarse-block Darcy bound
$\|R_{K_{I,J}} q\|_{a(K_{I,J})} \le H\,\kappa_{\min}^{-1/2}\,\|q\|_{L^2(K_{I,J})}$. -/
theorem darcyNormOn_rightInverseOp_coarseRect_le (G : NestedGrid2D)
    (I : Fin G.coarseN1) (J : Fin G.coarseN2) {κ : P0Space G.fineN1 G.fineN2} {κmin : ℝ}
    (hκmin_pos : 0 < κmin) (hκmin : ∀ p ∈ (G.coarseRect I J).cells, κmin ≤ κ p.1 p.2)
    (q : P0Space G.fineN1 G.fineN2) :
    darcyNormOn G (G.coarseRect I J).cells κ (rightInverseOp G (G.coarseRect I J) q) ≤
      G.coarseMeshSize / Real.sqrt κmin * l2PressureNormOn G (G.coarseRect I J).cells q := by
  have hmax : max (G.coarseRect I J).xWidth (G.coarseRect I J).yWidth ≤ G.coarseMeshSize := by
    rw [G.coarseRect_xWidth, G.coarseRect_yWidth]
    exact max_le (G.coarseWidth1_le_coarseMeshSize I) (G.coarseWidth2_le_coarseMeshSize J)
  exact (darcyNormOn_rightInverseOp_le G (G.coarseRect I J) hκmin_pos hκmin q).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmax (Real.sqrt_nonneg _))
      (l2PressureNormOn_nonneg _ _ _))

/-- Global domain $L^2(\Omega)$ bound
$\|R_\Omega q\|_{L^2(\Omega)} \le \max(L_1, L_2)\,\|q\|_{L^2(\Omega)}$. -/
theorem l2FluxNormOn_rightInverseOp_fullRect_le (G : NestedGrid2D)
    (q : P0Space G.fineN1 G.fineN2) :
    l2FluxNormOn G G.fullCells (rightInverseOp G G.fullRect q) ≤
      max G.length1 G.length2 * l2PressureNormOn G G.fullCells q := by
  have h := l2FluxNormOn_rightInverseOp_le G G.fullRect q
  rwa [G.fullRect_cells, G.fullRect_xWidth, G.fullRect_yWidth] at h

/-- Global domain Darcy bound
$\|R_\Omega q\|_{a(\Omega)} \le \max(L_1, L_2)\,\kappa_{\min}^{-1/2}\,\|q\|_{L^2(\Omega)}$. -/
theorem darcyNormOn_rightInverseOp_fullRect_le (G : NestedGrid2D)
    {κ : P0Space G.fineN1 G.fineN2} {κmin : ℝ} (hκmin_pos : 0 < κmin)
    (hκmin : ∀ p ∈ G.fullCells, κmin ≤ κ p.1 p.2) (q : P0Space G.fineN1 G.fineN2) :
    darcyNormOn G G.fullCells κ (rightInverseOp G G.fullRect q) ≤
      max G.length1 G.length2 / Real.sqrt κmin * l2PressureNormOn G G.fullCells q := by
  have h := darcyNormOn_rightInverseOp_le G G.fullRect hκmin_pos
    (by rwa [G.fullRect_cells]) q
  rwa [G.fullRect_cells, G.fullRect_xWidth, G.fullRect_yWidth] at h

/-- Discrete Ladyzhenskaya–Babuška–Brezzi inf-sup bound on `S`: for every nonzero
`q ∈ zeroMeanSubmodule G S`, `v = rightInverseOp G S q` is a nonzero bubble velocity satisfying
$\frac{\sqrt{\kappa_{\min}}}{\max(B_1 - A_1, B_2 - A_2)}\,\|v\|_{a(S)}\,\|q\|_{L^2(S)} \le
b_S(v, q)$. -/
theorem exists_mem_patchBubble_bFormOn_ge (G : NestedGrid2D) (S : FineSubRect G)
    {κ : P0Space G.fineN1 G.fineN2} {κmin : ℝ} (hκmin_pos : 0 < κmin)
    (hκmin : ∀ p ∈ S.cells, κmin ≤ κ p.1 p.2) {q : P0Space G.fineN1 G.fineN2}
    (hq : q ∈ zeroMeanSubmodule G S) (hq_ne : q ≠ 0) :
    ∃ v ∈ patchBubbleSubmodule G S, v ≠ 0 ∧
      Real.sqrt κmin / max S.xWidth S.yWidth * darcyNormOn G S.cells κ v *
        l2PressureNormOn G S.cells q ≤ bFormOn G S.cells v q := by
  refine ⟨rightInverseOp G S q, rightInverseOp_mem_patchBubble G S q, ?_, ?_⟩
  · intro hv0
    have hb0 : l2PressureFormOn G S.cells q q = 0 := by
      rw [← bFormOn_rightInverseOp_of_zeroMean hq.2 q, hv0, bFormOn_zero_left]
    exact hq_ne ((l2PressureFormOn_eq_zero_iff_of_mem_rectPressure hq.1).1 hb0)
  · rw [bFormOn_rightInverseOp_of_zeroMean hq.2 q, ← sq_l2PressureNormOn]
    have hM : 0 < max S.xWidth S.yWidth := lt_of_lt_of_le S.xWidth_pos (le_max_left _ _)
    have hs : 0 < Real.sqrt κmin := Real.sqrt_pos.2 hκmin_pos
    have hd := darcyNormOn_rightInverseOp_le G S hκmin_pos hκmin q
    calc Real.sqrt κmin / max S.xWidth S.yWidth *
          darcyNormOn G S.cells κ (rightInverseOp G S q) * l2PressureNormOn G S.cells q
      _ ≤ Real.sqrt κmin / max S.xWidth S.yWidth *
            (max S.xWidth S.yWidth / Real.sqrt κmin * l2PressureNormOn G S.cells q) *
            l2PressureNormOn G S.cells q :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hd (div_pos hs hM).le)
            (l2PressureNormOn_nonneg G S.cells q)
      _ = l2PressureNormOn G S.cells q ^ 2 := by
          have hMne := hM.ne'; have hsne := hs.ne'; field_simp

/-! ### 3. Finite-Dimensional Mixed Darcy Well-Posedness, Energy Minimization, and Stability -/

namespace RT0Space

/-- Canonical linear equivalence between `RT0Space M₁ M₂` and the product of edge-flux arrays. -/
def equivProd (M₁ M₂ : ℕ) :
    RT0Space M₁ M₂ ≃ₗ[ℝ] (Fin (M₁ + 1) → Fin M₂ → ℝ) × (Fin M₁ → Fin (M₂ + 1) → ℝ) where
  toFun u := (u.xFlux, u.yFlux)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] lemma equivProd_apply {M₁ M₂ : ℕ} (u : RT0Space M₁ M₂) :
    equivProd M₁ M₂ u = (u.xFlux, u.yFlux) := by rfl

@[simp, grind =] lemma equivProd_symm_apply {M₁ M₂ : ℕ}
    (p : (Fin (M₁ + 1) → Fin M₂ → ℝ) × (Fin M₁ → Fin (M₂ + 1) → ℝ)) :
    (equivProd M₁ M₂).symm p = ⟨p.1, p.2⟩ := by rfl

/-- Finite-dimensionality of `RT0Space M₁ M₂` over `ℝ`. -/
instance instFiniteDimensional (M₁ M₂ : ℕ) : FiniteDimensional ℝ (RT0Space M₁ M₂) :=
  Module.Finite.equiv (equivProd M₁ M₂).symm

end RT0Space

/-- Symmetric mixed Darcy saddle-point operator on `V_{h,0}(S) × Q_{h,0}(S)` sending `(u, p)` to
the linear functional `(v, q) ↦ a_S(κ; u, v) - b_S(v, p) - b_S(u, q)`. -/
def mixedDarcyMap (G : NestedGrid2D) (S : FineSubRect G) (κ : P0Space G.fineN1 G.fineN2) :
    (↥(patchBubbleSubmodule G S) × ↥(zeroMeanSubmodule G S)) →ₗ[ℝ]
      Module.Dual ℝ (↥(patchBubbleSubmodule G S) × ↥(zeroMeanSubmodule G S)) where
  toFun x :=
    { toFun := fun y ↦
        darcyFormOn G S.cells κ x.1.1 y.1.1 - bFormOn G S.cells y.1.1 x.2.1 -
          bFormOn G S.cells x.1.1 y.2.1
      map_add' := fun y₁ y₂ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, darcyFormOn_add_right,
          bFormOn_add_left, bFormOn_add_right]; ring
      map_smul' := fun c y ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, darcyFormOn_smul_right,
          bFormOn_smul_left, bFormOn_smul_right, RingHom.id_apply, smul_eq_mul]; ring }
  map_add' x₁ x₂ := by
    refine LinearMap.ext fun y ↦ ?_
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.add_apply, darcyFormOn_add_left, bFormOn_add_right, bFormOn_add_left]; ring
  map_smul' c x := by
    refine LinearMap.ext fun y ↦ ?_
    simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.smul_apply, darcyFormOn_smul_left, bFormOn_smul_right, bFormOn_smul_left,
      RingHom.id_apply, smul_eq_mul]; ring

@[simp, grind =] lemma mixedDarcyMap_apply (G : NestedGrid2D) (S : FineSubRect G)
    (κ : P0Space G.fineN1 G.fineN2)
    (x y : ↥(patchBubbleSubmodule G S) × ↥(zeroMeanSubmodule G S)) :
    mixedDarcyMap G S κ x y =
      darcyFormOn G S.cells κ x.1.1 y.1.1 - bFormOn G S.cells y.1.1 x.2.1 -
        bFormOn G S.cells x.1.1 y.2.1 := by rfl

lemma mixedDarcyMap_symm (G : NestedGrid2D) (S : FineSubRect G) (κ : P0Space G.fineN1 G.fineN2)
    (x y : ↥(patchBubbleSubmodule G S) × ↥(zeroMeanSubmodule G S)) :
    mixedDarcyMap G S κ x y = mixedDarcyMap G S κ y x := by
  simp only [mixedDarcyMap_apply, darcyFormOn_symm G S.cells κ x.1.1 y.1.1]; ring

private lemma extendPosPerm {G : NestedGrid2D} {S : FineSubRect G}
    {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ p ∈ S.cells, 0 < κ p.1 p.2) :
    ∃ κ' : P0Space G.fineN1 G.fineN2, (∀ i j, 0 < κ' i j) ∧
      (∀ u v, darcyFormOn G S.cells κ' u v = darcyFormOn G S.cells κ u v) ∧
      (∀ u, darcyNormSqOn G S.cells κ' u = darcyNormSqOn G S.cells κ u) ∧
      (∀ u, darcyNormOn G S.cells κ' u = darcyNormOn G S.cells κ u) := by
  let κ' : P0Space G.fineN1 G.fineN2 := fun i j ↦ if (i, j) ∈ S.cells then κ i j else 1
  have hform : ∀ u v, darcyFormOn G S.cells κ' u v = darcyFormOn G S.cells κ u v := fun u v ↦ by
    simp only [darcyFormOn_def]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    dsimp [κ']; split_ifs with h
    · rfl
    · exact absurd hp h
  refine ⟨κ', fun i j ↦ ?_, hform, fun u ↦ ?_, fun u ↦ ?_⟩
  · dsimp [κ']; split_ifs with h
    · exact hκ (i, j) h
    · exact zero_lt_one
  · rw [darcyNormSqOn_eq, darcyNormSqOn_eq, hform]
  · rw [darcyNormOn_def, darcyNormOn_def, darcyNormSqOn_eq, darcyNormSqOn_eq, hform]

private lemma ker_mixedDarcyMap_eq_bot_of_cells (G : NestedGrid2D) (S : FineSubRect G)
    {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ p ∈ S.cells, 0 < κ p.1 p.2) :
    LinearMap.ker (mixedDarcyMap G S κ) = ⊥ := by
  obtain ⟨κ', hκ'_pos, hform, hsq, _⟩ := extendPosPerm hκ
  rw [Submodule.eq_bot_iff]
  rintro ⟨u, p⟩ hx
  rw [LinearMap.mem_ker] at hx
  have hu0 : u = 0 := by
    have htest := LinearMap.congr_fun hx (u, -p)
    simp only [mixedDarcyMap_apply, Submodule.coe_neg, bFormOn_neg_right, sub_neg_eq_add,
      sub_add_cancel, LinearMap.zero_apply, ← darcyNormSqOn_eq, ← hsq] at htest
    by_contra hne
    have hne_val : u.1 ≠ 0 := fun h ↦ hne (Subtype.ext h)
    exact (darcyNormSqOn_pos_of_mem_patchBubble hκ'_pos u.2 hne_val).ne' htest
  subst hu0
  have hp0 : p = 0 := by
    let vp : ↥(patchBubbleSubmodule G S) :=
      ⟨rightInverseOp G S p.1, rightInverseOp_mem_patchBubble G S p.1⟩
    have htest := LinearMap.congr_fun hx (vp, 0)
    simp only [mixedDarcyMap_apply, Submodule.coe_zero, darcyFormOn_zero_left, zero_sub,
      bFormOn_zero_left, sub_zero, LinearMap.zero_apply, neg_eq_zero] at htest
    rw [bFormOn_rightInverseOp_of_zeroMean p.2.2 p.1] at htest
    exact Subtype.ext ((l2PressureFormOn_eq_zero_iff_of_mem_rectPressure p.2.1).1 htest)
  subst hp0; rfl

/-- Injectivity (`ker = ⊥`) of the mixed Darcy operator `mixedDarcyMap G S κ` whenever `κ > 0`. -/
theorem ker_mixedDarcyMap_eq_bot (G : NestedGrid2D) (S : FineSubRect G)
    {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j) :
    LinearMap.ker (mixedDarcyMap G S κ) = ⊥ :=
  ker_mixedDarcyMap_eq_bot_of_cells G S fun p _ ↦ hκ p.1 p.2

private def mixedDarcyEquivOfCells (G : NestedGrid2D) (S : FineSubRect G)
    {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ p ∈ S.cells, 0 < κ p.1 p.2) :
    (↥(patchBubbleSubmodule G S) × ↥(zeroMeanSubmodule G S)) ≃ₗ[ℝ]
      Module.Dual ℝ (↥(patchBubbleSubmodule G S) × ↥(zeroMeanSubmodule G S)) := by
  have hinj : Function.Injective (mixedDarcyMap G S κ) :=
    LinearMap.ker_eq_bot.1 (ker_mixedDarcyMap_eq_bot_of_cells G S hκ)
  have hsurj : Function.Surjective (mixedDarcyMap G S κ) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).1 hinj
  exact LinearEquiv.ofBijective (mixedDarcyMap G S κ) ⟨hinj, hsurj⟩

private def mixedDarcyRhs (G : NestedGrid2D) (S : FineSubRect G) :
    P0Space G.fineN1 G.fineN2 →ₗ[ℝ]
      Module.Dual ℝ (↥(patchBubbleSubmodule G S) × ↥(zeroMeanSubmodule G S)) where
  toFun F :=
    { toFun := fun y ↦ -l2PressureFormOn G S.cells F y.2.1
      map_add' := fun y₁ y₂ ↦ by simp [l2PressureFormOn_add_right]; ring
      map_smul' := fun c y ↦ by simp [l2PressureFormOn_smul_right] }
  map_add' F₁ F₂ := by
    refine LinearMap.ext fun y ↦ ?_
    simp [l2PressureFormOn_add_left]; ring
  map_smul' c F := by
    refine LinearMap.ext fun y ↦ ?_
    simp [l2PressureFormOn_smul_left]

private def mixedDarcySolOp (G : NestedGrid2D) (S : FineSubRect G)
    (κ : P0Space G.fineN1 G.fineN2) :
    P0Space G.fineN1 G.fineN2 →ₗ[ℝ]
      ↥(patchBubbleSubmodule G S) × ↥(zeroMeanSubmodule G S) := by
  classical
  exact if hκ : ∀ p ∈ S.cells, 0 < κ p.1 p.2 then
    (mixedDarcyEquivOfCells G S hκ).symm.toLinearMap.comp (mixedDarcyRhs G S)
  else 0

/-- Velocity component $u_S \in V_{h,0}(S)$ of the unique mixed Darcy solution on `S` for source
`F`. -/
def mixedDarcyVel (G : NestedGrid2D) (S : FineSubRect G) (κ F : P0Space G.fineN1 G.fineN2) :
    RT0Space G.fineN1 G.fineN2 :=
  (mixedDarcySolOp G S κ F).1.1

/-- Zero-mean pressure component $p_S \in Q_{h,0}(S)$ of the unique mixed Darcy solution on `S`
for source `F`. -/
def mixedDarcyPress (G : NestedGrid2D) (S : FineSubRect G) (κ F : P0Space G.fineN1 G.fineN2) :
    P0Space G.fineN1 G.fineN2 :=
  (mixedDarcySolOp G S κ F).2.1

/-- `mixedDarcyVel G S κ F` belongs to `patchBubbleSubmodule G S`. -/
theorem mixedDarcyVel_mem_patchBubble (G : NestedGrid2D) (S : FineSubRect G)
    (κ F : P0Space G.fineN1 G.fineN2) :
    mixedDarcyVel G S κ F ∈ patchBubbleSubmodule G S :=
  (mixedDarcySolOp G S κ F).1.2

/-- `mixedDarcyPress G S κ F` belongs to `zeroMeanSubmodule G S`. -/
theorem mixedDarcyPress_mem_zeroMean (G : NestedGrid2D) (S : FineSubRect G)
    (κ F : P0Space G.fineN1 G.fineN2) :
    mixedDarcyPress G S κ F ∈ zeroMeanSubmodule G S :=
  (mixedDarcySolOp G S κ F).2.2

@[simp] theorem mixedDarcyVel_zero (G : NestedGrid2D) (S : FineSubRect G)
    (κ : P0Space G.fineN1 G.fineN2) :
    mixedDarcyVel G S κ 0 = 0 := by simp [mixedDarcyVel]

theorem mixedDarcyVel_add (G : NestedGrid2D) (S : FineSubRect G)
    (κ F₁ F₂ : P0Space G.fineN1 G.fineN2) :
    mixedDarcyVel G S κ (F₁ + F₂) = mixedDarcyVel G S κ F₁ + mixedDarcyVel G S κ F₂ := by
  simp [mixedDarcyVel, map_add]

theorem mixedDarcyVel_smul (G : NestedGrid2D) (S : FineSubRect G)
    (κ : P0Space G.fineN1 G.fineN2) (c : ℝ) (F : P0Space G.fineN1 G.fineN2) :
    mixedDarcyVel G S κ (c • F) = c • mixedDarcyVel G S κ F := by
  simp [mixedDarcyVel, map_smul]

@[simp] theorem mixedDarcyPress_zero (G : NestedGrid2D) (S : FineSubRect G)
    (κ : P0Space G.fineN1 G.fineN2) :
    mixedDarcyPress G S κ 0 = 0 := by simp [mixedDarcyPress]

theorem mixedDarcyPress_add (G : NestedGrid2D) (S : FineSubRect G)
    (κ F₁ F₂ : P0Space G.fineN1 G.fineN2) :
    mixedDarcyPress G S κ (F₁ + F₂) = mixedDarcyPress G S κ F₁ + mixedDarcyPress G S κ F₂ := by
  simp [mixedDarcyPress, map_add]

theorem mixedDarcyPress_smul (G : NestedGrid2D) (S : FineSubRect G)
    (κ : P0Space G.fineN1 G.fineN2) (c : ℝ) (F : P0Space G.fineN1 G.fineN2) :
    mixedDarcyPress G S κ (c • F) = c • mixedDarcyPress G S κ F := by
  simp [mixedDarcyPress, map_smul]

private lemma mixedDarcyMap_sol_eq_of_cells {G : NestedGrid2D} {S : FineSubRect G}
    {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ p ∈ S.cells, 0 < κ p.1 p.2)
    (F : P0Space G.fineN1 G.fineN2) :
    mixedDarcyMap G S κ (mixedDarcySolOp G S κ F) = mixedDarcyRhs G S F := by
  classical
  dsimp [mixedDarcySolOp]
  rw [dite_eq_left_of_eq_true (eq_true hκ)]
  exact (mixedDarcyEquivOfCells G S hκ).apply_symm_apply (mixedDarcyRhs G S F)

private lemma darcyFormOn_mixedDarcyVel_eq_of_cells {G : NestedGrid2D} {S : FineSubRect G}
    {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ p ∈ S.cells, 0 < κ p.1 p.2)
    (F : P0Space G.fineN1 G.fineN2) {v : RT0Space G.fineN1 G.fineN2}
    (hv : v ∈ patchBubbleSubmodule G S) :
    darcyFormOn G S.cells κ (mixedDarcyVel G S κ F) v -
      bFormOn G S.cells v (mixedDarcyPress G S κ F) = 0 := by
  have h := LinearMap.congr_fun (mixedDarcyMap_sol_eq_of_cells hκ F) (⟨v, hv⟩, 0)
  simp only [mixedDarcyMap_apply, Submodule.coe_zero, bFormOn_zero_right, sub_zero] at h
  have hrhs : mixedDarcyRhs G S F (⟨v, hv⟩, 0) = 0 := by
    simp [mixedDarcyRhs, l2PressureFormOn_zero_right]
  rw [hrhs] at h
  exact h

private lemma bFormOn_mixedDarcyVel_eq_of_cells {G : NestedGrid2D} {S : FineSubRect G}
    {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ p ∈ S.cells, 0 < κ p.1 p.2)
    (F : P0Space G.fineN1 G.fineN2) {q : P0Space G.fineN1 G.fineN2}
    (hq : q ∈ zeroMeanSubmodule G S) :
    bFormOn G S.cells (mixedDarcyVel G S κ F) q = l2PressureFormOn G S.cells F q := by
  have h := LinearMap.congr_fun (mixedDarcyMap_sol_eq_of_cells hκ F) (0, ⟨q, hq⟩)
  simp only [mixedDarcyMap_apply, Submodule.coe_zero, darcyFormOn_zero_right, bFormOn_zero_left,
    sub_zero, zero_sub] at h
  have hrhs : mixedDarcyRhs G S F (0, ⟨q, hq⟩) = -l2PressureFormOn G S.cells F q := rfl
  rw [hrhs, neg_inj] at h
  exact h

/-- First mixed Darcy variational equation:
$a_S(\kappa; u_S, v) - b_S(v, p_S) = 0$ for all $v \in V_{h,0}(S)$. -/
theorem darcyFormOn_mixedDarcyVel_eq {G : NestedGrid2D} {S : FineSubRect G}
    {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j) (F : P0Space G.fineN1 G.fineN2)
    {v : RT0Space G.fineN1 G.fineN2} (hv : v ∈ patchBubbleSubmodule G S) :
    darcyFormOn G S.cells κ (mixedDarcyVel G S κ F) v -
      bFormOn G S.cells v (mixedDarcyPress G S κ F) = 0 :=
  darcyFormOn_mixedDarcyVel_eq_of_cells (fun p _ ↦ hκ p.1 p.2) F hv

/-- Second mixed Darcy variational equation on zero-mean test pressures $q \in Q_{h,0}(S)$:
$b_S(u_S, q) = (F, q)_{L^2(S)}$ for arbitrary source `F`. -/
theorem bFormOn_mixedDarcyVel_eq_of_mem_zeroMean {G : NestedGrid2D} {S : FineSubRect G}
    {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j) (F : P0Space G.fineN1 G.fineN2)
    {q : P0Space G.fineN1 G.fineN2} (hq : q ∈ zeroMeanSubmodule G S) :
    bFormOn G S.cells (mixedDarcyVel G S κ F) q = l2PressureFormOn G S.cells F q :=
  bFormOn_mixedDarcyVel_eq_of_cells (fun p _ ↦ hκ p.1 p.2) F hq

/-- Unconstrained second mixed Darcy equation when `F` has zero integral on `S`:
$b_S(u_S, q) = (F, q)_{L^2(S)}$ for ALL pressures $q \in Q_h$. -/
theorem bFormOn_mixedDarcyVel_eq_of_zeroMean {G : NestedGrid2D} {S : FineSubRect G}
    {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j) {F : P0Space G.fineN1 G.fineN2}
    (hF : rectIntegral G S F = 0) (q : P0Space G.fineN1 G.fineN2) :
    bFormOn G S.cells (mixedDarcyVel G S κ F) q = l2PressureFormOn G S.cells F q := by
  rw [← bFormOn_zeroMeanProj_of_mem_patchBubble (mixedDarcyVel_mem_patchBubble G S κ F) q,
    bFormOn_mixedDarcyVel_eq_of_mem_zeroMean hκ F (zeroMeanProj_mem G S q),
    l2PressureFormOn_zeroMeanProj_right_of_zeroMean hF q]

/-- Exact cellwise divergence identity $\mathrm{div}_h u_S = F$ on `S.cells` when `F` has zero
integral on `S`. -/
theorem divOp_mixedDarcyVel_eq_of_zeroMean {G : NestedGrid2D} {S : FineSubRect G}
    {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j) {F : P0Space G.fineN1 G.fineN2}
    (hF : rectIntegral G S F = 0) {p : Fin G.fineN1 × Fin G.fineN2} (hp : p ∈ S.cells) :
    RT0Space.divOp G (mixedDarcyVel G S κ F) p.1 p.2 = F p.1 p.2 := by
  classical
  let q : P0Space G.fineN1 G.fineN2 := fun i j ↦ if (i, j) = p then 1 else 0
  have hb := bFormOn_mixedDarcyVel_eq_of_zeroMean hκ hF q
  have hL : bFormOn G S.cells (mixedDarcyVel G S κ F) q =
      G.cellArea p.1 p.2 * RT0Space.divOp G (mixedDarcyVel G S κ F) p.1 p.2 := by
    rw [bFormOn_def]
    have hterm : ∀ c ∈ S.cells,
        G.cellArea c.1 c.2 * RT0Space.divOp G (mixedDarcyVel G S κ F) c.1 c.2 * q c.1 c.2 =
          if c = p then G.cellArea p.1 p.2 * RT0Space.divOp G (mixedDarcyVel G S κ F) p.1 p.2
          else 0 := fun c _ ↦ by
      dsimp [q]; split_ifs with hcp
      · subst hcp; ring
      · ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S.cells p]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hp h
  have hR : l2PressureFormOn G S.cells F q = G.cellArea p.1 p.2 * F p.1 p.2 := by
    rw [l2PressureFormOn_def]
    have hterm : ∀ c ∈ S.cells, G.cellArea c.1 c.2 * F c.1 c.2 * q c.1 c.2 =
        if c = p then G.cellArea p.1 p.2 * F p.1 p.2 else 0 := fun c _ ↦ by
      dsimp [q]; split_ifs with hcp
      · subst hcp; ring
      · ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S.cells p]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hp h
  rw [hL, hR] at hb
  exact mul_left_cancel₀ (G.cellArea_pos p.1 p.2).ne' hb

/-- Uniqueness of the mixed Darcy saddle-point solution `(mixedDarcyVel, mixedDarcyPress)` on
`patchBubbleSubmodule G S × zeroMeanSubmodule G S`. -/
theorem eq_mixedDarcy_of_equations {G : NestedGrid2D} {S : FineSubRect G}
    {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j) (F : P0Space G.fineN1 G.fineN2)
    {u : RT0Space G.fineN1 G.fineN2} {p : P0Space G.fineN1 G.fineN2}
    (hu : u ∈ patchBubbleSubmodule G S) (hp : p ∈ zeroMeanSubmodule G S)
    (h1 : ∀ v ∈ patchBubbleSubmodule G S, darcyFormOn G S.cells κ u v - bFormOn G S.cells v p = 0)
    (h2 : ∀ q ∈ zeroMeanSubmodule G S, bFormOn G S.cells u q = l2PressureFormOn G S.cells F q) :
    u = mixedDarcyVel G S κ F ∧ p = mixedDarcyPress G S κ F := by
  have hmap : mixedDarcyMap G S κ (⟨u, hu⟩, ⟨p, hp⟩) =
      mixedDarcyMap G S κ (mixedDarcySolOp G S κ F) := by
    rw [mixedDarcyMap_sol_eq_of_cells (fun c _ ↦ hκ c.1 c.2) F]
    refine LinearMap.ext fun ⟨v, q⟩ ↦ ?_
    simp only [mixedDarcyMap_apply]
    have hv := h1 v.1 v.2
    have hq := h2 q.1 q.2
    have hrhs : mixedDarcyRhs G S F (v, q) = -l2PressureFormOn G S.cells F q.1 := rfl
    rw [hrhs]; linarith
  have hinj : Function.Injective (mixedDarcyMap G S κ) :=
    LinearMap.ker_eq_bot.1 (ker_mixedDarcyMap_eq_bot G S hκ)
  have heq := hinj hmap
  exact ⟨congrArg (fun x ↦ x.1.1) heq, congrArg (fun x ↦ x.2.1) heq⟩

/-- Constrained Darcy energy minimization: `mixedDarcyVel G S κ F` minimizes the Darcy norm
`darcyNormOn G S.cells κ` over all bubble fields `w ∈ patchBubbleSubmodule G S` satisfying the
divergence constraint `bFormOn G S.cells w q = l2PressureFormOn G S.cells F q` on `Q_{h,0}(S)`. -/
theorem darcyNormOn_mixedDarcyVel_le_of_bFormOn_eq {G : NestedGrid2D} {S : FineSubRect G}
    {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j) (F : P0Space G.fineN1 G.fineN2)
    {w : RT0Space G.fineN1 G.fineN2} (hw : w ∈ patchBubbleSubmodule G S)
    (hbw : ∀ q ∈ zeroMeanSubmodule G S, bFormOn G S.cells w q = l2PressureFormOn G S.cells F q) :
    darcyNormOn G S.cells κ (mixedDarcyVel G S κ F) ≤ darcyNormOn G S.cells κ w := by
  let u := mixedDarcyVel G S κ F
  let p := mixedDarcyPress G S κ F
  have hu : u ∈ patchBubbleSubmodule G S := mixedDarcyVel_mem_patchBubble G S κ F
  have hp : p ∈ zeroMeanSubmodule G S := mixedDarcyPress_mem_zeroMean G S κ F
  have hdiff_mem : w - u ∈ patchBubbleSubmodule G S := (patchBubbleSubmodule G S).sub_mem hw hu
  have horth : darcyFormOn G S.cells κ u (w - u) = 0 := by
    have h1 := darcyFormOn_mixedDarcyVel_eq hκ F hdiff_mem
    have hbp : bFormOn G S.cells (w - u) p = 0 := by
      rw [bFormOn_sub_left, hbw p hp, bFormOn_mixedDarcyVel_eq_of_mem_zeroMean hκ F hp, sub_self]
    linarith
  have hpyth : darcyNormSqOn G S.cells κ w =
      darcyNormSqOn G S.cells κ u + darcyNormSqOn G S.cells κ (w - u) := by
    have hw_eq : w = u + (w - u) := by abel
    conv_lhs => rw [hw_eq]
    rw [darcyNormSqOn_eq, darcyFormOn_add_left, darcyFormOn_add_right, darcyFormOn_add_right,
      darcyFormOn_symm G S.cells κ (w - u) u, horth, ← darcyNormSqOn_eq, ← darcyNormSqOn_eq]
    ring
  have hnn : 0 ≤ darcyNormSqOn G S.cells κ (w - u) := by
    rw [darcyNormSqOn_eq]; exact darcyFormOn_self_nonneg G S.cells hκ (w - u)
  rw [darcyNormOn_def, darcyNormOn_def]
  exact Real.sqrt_le_sqrt (by linarith)

private lemma l2PressureNormOn_mixedDarcyPress_le_vel {G : NestedGrid2D} {S : FineSubRect G}
    {κ : P0Space G.fineN1 G.fineN2} {κmin : ℝ} (hκmin_pos : 0 < κmin)
    (hκmin : ∀ p ∈ S.cells, κmin ≤ κ p.1 p.2) (F : P0Space G.fineN1 G.fineN2) :
    l2PressureNormOn G S.cells (mixedDarcyPress G S κ F) ≤
      max S.xWidth S.yWidth / Real.sqrt κmin *
        darcyNormOn G S.cells κ (mixedDarcyVel G S κ F) := by
  have hκS : ∀ c ∈ S.cells, 0 < κ c.1 c.2 := fun c hc ↦ hκmin_pos.trans_le (hκmin c hc)
  obtain ⟨κ', hκ'_pos, hform, _, hnorm⟩ := extendPosPerm hκS
  let u := mixedDarcyVel G S κ F
  let p := mixedDarcyPress G S κ F
  have hp : p ∈ zeroMeanSubmodule G S := mixedDarcyPress_mem_zeroMean G S κ F
  let vp := rightInverseOp G S p
  have hvp : vp ∈ patchBubbleSubmodule G S := rightInverseOp_mem_patchBubble G S p
  have hsq : l2PressureNormOn G S.cells p ^ 2 ≤
      (max S.xWidth S.yWidth / Real.sqrt κmin * darcyNormOn G S.cells κ u) *
        l2PressureNormOn G S.cells p := by
    have heq1 := darcyFormOn_mixedDarcyVel_eq_of_cells hκS F hvp
    have hb : l2PressureNormOn G S.cells p ^ 2 = darcyFormOn G S.cells κ u vp := by
      rw [sq_l2PressureNormOn, ← bFormOn_rightInverseOp_of_zeroMean hp.2 p]; linarith
    have hcs : darcyFormOn G S.cells κ u vp ≤
        darcyNormOn G S.cells κ u * darcyNormOn G S.cells κ vp := by
      rw [← hform, ← hnorm u, ← hnorm vp]
      exact (le_abs_self _).trans (abs_darcyFormOn_le_mul_darcyNormOn G S.cells hκ'_pos u vp)
    have hvp_le := darcyNormOn_rightInverseOp_le G S hκmin_pos hκmin p
    calc l2PressureNormOn G S.cells p ^ 2
      _ = darcyFormOn G S.cells κ u vp := hb
      _ ≤ darcyNormOn G S.cells κ u * darcyNormOn G S.cells κ vp := hcs
      _ ≤ darcyNormOn G S.cells κ u *
            (max S.xWidth S.yWidth / Real.sqrt κmin * l2PressureNormOn G S.cells p) :=
          mul_le_mul_of_nonneg_left hvp_le (darcyNormOn_nonneg G S.cells κ u)
      _ = (max S.xWidth S.yWidth / Real.sqrt κmin * darcyNormOn G S.cells κ u) *
            l2PressureNormOn G S.cells p := by ring
  by_cases hp0 : l2PressureNormOn G S.cells p = 0
  · rw [hp0]
    exact mul_nonneg (div_nonneg (le_trans S.xWidth_pos.le (le_max_left _ _)) (Real.sqrt_nonneg _))
      (darcyNormOn_nonneg G S.cells κ u)
  · have hp_pos : 0 < l2PressureNormOn G S.cells p :=
      lt_of_le_of_ne (l2PressureNormOn_nonneg G S.cells p) (Ne.symm hp0)
    nlinarith

/-- Explicit a priori Darcy velocity stability bound on `S`:
$\|u_S\|_{a(S)} \le \max(B_1 - A_1, B_2 - A_2)\,\kappa_{\min}^{-1/2}\,\|F\|_{L^2(S)}$. -/
theorem darcyNormOn_mixedDarcyVel_le (G : NestedGrid2D) (S : FineSubRect G)
    {κ : P0Space G.fineN1 G.fineN2} {κmin : ℝ} (hκmin_pos : 0 < κmin)
    (hκmin : ∀ p ∈ S.cells, κmin ≤ κ p.1 p.2) (F : P0Space G.fineN1 G.fineN2) :
    darcyNormOn G S.cells κ (mixedDarcyVel G S κ F) ≤
      max S.xWidth S.yWidth / Real.sqrt κmin * l2PressureNormOn G S.cells F := by
  have hκS : ∀ c ∈ S.cells, 0 < κ c.1 c.2 := fun c hc ↦ hκmin_pos.trans_le (hκmin c hc)
  obtain ⟨κ', hκ'_pos, hform, _, hnorm⟩ := extendPosPerm hκS
  let u := mixedDarcyVel G S κ F
  let p := mixedDarcyPress G S κ F
  have hu : u ∈ patchBubbleSubmodule G S := mixedDarcyVel_mem_patchBubble G S κ F
  have hp : p ∈ zeroMeanSubmodule G S := mixedDarcyPress_mem_zeroMean G S κ F
  have hsq : darcyNormOn G S.cells κ u ^ 2 ≤
      (max S.xWidth S.yWidth / Real.sqrt κmin * l2PressureNormOn G S.cells F) *
        darcyNormOn G S.cells κ u := by
    have hnorm_sq : darcyNormOn G S.cells κ u ^ 2 = darcyFormOn G S.cells κ u u := by
      rw [← hnorm u, sq_darcyNormOn G S.cells hκ'_pos u, hform]
    have heq1 := darcyFormOn_mixedDarcyVel_eq_of_cells hκS F hu
    have heq2 := bFormOn_mixedDarcyVel_eq_of_cells hκS F hp
    have hcs := (le_abs_self _).trans (abs_l2PressureFormOn_le G S.cells F p)
    have hp_le := l2PressureNormOn_mixedDarcyPress_le_vel hκmin_pos hκmin F
    calc darcyNormOn G S.cells κ u ^ 2
      _ = darcyFormOn G S.cells κ u u := hnorm_sq
      _ = l2PressureFormOn G S.cells F p := by linarith
      _ ≤ l2PressureNormOn G S.cells F * l2PressureNormOn G S.cells p := hcs
      _ ≤ l2PressureNormOn G S.cells F *
            (max S.xWidth S.yWidth / Real.sqrt κmin * darcyNormOn G S.cells κ u) :=
          mul_le_mul_of_nonneg_left hp_le (l2PressureNormOn_nonneg G S.cells F)
      _ = (max S.xWidth S.yWidth / Real.sqrt κmin * l2PressureNormOn G S.cells F) *
            darcyNormOn G S.cells κ u := by ring
  by_cases hu0 : darcyNormOn G S.cells κ u = 0
  · rw [hu0]
    exact mul_nonneg (div_nonneg (le_trans S.xWidth_pos.le (le_max_left _ _)) (Real.sqrt_nonneg _))
      (l2PressureNormOn_nonneg G S.cells F)
  · have hu_pos : 0 < darcyNormOn G S.cells κ u :=
      lt_of_le_of_ne (darcyNormOn_nonneg G S.cells κ u) (Ne.symm hu0)
    nlinarith

/-- Explicit a priori $L^2(S)$ pressure stability bound on `S`:
$\|p_S\|_{L^2(S)} \le \max(B_1 - A_1, B_2 - A_2)^2\,\kappa_{\min}^{-1}\,\|F\|_{L^2(S)}$. -/
theorem l2PressureNormOn_mixedDarcyPress_le (G : NestedGrid2D) (S : FineSubRect G)
    {κ : P0Space G.fineN1 G.fineN2} {κmin : ℝ} (hκmin_pos : 0 < κmin)
    (hκmin : ∀ p ∈ S.cells, κmin ≤ κ p.1 p.2) (F : P0Space G.fineN1 G.fineN2) :
    l2PressureNormOn G S.cells (mixedDarcyPress G S κ F) ≤
      max S.xWidth S.yWidth ^ 2 / κmin * l2PressureNormOn G S.cells F := by
  have hp_vel := l2PressureNormOn_mixedDarcyPress_le_vel hκmin_pos hκmin F
  have hu_le := darcyNormOn_mixedDarcyVel_le G S hκmin_pos hκmin F
  have hc : 0 ≤ max S.xWidth S.yWidth / Real.sqrt κmin :=
    div_nonneg (le_trans S.xWidth_pos.le (le_max_left _ _)) (Real.sqrt_nonneg _)
  calc l2PressureNormOn G S.cells (mixedDarcyPress G S κ F)
    _ ≤ max S.xWidth S.yWidth / Real.sqrt κmin *
          darcyNormOn G S.cells κ (mixedDarcyVel G S κ F) := hp_vel
    _ ≤ max S.xWidth S.yWidth / Real.sqrt κmin *
          (max S.xWidth S.yWidth / Real.sqrt κmin * l2PressureNormOn G S.cells F) :=
        mul_le_mul_of_nonneg_left hu_le hc
    _ = (max S.xWidth S.yWidth / Real.sqrt κmin) ^ 2 * l2PressureNormOn G S.cells F := by ring
    _ = max S.xWidth S.yWidth ^ 2 / κmin * l2PressureNormOn G S.cells F := by
        rw [div_pow, Real.sq_sqrt hκmin_pos.le]

end FiniteElement.MixedCEM
