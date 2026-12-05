/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteElement.MixedCEM.NestedGrid

/-!
# Discrete Cartesian $\mathrm{RT}_0$–$\mathbb{P}_0$ Spaces, Weighted Forms, and Trace Bounds

Develops lowest-order rectangular Raviart–Thomas normal-flux spaces (`RT0Space`), cellwise
piecewise-constant pressure spaces (`P0Space`), exact discrete divergence (`RT0Space.divOp`),
patch zero-flux bubble submodules (`patchBubbleSubmodule`, `globalNoFlowSubmodule`), weighted
Darcy and spectral bilinear forms (`l2FluxFormOn`, `darcyFormOn`, `bFormOn`, `l2PressureFormOn`,
`sFormOn`) with bilinearity and Cauchy–Schwarz inequalities, sharp two-sided $\mathrm{RT}_0$
trace and cell-midpoint bounds, discrete inverse trace inequalities, discrete Gauss–Green
orthogonality against constants, and strict Darcy coercivity on bubble spaces. All declarations
are proved under standard Lean axioms.

## Main declarations

* `FiniteElement.MixedCEM.RT0Space`, `RT0Space.cellMidFlux1`, `RT0Space.cellMidFlux2`,
  `FiniteElement.MixedCEM.P0Space`, `RT0Space.divOp`.
* `FiniteElement.MixedCEM.patchBubbleSubmodule`, `FiniteElement.MixedCEM.globalNoFlowSubmodule`.
* `FiniteElement.MixedCEM.cellFluxInner`, `FiniteElement.MixedCEM.l2FluxFormOn`,
  `FiniteElement.MixedCEM.darcyFormOn`, `FiniteElement.MixedCEM.bFormOn`,
  `FiniteElement.MixedCEM.l2PressureFormOn`, `FiniteElement.MixedCEM.sFormOn`, and induced norms.
* `FiniteElement.MixedCEM.abs_darcyFormOn_le_mul_darcyNormOn`,
  `FiniteElement.MixedCEM.darcyNormOn_add_le`, `FiniteElement.MixedCEM.abs_l2PressureFormOn_le`,
  `FiniteElement.MixedCEM.abs_sFormOn_le`.
* `FiniteElement.MixedCEM.cellFluxInner_le_half_area_mul_edgeFluxSq`,
  `FiniteElement.MixedCEM.area_mul_cellMidFluxSq_le_cellFluxInner`,
  `FiniteElement.MixedCEM.cellEdgeFluxSq_le_six_div_width_mul_cellFluxInner`.
* `FiniteElement.MixedCEM.bFormOn_const_eq_zero_of_mem_patchBubble`,
  `FiniteElement.MixedCEM.darcyNormSqOn_pos_of_mem_patchBubble`.
-/

public section

noncomputable section

namespace FiniteElement.MixedCEM

/-! ### 1. Discrete $\mathrm{RT}_0$–$\mathbb{P}_0$ Spaces, Bubble Subspaces, and Divergence -/

/-- Lowest-order Raviart–Thomas space $\mathrm{RT}_0$ on an $M_1 \times M_2$ Cartesian grid,
represented by normal fluxes `xFlux` across vertical edges and `yFlux` across horizontal edges. -/
@[ext]
structure RT0Space (M₁ M₂ : ℕ) : Type where
  /-- Normal flux across vertical edges $x = x_i$ ($0 \le i \le M_1$, $0 \le j < M_2$). -/
  xFlux : Fin (M₁ + 1) → Fin M₂ → ℝ
  /-- Normal flux across horizontal edges $y = y_j$ ($0 \le i < M_1$, $0 \le j \le M_2$). -/
  yFlux : Fin M₁ → Fin (M₂ + 1) → ℝ

namespace RT0Space

variable {M₁ M₂ : ℕ}

/-- Zero flux field in `RT0Space M₁ M₂`. -/
instance instZero : Zero (RT0Space M₁ M₂) := ⟨⟨0, 0⟩⟩

/-- Pointwise addition of flux fields in `RT0Space M₁ M₂`. -/
instance instAdd : Add (RT0Space M₁ M₂) := ⟨fun u v ↦ ⟨u.xFlux + v.xFlux, u.yFlux + v.yFlux⟩⟩

/-- Pointwise negation of flux fields in `RT0Space M₁ M₂`. -/
instance instNeg : Neg (RT0Space M₁ M₂) := ⟨fun u ↦ ⟨-u.xFlux, -u.yFlux⟩⟩

/-- Pointwise subtraction of flux fields in `RT0Space M₁ M₂`. -/
instance instSub : Sub (RT0Space M₁ M₂) := ⟨fun u v ↦ ⟨u.xFlux - v.xFlux, u.yFlux - v.yFlux⟩⟩

/-- Scalar multiplication of flux fields in `RT0Space M₁ M₂`. -/
instance instSMulReal : SMul ℝ (RT0Space M₁ M₂) := ⟨fun c u ↦ ⟨c • u.xFlux, c • u.yFlux⟩⟩

@[simp, grind =] lemma zero_xFlux (i : Fin (M₁ + 1)) (j : Fin M₂) :
    (0 : RT0Space M₁ M₂).xFlux i j = 0 := rfl

@[simp, grind =] lemma zero_yFlux (i : Fin M₁) (j : Fin (M₂ + 1)) :
    (0 : RT0Space M₁ M₂).yFlux i j = 0 := rfl

@[simp, grind =] lemma add_xFlux (u v : RT0Space M₁ M₂) (i : Fin (M₁ + 1)) (j : Fin M₂) :
    (u + v).xFlux i j = u.xFlux i j + v.xFlux i j := rfl

@[simp, grind =] lemma add_yFlux (u v : RT0Space M₁ M₂) (i : Fin M₁) (j : Fin (M₂ + 1)) :
    (u + v).yFlux i j = u.yFlux i j + v.yFlux i j := rfl

@[simp, grind =] lemma neg_xFlux (u : RT0Space M₁ M₂) (i : Fin (M₁ + 1)) (j : Fin M₂) :
    (-u).xFlux i j = -u.xFlux i j := rfl

@[simp, grind =] lemma neg_yFlux (u : RT0Space M₁ M₂) (i : Fin M₁) (j : Fin (M₂ + 1)) :
    (-u).yFlux i j = -u.yFlux i j := rfl

@[simp, grind =] lemma sub_xFlux (u v : RT0Space M₁ M₂) (i : Fin (M₁ + 1)) (j : Fin M₂) :
    (u - v).xFlux i j = u.xFlux i j - v.xFlux i j := rfl

@[simp, grind =] lemma sub_yFlux (u v : RT0Space M₁ M₂) (i : Fin M₁) (j : Fin (M₂ + 1)) :
    (u - v).yFlux i j = u.yFlux i j - v.yFlux i j := rfl

@[simp, grind =] lemma smul_xFlux (c : ℝ) (u : RT0Space M₁ M₂) (i : Fin (M₁ + 1)) (j : Fin M₂) :
    (c • u).xFlux i j = c * u.xFlux i j := rfl

@[simp, grind =] lemma smul_yFlux (c : ℝ) (u : RT0Space M₁ M₂) (i : Fin M₁) (j : Fin (M₂ + 1)) :
    (c • u).yFlux i j = c * u.yFlux i j := rfl

/-- Additive abelian group structure on `RT0Space M₁ M₂`. -/
instance instAddCommGroup : AddCommGroup (RT0Space M₁ M₂) where
  add_assoc u v w := by ext <;> simp [add_assoc]
  zero_add u := by ext <;> simp
  add_zero u := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel u := by ext <;> simp
  add_comm u v := by ext <;> simp [add_comm]
  sub_eq_add_neg u v := by ext <;> simp [sub_eq_add_neg]

/-- Real vector space structure on `RT0Space M₁ M₂`. -/
instance instModule : Module ℝ (RT0Space M₁ M₂) where
  one_smul u := by ext <;> simp
  mul_smul a b u := by ext <;> simp [mul_assoc]
  smul_zero a := by ext <;> simp
  smul_add a u v := by ext <;> simp [mul_add]
  add_smul a b u := by ext <;> simp [add_mul]
  zero_smul u := by ext <;> simp

/-- Horizontal flux value $u_1(m_{i,j}) = \frac{1}{2}(u_{1,i,j} + u_{1,i+1,j})$ at the barycenter
of cell `(i, j)`. -/
def cellMidFlux1 (u : RT0Space M₁ M₂) (i : Fin M₁) (j : Fin M₂) : ℝ :=
  (u.xFlux i.castSucc j + u.xFlux i.succ j) / 2

lemma cellMidFlux1_def (u : RT0Space M₁ M₂) :
    u.cellMidFlux1 = fun i j ↦ (u.xFlux i.castSucc j + u.xFlux i.succ j) / 2 := by rfl

@[simp, grind =] lemma cellMidFlux1_apply (u : RT0Space M₁ M₂) (i : Fin M₁) (j : Fin M₂) :
    u.cellMidFlux1 i j = (u.xFlux i.castSucc j + u.xFlux i.succ j) / 2 := by rfl

/-- Vertical flux value $u_2(m_{i,j}) = \frac{1}{2}(u_{2,i,j} + u_{2,i,j+1})$ at the barycenter
of cell `(i, j)`. -/
def cellMidFlux2 (u : RT0Space M₁ M₂) (i : Fin M₁) (j : Fin M₂) : ℝ :=
  (u.yFlux i j.castSucc + u.yFlux i j.succ) / 2

lemma cellMidFlux2_def (u : RT0Space M₁ M₂) :
    u.cellMidFlux2 = fun i j ↦ (u.yFlux i j.castSucc + u.yFlux i j.succ) / 2 := by rfl

@[simp, grind =] lemma cellMidFlux2_apply (u : RT0Space M₁ M₂) (i : Fin M₁) (j : Fin M₂) :
    u.cellMidFlux2 i j = (u.yFlux i j.castSucc + u.yFlux i j.succ) / 2 := by rfl

end RT0Space

/-- Cellwise piecewise-constant pressure space $\mathbb{P}_0$ on an $M_1 \times M_2$ grid. -/
abbrev P0Space (M₁ M₂ : ℕ) : Type := Fin M₁ → Fin M₂ → ℝ

namespace RT0Space

/-- Exact elementwise divergence operator $\nabla \cdot : \mathrm{RT}_0 \to \mathbb{P}_0$. -/
def divOp (G : NestedGrid2D) : RT0Space G.fineN1 G.fineN2 →ₗ[ℝ] P0Space G.fineN1 G.fineN2 where
  toFun u i j :=
    (u.xFlux i.succ j - u.xFlux i.castSucc j) / G.fineWidth1 i +
      (u.yFlux i j.succ - u.yFlux i j.castSucc) / G.fineWidth2 j
  map_add' u v := by ext i j; simp; ring
  map_smul' c u := by ext i j; simp; ring

@[simp, grind =] lemma divOp_apply (G : NestedGrid2D) (u : RT0Space G.fineN1 G.fineN2)
    (i : Fin G.fineN1) (j : Fin G.fineN2) :
    divOp G u i j = (u.xFlux i.succ j - u.xFlux i.castSucc j) / G.fineWidth1 i +
      (u.yFlux i j.succ - u.yFlux i j.castSucc) / G.fineWidth2 j := by rfl

end RT0Space

/-- Bubble subspace $V_{h,0}(S)$ of $\mathrm{RT}_0$ functions supported in `S` with zero normal
flux on $\partial S$. -/
def patchBubbleSubmodule (G : NestedGrid2D) (S : FineSubRect G) :
    Submodule ℝ (RT0Space G.fineN1 G.fineN2) where
  carrier := {v | (∀ i j, v.xFlux i j ≠ 0 →
      S.i0 < i.1 ∧ i.1 < S.i1 ∧ S.j0 ≤ j.1 ∧ j.1 < S.j1) ∧
    (∀ i j, v.yFlux i j ≠ 0 →
      S.i0 ≤ i.1 ∧ i.1 < S.i1 ∧ S.j0 < j.1 ∧ j.1 < S.j1)}
  zero_mem' := ⟨fun _ _ h ↦ absurd rfl h, fun _ _ h ↦ absurd rfl h⟩
  add_mem' {u v} hu hv := ⟨fun i j h ↦ by
      by_contra hnot
      have hu0 : u.xFlux i j = 0 := by_contra fun hn ↦ hnot (hu.1 i j hn)
      have hv0 : v.xFlux i j = 0 := by_contra fun hn ↦ hnot (hv.1 i j hn)
      exact h (by simp [hu0, hv0]),
    fun i j h ↦ by
      by_contra hnot
      have hu0 : u.yFlux i j = 0 := by_contra fun hn ↦ hnot (hu.2 i j hn)
      have hv0 : v.yFlux i j = 0 := by_contra fun hn ↦ hnot (hv.2 i j hn)
      exact h (by simp [hu0, hv0])⟩
  smul_mem' c {v} hv := ⟨fun i j h ↦ hv.1 i j fun hv0 ↦ h (by simp [hv0]),
    fun i j h ↦ hv.2 i j fun hv0 ↦ h (by simp [hv0])⟩

@[simp, grind =] lemma mem_patchBubbleSubmodule_iff {G : NestedGrid2D} {S : FineSubRect G}
    {v : RT0Space G.fineN1 G.fineN2} :
    v ∈ patchBubbleSubmodule G S ↔
      (∀ i j, v.xFlux i j ≠ 0 → S.i0 < i.1 ∧ i.1 < S.i1 ∧ S.j0 ≤ j.1 ∧ j.1 < S.j1) ∧
      (∀ i j, v.yFlux i j ≠ 0 → S.i0 ≤ i.1 ∧ i.1 < S.i1 ∧ S.j0 < j.1 ∧ j.1 < S.j1) := by rfl

lemma patchBubbleSubmodule_mono {G : NestedGrid2D} {S₁ S₂ : FineSubRect G}
    (hx0 : S₂.i0 ≤ S₁.i0) (hx1 : S₁.i1 ≤ S₂.i1) (hy0 : S₂.j0 ≤ S₁.j0) (hy1 : S₁.j1 ≤ S₂.j1) :
    patchBubbleSubmodule G S₁ ≤ patchBubbleSubmodule G S₂ := by
  intro v hv
  refine ⟨fun i j h ↦ ?_, fun i j h ↦ ?_⟩
  · obtain ⟨a, b, c, d⟩ := hv.1 i j h; omega
  · obtain ⟨a, b, c, d⟩ := hv.2 i j h; omega

lemma patchBubbleSubmodule_patchRect_mono {G : NestedGrid2D} {I : Fin G.coarseN1}
    {J : Fin G.coarseN2} {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    patchBubbleSubmodule G (G.patchRect I J ℓ₁) ≤ patchBubbleSubmodule G (G.patchRect I J ℓ₂) :=
  patchBubbleSubmodule_mono (G.patchRect_i0_anti h) (G.patchRect_i1_mono h)
    (G.patchRect_j0_anti h) (G.patchRect_j1_mono h)

/-- Global homogeneous no-flow $\mathrm{RT}_0$ velocity subspace $V_{h,0}(\Omega)$. -/
def globalNoFlowSubmodule (G : NestedGrid2D) : Submodule ℝ (RT0Space G.fineN1 G.fineN2) :=
  patchBubbleSubmodule G G.fullRect

lemma globalNoFlowSubmodule_def (G : NestedGrid2D) :
    globalNoFlowSubmodule G = patchBubbleSubmodule G G.fullRect := by rfl

lemma mem_globalNoFlowSubmodule_iff_patchBubble {G : NestedGrid2D}
    {v : RT0Space G.fineN1 G.fineN2} :
    v ∈ globalNoFlowSubmodule G ↔ v ∈ patchBubbleSubmodule G G.fullRect := by rfl

@[simp, grind =] lemma mem_globalNoFlowSubmodule_iff {G : NestedGrid2D}
    {v : RT0Space G.fineN1 G.fineN2} :
    v ∈ globalNoFlowSubmodule G ↔
      (∀ i j, v.xFlux i j ≠ 0 → 0 < i.1 ∧ i.1 < G.fineN1) ∧
      (∀ i j, v.yFlux i j ≠ 0 → 0 < j.1 ∧ j.1 < G.fineN2) := by
  rw [mem_globalNoFlowSubmodule_iff_patchBubble, mem_patchBubbleSubmodule_iff]
  simp only [NestedGrid2D.fullRect_i0, NestedGrid2D.fullRect_i1,
    NestedGrid2D.fullRect_j0, NestedGrid2D.fullRect_j1]
  refine and_congr (forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ ?_)
    (forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ ?_)
  · have := j.2; omega
  · have := i.2; omega

lemma patchBubbleSubmodule_le_globalNoFlowSubmodule (G : NestedGrid2D) (S : FineSubRect G) :
    patchBubbleSubmodule G S ≤ globalNoFlowSubmodule G := by
  rw [globalNoFlowSubmodule_def]
  exact patchBubbleSubmodule_mono (G.fullRect_i0.symm ▸ Nat.zero_le _)
    (G.fullRect_i1.symm ▸ S.hi1) (G.fullRect_j0.symm ▸ Nat.zero_le _)
    (G.fullRect_j1.symm ▸ S.hj1)

private lemma edgeFlux_eq_zero_of_not_mem_patchBubble {G : NestedGrid2D} {S : FineSubRect G}
    {v : RT0Space G.fineN1 G.fineN2} (hv : v ∈ patchBubbleSubmodule G S)
    {p : Fin G.fineN1 × Fin G.fineN2} (hp : p ∉ S.cells) :
    v.xFlux p.1.castSucc p.2 = 0 ∧ v.xFlux p.1.succ p.2 = 0 ∧
      v.yFlux p.1 p.2.castSucc = 0 ∧ v.yFlux p.1 p.2.succ = 0 := by
  simp only [FineSubRect.mem_cells_iff, not_and, not_lt] at hp
  refine ⟨by_contra fun h ↦ ?_, by_contra fun h ↦ ?_, by_contra fun h ↦ ?_, by_contra fun h ↦ ?_⟩
  · obtain ⟨a, b, c, d⟩ := hv.1 _ _ h; simp only [Fin.val_castSucc] at a b; omega
  · obtain ⟨a, b, c, d⟩ := hv.1 _ _ h; simp only [Fin.val_succ] at a b; omega
  · obtain ⟨a, b, c, d⟩ := hv.2 _ _ h; simp only [Fin.val_castSucc] at c d; omega
  · obtain ⟨a, b, c, d⟩ := hv.2 _ _ h; simp only [Fin.val_succ] at c d; omega

lemma divOp_eq_zero_of_not_mem_patchBubble {G : NestedGrid2D} {S : FineSubRect G}
    {v : RT0Space G.fineN1 G.fineN2} (hv : v ∈ patchBubbleSubmodule G S)
    {p : Fin G.fineN1 × Fin G.fineN2} (hp : p ∉ S.cells) :
    RT0Space.divOp G v p.1 p.2 = 0 := by
  obtain ⟨hx0, hx1, hy0, hy1⟩ := edgeFlux_eq_zero_of_not_mem_patchBubble hv hp
  simp [hx0, hx1, hy0, hy1]

/-! ### 2. Weighted Bilinear Forms, Norms, Bilinearity, and Cauchy–Schwarz -/

/-- Exact cellwise $\mathrm{RT}_0$ $L^2$-inner product on fine cell `(i, j)`. -/
def cellFluxInner (G : NestedGrid2D) (i : Fin G.fineN1) (j : Fin G.fineN2)
    (u v : RT0Space G.fineN1 G.fineN2) : ℝ :=
  G.cellArea i j *
    ((2 * u.xFlux i.castSucc j * v.xFlux i.castSucc j +
        u.xFlux i.castSucc j * v.xFlux i.succ j +
        u.xFlux i.succ j * v.xFlux i.castSucc j +
        2 * u.xFlux i.succ j * v.xFlux i.succ j) / 6 +
     (2 * u.yFlux i j.castSucc * v.yFlux i j.castSucc +
        u.yFlux i j.castSucc * v.yFlux i j.succ +
        u.yFlux i j.succ * v.yFlux i j.castSucc +
        2 * u.yFlux i j.succ * v.yFlux i j.succ) / 6)

lemma cellFluxInner_def (G : NestedGrid2D) (i : Fin G.fineN1) (j : Fin G.fineN2)
    (u v : RT0Space G.fineN1 G.fineN2) :
    cellFluxInner G i j u v = G.cellArea i j *
      ((2 * u.xFlux i.castSucc j * v.xFlux i.castSucc j +
          u.xFlux i.castSucc j * v.xFlux i.succ j +
          u.xFlux i.succ j * v.xFlux i.castSucc j +
          2 * u.xFlux i.succ j * v.xFlux i.succ j) / 6 +
       (2 * u.yFlux i j.castSucc * v.yFlux i j.castSucc +
          u.yFlux i j.castSucc * v.yFlux i j.succ +
          u.yFlux i j.succ * v.yFlux i j.castSucc +
          2 * u.yFlux i j.succ * v.yFlux i j.succ) / 6) := by rfl

lemma cellFluxInner_symm (G : NestedGrid2D) (i : Fin G.fineN1) (j : Fin G.fineN2)
    (u v : RT0Space G.fineN1 G.fineN2) :
    cellFluxInner G i j u v = cellFluxInner G i j v u := by
  simp only [cellFluxInner_def]; ring

@[simp, grind =] lemma cellFluxInner_zero_left (G : NestedGrid2D) (i : Fin G.fineN1)
    (j : Fin G.fineN2) (v : RT0Space G.fineN1 G.fineN2) :
    cellFluxInner G i j 0 v = 0 := by
  simp [cellFluxInner_def]

@[simp, grind =] lemma cellFluxInner_zero_right (G : NestedGrid2D) (i : Fin G.fineN1)
    (j : Fin G.fineN2) (u : RT0Space G.fineN1 G.fineN2) :
    cellFluxInner G i j u 0 = 0 := by
  simp [cellFluxInner_def]

lemma cellFluxInner_add_left (G : NestedGrid2D) (i : Fin G.fineN1) (j : Fin G.fineN2)
    (u₁ u₂ v : RT0Space G.fineN1 G.fineN2) :
    cellFluxInner G i j (u₁ + u₂) v =
      cellFluxInner G i j u₁ v + cellFluxInner G i j u₂ v := by
  simp only [cellFluxInner_def, RT0Space.add_xFlux, RT0Space.add_yFlux]; ring

lemma cellFluxInner_add_right (G : NestedGrid2D) (i : Fin G.fineN1) (j : Fin G.fineN2)
    (u v₁ v₂ : RT0Space G.fineN1 G.fineN2) :
    cellFluxInner G i j u (v₁ + v₂) =
      cellFluxInner G i j u v₁ + cellFluxInner G i j u v₂ := by
  simp only [cellFluxInner_def, RT0Space.add_xFlux, RT0Space.add_yFlux]; ring

lemma cellFluxInner_smul_left (G : NestedGrid2D) (i : Fin G.fineN1) (j : Fin G.fineN2)
    (c : ℝ) (u v : RT0Space G.fineN1 G.fineN2) :
    cellFluxInner G i j (c • u) v = c * cellFluxInner G i j u v := by
  simp only [cellFluxInner_def, RT0Space.smul_xFlux, RT0Space.smul_yFlux]; ring

lemma cellFluxInner_smul_right (G : NestedGrid2D) (i : Fin G.fineN1) (j : Fin G.fineN2)
    (c : ℝ) (u v : RT0Space G.fineN1 G.fineN2) :
    cellFluxInner G i j u (c • v) = c * cellFluxInner G i j u v := by
  simp only [cellFluxInner_def, RT0Space.smul_xFlux, RT0Space.smul_yFlux]; ring

lemma cellFluxInner_neg_left (G : NestedGrid2D) (i : Fin G.fineN1) (j : Fin G.fineN2)
    (u v : RT0Space G.fineN1 G.fineN2) :
    cellFluxInner G i j (-u) v = -cellFluxInner G i j u v := by
  simp only [cellFluxInner_def, RT0Space.neg_xFlux, RT0Space.neg_yFlux]; ring

lemma cellFluxInner_neg_right (G : NestedGrid2D) (i : Fin G.fineN1) (j : Fin G.fineN2)
    (u v : RT0Space G.fineN1 G.fineN2) :
    cellFluxInner G i j u (-v) = -cellFluxInner G i j u v := by
  simp only [cellFluxInner_def, RT0Space.neg_xFlux, RT0Space.neg_yFlux]; ring

lemma cellFluxInner_sub_left (G : NestedGrid2D) (i : Fin G.fineN1) (j : Fin G.fineN2)
    (u₁ u₂ v : RT0Space G.fineN1 G.fineN2) :
    cellFluxInner G i j (u₁ - u₂) v =
      cellFluxInner G i j u₁ v - cellFluxInner G i j u₂ v := by
  simp only [cellFluxInner_def, RT0Space.sub_xFlux, RT0Space.sub_yFlux]; ring

lemma cellFluxInner_sub_right (G : NestedGrid2D) (i : Fin G.fineN1) (j : Fin G.fineN2)
    (u v₁ v₂ : RT0Space G.fineN1 G.fineN2) :
    cellFluxInner G i j u (v₁ - v₂) =
      cellFluxInner G i j u v₁ - cellFluxInner G i j u v₂ := by
  simp only [cellFluxInner_def, RT0Space.sub_xFlux, RT0Space.sub_yFlux]; ring

/-- Exact Simpson–midpoint representation of the cellwise $\mathrm{RT}_0$ $L^2$ norm squared. -/
theorem cellFluxInner_self_eq_simpson (G : NestedGrid2D) (i : Fin G.fineN1) (j : Fin G.fineN2)
    (u : RT0Space G.fineN1 G.fineN2) :
    cellFluxInner G i j u u = G.cellArea i j / 6 *
      (u.xFlux i.castSucc j ^ 2 + u.xFlux i.succ j ^ 2 +
        4 * ((u.xFlux i.castSucc j + u.xFlux i.succ j) / 2) ^ 2 +
       u.yFlux i j.castSucc ^ 2 + u.yFlux i j.succ ^ 2 +
        4 * ((u.yFlux i j.castSucc + u.yFlux i j.succ) / 2) ^ 2) := by
  simp only [cellFluxInner_def]; ring

lemma cellFluxInner_self_nonneg (G : NestedGrid2D) (i : Fin G.fineN1) (j : Fin G.fineN2)
    (u : RT0Space G.fineN1 G.fineN2) : 0 ≤ cellFluxInner G i j u u := by
  rw [cellFluxInner_self_eq_simpson]
  exact mul_nonneg (div_nonneg (G.cellArea_pos i j).le (by norm_num)) (by positivity)

lemma cellFluxInner_self_eq_zero_iff (G : NestedGrid2D) (i : Fin G.fineN1) (j : Fin G.fineN2)
    (u : RT0Space G.fineN1 G.fineN2) :
    cellFluxInner G i j u u = 0 ↔
      u.xFlux i.castSucc j = 0 ∧ u.xFlux i.succ j = 0 ∧
      u.yFlux i j.castSucc = 0 ∧ u.yFlux i j.succ = 0 := by
  rw [cellFluxInner_self_eq_simpson]
  have ha : 0 < G.cellArea i j / 6 := div_pos (G.cellArea_pos i j) (by norm_num)
  constructor
  · intro h
    have hsum : u.xFlux i.castSucc j ^ 2 + u.xFlux i.succ j ^ 2 +
        4 * ((u.xFlux i.castSucc j + u.xFlux i.succ j) / 2) ^ 2 +
        u.yFlux i j.castSucc ^ 2 + u.yFlux i j.succ ^ 2 +
        4 * ((u.yFlux i j.castSucc + u.yFlux i j.succ) / 2) ^ 2 = 0 :=
      (mul_eq_zero.1 h).resolve_left ha.ne'
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [
      sq_nonneg (u.xFlux i.castSucc j), sq_nonneg (u.xFlux i.succ j),
      sq_nonneg ((u.xFlux i.castSucc j + u.xFlux i.succ j) / 2),
      sq_nonneg (u.yFlux i j.castSucc), sq_nonneg (u.yFlux i j.succ),
      sq_nonneg ((u.yFlux i j.castSucc + u.yFlux i j.succ) / 2)]
  · rintro ⟨h1, h2, h3, h4⟩; simp [h1, h2, h3, h4]

lemma cellFluxInner_eq_zero_of_not_mem_patchBubble_right {G : NestedGrid2D} {S : FineSubRect G}
    (u : RT0Space G.fineN1 G.fineN2) {v : RT0Space G.fineN1 G.fineN2}
    (hv : v ∈ patchBubbleSubmodule G S) {p : Fin G.fineN1 × Fin G.fineN2} (hp : p ∉ S.cells) :
    cellFluxInner G p.1 p.2 u v = 0 := by
  obtain ⟨hx0, hx1, hy0, hy1⟩ := edgeFlux_eq_zero_of_not_mem_patchBubble hv hp
  simp [cellFluxInner_def, hx0, hx1, hy0, hy1]

lemma cellFluxInner_eq_zero_of_not_mem_patchBubble_left {G : NestedGrid2D} {S : FineSubRect G}
    {u : RT0Space G.fineN1 G.fineN2} (hu : u ∈ patchBubbleSubmodule G S)
    (v : RT0Space G.fineN1 G.fineN2) {p : Fin G.fineN1 × Fin G.fineN2} (hp : p ∉ S.cells) :
    cellFluxInner G p.1 p.2 u v = 0 := by
  rw [cellFluxInner_symm]
  exact cellFluxInner_eq_zero_of_not_mem_patchBubble_right v hu hp

/-- Unweighted $L^2$ flux inner product $\int_T u \cdot v \, dx$ on cell subset `T`. -/
def l2FluxFormOn (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (u v : RT0Space G.fineN1 G.fineN2) : ℝ :=
  ∑ p ∈ T, cellFluxInner G p.1 p.2 u v

/-- Weighted Darcy inner product $a_T(\kappa; u, v) = \int_T \kappa^{-1} u \cdot v \, dx$. -/
def darcyFormOn (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (κ : P0Space G.fineN1 G.fineN2) (u v : RT0Space G.fineN1 G.fineN2) : ℝ :=
  ∑ p ∈ T, (κ p.1 p.2)⁻¹ * cellFluxInner G p.1 p.2 u v

/-- Divergence pairing $b_T(u, q) = \int_T q (\nabla \cdot u) \, dx$. -/
def bFormOn (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (u : RT0Space G.fineN1 G.fineN2) (q : P0Space G.fineN1 G.fineN2) : ℝ :=
  ∑ p ∈ T, G.cellArea p.1 p.2 * RT0Space.divOp G u p.1 p.2 * q p.1 p.2

/-- $L^2$ pressure inner product $\int_T p q \, dx$. -/
def l2PressureFormOn (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (p q : P0Space G.fineN1 G.fineN2) : ℝ :=
  ∑ c ∈ T, G.cellArea c.1 c.2 * p c.1 c.2 * q c.1 c.2

/-- Weighted $s$-inner product $\int_T w p q \, dx$. -/
def sFormOn (G : NestedGrid2D) (w : P0Space G.fineN1 G.fineN2)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (p q : P0Space G.fineN1 G.fineN2) : ℝ :=
  ∑ c ∈ T, G.cellArea c.1 c.2 * w c.1 c.2 * p c.1 c.2 * q c.1 c.2

/-- $L^2$ flux norm squared $\|u\|_{L^2(T)}^2$. -/
def l2FluxNormSqOn (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (u : RT0Space G.fineN1 G.fineN2) : ℝ := l2FluxFormOn G T u u

/-- $L^2$ flux norm $\|u\|_{L^2(T)}$. -/
def l2FluxNormOn (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (u : RT0Space G.fineN1 G.fineN2) : ℝ := Real.sqrt (l2FluxNormSqOn G T u)

/-- Weighted Darcy norm squared $\|u\|_{a(T)}^2$. -/
def darcyNormSqOn (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (κ : P0Space G.fineN1 G.fineN2) (u : RT0Space G.fineN1 G.fineN2) : ℝ :=
  darcyFormOn G T κ u u

/-- Weighted Darcy norm $\|u\|_{a(T)}$. -/
def darcyNormOn (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (κ : P0Space G.fineN1 G.fineN2) (u : RT0Space G.fineN1 G.fineN2) : ℝ :=
  Real.sqrt (darcyNormSqOn G T κ u)

/-- $L^2$ pressure norm $\|q\|_{L^2(T)}$. -/
def l2PressureNormOn (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (q : P0Space G.fineN1 G.fineN2) : ℝ := Real.sqrt (l2PressureFormOn G T q q)

/-- Weighted $s$-norm $\|q\|_{s(T)}$. -/
def sNormOn (G : NestedGrid2D) (w : P0Space G.fineN1 G.fineN2)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (q : P0Space G.fineN1 G.fineN2) : ℝ :=
  Real.sqrt (sFormOn G w T q q)

lemma l2FluxFormOn_def (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (u v : RT0Space G.fineN1 G.fineN2) :
    l2FluxFormOn G T u v = ∑ p ∈ T, cellFluxInner G p.1 p.2 u v := by rfl

lemma darcyFormOn_def (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (κ : P0Space G.fineN1 G.fineN2) (u v : RT0Space G.fineN1 G.fineN2) :
    darcyFormOn G T κ u v = ∑ p ∈ T, (κ p.1 p.2)⁻¹ * cellFluxInner G p.1 p.2 u v := by rfl

lemma bFormOn_def (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (u : RT0Space G.fineN1 G.fineN2) (q : P0Space G.fineN1 G.fineN2) :
    bFormOn G T u q = ∑ p ∈ T, G.cellArea p.1 p.2 * RT0Space.divOp G u p.1 p.2 * q p.1 p.2 := by
  rfl

lemma l2PressureFormOn_def (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (p q : P0Space G.fineN1 G.fineN2) :
    l2PressureFormOn G T p q = ∑ c ∈ T, G.cellArea c.1 c.2 * p c.1 c.2 * q c.1 c.2 := by rfl

lemma sFormOn_def (G : NestedGrid2D) (w : P0Space G.fineN1 G.fineN2)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (p q : P0Space G.fineN1 G.fineN2) :
    sFormOn G w T p q = ∑ c ∈ T, G.cellArea c.1 c.2 * w c.1 c.2 * p c.1 c.2 * q c.1 c.2 := by rfl

@[simp, grind =] lemma l2FluxNormSqOn_eq (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (u : RT0Space G.fineN1 G.fineN2) :
    l2FluxNormSqOn G T u = l2FluxFormOn G T u u := by rfl

@[simp, grind =] lemma darcyNormSqOn_eq (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (κ : P0Space G.fineN1 G.fineN2)
    (u : RT0Space G.fineN1 G.fineN2) : darcyNormSqOn G T κ u = darcyFormOn G T κ u u := by rfl

lemma l2FluxNormOn_def (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (u : RT0Space G.fineN1 G.fineN2) :
    l2FluxNormOn G T u = Real.sqrt (l2FluxNormSqOn G T u) := by rfl

lemma darcyNormOn_def (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (κ : P0Space G.fineN1 G.fineN2) (u : RT0Space G.fineN1 G.fineN2) :
    darcyNormOn G T κ u = Real.sqrt (darcyNormSqOn G T κ u) := by rfl

lemma l2PressureNormOn_def (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (q : P0Space G.fineN1 G.fineN2) :
    l2PressureNormOn G T q = Real.sqrt (l2PressureFormOn G T q q) := by rfl

lemma sNormOn_def (G : NestedGrid2D) (w : P0Space G.fineN1 G.fineN2)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (q : P0Space G.fineN1 G.fineN2) :
    sNormOn G w T q = Real.sqrt (sFormOn G w T q q) := by rfl

/-! #### Algebraic APIs for `l2FluxFormOn` and `l2FluxNormOn` -/

@[simp, grind =] lemma l2FluxFormOn_empty (G : NestedGrid2D)
    (u v : RT0Space G.fineN1 G.fineN2) : l2FluxFormOn G ∅ u v = 0 := by simp [l2FluxFormOn_def]

@[simp, grind =] lemma l2FluxFormOn_zero_left (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (v : RT0Space G.fineN1 G.fineN2) :
    l2FluxFormOn G T 0 v = 0 := by simp [l2FluxFormOn_def]

@[simp, grind =] lemma l2FluxFormOn_zero_right (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (u : RT0Space G.fineN1 G.fineN2) :
    l2FluxFormOn G T u 0 = 0 := by simp [l2FluxFormOn_def]

lemma l2FluxFormOn_symm (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (u v : RT0Space G.fineN1 G.fineN2) : l2FluxFormOn G T u v = l2FluxFormOn G T v u :=
  Finset.sum_congr rfl fun p _ ↦ cellFluxInner_symm G p.1 p.2 u v

lemma l2FluxFormOn_add_left (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (u₁ u₂ v : RT0Space G.fineN1 G.fineN2) :
    l2FluxFormOn G T (u₁ + u₂) v = l2FluxFormOn G T u₁ v + l2FluxFormOn G T u₂ v := by
  simp only [l2FluxFormOn_def, cellFluxInner_add_left, Finset.sum_add_distrib]

lemma l2FluxFormOn_add_right (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (u v₁ v₂ : RT0Space G.fineN1 G.fineN2) :
    l2FluxFormOn G T u (v₁ + v₂) = l2FluxFormOn G T u v₁ + l2FluxFormOn G T u v₂ := by
  simp only [l2FluxFormOn_def, cellFluxInner_add_right, Finset.sum_add_distrib]

lemma l2FluxFormOn_smul_left (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (c : ℝ) (u v : RT0Space G.fineN1 G.fineN2) :
    l2FluxFormOn G T (c • u) v = c * l2FluxFormOn G T u v := by
  simp only [l2FluxFormOn_def, cellFluxInner_smul_left, ← Finset.mul_sum]

lemma l2FluxFormOn_smul_right (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (c : ℝ) (u v : RT0Space G.fineN1 G.fineN2) :
    l2FluxFormOn G T u (c • v) = c * l2FluxFormOn G T u v := by
  simp only [l2FluxFormOn_def, cellFluxInner_smul_right, ← Finset.mul_sum]

lemma l2FluxFormOn_neg_left (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (u v : RT0Space G.fineN1 G.fineN2) :
    l2FluxFormOn G T (-u) v = -l2FluxFormOn G T u v := by
  simp only [l2FluxFormOn_def, cellFluxInner_neg_left, Finset.sum_neg_distrib]

lemma l2FluxFormOn_neg_right (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (u v : RT0Space G.fineN1 G.fineN2) :
    l2FluxFormOn G T u (-v) = -l2FluxFormOn G T u v := by
  simp only [l2FluxFormOn_def, cellFluxInner_neg_right, Finset.sum_neg_distrib]

lemma l2FluxFormOn_sub_left (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (u₁ u₂ v : RT0Space G.fineN1 G.fineN2) :
    l2FluxFormOn G T (u₁ - u₂) v = l2FluxFormOn G T u₁ v - l2FluxFormOn G T u₂ v := by
  simp only [l2FluxFormOn_def, cellFluxInner_sub_left, Finset.sum_sub_distrib]

lemma l2FluxFormOn_sub_right (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (u v₁ v₂ : RT0Space G.fineN1 G.fineN2) :
    l2FluxFormOn G T u (v₁ - v₂) = l2FluxFormOn G T u v₁ - l2FluxFormOn G T u v₂ := by
  simp only [l2FluxFormOn_def, cellFluxInner_sub_right, Finset.sum_sub_distrib]

lemma l2FluxFormOn_self_nonneg (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (u : RT0Space G.fineN1 G.fineN2) : 0 ≤ l2FluxFormOn G T u u :=
  Finset.sum_nonneg fun p _ ↦ cellFluxInner_self_nonneg G p.1 p.2 u

lemma l2FluxNormOn_nonneg (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (u : RT0Space G.fineN1 G.fineN2) : 0 ≤ l2FluxNormOn G T u := Real.sqrt_nonneg _

lemma sq_l2FluxNormOn (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (u : RT0Space G.fineN1 G.fineN2) :
    l2FluxNormOn G T u ^ 2 = l2FluxFormOn G T u u :=
  Real.sq_sqrt (l2FluxFormOn_self_nonneg G T u)

lemma l2FluxFormOn_union_disjoint (G : NestedGrid2D)
    {T₁ T₂ : Finset (Fin G.fineN1 × Fin G.fineN2)} (h : Disjoint T₁ T₂)
    (u v : RT0Space G.fineN1 G.fineN2) :
    l2FluxFormOn G (T₁ ∪ T₂) u v = l2FluxFormOn G T₁ u v + l2FluxFormOn G T₂ u v := by
  classical
  simp only [l2FluxFormOn_def, Finset.sum_union h]

lemma l2FluxNormSqOn_mono (G : NestedGrid2D) {T₁ T₂ : Finset (Fin G.fineN1 × Fin G.fineN2)}
    (h : T₁ ⊆ T₂) (u : RT0Space G.fineN1 G.fineN2) :
    l2FluxNormSqOn G T₁ u ≤ l2FluxNormSqOn G T₂ u :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun p _ _ ↦ cellFluxInner_self_nonneg G p.1 p.2 u

/-! #### Algebraic APIs for `darcyFormOn` and `darcyNormOn` -/

@[simp, grind =] lemma darcyFormOn_empty (G : NestedGrid2D) (κ : P0Space G.fineN1 G.fineN2)
    (u v : RT0Space G.fineN1 G.fineN2) : darcyFormOn G ∅ κ u v = 0 := by simp [darcyFormOn_def]

@[simp, grind =] lemma darcyFormOn_zero_left (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (κ : P0Space G.fineN1 G.fineN2)
    (v : RT0Space G.fineN1 G.fineN2) : darcyFormOn G T κ 0 v = 0 := by simp [darcyFormOn_def]

@[simp, grind =] lemma darcyFormOn_zero_right (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (κ : P0Space G.fineN1 G.fineN2)
    (u : RT0Space G.fineN1 G.fineN2) : darcyFormOn G T κ u 0 = 0 := by simp [darcyFormOn_def]

lemma darcyFormOn_symm (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (κ : P0Space G.fineN1 G.fineN2) (u v : RT0Space G.fineN1 G.fineN2) :
    darcyFormOn G T κ u v = darcyFormOn G T κ v u :=
  Finset.sum_congr rfl fun p _ ↦ by rw [cellFluxInner_symm]

lemma darcyFormOn_add_left (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (κ : P0Space G.fineN1 G.fineN2) (u₁ u₂ v : RT0Space G.fineN1 G.fineN2) :
    darcyFormOn G T κ (u₁ + u₂) v = darcyFormOn G T κ u₁ v + darcyFormOn G T κ u₂ v := by
  simp only [darcyFormOn_def, cellFluxInner_add_left, mul_add, Finset.sum_add_distrib]

lemma darcyFormOn_add_right (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (κ : P0Space G.fineN1 G.fineN2) (u v₁ v₂ : RT0Space G.fineN1 G.fineN2) :
    darcyFormOn G T κ u (v₁ + v₂) = darcyFormOn G T κ u v₁ + darcyFormOn G T κ u v₂ := by
  simp only [darcyFormOn_def, cellFluxInner_add_right, mul_add, Finset.sum_add_distrib]

lemma darcyFormOn_smul_left (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (κ : P0Space G.fineN1 G.fineN2) (c : ℝ) (u v : RT0Space G.fineN1 G.fineN2) :
    darcyFormOn G T κ (c • u) v = c * darcyFormOn G T κ u v := by
  rw [darcyFormOn_def, darcyFormOn_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [cellFluxInner_smul_left]; ring

lemma darcyFormOn_smul_right (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (κ : P0Space G.fineN1 G.fineN2) (c : ℝ) (u v : RT0Space G.fineN1 G.fineN2) :
    darcyFormOn G T κ u (c • v) = c * darcyFormOn G T κ u v := by
  rw [darcyFormOn_def, darcyFormOn_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [cellFluxInner_smul_right]; ring

lemma darcyFormOn_neg_left (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (κ : P0Space G.fineN1 G.fineN2) (u v : RT0Space G.fineN1 G.fineN2) :
    darcyFormOn G T κ (-u) v = -darcyFormOn G T κ u v := by
  simp only [darcyFormOn_def, cellFluxInner_neg_left, mul_neg, Finset.sum_neg_distrib]

lemma darcyFormOn_neg_right (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (κ : P0Space G.fineN1 G.fineN2) (u v : RT0Space G.fineN1 G.fineN2) :
    darcyFormOn G T κ u (-v) = -darcyFormOn G T κ u v := by
  simp only [darcyFormOn_def, cellFluxInner_neg_right, mul_neg, Finset.sum_neg_distrib]

lemma darcyFormOn_sub_left (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (κ : P0Space G.fineN1 G.fineN2) (u₁ u₂ v : RT0Space G.fineN1 G.fineN2) :
    darcyFormOn G T κ (u₁ - u₂) v = darcyFormOn G T κ u₁ v - darcyFormOn G T κ u₂ v := by
  simp only [darcyFormOn_def, cellFluxInner_sub_left, mul_sub, Finset.sum_sub_distrib]

lemma darcyFormOn_sub_right (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (κ : P0Space G.fineN1 G.fineN2) (u v₁ v₂ : RT0Space G.fineN1 G.fineN2) :
    darcyFormOn G T κ u (v₁ - v₂) = darcyFormOn G T κ u v₁ - darcyFormOn G T κ u v₂ := by
  simp only [darcyFormOn_def, cellFluxInner_sub_right, mul_sub, Finset.sum_sub_distrib]

lemma darcyFormOn_self_nonneg (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    (u : RT0Space G.fineN1 G.fineN2) : 0 ≤ darcyFormOn G T κ u u :=
  Finset.sum_nonneg fun p _ ↦
    mul_nonneg (inv_nonneg.2 (hκ p.1 p.2).le) (cellFluxInner_self_nonneg G p.1 p.2 u)

lemma darcyNormOn_nonneg (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (κ : P0Space G.fineN1 G.fineN2) (u : RT0Space G.fineN1 G.fineN2) :
    0 ≤ darcyNormOn G T κ u := Real.sqrt_nonneg _

lemma sq_darcyNormOn (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    (u : RT0Space G.fineN1 G.fineN2) :
    darcyNormOn G T κ u ^ 2 = darcyFormOn G T κ u u :=
  Real.sq_sqrt (darcyFormOn_self_nonneg G T hκ u)

lemma darcyFormOn_union_disjoint (G : NestedGrid2D)
    {T₁ T₂ : Finset (Fin G.fineN1 × Fin G.fineN2)} (h : Disjoint T₁ T₂)
    (κ : P0Space G.fineN1 G.fineN2) (u v : RT0Space G.fineN1 G.fineN2) :
    darcyFormOn G (T₁ ∪ T₂) κ u v = darcyFormOn G T₁ κ u v + darcyFormOn G T₂ κ u v := by
  classical
  simp only [darcyFormOn_def, Finset.sum_union h]

lemma darcyFormOn_biUnion_disjoint {ι : Type*} (G : NestedGrid2D) (s : Finset ι)
    (f : ι → Finset (Fin G.fineN1 × Fin G.fineN2))
    (hdisj : Set.PairwiseDisjoint (s : Set ι) f) (κ : P0Space G.fineN1 G.fineN2)
    (u v : RT0Space G.fineN1 G.fineN2) :
    darcyFormOn G (s.biUnion f) κ u v = ∑ a ∈ s, darcyFormOn G (f a) κ u v := by
  classical
  simp only [darcyFormOn_def, Finset.sum_biUnion hdisj]

lemma darcyNormSqOn_mono (G : NestedGrid2D) {T₁ T₂ : Finset (Fin G.fineN1 × Fin G.fineN2)}
    (h : T₁ ⊆ T₂) {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    (u : RT0Space G.fineN1 G.fineN2) :
    darcyNormSqOn G T₁ κ u ≤ darcyNormSqOn G T₂ κ u :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun p _ _ ↦
    mul_nonneg (inv_nonneg.2 (hκ p.1 p.2).le) (cellFluxInner_self_nonneg G p.1 p.2 u)

lemma darcyFormOn_eq_of_mem_patchBubble_right {G : NestedGrid2D} {S : FineSubRect G}
    {T : Finset (Fin G.fineN1 × Fin G.fineN2)} (hST : S.cells ⊆ T)
    (κ : P0Space G.fineN1 G.fineN2) (u : RT0Space G.fineN1 G.fineN2)
    {v : RT0Space G.fineN1 G.fineN2} (hv : v ∈ patchBubbleSubmodule G S) :
    darcyFormOn G T κ u v = darcyFormOn G S.cells κ u v := by
  rw [darcyFormOn_def, darcyFormOn_def]
  exact (Finset.sum_subset hST fun p _ hp ↦ by
    rw [cellFluxInner_eq_zero_of_not_mem_patchBubble_right u hv hp, mul_zero]).symm

lemma darcyFormOn_eq_of_mem_patchBubble_left {G : NestedGrid2D} {S : FineSubRect G}
    {T : Finset (Fin G.fineN1 × Fin G.fineN2)} (hST : S.cells ⊆ T)
    (κ : P0Space G.fineN1 G.fineN2) {u : RT0Space G.fineN1 G.fineN2}
    (hu : u ∈ patchBubbleSubmodule G S) (v : RT0Space G.fineN1 G.fineN2) :
    darcyFormOn G T κ u v = darcyFormOn G S.cells κ u v := by
  rw [darcyFormOn_symm, darcyFormOn_eq_of_mem_patchBubble_right hST κ v hu, darcyFormOn_symm]

/-- Lower Darcy-to-$L^2$ norm comparison $\|u\|_{L^2(T)}^2 \le \kappa_{\max} \|u\|_{a(T)}^2$. -/
theorem l2FluxNormSqOn_le_mul_darcyNormSqOn (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) {κ : P0Space G.fineN1 G.fineN2}
    {κ_max : ℝ} (hκ_pos : ∀ i j, 0 < κ i j) (hκ_max : ∀ i j, κ i j ≤ κ_max)
    (u : RT0Space G.fineN1 G.fineN2) :
    l2FluxNormSqOn G T u ≤ κ_max * darcyNormSqOn G T κ u := by
  rw [l2FluxNormSqOn_eq, darcyNormSqOn_eq, l2FluxFormOn_def, darcyFormOn_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have h1 : 1 ≤ κ_max * (κ p.1 p.2)⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div (hκ_pos p.1 p.2)]
    exact hκ_max p.1 p.2
  nlinarith [cellFluxInner_self_nonneg G p.1 p.2 u]

/-- Upper Darcy-to-$L^2$ norm comparison
$\|u\|_{a(T)}^2 \le \kappa_{\min}^{-1} \|u\|_{L^2(T)}^2$. -/
theorem darcyNormSqOn_le_inv_mul_l2FluxNormSqOn (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) {κ : P0Space G.fineN1 G.fineN2}
    {κ_min : ℝ} (hκ_min_pos : 0 < κ_min) (hκ_min : ∀ i j, κ_min ≤ κ i j)
    (u : RT0Space G.fineN1 G.fineN2) :
    darcyNormSqOn G T κ u ≤ κ_min⁻¹ * l2FluxNormSqOn G T u := by
  rw [l2FluxNormSqOn_eq, darcyNormSqOn_eq, l2FluxFormOn_def, darcyFormOn_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have hinv : (κ p.1 p.2)⁻¹ ≤ κ_min⁻¹ := inv_anti₀ hκ_min_pos (hκ_min p.1 p.2)
  exact mul_le_mul_of_nonneg_right hinv (cellFluxInner_self_nonneg G p.1 p.2 u)

/-! #### Algebraic APIs for `bFormOn` -/

@[simp, grind =] lemma bFormOn_empty (G : NestedGrid2D) (u : RT0Space G.fineN1 G.fineN2)
    (q : P0Space G.fineN1 G.fineN2) : bFormOn G ∅ u q = 0 := by simp [bFormOn_def]

@[simp, grind =] lemma bFormOn_zero_left (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (q : P0Space G.fineN1 G.fineN2) :
    bFormOn G T 0 q = 0 := by simp [bFormOn_def]

@[simp, grind =] lemma bFormOn_zero_right (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (u : RT0Space G.fineN1 G.fineN2) :
    bFormOn G T u 0 = 0 := by simp [bFormOn_def]

lemma bFormOn_add_left (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (u₁ u₂ : RT0Space G.fineN1 G.fineN2) (q : P0Space G.fineN1 G.fineN2) :
    bFormOn G T (u₁ + u₂) q = bFormOn G T u₁ q + bFormOn G T u₂ q := by
  rw [bFormOn_def, bFormOn_def, bFormOn_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [map_add]; dsimp; ring

lemma bFormOn_add_right (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (u : RT0Space G.fineN1 G.fineN2) (q₁ q₂ : P0Space G.fineN1 G.fineN2) :
    bFormOn G T u (q₁ + q₂) = bFormOn G T u q₁ + bFormOn G T u q₂ := by
  rw [bFormOn_def, bFormOn_def, bFormOn_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ by dsimp; ring

lemma bFormOn_smul_left (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (c : ℝ) (u : RT0Space G.fineN1 G.fineN2) (q : P0Space G.fineN1 G.fineN2) :
    bFormOn G T (c • u) q = c * bFormOn G T u q := by
  rw [bFormOn_def, bFormOn_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [map_smul]; dsimp; ring

lemma bFormOn_smul_right (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (c : ℝ) (u : RT0Space G.fineN1 G.fineN2) (q : P0Space G.fineN1 G.fineN2) :
    bFormOn G T u (c • q) = c * bFormOn G T u q := by
  rw [bFormOn_def, bFormOn_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by dsimp; ring

lemma bFormOn_neg_left (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (u : RT0Space G.fineN1 G.fineN2) (q : P0Space G.fineN1 G.fineN2) :
    bFormOn G T (-u) q = -bFormOn G T u q := by
  rw [bFormOn_def, bFormOn_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [map_neg]; dsimp; ring

lemma bFormOn_neg_right (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (u : RT0Space G.fineN1 G.fineN2) (q : P0Space G.fineN1 G.fineN2) :
    bFormOn G T u (-q) = -bFormOn G T u q := by
  rw [bFormOn_def, bFormOn_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ by dsimp; ring

lemma bFormOn_sub_left (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (u₁ u₂ : RT0Space G.fineN1 G.fineN2) (q : P0Space G.fineN1 G.fineN2) :
    bFormOn G T (u₁ - u₂) q = bFormOn G T u₁ q - bFormOn G T u₂ q := by
  rw [sub_eq_add_neg, bFormOn_add_left, bFormOn_neg_left, sub_eq_add_neg]

lemma bFormOn_sub_right (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (u : RT0Space G.fineN1 G.fineN2) (q₁ q₂ : P0Space G.fineN1 G.fineN2) :
    bFormOn G T u (q₁ - q₂) = bFormOn G T u q₁ - bFormOn G T u q₂ := by
  rw [sub_eq_add_neg, bFormOn_add_right, bFormOn_neg_right, sub_eq_add_neg]

lemma bFormOn_union_disjoint (G : NestedGrid2D)
    {T₁ T₂ : Finset (Fin G.fineN1 × Fin G.fineN2)} (h : Disjoint T₁ T₂)
    (u : RT0Space G.fineN1 G.fineN2) (q : P0Space G.fineN1 G.fineN2) :
    bFormOn G (T₁ ∪ T₂) u q = bFormOn G T₁ u q + bFormOn G T₂ u q := by
  classical
  simp only [bFormOn_def, Finset.sum_union h]

lemma bFormOn_biUnion_disjoint {ι : Type*} (G : NestedGrid2D) (s : Finset ι)
    (f : ι → Finset (Fin G.fineN1 × Fin G.fineN2))
    (hdisj : Set.PairwiseDisjoint (s : Set ι) f)
    (u : RT0Space G.fineN1 G.fineN2) (q : P0Space G.fineN1 G.fineN2) :
    bFormOn G (s.biUnion f) u q = ∑ a ∈ s, bFormOn G (f a) u q := by
  classical
  simp only [bFormOn_def, Finset.sum_biUnion hdisj]

lemma bFormOn_eq_of_mem_patchBubble {G : NestedGrid2D} {S : FineSubRect G}
    {T : Finset (Fin G.fineN1 × Fin G.fineN2)} (hST : S.cells ⊆ T)
    {v : RT0Space G.fineN1 G.fineN2} (hv : v ∈ patchBubbleSubmodule G S)
    (q : P0Space G.fineN1 G.fineN2) :
    bFormOn G T v q = bFormOn G S.cells v q := by
  rw [bFormOn_def, bFormOn_def]
  exact (Finset.sum_subset hST fun p _ hp ↦ by
    rw [divOp_eq_zero_of_not_mem_patchBubble hv hp]; ring).symm

/-! #### Algebraic APIs for `l2PressureFormOn` and `sFormOn` -/

@[simp, grind =] lemma l2PressureFormOn_empty (G : NestedGrid2D)
    (p q : P0Space G.fineN1 G.fineN2) : l2PressureFormOn G ∅ p q = 0 := by
  simp [l2PressureFormOn_def]

@[simp, grind =] lemma l2PressureFormOn_zero_left (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (q : P0Space G.fineN1 G.fineN2) :
    l2PressureFormOn G T 0 q = 0 := by simp [l2PressureFormOn_def]

@[simp, grind =] lemma l2PressureFormOn_zero_right (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (p : P0Space G.fineN1 G.fineN2) :
    l2PressureFormOn G T p 0 = 0 := by simp [l2PressureFormOn_def]

lemma l2PressureFormOn_symm (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (p q : P0Space G.fineN1 G.fineN2) :
    l2PressureFormOn G T p q = l2PressureFormOn G T q p :=
  Finset.sum_congr rfl fun c _ ↦ by ring

lemma l2PressureFormOn_add_left (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (p₁ p₂ q : P0Space G.fineN1 G.fineN2) :
    l2PressureFormOn G T (p₁ + p₂) q = l2PressureFormOn G T p₁ q + l2PressureFormOn G T p₂ q := by
  rw [l2PressureFormOn_def, l2PressureFormOn_def, l2PressureFormOn_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ ↦ by dsimp; ring

lemma l2PressureFormOn_add_right (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (p q₁ q₂ : P0Space G.fineN1 G.fineN2) :
    l2PressureFormOn G T p (q₁ + q₂) = l2PressureFormOn G T p q₁ + l2PressureFormOn G T p q₂ := by
  rw [l2PressureFormOn_def, l2PressureFormOn_def, l2PressureFormOn_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ ↦ by dsimp; ring

lemma l2PressureFormOn_smul_left (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (a : ℝ) (p q : P0Space G.fineN1 G.fineN2) :
    l2PressureFormOn G T (a • p) q = a * l2PressureFormOn G T p q := by
  rw [l2PressureFormOn_def, l2PressureFormOn_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by dsimp; ring

lemma l2PressureFormOn_smul_right (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (a : ℝ) (p q : P0Space G.fineN1 G.fineN2) :
    l2PressureFormOn G T p (a • q) = a * l2PressureFormOn G T p q := by
  rw [l2PressureFormOn_def, l2PressureFormOn_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by dsimp; ring

lemma l2PressureFormOn_neg_left (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (p q : P0Space G.fineN1 G.fineN2) :
    l2PressureFormOn G T (-p) q = -l2PressureFormOn G T p q := by
  rw [l2PressureFormOn_def, l2PressureFormOn_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun c _ ↦ by dsimp; ring

lemma l2PressureFormOn_neg_right (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (p q : P0Space G.fineN1 G.fineN2) :
    l2PressureFormOn G T p (-q) = -l2PressureFormOn G T p q := by
  rw [l2PressureFormOn_def, l2PressureFormOn_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun c _ ↦ by dsimp; ring

lemma l2PressureFormOn_sub_left (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (p₁ p₂ q : P0Space G.fineN1 G.fineN2) :
    l2PressureFormOn G T (p₁ - p₂) q = l2PressureFormOn G T p₁ q - l2PressureFormOn G T p₂ q := by
  rw [sub_eq_add_neg, l2PressureFormOn_add_left, l2PressureFormOn_neg_left, sub_eq_add_neg]

lemma l2PressureFormOn_sub_right (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (p q₁ q₂ : P0Space G.fineN1 G.fineN2) :
    l2PressureFormOn G T p (q₁ - q₂) = l2PressureFormOn G T p q₁ - l2PressureFormOn G T p q₂ := by
  rw [sub_eq_add_neg, l2PressureFormOn_add_right, l2PressureFormOn_neg_right, sub_eq_add_neg]

lemma l2PressureFormOn_self_nonneg (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (q : P0Space G.fineN1 G.fineN2) : 0 ≤ l2PressureFormOn G T q q :=
  Finset.sum_nonneg fun c _ ↦ by nlinarith [G.cellArea_pos c.1 c.2, sq_nonneg (q c.1 c.2)]

lemma l2PressureNormOn_nonneg (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (q : P0Space G.fineN1 G.fineN2) : 0 ≤ l2PressureNormOn G T q := Real.sqrt_nonneg _

lemma sq_l2PressureNormOn (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (q : P0Space G.fineN1 G.fineN2) :
    l2PressureNormOn G T q ^ 2 = l2PressureFormOn G T q q :=
  Real.sq_sqrt (l2PressureFormOn_self_nonneg G T q)

lemma l2PressureFormOn_union_disjoint (G : NestedGrid2D)
    {T₁ T₂ : Finset (Fin G.fineN1 × Fin G.fineN2)} (h : Disjoint T₁ T₂)
    (p q : P0Space G.fineN1 G.fineN2) :
    l2PressureFormOn G (T₁ ∪ T₂) p q = l2PressureFormOn G T₁ p q + l2PressureFormOn G T₂ p q := by
  classical
  simp only [l2PressureFormOn_def, Finset.sum_union h]

@[simp, grind =] lemma sFormOn_empty (G : NestedGrid2D) (w : P0Space G.fineN1 G.fineN2)
    (p q : P0Space G.fineN1 G.fineN2) : sFormOn G w ∅ p q = 0 := by simp [sFormOn_def]

@[simp, grind =] lemma sFormOn_zero_left (G : NestedGrid2D) (w : P0Space G.fineN1 G.fineN2)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (q : P0Space G.fineN1 G.fineN2) :
    sFormOn G w T 0 q = 0 := by simp [sFormOn_def]

@[simp, grind =] lemma sFormOn_zero_right (G : NestedGrid2D) (w : P0Space G.fineN1 G.fineN2)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (p : P0Space G.fineN1 G.fineN2) :
    sFormOn G w T p 0 = 0 := by simp [sFormOn_def]

lemma sFormOn_symm (G : NestedGrid2D) (w : P0Space G.fineN1 G.fineN2)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (p q : P0Space G.fineN1 G.fineN2) :
    sFormOn G w T p q = sFormOn G w T q p :=
  Finset.sum_congr rfl fun c _ ↦ by ring

lemma sFormOn_add_left (G : NestedGrid2D) (w : P0Space G.fineN1 G.fineN2)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (p₁ p₂ q : P0Space G.fineN1 G.fineN2) :
    sFormOn G w T (p₁ + p₂) q = sFormOn G w T p₁ q + sFormOn G w T p₂ q := by
  rw [sFormOn_def, sFormOn_def, sFormOn_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ ↦ by dsimp; ring

lemma sFormOn_add_right (G : NestedGrid2D) (w : P0Space G.fineN1 G.fineN2)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (p q₁ q₂ : P0Space G.fineN1 G.fineN2) :
    sFormOn G w T p (q₁ + q₂) = sFormOn G w T p q₁ + sFormOn G w T p q₂ := by
  rw [sFormOn_def, sFormOn_def, sFormOn_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ ↦ by dsimp; ring

lemma sFormOn_smul_left (G : NestedGrid2D) (w : P0Space G.fineN1 G.fineN2)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (a : ℝ) (p q : P0Space G.fineN1 G.fineN2) :
    sFormOn G w T (a • p) q = a * sFormOn G w T p q := by
  rw [sFormOn_def, sFormOn_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by dsimp; ring

lemma sFormOn_smul_right (G : NestedGrid2D) (w : P0Space G.fineN1 G.fineN2)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (a : ℝ) (p q : P0Space G.fineN1 G.fineN2) :
    sFormOn G w T p (a • q) = a * sFormOn G w T p q := by
  rw [sFormOn_def, sFormOn_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by dsimp; ring

lemma sFormOn_neg_left (G : NestedGrid2D) (w : P0Space G.fineN1 G.fineN2)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (p q : P0Space G.fineN1 G.fineN2) :
    sFormOn G w T (-p) q = -sFormOn G w T p q := by
  rw [sFormOn_def, sFormOn_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun c _ ↦ by dsimp; ring

lemma sFormOn_neg_right (G : NestedGrid2D) (w : P0Space G.fineN1 G.fineN2)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (p q : P0Space G.fineN1 G.fineN2) :
    sFormOn G w T p (-q) = -sFormOn G w T p q := by
  rw [sFormOn_def, sFormOn_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun c _ ↦ by dsimp; ring

lemma sFormOn_sub_left (G : NestedGrid2D) (w : P0Space G.fineN1 G.fineN2)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (p₁ p₂ q : P0Space G.fineN1 G.fineN2) :
    sFormOn G w T (p₁ - p₂) q = sFormOn G w T p₁ q - sFormOn G w T p₂ q := by
  rw [sub_eq_add_neg, sFormOn_add_left, sFormOn_neg_left, sub_eq_add_neg]

lemma sFormOn_sub_right (G : NestedGrid2D) (w : P0Space G.fineN1 G.fineN2)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (p q₁ q₂ : P0Space G.fineN1 G.fineN2) :
    sFormOn G w T p (q₁ - q₂) = sFormOn G w T p q₁ - sFormOn G w T p q₂ := by
  rw [sub_eq_add_neg, sFormOn_add_right, sFormOn_neg_right, sub_eq_add_neg]

lemma sFormOn_self_nonneg (G : NestedGrid2D) {w : P0Space G.fineN1 G.fineN2}
    (hw : ∀ i j, 0 ≤ w i j) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (q : P0Space G.fineN1 G.fineN2) : 0 ≤ sFormOn G w T q q :=
  Finset.sum_nonneg fun c _ ↦ by
    have h1 : 0 ≤ G.cellArea c.1 c.2 * w c.1 c.2 :=
      mul_nonneg (G.cellArea_pos c.1 c.2).le (hw c.1 c.2)
    have h2 : G.cellArea c.1 c.2 * w c.1 c.2 * q c.1 c.2 * q c.1 c.2 =
        (G.cellArea c.1 c.2 * w c.1 c.2) * q c.1 c.2 ^ 2 := by ring
    rw [h2]; exact mul_nonneg h1 (sq_nonneg _)

lemma sNormOn_nonneg (G : NestedGrid2D) (w : P0Space G.fineN1 G.fineN2)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (q : P0Space G.fineN1 G.fineN2) :
    0 ≤ sNormOn G w T q := Real.sqrt_nonneg _

lemma sq_sNormOn (G : NestedGrid2D) {w : P0Space G.fineN1 G.fineN2}
    (hw : ∀ i j, 0 ≤ w i j) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (q : P0Space G.fineN1 G.fineN2) :
    sNormOn G w T q ^ 2 = sFormOn G w T q q :=
  Real.sq_sqrt (sFormOn_self_nonneg G hw T q)

lemma sFormOn_union_disjoint (G : NestedGrid2D) (w : P0Space G.fineN1 G.fineN2)
    {T₁ T₂ : Finset (Fin G.fineN1 × Fin G.fineN2)} (h : Disjoint T₁ T₂)
    (p q : P0Space G.fineN1 G.fineN2) :
    sFormOn G w (T₁ ∪ T₂) p q = sFormOn G w T₁ p q + sFormOn G w T₂ p q := by
  classical
  simp only [sFormOn_def, Finset.sum_union h]

/-! #### Cauchy–Schwarz and Minkowski Triangle Inequalities -/

private lemma symm_psd_sq_le {V : Type*} [AddCommGroup V] [Module ℝ V] (B : V → V → ℝ)
    (hadd_l : ∀ x y z, B (x + y) z = B x z + B y z)
    (hadd_r : ∀ x y z, B x (y + z) = B x y + B x z)
    (hsmul_l : ∀ (c : ℝ) x y, B (c • x) y = c * B x y)
    (hsmul_r : ∀ (c : ℝ) x y, B x (c • y) = c * B x y)
    (hsym : ∀ x y, B x y = B y x) (hpos : ∀ x, 0 ≤ B x x) (u v : V) :
    B u v ^ 2 ≤ B u u * B v v := by
  have hexp (t : ℝ) : 0 ≤ B u u + 2 * t * B u v + t ^ 2 * B v v := by
    have heq : B (u + t • v) (u + t • v) = B u u + 2 * t * B u v + t ^ 2 * B v v := by
      rw [hadd_l, hadd_r, hadd_r, hsmul_l, hsmul_r, hsmul_r, hsmul_l, hsym v u]; ring
    exact heq ▸ hpos (u + t • v)
  by_cases hvv : B v v = 0
  · have hbuv : B u v = 0 := by
      by_contra hne
      have h1 := hexp (-(B u u + 1) / (2 * B u v))
      rw [hvv, mul_zero, add_zero] at h1
      have h2 : 2 * (-(B u u + 1) / (2 * B u v)) * B u v = -(B u u + 1) := by field_simp
      linarith
    simp [hbuv, hvv]
  · have hvv_pos : 0 < B v v := lt_of_le_of_ne (hpos v) (Ne.symm hvv)
    have h1 := mul_nonneg hvv_pos.le (hexp (-B u v / B v v))
    have h2 : B v v * (B u u + 2 * (-B u v / B v v) * B u v + (-B u v / B v v) ^ 2 * B v v) =
        B u u * B v v - B u v ^ 2 := by field_simp; ring
    linarith

private lemma symm_psd_abs_le {V : Type*} [AddCommGroup V] [Module ℝ V] (B : V → V → ℝ)
    (hadd_l : ∀ x y z, B (x + y) z = B x z + B y z)
    (hadd_r : ∀ x y z, B x (y + z) = B x y + B x z)
    (hsmul_l : ∀ (c : ℝ) x y, B (c • x) y = c * B x y)
    (hsmul_r : ∀ (c : ℝ) x y, B x (c • y) = c * B x y)
    (hsym : ∀ x y, B x y = B y x) (hpos : ∀ x, 0 ≤ B x x) (u v : V) :
    |B u v| ≤ Real.sqrt (B u u) * Real.sqrt (B v v) := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (hpos u)]
  exact Real.sqrt_le_sqrt (symm_psd_sq_le B hadd_l hadd_r hsmul_l hsmul_r hsym hpos u v)

private lemma symm_psd_sqrt_add_le {V : Type*} [AddCommGroup V] [Module ℝ V] (B : V → V → ℝ)
    (hadd_l : ∀ x y z, B (x + y) z = B x z + B y z)
    (hadd_r : ∀ x y z, B x (y + z) = B x y + B x z)
    (hsmul_l : ∀ (c : ℝ) x y, B (c • x) y = c * B x y)
    (hsmul_r : ∀ (c : ℝ) x y, B x (c • y) = c * B x y)
    (hsym : ∀ x y, B x y = B y x) (hpos : ∀ x, 0 ≤ B x x) (u v : V) :
    Real.sqrt (B (u + v) (u + v)) ≤ Real.sqrt (B u u) + Real.sqrt (B v v) := by
  have hcs := symm_psd_abs_le B hadd_l hadd_r hsmul_l hsmul_r hsym hpos u v
  refine Real.sqrt_le_iff.2 ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have hexp : B (u + v) (u + v) = B u u + 2 * B u v + B v v := by
    rw [hadd_l, hadd_r, hadd_r, hsym v u]; ring
  have hsq : (Real.sqrt (B u u) + Real.sqrt (B v v)) ^ 2 =
      B u u + 2 * (Real.sqrt (B u u) * Real.sqrt (B v v)) + B v v := by
    calc (Real.sqrt (B u u) + Real.sqrt (B v v)) ^ 2
      _ = Real.sqrt (B u u) ^ 2 + 2 * (Real.sqrt (B u u) * Real.sqrt (B v v)) +
            Real.sqrt (B v v) ^ 2 := by ring
      _ = B u u + 2 * (Real.sqrt (B u u) * Real.sqrt (B v v)) + B v v := by
            rw [Real.sq_sqrt (hpos u), Real.sq_sqrt (hpos v)]
  linarith [le_abs_self (B u v)]

/-- Cauchy–Schwarz inequality for `l2FluxFormOn`. -/
theorem abs_l2FluxFormOn_le_mul_l2FluxNormOn (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (u v : RT0Space G.fineN1 G.fineN2) :
    |l2FluxFormOn G T u v| ≤ l2FluxNormOn G T u * l2FluxNormOn G T v :=
  symm_psd_abs_le (l2FluxFormOn G T) (l2FluxFormOn_add_left G T) (l2FluxFormOn_add_right G T)
    (l2FluxFormOn_smul_left G T) (l2FluxFormOn_smul_right G T) (l2FluxFormOn_symm G T)
    (l2FluxFormOn_self_nonneg G T) u v

/-- Triangle inequality for `l2FluxNormOn`. -/
theorem l2FluxNormOn_add_le (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (u v : RT0Space G.fineN1 G.fineN2) :
    l2FluxNormOn G T (u + v) ≤ l2FluxNormOn G T u + l2FluxNormOn G T v :=
  symm_psd_sqrt_add_le (l2FluxFormOn G T) (l2FluxFormOn_add_left G T) (l2FluxFormOn_add_right G T)
    (l2FluxFormOn_smul_left G T) (l2FluxFormOn_smul_right G T) (l2FluxFormOn_symm G T)
    (l2FluxFormOn_self_nonneg G T) u v

/-- Cauchy–Schwarz inequality for the $\kappa^{-1}$-weighted Darcy form `darcyFormOn`. -/
theorem abs_darcyFormOn_le_mul_darcyNormOn (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) {κ : P0Space G.fineN1 G.fineN2}
    (hκ : ∀ i j, 0 < κ i j) (u v : RT0Space G.fineN1 G.fineN2) :
    |darcyFormOn G T κ u v| ≤ darcyNormOn G T κ u * darcyNormOn G T κ v :=
  symm_psd_abs_le (darcyFormOn G T κ) (darcyFormOn_add_left G T κ) (darcyFormOn_add_right G T κ)
    (darcyFormOn_smul_left G T κ) (darcyFormOn_smul_right G T κ) (darcyFormOn_symm G T κ)
    (darcyFormOn_self_nonneg G T hκ) u v

/-- Triangle inequality for the $\kappa^{-1}$-weighted Darcy norm `darcyNormOn`. -/
theorem darcyNormOn_add_le (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    (u v : RT0Space G.fineN1 G.fineN2) :
    darcyNormOn G T κ (u + v) ≤ darcyNormOn G T κ u + darcyNormOn G T κ v :=
  symm_psd_sqrt_add_le (darcyFormOn G T κ) (darcyFormOn_add_left G T κ)
    (darcyFormOn_add_right G T κ) (darcyFormOn_smul_left G T κ) (darcyFormOn_smul_right G T κ)
    (darcyFormOn_symm G T κ) (darcyFormOn_self_nonneg G T hκ) u v

/-- Cauchy–Schwarz inequality for `l2PressureFormOn`. -/
theorem abs_l2PressureFormOn_le (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (p q : P0Space G.fineN1 G.fineN2) :
    |l2PressureFormOn G T p q| ≤ l2PressureNormOn G T p * l2PressureNormOn G T q :=
  symm_psd_abs_le (l2PressureFormOn G T) (l2PressureFormOn_add_left G T)
    (l2PressureFormOn_add_right G T) (l2PressureFormOn_smul_left G T)
    (l2PressureFormOn_smul_right G T) (l2PressureFormOn_symm G T)
    (l2PressureFormOn_self_nonneg G T) p q

/-- Triangle inequality for `l2PressureNormOn`. -/
theorem l2PressureNormOn_add_le (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (p q : P0Space G.fineN1 G.fineN2) :
    l2PressureNormOn G T (p + q) ≤ l2PressureNormOn G T p + l2PressureNormOn G T q :=
  symm_psd_sqrt_add_le (l2PressureFormOn G T) (l2PressureFormOn_add_left G T)
    (l2PressureFormOn_add_right G T) (l2PressureFormOn_smul_left G T)
    (l2PressureFormOn_smul_right G T) (l2PressureFormOn_symm G T)
    (l2PressureFormOn_self_nonneg G T) p q

/-- Cauchy–Schwarz inequality for the nonnegative-weight form `sFormOn`. -/
theorem abs_sFormOn_le (G : NestedGrid2D) {w : P0Space G.fineN1 G.fineN2}
    (hw : ∀ i j, 0 ≤ w i j) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (p q : P0Space G.fineN1 G.fineN2) :
    |sFormOn G w T p q| ≤ sNormOn G w T p * sNormOn G w T q :=
  symm_psd_abs_le (sFormOn G w T) (sFormOn_add_left G w T) (sFormOn_add_right G w T)
    (sFormOn_smul_left G w T) (sFormOn_smul_right G w T) (sFormOn_symm G w T)
    (sFormOn_self_nonneg G hw T) p q

/-- Triangle inequality for `sNormOn`. -/
theorem sNormOn_add_le (G : NestedGrid2D) {w : P0Space G.fineN1 G.fineN2}
    (hw : ∀ i j, 0 ≤ w i j) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (p q : P0Space G.fineN1 G.fineN2) :
    sNormOn G w T (p + q) ≤ sNormOn G w T p + sNormOn G w T q :=
  symm_psd_sqrt_add_le (sFormOn G w T) (sFormOn_add_left G w T) (sFormOn_add_right G w T)
    (sFormOn_smul_left G w T) (sFormOn_smul_right G w T) (sFormOn_symm G w T)
    (sFormOn_self_nonneg G hw T) p q

/-! ### 3. Two-Sided Trace Equivalence, Midpoint Bound, Gauss–Green, and Bubble Coercivity -/

/-- Sharp lower trace bound
$\frac{|K^h_{i,j}|}{6} \sum_e |u \cdot n_e|^2 \le \|u\|_{L^2(K^h_{i,j})}^2$
for $\mathrm{RT}_0$ normal fluxes on fine cell `(i, j)`. -/
theorem sixth_area_mul_edgeFluxSq_le_cellFluxInner (G : NestedGrid2D)
    (i : Fin G.fineN1) (j : Fin G.fineN2) (u : RT0Space G.fineN1 G.fineN2) :
    G.cellArea i j / 6 *
      (u.xFlux i.castSucc j ^ 2 + u.xFlux i.succ j ^ 2 +
        u.yFlux i j.castSucc ^ 2 + u.yFlux i j.succ ^ 2) ≤
      cellFluxInner G i j u u := by
  rw [cellFluxInner_self_eq_simpson]
  have ha : 0 ≤ G.cellArea i j / 6 := div_nonneg (G.cellArea_pos i j).le (by norm_num)
  have hm1 : 0 ≤ ((u.xFlux i.castSucc j + u.xFlux i.succ j) / 2) ^ 2 := sq_nonneg _
  have hm2 : 0 ≤ ((u.yFlux i j.castSucc + u.yFlux i j.succ) / 2) ^ 2 := sq_nonneg _
  exact mul_le_mul_of_nonneg_left (by linarith) ha

/-- Sharp upper trace bound
$\|u\|_{L^2(K^h_{i,j})}^2 \le \frac{|K^h_{i,j}|}{2} \sum_e |u \cdot n_e|^2$
for $\mathrm{RT}_0$ normal fluxes on fine cell `(i, j)`. -/
theorem cellFluxInner_le_half_area_mul_edgeFluxSq (G : NestedGrid2D)
    (i : Fin G.fineN1) (j : Fin G.fineN2) (u : RT0Space G.fineN1 G.fineN2) :
    cellFluxInner G i j u u ≤ G.cellArea i j / 2 *
      (u.xFlux i.castSucc j ^ 2 + u.xFlux i.succ j ^ 2 +
        u.yFlux i j.castSucc ^ 2 + u.yFlux i j.succ ^ 2) := by
  have hdiff : G.cellArea i j / 2 *
      (u.xFlux i.castSucc j ^ 2 + u.xFlux i.succ j ^ 2 +
        u.yFlux i j.castSucc ^ 2 + u.yFlux i j.succ ^ 2) - cellFluxInner G i j u u =
      G.cellArea i j / 6 *
        ((u.xFlux i.succ j - u.xFlux i.castSucc j) ^ 2 +
          (u.yFlux i j.succ - u.yFlux i j.castSucc) ^ 2) := by
    simp only [cellFluxInner_def]; ring
  have hnn : 0 ≤ G.cellArea i j / 6 *
      ((u.xFlux i.succ j - u.xFlux i.castSucc j) ^ 2 +
        (u.yFlux i j.succ - u.yFlux i j.castSucc) ^ 2) :=
    mul_nonneg (div_nonneg (G.cellArea_pos i j).le (by norm_num)) (by positivity)
  linarith

/-- Sharp cell-midpoint evaluation bound
$|K^h_{i,j}| \, |u(m_{i,j})|^2 \le \|u\|_{L^2(K^h_{i,j})}^2$
for $\mathrm{RT}_0$ fields on fine cell `(i, j)`. -/
theorem area_mul_cellMidFluxSq_le_cellFluxInner (G : NestedGrid2D)
    (i : Fin G.fineN1) (j : Fin G.fineN2) (u : RT0Space G.fineN1 G.fineN2) :
    G.cellArea i j * (u.cellMidFlux1 i j ^ 2 + u.cellMidFlux2 i j ^ 2) ≤
      cellFluxInner G i j u u := by
  have hdiff : cellFluxInner G i j u u -
      G.cellArea i j * (u.cellMidFlux1 i j ^ 2 + u.cellMidFlux2 i j ^ 2) =
      G.cellArea i j / 12 *
        ((u.xFlux i.succ j - u.xFlux i.castSucc j) ^ 2 +
          (u.yFlux i j.succ - u.yFlux i j.castSucc) ^ 2) := by
    simp only [cellFluxInner_def, RT0Space.cellMidFlux1_apply, RT0Space.cellMidFlux2_apply]
    ring
  have hnn : 0 ≤ G.cellArea i j / 12 *
      ((u.xFlux i.succ j - u.xFlux i.castSucc j) ^ 2 +
        (u.yFlux i j.succ - u.yFlux i j.castSucc) ^ 2) :=
    mul_nonneg (div_nonneg (G.cellArea_pos i j).le (by norm_num)) (by positivity)
  linarith

/-- Exact elementwise discrete inverse trace bound for $\mathrm{RT}_0$ normal fluxes. -/
theorem cellEdgeFluxSq_le_six_div_width_mul_cellFluxInner (G : NestedGrid2D)
    (i : Fin G.fineN1) (j : Fin G.fineN2) (u : RT0Space G.fineN1 G.fineN2) :
    G.fineWidth2 j * (u.xFlux i.castSucc j ^ 2 + u.xFlux i.succ j ^ 2) +
      G.fineWidth1 i * (u.yFlux i j.castSucc ^ 2 + u.yFlux i j.succ ^ 2) ≤
      6 / G.fineMinWidth * cellFluxInner G i j u u := by
  have hmin : 0 < G.fineMinWidth := G.fineMinWidth_pos
  have h1pos : 0 < G.fineWidth1 i := G.fineWidth1_pos i
  have h2pos : 0 < G.fineWidth2 j := G.fineWidth2_pos j
  have hx : G.fineWidth2 j * (u.xFlux i.castSucc j ^ 2 + u.xFlux i.succ j ^ 2) ≤
      6 / G.fineMinWidth * (G.cellArea i j / 6 *
        (u.xFlux i.castSucc j ^ 2 + u.xFlux i.succ j ^ 2 +
          4 * ((u.xFlux i.castSucc j + u.xFlux i.succ j) / 2) ^ 2)) := by
    have hle1 : 1 ≤ G.fineWidth1 i / G.fineMinWidth :=
      (one_le_div hmin).2 (G.fineMinWidth_le_width1 i)
    have hsq_nn : 0 ≤ u.xFlux i.castSucc j ^ 2 + u.xFlux i.succ j ^ 2 := by positivity
    have hmid_nn : 0 ≤ 4 * ((u.xFlux i.castSucc j + u.xFlux i.succ j) / 2) ^ 2 := by positivity
    calc G.fineWidth2 j * (u.xFlux i.castSucc j ^ 2 + u.xFlux i.succ j ^ 2)
      _ ≤ G.fineWidth2 j * ((G.fineWidth1 i / G.fineMinWidth) *
            (u.xFlux i.castSucc j ^ 2 + u.xFlux i.succ j ^ 2 +
              4 * ((u.xFlux i.castSucc j + u.xFlux i.succ j) / 2) ^ 2)) :=
          mul_le_mul_of_nonneg_left (by nlinarith) h2pos.le
      _ = 6 / G.fineMinWidth * (G.cellArea i j / 6 *
            (u.xFlux i.castSucc j ^ 2 + u.xFlux i.succ j ^ 2 +
              4 * ((u.xFlux i.castSucc j + u.xFlux i.succ j) / 2) ^ 2)) := by
          simp only [G.cellArea_def]; field_simp
  have hy : G.fineWidth1 i * (u.yFlux i j.castSucc ^ 2 + u.yFlux i j.succ ^ 2) ≤
      6 / G.fineMinWidth * (G.cellArea i j / 6 *
        (u.yFlux i j.castSucc ^ 2 + u.yFlux i j.succ ^ 2 +
          4 * ((u.yFlux i j.castSucc + u.yFlux i j.succ) / 2) ^ 2)) := by
    have hle2 : 1 ≤ G.fineWidth2 j / G.fineMinWidth :=
      (one_le_div hmin).2 (G.fineMinWidth_le_width2 j)
    have hsq_nn : 0 ≤ u.yFlux i j.castSucc ^ 2 + u.yFlux i j.succ ^ 2 := by positivity
    have hmid_nn : 0 ≤ 4 * ((u.yFlux i j.castSucc + u.yFlux i j.succ) / 2) ^ 2 := by positivity
    calc G.fineWidth1 i * (u.yFlux i j.castSucc ^ 2 + u.yFlux i j.succ ^ 2)
      _ ≤ G.fineWidth1 i * ((G.fineWidth2 j / G.fineMinWidth) *
            (u.yFlux i j.castSucc ^ 2 + u.yFlux i j.succ ^ 2 +
              4 * ((u.yFlux i j.castSucc + u.yFlux i j.succ) / 2) ^ 2)) :=
          mul_le_mul_of_nonneg_left (by nlinarith) h1pos.le
      _ = 6 / G.fineMinWidth * (G.cellArea i j / 6 *
            (u.yFlux i j.castSucc ^ 2 + u.yFlux i j.succ ^ 2 +
              4 * ((u.yFlux i j.castSucc + u.yFlux i j.succ) / 2) ^ 2)) := by
          simp only [G.cellArea_def]; field_simp
  rw [cellFluxInner_self_eq_simpson]; linarith

private lemma sum_filter_Ico_sub {M a b : ℕ} (hab : a < b) (hbM : b ≤ M)
    (f : Fin (M + 1) → ℝ) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ a ≤ k.1 ∧ k.1 < b),
      (f k.succ - f k.castSucc) =
    f ⟨b, Nat.lt_succ_of_le hbM⟩ - f ⟨a, lt_of_lt_of_le hab (Nat.le_succ_of_le hbM)⟩ := by
  induction b with
  | zero => exact absurd hab (Nat.not_lt_zero _)
  | succ b ih =>
    have hblt : b < M := Nat.lt_of_succ_le hbM
    have hc : (⟨b, hblt⟩ : Fin M).castSucc = ⟨b, Nat.lt_succ_of_le hblt.le⟩ := rfl
    have hs : (⟨b, hblt⟩ : Fin M).succ = ⟨b + 1, Nat.lt_succ_of_le hbM⟩ := rfl
    rcases Nat.lt_succ_iff_lt_or_eq.1 hab with hlt | rfl
    · have hset : Finset.univ.filter (fun k : Fin M ↦ a ≤ k.1 ∧ k.1 < b + 1) =
          insert ⟨b, hblt⟩ (Finset.univ.filter (fun k : Fin M ↦ a ≤ k.1 ∧ k.1 < b)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnot : (⟨b, hblt⟩ : Fin M) ∉
          Finset.univ.filter (fun k : Fin M ↦ a ≤ k.1 ∧ k.1 < b) := by simp
      rw [hset, Finset.sum_insert hnot, ih hlt hblt.le, hc, hs]; ring
    · have hset : Finset.univ.filter (fun k : Fin M ↦ a ≤ k.1 ∧ k.1 < a + 1) = {⟨a, hblt⟩} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; omega
      rw [hset, Finset.sum_singleton, hc, hs]

/-- Discrete Gauss–Green theorem on sub-rectangle `S`: any bubble flux in
`patchBubbleSubmodule G S` has zero divergence pairing against constants on `S`. -/
theorem bFormOn_const_eq_zero_of_mem_patchBubble {G : NestedGrid2D} {S : FineSubRect G}
    {v : RT0Space G.fineN1 G.fineN2} (hv : v ∈ patchBubbleSubmodule G S) (c : ℝ) :
    bFormOn G S.cells v (fun _ _ ↦ c) = 0 := by
  let Ix := Finset.univ.filter (fun i : Fin G.fineN1 ↦ S.i0 ≤ i.1 ∧ i.1 < S.i1)
  let Jy := Finset.univ.filter (fun j : Fin G.fineN2 ↦ S.j0 ≤ j.1 ∧ j.1 < S.j1)
  have hcells : S.cells = Ix ×ˢ Jy := by
    ext ⟨i, j⟩; simp [Ix, Jy, and_assoc]
  rw [bFormOn_def, hcells, Finset.sum_product]
  have hterm (i : Fin G.fineN1) (j : Fin G.fineN2) :
      G.cellArea i j * RT0Space.divOp G v i j * c =
        c * (G.fineWidth2 j * (v.xFlux i.succ j - v.xFlux i.castSucc j) +
          G.fineWidth1 i * (v.yFlux i j.succ - v.yFlux i j.castSucc)) := by
    have h1 : G.fineWidth1 i ≠ 0 := (G.fineWidth1_pos i).ne'
    have h2 : G.fineWidth2 j ≠ 0 := (G.fineWidth2_pos j).ne'
    simp only [G.cellArea_def, RT0Space.divOp_apply]; field_simp
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hx_sum : ∑ i ∈ Ix, ∑ j ∈ Jy,
      G.fineWidth2 j * (v.xFlux i.succ j - v.xFlux i.castSucc j) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.mul_sum, sum_filter_Ico_sub S.hi0 S.hi1 (fun i ↦ v.xFlux i j)]
    have hx0 : v.xFlux ⟨S.i0, lt_of_lt_of_le S.hi0 (Nat.le_succ_of_le S.hi1)⟩ j = 0 :=
      by_contra fun h ↦ (lt_irrefl S.i0) (hv.1 _ _ h).1
    have hx1 : v.xFlux ⟨S.i1, Nat.lt_succ_of_le S.hi1⟩ j = 0 :=
      by_contra fun h ↦ (lt_irrefl S.i1) (hv.1 _ _ h).2.1
    simp [hx0, hx1]
  have hy_sum : ∑ i ∈ Ix, ∑ j ∈ Jy,
      G.fineWidth1 i * (v.yFlux i j.succ - v.yFlux i j.castSucc) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.mul_sum, sum_filter_Ico_sub S.hj0 S.hj1 (fun j ↦ v.yFlux i j)]
    have hy0 : v.yFlux i ⟨S.j0, lt_of_lt_of_le S.hj0 (Nat.le_succ_of_le S.hj1)⟩ = 0 :=
      by_contra fun h ↦ (lt_irrefl S.j0) (hv.2 _ _ h).2.2.1
    have hy1 : v.yFlux i ⟨S.j1, Nat.lt_succ_of_le S.hj1⟩ = 0 :=
      by_contra fun h ↦ (lt_irrefl S.j1) (hv.2 _ _ h).2.2.2
    simp [hy0, hy1]
  simp [hx_sum, hy_sum]

/-- Strict positivity of `darcyNormSqOn G S.cells κ` on nonzero elements of
`patchBubbleSubmodule`. -/
theorem darcyNormSqOn_pos_of_mem_patchBubble {G : NestedGrid2D} {S : FineSubRect G}
    {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    {v : RT0Space G.fineN1 G.fineN2} (hv : v ∈ patchBubbleSubmodule G S) (hne : v ≠ 0) :
    0 < darcyNormSqOn G S.cells κ v := by
  have hex : (∃ i j, v.xFlux i j ≠ 0) ∨ (∃ i j, v.yFlux i j ≠ 0) := by
    by_contra h; push Not at h; exact hne (by ext i j <;> [exact h.1 i j; exact h.2 i j])
  have hnonneg : ∀ p ∈ S.cells, 0 ≤ (κ p.1 p.2)⁻¹ * cellFluxInner G p.1 p.2 v v :=
    fun p _ ↦ mul_nonneg (inv_nonneg.2 (hκ p.1 p.2).le) (cellFluxInner_self_nonneg G p.1 p.2 v)
  rw [darcyNormSqOn_eq, darcyFormOn_def]
  rcases hex with ⟨i, j, hxne⟩ | ⟨i, j, hyne⟩
  · obtain ⟨ha, hb, hc, hd⟩ := hv.1 i j hxne
    let i' : Fin G.fineN1 := ⟨i.1 - 1, by omega⟩
    have hmem : (i', j) ∈ S.cells := by simp only [FineSubRect.mem_cells_iff, i']; omega
    refine Finset.sum_pos' hnonneg ⟨(i', j), hmem, mul_pos (inv_pos.2 (hκ i' j)) ?_⟩
    refine lt_of_le_of_ne (cellFluxInner_self_nonneg G i' j v) (Ne.symm fun hz ↦ hxne ?_)
    have hsucc : i'.succ = i := Fin.ext (by simp [i']; omega)
    exact hsucc ▸ ((cellFluxInner_self_eq_zero_iff G i' j v).1 hz).2.1
  · obtain ⟨ha, hb, hc, hd⟩ := hv.2 i j hyne
    let j' : Fin G.fineN2 := ⟨j.1 - 1, by omega⟩
    have hmem : (i, j') ∈ S.cells := by simp only [FineSubRect.mem_cells_iff, j']; omega
    refine Finset.sum_pos' hnonneg ⟨(i, j'), hmem, mul_pos (inv_pos.2 (hκ i j')) ?_⟩
    refine lt_of_le_of_ne (cellFluxInner_self_nonneg G i j' v) (Ne.symm fun hz ↦ hyne ?_)
    have hsucc : j'.succ = j := Fin.ext (by simp [j']; omega)
    exact hsucc ▸ ((cellFluxInner_self_eq_zero_iff G i j' v).1 hz).2.2.2

end FiniteElement.MixedCEM
