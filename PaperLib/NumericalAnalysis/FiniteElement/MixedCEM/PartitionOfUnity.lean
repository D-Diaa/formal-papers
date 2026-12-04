/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteElement.MixedCEM.CartesianRT0
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Coarse Bilinear Partition of Unity and Auxiliary Permeability Weight

Constructs the coarse bilinear ($Q_1$) nodal partition of unity (`coarseHat1`, `coarseHat2`,
`coarseQ1Basis`) on two-level nested 2D Cartesian grids (`NestedGrid2D`), its pointwise squared
gradient sum (`pouGradSq`) and exact fine-cellwise integral average (`pouGradSqCellAvg`), the
exact 1D quadratic midpoint-to-average Jensen identity (`quadMid_le_quadCellAvg`) and 2D
barycenter gradient bound (`pouGradSqMid_le_pouGradSqCellAvg`), two-sided coarse-mesh enclosures,
and the auxiliary permeability weight (`auxWeight`). All declarations are proved under standard
Lean axioms.

## Main declarations

* `FiniteElement.MixedCEM.coarseHat1`, `FiniteElement.MixedCEM.coarseHat2`,
  `FiniteElement.MixedCEM.coarseQ1Basis`: 1D coarse nodal hat functions and 2D coarse $Q_1$ nodal
  partition of unity.
* `FiniteElement.MixedCEM.coarseQ1Basis_nonneg`, `FiniteElement.MixedCEM.coarseQ1Basis_le_one`,
  `FiniteElement.MixedCEM.sum_coarseQ1Basis_eq_one`: partition-of-unity bounds on
  $[0, L_1] \times [0, L_2]$.
* `FiniteElement.MixedCEM.pouGradSq`, `FiniteElement.MixedCEM.pouGradSq_eq_of_mem_Ioo`,
  `FiniteElement.MixedCEM.pouGradSqCellAvg`,
  `FiniteElement.MixedCEM.setIntegral_pouGradSq_eq_cellArea_mul_pouGradSqCellAvg`: squared
  gradient sum and exact cellwise average.
* `FiniteElement.MixedCEM.quadMid_le_quadCellAvg`,
  `FiniteElement.MixedCEM.pouGradSqMid_le_pouGradSqCellAvg`: midpoint-Jensen lower bound for the
  cellwise average gradient squared.
* `FiniteElement.MixedCEM.coarseWidth_sq_inv_le_pouGradSqCellAvg`,
  `FiniteElement.MixedCEM.two_div_coarseMeshSize_sq_le_pouGradSqCellAvg`,
  `FiniteElement.MixedCEM.pouGradSqCellAvg_le_four_div_coarseMinWidth_sq`,
  `FiniteElement.MixedCEM.auxWeight`, `FiniteElement.MixedCEM.auxWeight_pos`,
  `FiniteElement.MixedCEM.two_div_coarseMeshSize_sq_mul_le_auxWeight`,
  `FiniteElement.MixedCEM.auxWeight_le_four_div_coarseMinWidth_sq_mul`: uniform two-sided
  coarse-mesh enclosures for `pouGradSqCellAvg` and `auxWeight`.
-/

public section

noncomputable section

namespace FiniteElement.MixedCEM

open MeasureTheory Set

private def hat1D {N : ℕ} (X : Fin (N + 1) → ℝ) (ν : Fin (N + 1)) (x : ℝ) : ℝ :=
  let prev : Fin (N + 1) := ⟨ν.1 - 1, by omega⟩
  let next : Fin (N + 1) := ⟨min (ν.1 + 1) N, by omega⟩
  if x = X ν then 1
  else if x < X ν then
    if X prev < x then (x - X prev) / (X ν - X prev) else 0
  else
    if x < X next then (X next - x) / (X next - X ν) else 0

private lemma hat1D_nonneg {N : ℕ} (X : Fin (N + 1) → ℝ)
    (ν : Fin (N + 1)) (x : ℝ) : 0 ≤ hat1D X ν x := by
  dsimp [hat1D]
  split_ifs <;>
    first | exact zero_le_one | exact le_rfl | exact div_nonneg (by linarith) (by linarith)

private lemma hat1D_le_one {N : ℕ} (X : Fin (N + 1) → ℝ)
    (ν : Fin (N + 1)) (x : ℝ) : hat1D X ν x ≤ 1 := by
  dsimp [hat1D]
  split_ifs <;> first | exact le_rfl | exact zero_le_one |
    exact div_le_one_of_le₀ (by linarith) (by linarith)

private lemma hat1D_node {N : ℕ} {X : Fin (N + 1) → ℝ} (hX : StrictMono X)
    (ν r : Fin (N + 1)) : hat1D X ν (X r) = if ν = r then 1 else 0 := by
  dsimp [hat1D]
  by_cases hνr : ν = r
  · subst hνr; simp
  · have hne : X r ≠ X ν := fun h ↦ hνr (hX.injective h).symm
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hνr]
    split_ifs with heq hlt hprev hnext
    · exact absurd heq hne
    · have hrν : r < ν := hX.lt_iff_lt.1 hlt
      have hle : X r ≤ X ⟨ν.1 - 1, by omega⟩ := hX.monotone (Fin.le_def.2 (by dsimp; omega))
      linarith
    · rfl
    · have hνr' : ν < r := hX.lt_iff_lt.1 (lt_of_le_of_ne (not_lt.1 hlt) hne.symm)
      have hle : X ⟨min (ν.1 + 1) N, by omega⟩ ≤ X r :=
        hX.monotone (Fin.le_def.2 (by dsimp; have := r.2; omega))
      linarith
    · rfl

private lemma hat1D_of_mem_Icc {N : ℕ} {X : Fin (N + 1) → ℝ} (hX : StrictMono X)
    (I : Fin N) {x : ℝ} (hx : x ∈ Icc (X I.castSucc) (X I.succ)) (ν : Fin (N + 1)) :
    hat1D X ν x =
      if ν = I.castSucc then (X I.succ - x) / (X I.succ - X I.castSucc)
      else if ν = I.succ then (x - X I.castSucc) / (X I.succ - X I.castSucc)
      else 0 := by
  have hI : X I.castSucc < X I.succ := hX (Fin.castSucc_lt_succ (i := I))
  have hw : X I.succ - X I.castSucc ≠ 0 := sub_ne_zero.2 hI.ne'
  have hne : I.castSucc ≠ I.succ := (Fin.castSucc_lt_succ (i := I)).ne
  rcases eq_or_lt_of_le hx.1 with rfl | hx1
  · rw [hat1D_node hX]
    by_cases h1 : ν = I.castSucc
    · subst h1; simp [div_self hw]
    · by_cases h2 : ν = I.succ
      · subst h2; simp [hne.symm]
      · simp [h1, h2]
  · rcases eq_or_lt_of_le hx.2 with rfl | hx2
    · rw [hat1D_node hX]
      by_cases h1 : ν = I.castSucc
      · subst h1; simp [hne]
      · by_cases h2 : ν = I.succ
        · subst h2; simp [h1, div_self hw]
        · simp [h1, h2]
    · by_cases hν0 : ν = I.castSucc
      · subst hν0
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        dsimp [hat1D]
        have hnext_eq : (⟨min (I.1 + 1) N, by omega⟩ : Fin (N + 1)) = I.succ := by
          ext; dsimp; have := I.2; omega
        simp only [hnext_eq]
        split_ifs <;> first | rfl | linarith
      · by_cases hν1 : ν = I.succ
        · subst hν1
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hν0,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          dsimp [hat1D]
          have hprev_eq : (⟨I.1, by omega⟩ : Fin (N + 1)) = I.castSucc := by ext; simp
          simp only [hprev_eq]
          split_ifs <;> first | rfl | linarith
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hν0,
            ite_eq_right_iff.mpr fun h ↦ absurd h hν1]
          dsimp [hat1D]
          rcases lt_trichotomy ν.1 I.1 with hlt | heq | hgt
          · have hXν : X ν < X I.castSucc := hX (Fin.lt_def.2 hlt)
            have hle : X ⟨min (ν.1 + 1) N, by omega⟩ ≤ X I.castSucc :=
              hX.monotone (Fin.le_def.2 (by dsimp; have := I.2; omega))
            split_ifs <;> first | rfl | linarith
          · exact absurd (Fin.ext heq) hν0
          · have hgt' : I.1 + 1 < ν.1 := by
              have : ν.1 ≠ I.1 + 1 := fun h ↦ hν1 (Fin.ext h)
              omega
            have hXν : X I.succ < X ν := hX (Fin.lt_def.2 hgt')
            have hle : X I.succ ≤ X ⟨ν.1 - 1, by omega⟩ :=
              hX.monotone (Fin.le_def.2 (by dsimp; omega))
            split_ifs <;> first | rfl | linarith

private lemma sum_hat1D_eq_one_of_mem_Icc_cell {N : ℕ} {X : Fin (N + 1) → ℝ}
    (hX : StrictMono X) (I : Fin N) {x : ℝ} (hx : x ∈ Icc (X I.castSucc) (X I.succ)) :
    ∑ ν : Fin (N + 1), hat1D X ν x = 1 := by
  have hI : X I.castSucc < X I.succ := hX (Fin.castSucc_lt_succ (i := I))
  have hw : X I.succ - X I.castSucc ≠ 0 := sub_ne_zero.2 hI.ne'
  have hne : I.castSucc ≠ I.succ := (Fin.castSucc_lt_succ (i := I)).ne
  have hcongr : ∀ ν : Fin (N + 1), hat1D X ν x =
      (if ν = I.castSucc then (X I.succ - x) / (X I.succ - X I.castSucc) else 0) +
      (if ν = I.succ then (x - X I.castSucc) / (X I.succ - X I.castSucc) else 0) := fun ν ↦ by
    rw [hat1D_of_mem_Icc hX I hx ν]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hne
    · ring
    · ring
    · ring
  simp_rw [hcongr, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  field_simp; ring

private lemma exists_mem_Icc_cell {N : ℕ} (hN : 0 < N) {X : Fin (N + 1) → ℝ}
    {x : ℝ} (hx : x ∈ Icc (X 0) (X (Fin.last N))) :
    ∃ I : Fin N, x ∈ Icc (X I.castSucc) (X I.succ) := by
  let S := Finset.univ.filter (fun I : Fin N ↦ X I.castSucc ≤ x)
  have h0_mem : (⟨0, hN⟩ : Fin N) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have hc : (⟨0, hN⟩ : Fin N).castSucc = 0 := by ext; simp
    rw [hc]; exact hx.1
  let I := S.max' ⟨⟨0, hN⟩, h0_mem⟩
  refine ⟨I, (Finset.mem_filter.1 (S.max'_mem _)).2, ?_⟩
  by_cases hlast : I.1 + 1 = N
  · have hs : I.succ = Fin.last N := by ext; simp [hlast]
    rw [hs]; exact hx.2
  · have hlt : I.1 + 1 < N := by omega
    let I' : Fin N := ⟨I.1 + 1, hlt⟩
    have hnot : I' ∉ S := fun hm ↦ by
      have hle : I' ≤ I := S.le_max' I' hm
      simp only [Fin.le_def, I'] at hle; omega
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
    have heq : I'.castSucc = I.succ := by ext; simp [I']
    rw [heq] at hnot; exact hnot.le

private lemma deriv_hat1D_of_mem_Ioo {N : ℕ} {X : Fin (N + 1) → ℝ} (hX : StrictMono X)
    (I : Fin N) {x : ℝ} (hx : x ∈ Ioo (X I.castSucc) (X I.succ)) (ν : Fin (N + 1)) :
    deriv (hat1D X ν) x =
      if ν = I.castSucc then -1 / (X I.succ - X I.castSucc)
      else if ν = I.succ then 1 / (X I.succ - X I.castSucc)
      else 0 := by
  let g : ℝ → ℝ :=
    if ν = I.castSucc then fun s ↦ (X I.succ - s) / (X I.succ - X I.castSucc)
    else if ν = I.succ then fun s ↦ (s - X I.castSucc) / (X I.succ - X I.castSucc)
    else fun _ ↦ 0
  have hev : hat1D X ν =ᶠ[nhds x] g := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with s hs
    rw [hat1D_of_mem_Icc hX I ⟨hs.1.le, hs.2.le⟩ ν]
    dsimp [g]; split_ifs <;> rfl
  rw [hev.deriv_eq]
  dsimp [g]
  split_ifs with h1 h2
  · have hd : HasDerivAt (fun s : ℝ ↦ (-(X I.succ - X I.castSucc)⁻¹) * s +
        X I.succ * (X I.succ - X I.castSucc)⁻¹) (-1 / (X I.succ - X I.castSucc)) x := by
      have hm : HasDerivAt (fun s : ℝ ↦ (-(X I.succ - X I.castSucc)⁻¹) * s)
          (-1 / (X I.succ - X I.castSucc)) x := by
        convert (hasDerivAt_id' x).const_mul (-(X I.succ - X I.castSucc)⁻¹) using 1; ring
      exact hm.add_const (X I.succ * (X I.succ - X I.castSucc)⁻¹)
    have heq : (fun s : ℝ ↦ (X I.succ - s) / (X I.succ - X I.castSucc)) =
        (fun s : ℝ ↦ (-(X I.succ - X I.castSucc)⁻¹) * s +
          X I.succ * (X I.succ - X I.castSucc)⁻¹) := by ext s; ring
    rw [heq, hd.deriv]
  · have hd : HasDerivAt (fun s : ℝ ↦ (X I.succ - X I.castSucc)⁻¹ * s +
        (-X I.castSucc) * (X I.succ - X I.castSucc)⁻¹) (1 / (X I.succ - X I.castSucc)) x := by
      have hm : HasDerivAt (fun s : ℝ ↦ (X I.succ - X I.castSucc)⁻¹ * s)
          (1 / (X I.succ - X I.castSucc)) x := by
        convert (hasDerivAt_id' x).const_mul (X I.succ - X I.castSucc)⁻¹ using 1; ring
      exact hm.add_const ((-X I.castSucc) * (X I.succ - X I.castSucc)⁻¹)
    have heq : (fun s : ℝ ↦ (s - X I.castSucc) / (X I.succ - X I.castSucc)) =
        (fun s : ℝ ↦ (X I.succ - X I.castSucc)⁻¹ * s +
          (-X I.castSucc) * (X I.succ - X I.castSucc)⁻¹) := by ext s; ring
    rw [heq, hd.deriv]
  · exact deriv_const x (0 : ℝ)

/-- Horizontal 1D coarse piecewise-affine nodal hat function $\varphi_{1,\nu}$ on
`[0, G.length1]`. -/
def coarseHat1 (G : NestedGrid2D) (ν : Fin (G.coarseN1 + 1)) (x : ℝ) : ℝ :=
  hat1D G.coarseNode1 ν x

/-- Vertical 1D coarse piecewise-affine nodal hat function $\varphi_{2,\mu}$ on
`[0, G.length2]`. -/
def coarseHat2 (G : NestedGrid2D) (μ : Fin (G.coarseN2 + 1)) (y : ℝ) : ℝ :=
  hat1D G.coarseNode2 μ y

lemma coarseHat1_nonneg (G : NestedGrid2D) (ν : Fin (G.coarseN1 + 1)) (x : ℝ) :
    0 ≤ coarseHat1 G ν x := hat1D_nonneg G.coarseNode1 ν x

lemma coarseHat1_le_one (G : NestedGrid2D) (ν : Fin (G.coarseN1 + 1)) (x : ℝ) :
    coarseHat1 G ν x ≤ 1 := hat1D_le_one G.coarseNode1 ν x

@[simp] lemma coarseHat1_coarseNode1 (G : NestedGrid2D) (ν r : Fin (G.coarseN1 + 1)) :
    coarseHat1 G ν (G.coarseNode1 r) = if ν = r then 1 else 0 :=
  hat1D_node G.coarseNode1_strictMono ν r

lemma sum_coarseHat1_eq_one (G : NestedGrid2D) {x : ℝ} (hx : x ∈ Icc 0 G.length1) :
    ∑ ν : Fin (G.coarseN1 + 1), coarseHat1 G ν x = 1 := by
  have hx' : x ∈ Icc (G.coarseNode1 0) (G.coarseNode1 (Fin.last G.coarseN1)) := by
    rwa [G.coarseNode1_zero, G.coarseNode1_last]
  obtain ⟨I, hI⟩ := exists_mem_Icc_cell G.coarseN1_pos hx'
  exact sum_hat1D_eq_one_of_mem_Icc_cell G.coarseNode1_strictMono I hI

lemma coarseHat2_nonneg (G : NestedGrid2D) (μ : Fin (G.coarseN2 + 1)) (y : ℝ) :
    0 ≤ coarseHat2 G μ y := hat1D_nonneg G.coarseNode2 μ y

lemma coarseHat2_le_one (G : NestedGrid2D) (μ : Fin (G.coarseN2 + 1)) (y : ℝ) :
    coarseHat2 G μ y ≤ 1 := hat1D_le_one G.coarseNode2 μ y

@[simp] lemma coarseHat2_coarseNode2 (G : NestedGrid2D) (μ r : Fin (G.coarseN2 + 1)) :
    coarseHat2 G μ (G.coarseNode2 r) = if μ = r then 1 else 0 :=
  hat1D_node G.coarseNode2_strictMono μ r

lemma sum_coarseHat2_eq_one (G : NestedGrid2D) {y : ℝ} (hy : y ∈ Icc 0 G.length2) :
    ∑ μ : Fin (G.coarseN2 + 1), coarseHat2 G μ y = 1 := by
  have hy' : y ∈ Icc (G.coarseNode2 0) (G.coarseNode2 (Fin.last G.coarseN2)) := by
    rwa [G.coarseNode2_zero, G.coarseNode2_last]
  obtain ⟨J, hJ⟩ := exists_mem_Icc_cell G.coarseN2_pos hy'
  exact sum_hat1D_eq_one_of_mem_Icc_cell G.coarseNode2_strictMono J hJ

/-- Coarse bilinear ($Q_1$) nodal basis function
$\chi_{\nu,\mu}(x, y) = \varphi_{1,\nu}(x)\,\varphi_{2,\mu}(y)$. -/
def coarseQ1Basis (G : NestedGrid2D) (ν : Fin (G.coarseN1 + 1)) (μ : Fin (G.coarseN2 + 1))
    (x y : ℝ) : ℝ :=
  coarseHat1 G ν x * coarseHat2 G μ y

@[simp, grind =] lemma coarseQ1Basis_apply (G : NestedGrid2D) (ν : Fin (G.coarseN1 + 1))
    (μ : Fin (G.coarseN2 + 1)) (x y : ℝ) :
    coarseQ1Basis G ν μ x y = coarseHat1 G ν x * coarseHat2 G μ y := by rfl

/-- Nonnegativity $0 \le \chi_{\nu,\mu}(x, y)$ of the coarse $Q_1$ basis. -/
theorem coarseQ1Basis_nonneg (G : NestedGrid2D) (ν : Fin (G.coarseN1 + 1))
    (μ : Fin (G.coarseN2 + 1)) (x y : ℝ) :
    0 ≤ coarseQ1Basis G ν μ x y :=
  mul_nonneg (coarseHat1_nonneg G ν x) (coarseHat2_nonneg G μ y)

/-- Upper bound $\chi_{\nu,\mu}(x, y) \le 1$ of the coarse $Q_1$ basis. -/
theorem coarseQ1Basis_le_one (G : NestedGrid2D) (ν : Fin (G.coarseN1 + 1))
    (μ : Fin (G.coarseN2 + 1)) (x y : ℝ) :
    coarseQ1Basis G ν μ x y ≤ 1 := by
  calc coarseHat1 G ν x * coarseHat2 G μ y
    _ ≤ 1 * 1 := mul_le_mul (coarseHat1_le_one G ν x) (coarseHat2_le_one G μ y)
          (coarseHat2_nonneg G μ y) zero_le_one
    _ = 1 := mul_one 1

/-- Partition-of-unity identity $\sum_\nu \sum_\mu \chi_{\nu,\mu}(x, y) = 1$ on
`[0, G.length1] × [0, G.length2]`. -/
theorem sum_coarseQ1Basis_eq_one (G : NestedGrid2D) {x y : ℝ}
    (hx : x ∈ Icc 0 G.length1) (hy : y ∈ Icc 0 G.length2) :
    ∑ ν : Fin (G.coarseN1 + 1), ∑ μ : Fin (G.coarseN2 + 1), coarseQ1Basis G ν μ x y = 1 := by
  simp_rw [coarseQ1Basis_apply, ← Finset.mul_sum, sum_coarseHat2_eq_one G hy, mul_one,
    sum_coarseHat1_eq_one G hx]

/-- Pointwise squared gradient sum $\sum_{\nu,\mu} |\nabla \chi_{\nu,\mu}(x, y)|^2$ of the coarse
bilinear partition of unity. -/
def pouGradSq (G : NestedGrid2D) (x y : ℝ) : ℝ :=
  ∑ ν : Fin (G.coarseN1 + 1), ∑ μ : Fin (G.coarseN2 + 1),
    (deriv (fun s ↦ coarseQ1Basis G ν μ s y) x ^ 2 +
      deriv (fun t ↦ coarseQ1Basis G ν μ x t) y ^ 2)

private lemma sum_deriv_hat1D_sq_of_mem_Ioo {N : ℕ} {X : Fin (N + 1) → ℝ} (hX : StrictMono X)
    (I : Fin N) {x : ℝ} (hx : x ∈ Ioo (X I.castSucc) (X I.succ)) :
    ∑ ν : Fin (N + 1), deriv (hat1D X ν) x ^ 2 = 2 / (X I.succ - X I.castSucc) ^ 2 := by
  have hne : I.castSucc ≠ I.succ := (Fin.castSucc_lt_succ (i := I)).ne
  have hc : ∀ ν : Fin (N + 1), deriv (hat1D X ν) x ^ 2 =
      (if ν = I.castSucc then (-1 / (X I.succ - X I.castSucc)) ^ 2 else 0) +
      (if ν = I.succ then (1 / (X I.succ - X I.castSucc)) ^ 2 else 0) := fun ν ↦ by
    rw [deriv_hat1D_of_mem_Ioo hX I hx ν]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hne
    · ring
    · ring
    · ring
  simp_rw [hc, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  have hw : X I.succ - X I.castSucc ≠ 0 :=
    sub_ne_zero.2 (hX (Fin.castSucc_lt_succ (i := I))).ne'
  field_simp; ring

private lemma sum_hat1D_sq_of_mem_Icc {N : ℕ} {X : Fin (N + 1) → ℝ} (hX : StrictMono X)
    (I : Fin N) {x : ℝ} (hx : x ∈ Icc (X I.castSucc) (X I.succ)) :
    ∑ ν : Fin (N + 1), hat1D X ν x ^ 2 =
      ((x - X I.castSucc) / (X I.succ - X I.castSucc)) ^ 2 +
        (1 - (x - X I.castSucc) / (X I.succ - X I.castSucc)) ^ 2 := by
  have hne : I.castSucc ≠ I.succ := (Fin.castSucc_lt_succ (i := I)).ne
  have hw : X I.succ - X I.castSucc ≠ 0 :=
    sub_ne_zero.2 (hX (Fin.castSucc_lt_succ (i := I))).ne'
  have hc : ∀ ν : Fin (N + 1), hat1D X ν x ^ 2 =
      (if ν = I.castSucc then ((X I.succ - x) / (X I.succ - X I.castSucc)) ^ 2 else 0) +
      (if ν = I.succ then ((x - X I.castSucc) / (X I.succ - X I.castSucc)) ^ 2 else 0) :=
    fun ν ↦ by
      rw [hat1D_of_mem_Icc hX I hx ν]
      split_ifs with h1 h2
      · exact absurd (h1.symm.trans h2) hne
      · ring
      · ring
      · ring
  simp_rw [hc, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  have hsub : (X I.succ - x) / (X I.succ - X I.castSucc) =
      1 - (x - X I.castSucc) / (X I.succ - X I.castSucc) := by field_simp; ring
  rw [hsub]; ring

/-- On the interior of coarse block `K_{I,J}`, the squared gradient sum of the coarse $Q_1$
partition of unity equals
$2 H_{1,I}^{-2}(\hat{y}^2 + (1 - \hat{y})^2) + 2 H_{2,J}^{-2}(\hat{x}^2 + (1 - \hat{x})^2)$. -/
theorem pouGradSq_eq_of_mem_Ioo (G : NestedGrid2D) (I : Fin G.coarseN1) (J : Fin G.coarseN2)
    {x y : ℝ} (hx : x ∈ Ioo (G.coarseNode1 I.castSucc) (G.coarseNode1 I.succ))
    (hy : y ∈ Ioo (G.coarseNode2 J.castSucc) (G.coarseNode2 J.succ)) :
    pouGradSq G x y =
      2 / G.coarseWidth1 I ^ 2 *
        (((y - G.coarseNode2 J.castSucc) / G.coarseWidth2 J) ^ 2 +
          (1 - (y - G.coarseNode2 J.castSucc) / G.coarseWidth2 J) ^ 2) +
      2 / G.coarseWidth2 J ^ 2 *
        (((x - G.coarseNode1 I.castSucc) / G.coarseWidth1 I) ^ 2 +
          (1 - (x - G.coarseNode1 I.castSucc) / G.coarseWidth1 I) ^ 2) := by
  have hW1 : G.coarseNode1 I.succ - G.coarseNode1 I.castSucc = G.coarseWidth1 I := by
    linarith [G.coarseNode1_succ I]
  have hW2 : G.coarseNode2 J.succ - G.coarseNode2 J.castSucc = G.coarseWidth2 J := by
    linarith [G.coarseNode2_succ J]
  have hdx (ν : Fin (G.coarseN1 + 1)) (μ : Fin (G.coarseN2 + 1)) :
      deriv (fun s ↦ coarseQ1Basis G ν μ s y) x =
        deriv (coarseHat1 G ν) x * coarseHat2 G μ y := by
    simp only [coarseQ1Basis_apply]; exact deriv_mul_const_field (coarseHat2 G μ y)
  have hdy (ν : Fin (G.coarseN1 + 1)) (μ : Fin (G.coarseN2 + 1)) :
      deriv (fun t ↦ coarseQ1Basis G ν μ x t) y =
        coarseHat1 G ν x * deriv (coarseHat2 G μ) y := by
    simp only [coarseQ1Basis_apply]; exact deriv_const_mul_field (coarseHat1 G ν x)
  have hd1 := sum_deriv_hat1D_sq_of_mem_Ioo G.coarseNode1_strictMono I hx
  have hd2 := sum_deriv_hat1D_sq_of_mem_Ioo G.coarseNode2_strictMono J hy
  have hv1 := sum_hat1D_sq_of_mem_Icc G.coarseNode1_strictMono I ⟨hx.1.le, hx.2.le⟩
  have hv2 := sum_hat1D_sq_of_mem_Icc G.coarseNode2_strictMono J ⟨hy.1.le, hy.2.le⟩
  change ∑ ν : Fin (G.coarseN1 + 1), deriv (coarseHat1 G ν) x ^ 2 = _ at hd1
  change ∑ μ : Fin (G.coarseN2 + 1), deriv (coarseHat2 G μ) y ^ 2 = _ at hd2
  change ∑ ν : Fin (G.coarseN1 + 1), coarseHat1 G ν x ^ 2 = _ at hv1
  change ∑ μ : Fin (G.coarseN2 + 1), coarseHat2 G μ y ^ 2 = _ at hv2
  rw [pouGradSq]
  simp_rw [hdx, hdy, mul_pow, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    hd1, hd2, hv1, hv2, hW1, hW2]
  ring

/-- Coarse column index `⟨i.1 / G.subN1, _⟩` containing fine column `i`. -/
def NestedGrid2D.coarseColOfFine (G : NestedGrid2D) (i : Fin G.fineN1) : Fin G.coarseN1 :=
  ⟨i.1 / G.subN1, (Nat.div_lt_iff_lt_mul G.subN1_pos).2 i.2⟩

@[simp, grind =] lemma NestedGrid2D.coarseColOfFine_val (G : NestedGrid2D) (i : Fin G.fineN1) :
    (G.coarseColOfFine i).1 = i.1 / G.subN1 := by rfl

/-- Coarse row index `⟨j.1 / G.subN2, _⟩` containing fine row `j`. -/
def NestedGrid2D.coarseRowOfFine (G : NestedGrid2D) (j : Fin G.fineN2) : Fin G.coarseN2 :=
  ⟨j.1 / G.subN2, (Nat.div_lt_iff_lt_mul G.subN2_pos).2 j.2⟩

@[simp, grind =] lemma NestedGrid2D.coarseRowOfFine_val (G : NestedGrid2D) (j : Fin G.fineN2) :
    (G.coarseRowOfFine j).1 = j.1 / G.subN2 := by rfl

lemma NestedGrid2D.mem_coarseRect_cells_iff (G : NestedGrid2D) (I : Fin G.coarseN1)
    (J : Fin G.coarseN2) (i : Fin G.fineN1) (j : Fin G.fineN2) :
    (i, j) ∈ (G.coarseRect I J).cells ↔
      G.coarseColOfFine i = I ∧ G.coarseRowOfFine j = J := by
  simp only [FineSubRect.mem_cells_iff, NestedGrid2D.coarseRect_i0, NestedGrid2D.coarseRect_i1,
    NestedGrid2D.coarseRect_j0, NestedGrid2D.coarseRect_j1, NestedGrid2D.coarseColOfFine,
    NestedGrid2D.coarseRowOfFine, Fin.ext_iff]
  constructor
  · rintro ⟨hi0, hi1, hj0, hj1⟩
    have h1 := (Nat.le_div_iff_mul_le G.subN1_pos).2 hi0
    have h2 := (Nat.div_lt_iff_lt_mul G.subN1_pos).2 hi1
    have h3 := (Nat.le_div_iff_mul_le G.subN2_pos).2 hj0
    have h4 := (Nat.div_lt_iff_lt_mul G.subN2_pos).2 hj1
    omega
  · rintro ⟨hI, hJ⟩
    rw [← hI, ← hJ]
    refine ⟨Nat.div_mul_le_self _ _, ?_, Nat.div_mul_le_self _ _, ?_⟩
    · have := Nat.mod_lt i.1 G.subN1_pos; have := Nat.div_add_mod i.1 G.subN1; nlinarith
    · have := Nat.mod_lt j.1 G.subN2_pos; have := Nat.div_add_mod j.1 G.subN2; nlinarith

lemma NestedGrid2D.mem_coarseRect_coarseOfFine (G : NestedGrid2D) (i : Fin G.fineN1)
    (j : Fin G.fineN2) :
    (i, j) ∈ (G.coarseRect (G.coarseColOfFine i) (G.coarseRowOfFine j)).cells :=
  (G.mem_coarseRect_cells_iff _ _ i j).2 ⟨rfl, rfl⟩

lemma NestedGrid2D.mem_coarseRect_fineIdx (G : NestedGrid2D) (I : Fin G.coarseN1)
    (J : Fin G.coarseN2) (k : Fin G.subN1) (l : Fin G.subN2) :
    (G.fineColIdx I k, G.fineRowIdx J l) ∈ (G.coarseRect I J).cells := by
  rw [FineSubRect.mem_cells_iff, G.coarseRect_i0, G.coarseRect_i1, G.coarseRect_j0,
    G.coarseRect_j1]
  dsimp only
  rw [G.fineColIdx_val, G.fineRowIdx_val]
  have hk := k.2; have hl := l.2
  refine ⟨by omega, by nlinarith, by omega, by nlinarith⟩

private lemma fineNode1_bounds_of_mem_coarseRect {G : NestedGrid2D} {I : Fin G.coarseN1}
    {J : Fin G.coarseN2} {i : Fin G.fineN1} {j : Fin G.fineN2}
    (hij : (i, j) ∈ (G.coarseRect I J).cells) :
    G.coarseNode1 I.castSucc ≤ G.fineNode1 i.castSucc ∧
      G.fineNode1 i.castSucc < G.fineNode1 i.succ ∧
      G.fineNode1 i.succ ≤ G.coarseNode1 I.succ := by
  obtain ⟨hi0, hi1, _, _⟩ := FineSubRect.mem_cells_iff.1 hij
  dsimp only at hi0 hi1
  rw [G.coarseRect_i0] at hi0; rw [G.coarseRect_i1] at hi1
  refine ⟨?_, G.fineNode1_strictMono (Fin.castSucc_lt_succ (i := i)), ?_⟩
  · rw [G.coarseNode1_eq_fineNode1 I.castSucc]
    exact G.fineNode1_strictMono.monotone (Fin.le_def.2 hi0)
  · rw [G.coarseNode1_eq_fineNode1 I.succ]
    exact G.fineNode1_strictMono.monotone (Fin.le_def.2 (by dsimp; omega))

private lemma fineNode2_bounds_of_mem_coarseRect {G : NestedGrid2D} {I : Fin G.coarseN1}
    {J : Fin G.coarseN2} {i : Fin G.fineN1} {j : Fin G.fineN2}
    (hij : (i, j) ∈ (G.coarseRect I J).cells) :
    G.coarseNode2 J.castSucc ≤ G.fineNode2 j.castSucc ∧
      G.fineNode2 j.castSucc < G.fineNode2 j.succ ∧
      G.fineNode2 j.succ ≤ G.coarseNode2 J.succ := by
  obtain ⟨_, _, hj0, hj1⟩ := FineSubRect.mem_cells_iff.1 hij
  dsimp only at hj0 hj1
  rw [G.coarseRect_j0] at hj0; rw [G.coarseRect_j1] at hj1
  refine ⟨?_, G.fineNode2_strictMono (Fin.castSucc_lt_succ (i := j)), ?_⟩
  · rw [G.coarseNode2_eq_fineNode2 J.castSucc]
    exact G.fineNode2_strictMono.monotone (Fin.le_def.2 hj0)
  · rw [G.coarseNode2_eq_fineNode2 J.succ]
    exact G.fineNode2_strictMono.monotone (Fin.le_def.2 (by dsimp; omega))

/-- Exact cellwise integral average of $\sum_{\nu,\mu} |\nabla \chi_{\nu,\mu}|^2$ over fine cell
`(i, j)`. -/
def pouGradSqCellAvg (G : NestedGrid2D) (i : Fin G.fineN1) (j : Fin G.fineN2) : ℝ :=
  let I := G.coarseColOfFine i
  let J := G.coarseRowOfFine j
  let ξ₀ := (G.fineNode1 i.castSucc - G.coarseNode1 I.castSucc) / G.coarseWidth1 I
  let ξ₁ := (G.fineNode1 i.succ - G.coarseNode1 I.castSucc) / G.coarseWidth1 I
  let η₀ := (G.fineNode2 j.castSucc - G.coarseNode2 J.castSucc) / G.coarseWidth2 J
  let η₁ := (G.fineNode2 j.succ - G.coarseNode2 J.castSucc) / G.coarseWidth2 J
  2 / G.coarseWidth1 I ^ 2 *
    ((η₀ ^ 2 + η₀ * η₁ + η₁ ^ 2) / 3 +
      ((1 - η₀) ^ 2 + (1 - η₀) * (1 - η₁) + (1 - η₁) ^ 2) / 3) +
  2 / G.coarseWidth2 J ^ 2 *
    ((ξ₀ ^ 2 + ξ₀ * ξ₁ + ξ₁ ^ 2) / 3 +
      ((1 - ξ₀) ^ 2 + (1 - ξ₀) * (1 - ξ₁) + (1 - ξ₁) ^ 2) / 3)

lemma pouGradSqCellAvg_eq_of_mem_coarseRect {G : NestedGrid2D} {I : Fin G.coarseN1}
    {J : Fin G.coarseN2} {i : Fin G.fineN1} {j : Fin G.fineN2}
    (hij : (i, j) ∈ (G.coarseRect I J).cells) :
    let ξ₀ := (G.fineNode1 i.castSucc - G.coarseNode1 I.castSucc) / G.coarseWidth1 I
    let ξ₁ := (G.fineNode1 i.succ - G.coarseNode1 I.castSucc) / G.coarseWidth1 I
    let η₀ := (G.fineNode2 j.castSucc - G.coarseNode2 J.castSucc) / G.coarseWidth2 J
    let η₁ := (G.fineNode2 j.succ - G.coarseNode2 J.castSucc) / G.coarseWidth2 J
    pouGradSqCellAvg G i j =
      2 / G.coarseWidth1 I ^ 2 *
        ((η₀ ^ 2 + η₀ * η₁ + η₁ ^ 2) / 3 +
          ((1 - η₀) ^ 2 + (1 - η₀) * (1 - η₁) + (1 - η₁) ^ 2) / 3) +
      2 / G.coarseWidth2 J ^ 2 *
        ((ξ₀ ^ 2 + ξ₀ * ξ₁ + ξ₁ ^ 2) / 3 +
          ((1 - ξ₀) ^ 2 + (1 - ξ₀) * (1 - ξ₁) + (1 - ξ₁) ^ 2) / 3) := by
  obtain ⟨rfl, rfl⟩ := (G.mem_coarseRect_cells_iff I J i j).1 hij
  rfl

/-- Exact 1D midpoint-to-average Jensen identity: the quadratic cell average exceeds its midpoint
evaluation by $(b - a)^2 / 6 \ge 0$. -/
theorem quadMid_le_quadCellAvg (a b : ℝ) :
    ((2 * ((a + b) / 2) - 1) ^ 2 + 1) / 2 ≤
      (a ^ 2 + a * b + b ^ 2) / 3 +
        ((1 - a) ^ 2 + (1 - a) * (1 - b) + (1 - b) ^ 2) / 3 := by
  have hdiff :
      ((a ^ 2 + a * b + b ^ 2) / 3 +
        ((1 - a) ^ 2 + (1 - a) * (1 - b) + (1 - b) ^ 2) / 3) -
      (((2 * ((a + b) / 2) - 1) ^ 2 + 1) / 2) = (b - a) ^ 2 / 6 := by ring
  nlinarith [sq_nonneg (b - a)]

private lemma half_le_quadCellAvg (a b : ℝ) :
    1 / 2 ≤ (a ^ 2 + a * b + b ^ 2) / 3 +
      ((1 - a) ^ 2 + (1 - a) * (1 - b) + (1 - b) ^ 2) / 3 := by
  refine le_trans ?_ (quadMid_le_quadCellAvg a b)
  nlinarith [sq_nonneg (2 * ((a + b) / 2) - 1)]

private lemma quadCellAvg_le_one {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (a ^ 2 + a * b + b ^ 2) / 3 +
      ((1 - a) ^ 2 + (1 - a) * (1 - b) + (1 - b) ^ 2) / 3 ≤ 1 := by
  have hid : 1 - ((a ^ 2 + a * b + b ^ 2) / 3 +
      ((1 - a) ^ 2 + (1 - a) * (1 - b) + (1 - b) ^ 2) / 3) =
      (2 * a * (1 - a) + 2 * b * (1 - b) + a * (1 - b) + b * (1 - a)) / 3 := by ring
  nlinarith [mul_nonneg ha0 (sub_nonneg.2 ha1), mul_nonneg hb0 (sub_nonneg.2 hb1),
    mul_nonneg ha0 (sub_nonneg.2 hb1), mul_nonneg hb0 (sub_nonneg.2 ha1)]

/-- Midpoint-Jensen inequality: the squared gradient sum `pouGradSq` at the barycenter of fine
cell `(i, j)` is bounded above by the exact cellwise average `pouGradSqCellAvg G i j`. -/
theorem pouGradSqMid_le_pouGradSqCellAvg (G : NestedGrid2D) (i : Fin G.fineN1)
    (j : Fin G.fineN2) :
    pouGradSq G ((G.fineNode1 i.castSucc + G.fineNode1 i.succ) / 2)
      ((G.fineNode2 j.castSucc + G.fineNode2 j.succ) / 2) ≤ pouGradSqCellAvg G i j := by
  let I := G.coarseColOfFine i
  let J := G.coarseRowOfFine j
  have hij := G.mem_coarseRect_coarseOfFine i j
  obtain ⟨hx0, hxlt, hx1⟩ := fineNode1_bounds_of_mem_coarseRect hij
  obtain ⟨hy0, hylt, hy1⟩ := fineNode2_bounds_of_mem_coarseRect hij
  have hx_mem : (G.fineNode1 i.castSucc + G.fineNode1 i.succ) / 2 ∈
      Ioo (G.coarseNode1 I.castSucc) (G.coarseNode1 I.succ) := ⟨by linarith, by linarith⟩
  have hy_mem : (G.fineNode2 j.castSucc + G.fineNode2 j.succ) / 2 ∈
      Ioo (G.coarseNode2 J.castSucc) (G.coarseNode2 J.succ) := ⟨by linarith, by linarith⟩
  rw [pouGradSq_eq_of_mem_Ioo G I J hx_mem hy_mem, pouGradSqCellAvg_eq_of_mem_coarseRect hij]
  let ξ₀ := (G.fineNode1 i.castSucc - G.coarseNode1 I.castSucc) / G.coarseWidth1 I
  let ξ₁ := (G.fineNode1 i.succ - G.coarseNode1 I.castSucc) / G.coarseWidth1 I
  let η₀ := (G.fineNode2 j.castSucc - G.coarseNode2 J.castSucc) / G.coarseWidth2 J
  let η₁ := (G.fineNode2 j.succ - G.coarseNode2 J.castSucc) / G.coarseWidth2 J
  have hξm : ((G.fineNode1 i.castSucc + G.fineNode1 i.succ) / 2 - G.coarseNode1 I.castSucc) /
      G.coarseWidth1 I = (ξ₀ + ξ₁) / 2 := by dsimp [ξ₀, ξ₁]; ring
  have hηm : ((G.fineNode2 j.castSucc + G.fineNode2 j.succ) / 2 - G.coarseNode2 J.castSucc) /
      G.coarseWidth2 J = (η₀ + η₁) / 2 := by dsimp [η₀, η₁]; ring
  rw [hξm, hηm]
  have hid (a b : ℝ) : ((a + b) / 2) ^ 2 + (1 - (a + b) / 2) ^ 2 =
      ((2 * ((a + b) / 2) - 1) ^ 2 + 1) / 2 := by ring
  rw [hid η₀ η₁, hid ξ₀ ξ₁]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (quadMid_le_quadCellAvg η₀ η₁) (by positivity))
    (mul_le_mul_of_nonneg_left (quadMid_le_quadCellAvg ξ₀ ξ₁) (by positivity))

private lemma setIntegral_Ioo_quad_norm (X H a b : ℝ) (hH : 0 < H) (hab : a < b) :
    ∫ t in Ioo a b, (((t - X) / H) ^ 2 + (1 - (t - X) / H) ^ 2) =
      (b - a) * ((((a - X) / H) ^ 2 + ((a - X) / H) * ((b - X) / H) + ((b - X) / H) ^ 2) / 3 +
        ((1 - (a - X) / H) ^ 2 + (1 - (a - X) / H) * (1 - (b - X) / H) +
          (1 - (b - X) / H) ^ 2) / 3) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  have hne : H ≠ 0 := hH.ne'
  let c₀ : ℝ := 1 + 2 * X / H + 2 * X ^ 2 / H ^ 2
  let c₁ : ℝ := -(2 / H + 4 * X / H ^ 2)
  let c₂ : ℝ := 2 / H ^ 2
  have hid (t : ℝ) : ((t - X) / H) ^ 2 + (1 - (t - X) / H) ^ 2 =
      c₀ + c₁ * t + c₂ * t ^ 2 := by
    dsimp [c₀, c₁, c₂]; field_simp; ring
  simp_rw [hid]
  let F : ℝ → ℝ := fun t ↦ c₀ * t + c₁ / 2 * t ^ 2 + c₂ / 3 * t ^ 3
  have hderiv (t : ℝ) (_ : t ∈ uIcc a b) :
      HasDerivAt F (c₀ + c₁ * t + c₂ * t ^ 2) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ c₀ * s) c₀ t := by
      simpa using (hasDerivAt_id t).const_mul c₀
    have h2 : HasDerivAt (fun s : ℝ ↦ c₁ / 2 * s ^ 2) (c₁ * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul (c₁ / 2) using 1; ring
    have h3 : HasDerivAt (fun s : ℝ ↦ c₂ / 3 * s ^ 3) (c₂ * t ^ 2) t := by
      convert (hasDerivAt_pow 3 t).const_mul (c₂ / 3) using 1; ring
    exact (h1.add h2).add h3
  have hcont : Continuous (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)]
  dsimp [F, c₀, c₁, c₂]
  field_simp; ring

/-- The iterated integral of `pouGradSq G` over open fine cell `(i, j)` equals
`G.cellArea i j * pouGradSqCellAvg G i j`. -/
theorem setIntegral_pouGradSq_eq_cellArea_mul_pouGradSqCellAvg (G : NestedGrid2D)
    (i : Fin G.fineN1) (j : Fin G.fineN2) :
    (∫ x in Ioo (G.fineNode1 i.castSucc) (G.fineNode1 i.succ),
      ∫ y in Ioo (G.fineNode2 j.castSucc) (G.fineNode2 j.succ), pouGradSq G x y) =
      G.cellArea i j * pouGradSqCellAvg G i j := by
  let I := G.coarseColOfFine i
  let J := G.coarseRowOfFine j
  have hij := G.mem_coarseRect_coarseOfFine i j
  obtain ⟨hx0, hxlt, hx1⟩ := fineNode1_bounds_of_mem_coarseRect hij
  obtain ⟨hy0, hylt, hy1⟩ := fineNode2_bounds_of_mem_coarseRect hij
  set a₁ := G.fineNode1 i.castSucc; set b₁ := G.fineNode1 i.succ
  set a₂ := G.fineNode2 j.castSucc; set b₂ := G.fineNode2 j.succ
  have hw1 : G.fineWidth1 i = b₁ - a₁ := by linarith [G.fineNode1_succ i]
  have hw2 : G.fineWidth2 j = b₂ - a₂ := by linarith [G.fineNode2_succ j]
  let gx : ℝ → ℝ := fun x ↦ 2 / G.coarseWidth2 J ^ 2 *
    (((x - G.coarseNode1 I.castSucc) / G.coarseWidth1 I) ^ 2 +
      (1 - (x - G.coarseNode1 I.castSucc) / G.coarseWidth1 I) ^ 2)
  let gy : ℝ → ℝ := fun y ↦ 2 / G.coarseWidth1 I ^ 2 *
    (((y - G.coarseNode2 J.castSucc) / G.coarseWidth2 J) ^ 2 +
      (1 - (y - G.coarseNode2 J.castSucc) / G.coarseWidth2 J) ^ 2)
  have hcongr_x : EqOn (fun x ↦ ∫ y in Ioo a₂ b₂, pouGradSq G x y)
      (fun x ↦ (∫ y in Ioo a₂ b₂, gy y) + (b₂ - a₂) * gx x) (Ioo a₁ b₁) := by
    intro x hx
    dsimp only
    have hxI : x ∈ Ioo (G.coarseNode1 I.castSucc) (G.coarseNode1 I.succ) :=
      ⟨lt_of_le_of_lt hx0 hx.1, lt_of_lt_of_le hx.2 hx1⟩
    have hcongr_y : EqOn (fun y ↦ pouGradSq G x y) (fun y ↦ gy y + gx x) (Ioo a₂ b₂) := by
      intro y hy
      have hyJ : y ∈ Ioo (G.coarseNode2 J.castSucc) (G.coarseNode2 J.succ) :=
        ⟨lt_of_le_of_lt hy0 hy.1, lt_of_lt_of_le hy.2 hy1⟩
      exact pouGradSq_eq_of_mem_Ioo G I J hxI hyJ
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr_y]
    have hcy : Continuous gy := by dsimp [gy]; fun_prop
    have hint_gy : IntegrableOn gy (Ioo a₂ b₂) volume :=
      (hcy.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hint_c : IntegrableOn (fun _ : ℝ ↦ gx x) (Ioo a₂ b₂) volume :=
      (continuous_const.continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioo_subset_Icc_self
    rw [integral_add hint_gy hint_c, MeasureTheory.setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo_of_le hylt.le]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr_x]
  have hcx : Continuous (fun x ↦ (b₂ - a₂) * gx x) := by dsimp [gx]; fun_prop
  have hint_c : IntegrableOn (fun _ : ℝ ↦ ∫ y in Ioo a₂ b₂, gy y) (Ioo a₁ b₁) volume :=
    (continuous_const.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have hint_gx : IntegrableOn (fun x ↦ (b₂ - a₂) * gx x) (Ioo a₁ b₁) volume :=
    (hcx.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  rw [integral_add hint_c hint_gx, MeasureTheory.setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioo_of_le hxlt.le]
  dsimp [gx, gy]
  rw [integral_const_mul, integral_const_mul, integral_const_mul,
    setIntegral_Ioo_quad_norm _ _ a₂ b₂ (G.coarseWidth2_pos J) hylt,
    setIntegral_Ioo_quad_norm _ _ a₁ b₁ (G.coarseWidth1_pos I) hxlt,
    pouGradSqCellAvg_eq_of_mem_coarseRect hij, G.cellArea_def, hw1, hw2]
  ring

/-- Coarse-block inverse-width bounds
$H_{1,I}^{-2} + H_{2,J}^{-2} \le \mathrm{pouGradSqCellAvg} \le 2(H_{1,I}^{-2} + H_{2,J}^{-2})$
for `(i, j) ∈ (G.coarseRect I J).cells`. -/
theorem coarseWidth_sq_inv_le_pouGradSqCellAvg {G : NestedGrid2D} {I : Fin G.coarseN1}
    {J : Fin G.coarseN2} {i : Fin G.fineN1} {j : Fin G.fineN2}
    (hij : (i, j) ∈ (G.coarseRect I J).cells) :
    1 / G.coarseWidth1 I ^ 2 + 1 / G.coarseWidth2 J ^ 2 ≤ pouGradSqCellAvg G i j ∧
      pouGradSqCellAvg G i j ≤ 2 * (1 / G.coarseWidth1 I ^ 2 + 1 / G.coarseWidth2 J ^ 2) := by
  rw [pouGradSqCellAvg_eq_of_mem_coarseRect hij]
  obtain ⟨hx0, hxlt, hx1⟩ := fineNode1_bounds_of_mem_coarseRect hij
  obtain ⟨hy0, hylt, hy1⟩ := fineNode2_bounds_of_mem_coarseRect hij
  have hW1 : G.coarseNode1 I.succ - G.coarseNode1 I.castSucc = G.coarseWidth1 I := by
    linarith [G.coarseNode1_succ I]
  have hW2 : G.coarseNode2 J.succ - G.coarseNode2 J.castSucc = G.coarseWidth2 J := by
    linarith [G.coarseNode2_succ J]
  let ξ₀ := (G.fineNode1 i.castSucc - G.coarseNode1 I.castSucc) / G.coarseWidth1 I
  let ξ₁ := (G.fineNode1 i.succ - G.coarseNode1 I.castSucc) / G.coarseWidth1 I
  let η₀ := (G.fineNode2 j.castSucc - G.coarseNode2 J.castSucc) / G.coarseWidth2 J
  let η₁ := (G.fineNode2 j.succ - G.coarseNode2 J.castSucc) / G.coarseWidth2 J
  have hξ0 : 0 ≤ ξ₀ := div_nonneg (by linarith) (G.coarseWidth1_pos I).le
  have hξ1 : ξ₁ ≤ 1 := div_le_one_of_le₀ (by linarith) (G.coarseWidth1_pos I).le
  have hξ01 : ξ₀ ≤ ξ₁ := div_le_div_of_nonneg_right (by linarith) (G.coarseWidth1_pos I).le
  have hη0 : 0 ≤ η₀ := div_nonneg (by linarith) (G.coarseWidth2_pos J).le
  have hη1 : η₁ ≤ 1 := div_le_one_of_le₀ (by linarith) (G.coarseWidth2_pos J).le
  have hη01 : η₀ ≤ η₁ := div_le_div_of_nonneg_right (by linarith) (G.coarseWidth2_pos J).le
  have hlo_η := half_le_quadCellAvg η₀ η₁
  have hlo_ξ := half_le_quadCellAvg ξ₀ ξ₁
  have hhi_η := quadCellAvg_le_one hη0 (hη01.trans hη1) (hη0.trans hη01) hη1
  have hhi_ξ := quadCellAvg_le_one hξ0 (hξ01.trans hξ1) (hξ0.trans hξ01) hξ1
  have hc1 : 0 ≤ 2 / G.coarseWidth1 I ^ 2 := by positivity
  have hc2 : 0 ≤ 2 / G.coarseWidth2 J ^ 2 := by positivity
  constructor
  · calc 1 / G.coarseWidth1 I ^ 2 + 1 / G.coarseWidth2 J ^ 2
      _ = 2 / G.coarseWidth1 I ^ 2 * (1 / 2) + 2 / G.coarseWidth2 J ^ 2 * (1 / 2) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hlo_η hc1)
            (mul_le_mul_of_nonneg_left hlo_ξ hc2)
  · calc _
      _ ≤ 2 / G.coarseWidth1 I ^ 2 * 1 + 2 / G.coarseWidth2 J ^ 2 * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hhi_η hc1)
            (mul_le_mul_of_nonneg_left hhi_ξ hc2)
      _ = 2 * (1 / G.coarseWidth1 I ^ 2 + 1 / G.coarseWidth2 J ^ 2) := by ring

/-- Uniform coarse-mesh lower bound $2 H^{-2} \le \mathrm{pouGradSqCellAvg}$. -/
theorem two_div_coarseMeshSize_sq_le_pouGradSqCellAvg (G : NestedGrid2D) (i : Fin G.fineN1)
    (j : Fin G.fineN2) :
    2 / G.coarseMeshSize ^ 2 ≤ pouGradSqCellAvg G i j := by
  have hlo := (coarseWidth_sq_inv_le_pouGradSqCellAvg (G.mem_coarseRect_coarseOfFine i j)).1
  have h1 : 1 / G.coarseMeshSize ^ 2 ≤ 1 / G.coarseWidth1 (G.coarseColOfFine i) ^ 2 :=
    one_div_le_one_div_of_le (pow_pos (G.coarseWidth1_pos _) 2)
      (pow_le_pow_left₀ (G.coarseWidth1_pos _).le (G.coarseWidth1_le_coarseMeshSize _) 2)
  have h2 : 1 / G.coarseMeshSize ^ 2 ≤ 1 / G.coarseWidth2 (G.coarseRowOfFine j) ^ 2 :=
    one_div_le_one_div_of_le (pow_pos (G.coarseWidth2_pos _) 2)
      (pow_le_pow_left₀ (G.coarseWidth2_pos _).le (G.coarseWidth2_le_coarseMeshSize _) 2)
  have hsum : 2 / G.coarseMeshSize ^ 2 =
      1 / G.coarseMeshSize ^ 2 + 1 / G.coarseMeshSize ^ 2 := by ring
  linarith

/-- Uniform coarse-mesh upper bound $\mathrm{pouGradSqCellAvg} \le 4 H_{\min}^{-2}$. -/
theorem pouGradSqCellAvg_le_four_div_coarseMinWidth_sq (G : NestedGrid2D) (i : Fin G.fineN1)
    (j : Fin G.fineN2) :
    pouGradSqCellAvg G i j ≤ 4 / G.coarseMinWidth ^ 2 := by
  have hhi := (coarseWidth_sq_inv_le_pouGradSqCellAvg (G.mem_coarseRect_coarseOfFine i j)).2
  have h1 : 1 / G.coarseWidth1 (G.coarseColOfFine i) ^ 2 ≤ 1 / G.coarseMinWidth ^ 2 :=
    one_div_le_one_div_of_le (pow_pos G.coarseMinWidth_pos 2)
      (pow_le_pow_left₀ G.coarseMinWidth_pos.le (G.coarseMinWidth_le_coarseWidth1 _) 2)
  have h2 : 1 / G.coarseWidth2 (G.coarseRowOfFine j) ^ 2 ≤ 1 / G.coarseMinWidth ^ 2 :=
    one_div_le_one_div_of_le (pow_pos G.coarseMinWidth_pos 2)
      (pow_le_pow_left₀ G.coarseMinWidth_pos.le (G.coarseMinWidth_le_coarseWidth2 _) 2)
  have hsum : 4 / G.coarseMinWidth ^ 2 =
      2 * (1 / G.coarseMinWidth ^ 2 + 1 / G.coarseMinWidth ^ 2) := by ring
  linarith

/-- Strict positivity of `pouGradSqCellAvg G i j`. -/
theorem pouGradSqCellAvg_pos (G : NestedGrid2D) (i : Fin G.fineN1) (j : Fin G.fineN2) :
    0 < pouGradSqCellAvg G i j :=
  lt_of_lt_of_le (div_pos zero_lt_two (pow_pos G.coarseMeshSize_pos 2))
    (two_div_coarseMeshSize_sq_le_pouGradSqCellAvg G i j)

/-- Fine-cellwise auxiliary permeability weight $\tilde{\kappa}_h = \kappa \cdot
\mathrm{pouGradSqCellAvg}$. -/
def auxWeight (G : NestedGrid2D) (κ : P0Space G.fineN1 G.fineN2) : P0Space G.fineN1 G.fineN2 :=
  fun i j ↦ κ i j * pouGradSqCellAvg G i j

lemma auxWeight_def (G : NestedGrid2D) (κ : P0Space G.fineN1 G.fineN2) :
    auxWeight G κ = fun i j ↦ κ i j * pouGradSqCellAvg G i j := by rfl

@[simp, grind =] lemma auxWeight_apply (G : NestedGrid2D) (κ : P0Space G.fineN1 G.fineN2)
    (i : Fin G.fineN1) (j : Fin G.fineN2) :
    auxWeight G κ i j = κ i j * pouGradSqCellAvg G i j := by rfl

/-- Strict positivity of `auxWeight G κ` when `κ > 0`. -/
theorem auxWeight_pos (G : NestedGrid2D) {κ : P0Space G.fineN1 G.fineN2}
    (hκ : ∀ i j, 0 < κ i j) (i : Fin G.fineN1) (j : Fin G.fineN2) :
    0 < auxWeight G κ i j :=
  mul_pos (hκ i j) (pouGradSqCellAvg_pos G i j)

/-- Lower enclosure $2 H^{-2} \kappa_{i,j} \le \tilde{\kappa}_{h,i,j}$. -/
theorem two_div_coarseMeshSize_sq_mul_le_auxWeight (G : NestedGrid2D)
    {κ : P0Space G.fineN1 G.fineN2} {i : Fin G.fineN1} {j : Fin G.fineN2} (hκ : 0 ≤ κ i j) :
    2 / G.coarseMeshSize ^ 2 * κ i j ≤ auxWeight G κ i j := by
  rw [auxWeight_apply, mul_comm (κ i j)]
  exact mul_le_mul_of_nonneg_right (two_div_coarseMeshSize_sq_le_pouGradSqCellAvg G i j) hκ

/-- Upper enclosure $\tilde{\kappa}_{h,i,j} \le 4 H_{\min}^{-2} \kappa_{i,j}$. -/
theorem auxWeight_le_four_div_coarseMinWidth_sq_mul (G : NestedGrid2D)
    {κ : P0Space G.fineN1 G.fineN2} {i : Fin G.fineN1} {j : Fin G.fineN2} (hκ : 0 ≤ κ i j) :
    auxWeight G κ i j ≤ 4 / G.coarseMinWidth ^ 2 * κ i j := by
  rw [auxWeight_apply, mul_comm (κ i j)]
  exact mul_le_mul_of_nonneg_right (pouGradSqCellAvg_le_four_div_coarseMinWidth_sq G i j) hκ

end FiniteElement.MixedCEM
