/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteVolume.TPFA.CartesianGrid

/-!
# Two-Level Nested 2D Cartesian Grids and Oversampled Coarse Patches

Develops two-level nested 2D rectangular partitions (`FiniteElement.MixedCEM.NestedGrid2D`) in
which an $N_1 \times N_2$ coarse grid is refined blockwise into $m_1 \times m_2$ fine subcells of
arbitrary strictly positive widths, together with grid-aligned rectangular fine-cell sub-patches
(`FineSubRect`), coarse blocks (`coarseRect`), and $\ell$-layer oversampled coarse patches
(`patchRect`). All declarations are proved under standard Lean axioms.

## Main declarations

* `FiniteElement.MixedCEM.NestedGrid2D`, `NestedGrid2D.toFineCartesianGrid`,
  `NestedGrid2D.toCoarseCartesianGrid`: two-scale 2D Cartesian grid specification and canonical
  realizations as `PaperLib.NumericalAnalysis.TPFA.CartesianGrid 2`.
* `FiniteElement.MixedCEM.NestedGrid2D.coarseNode1_eq_fineNode1`,
  `FiniteElement.MixedCEM.NestedGrid2D.coarseNode2_eq_fineNode2`: exact node nestedness of the
  coarse partition inside the fine partition.
* `FiniteElement.MixedCEM.NestedGrid2D.coarseMeshSize`, `NestedGrid2D.coarseMinWidth`,
  `NestedGrid2D.fineMeshSize`, `NestedGrid2D.fineMinWidth`: mesh-width extrema and bounds.
* `FiniteElement.MixedCEM.FineSubRect`, `NestedGrid2D.fullRect`, `NestedGrid2D.coarseRect`,
  `NestedGrid2D.patchRect`: rectangular cell patches, coarse blocks, and $\ell$-layer oversampled
  patches with monotonicity and partition properties.
-/

public section

noncomputable section

open Set

namespace FiniteElement.MixedCEM

/-! ### 1. Two-Level Nested 2D Cartesian Grids -/

/-- Two-level nested 2D rectangular partition with $N_1 \times N_2$ coarse cells, each subdivided
into $m_1 \times m_2$ fine subcells of arbitrary positive widths. -/
structure NestedGrid2D where
  /-- Number of coarse subdivisions along axis 0 (`N₁ ≥ 1`). -/
  coarseN1 : ℕ
  /-- Positivity of `coarseN1`. -/
  coarseN1_pos : 0 < coarseN1
  /-- Number of coarse subdivisions along axis 1 (`N₂ ≥ 1`). -/
  coarseN2 : ℕ
  /-- Positivity of `coarseN2`. -/
  coarseN2_pos : 0 < coarseN2
  /-- Fine subdivisions per coarse cell along axis 0 (`m₁ ≥ 1`). -/
  subN1 : ℕ
  /-- Positivity of `subN1`. -/
  subN1_pos : 0 < subN1
  /-- Fine subdivisions per coarse cell along axis 1 (`m₂ ≥ 1`). -/
  subN2 : ℕ
  /-- Positivity of `subN2`. -/
  subN2_pos : 0 < subN2
  /-- Fine cell widths along axis 0. -/
  fineWidth1 : Fin (coarseN1 * subN1) → ℝ
  /-- Strict positivity of `fineWidth1`. -/
  fineWidth1_pos : ∀ i, 0 < fineWidth1 i
  /-- Fine cell widths along axis 1. -/
  fineWidth2 : Fin (coarseN2 * subN2) → ℝ
  /-- Strict positivity of `fineWidth2`. -/
  fineWidth2_pos : ∀ j, 0 < fineWidth2 j
  /-- Boundary condition selector on the four outer sides of the rectangle. -/
  isDirichlet : Fin 2 → Bool → Bool

namespace NestedGrid2D

variable (G : NestedGrid2D)

/-- Total number of fine subdivisions along axis 0. -/
abbrev fineN1 : ℕ := G.coarseN1 * G.subN1

/-- Total number of fine subdivisions along axis 1. -/
abbrev fineN2 : ℕ := G.coarseN2 * G.subN2

/-- Positivity of `G.fineN1`. -/
lemma fineN1_pos : 0 < G.fineN1 := Nat.mul_pos G.coarseN1_pos G.subN1_pos

/-- Positivity of `G.fineN2`. -/
lemma fineN2_pos : 0 < G.fineN2 := Nat.mul_pos G.coarseN2_pos G.subN2_pos

/-- Nonemptiness of `Fin G.coarseN1`. -/
instance instNonemptyFinCoarseN1 : Nonempty (Fin G.coarseN1) := ⟨⟨0, G.coarseN1_pos⟩⟩

/-- Nonemptiness of `Fin G.coarseN2`. -/
instance instNonemptyFinCoarseN2 : Nonempty (Fin G.coarseN2) := ⟨⟨0, G.coarseN2_pos⟩⟩

/-- Nonemptiness of `Fin G.subN1`. -/
instance instNonemptyFinSubN1 : Nonempty (Fin G.subN1) := ⟨⟨0, G.subN1_pos⟩⟩

/-- Nonemptiness of `Fin G.subN2`. -/
instance instNonemptyFinSubN2 : Nonempty (Fin G.subN2) := ⟨⟨0, G.subN2_pos⟩⟩

/-- Nonemptiness of `Fin G.fineN1`. -/
instance instNonemptyFinFineN1 : Nonempty (Fin G.fineN1) := ⟨⟨0, G.fineN1_pos⟩⟩

/-- Nonemptiness of `Fin G.fineN2`. -/
instance instNonemptyFinFineN2 : Nonempty (Fin G.fineN2) := ⟨⟨0, G.fineN2_pos⟩⟩

/-- Fine-cell index inside coarse column `I` at local offset `k`. -/
def fineColIdx (I : Fin G.coarseN1) (k : Fin G.subN1) : Fin G.fineN1 :=
  ⟨I.1 * G.subN1 + k.1, by nlinarith [I.2, k.2]⟩

@[simp, grind =] lemma fineColIdx_val (I : Fin G.coarseN1) (k : Fin G.subN1) :
    (G.fineColIdx I k).1 = I.1 * G.subN1 + k.1 := by rfl

/-- Fine-cell index inside coarse row `J` at local offset `l`. -/
def fineRowIdx (J : Fin G.coarseN2) (l : Fin G.subN2) : Fin G.fineN2 :=
  ⟨J.1 * G.subN2 + l.1, by nlinarith [J.2, l.2]⟩

@[simp, grind =] lemma fineRowIdx_val (J : Fin G.coarseN2) (l : Fin G.subN2) :
    (G.fineRowIdx J l).1 = J.1 * G.subN2 + l.1 := by rfl

/-- Coarse cell width along axis 0 for coarse column `I`. -/
def coarseWidth1 (I : Fin G.coarseN1) : ℝ :=
  ∑ k : Fin G.subN1, G.fineWidth1 (G.fineColIdx I k)

lemma coarseWidth1_def (I : Fin G.coarseN1) :
    G.coarseWidth1 I = ∑ k : Fin G.subN1, G.fineWidth1 (G.fineColIdx I k) := by rfl

/-- Coarse cell width along axis 1 for coarse row `J`. -/
def coarseWidth2 (J : Fin G.coarseN2) : ℝ :=
  ∑ l : Fin G.subN2, G.fineWidth2 (G.fineRowIdx J l)

lemma coarseWidth2_def (J : Fin G.coarseN2) :
    G.coarseWidth2 J = ∑ l : Fin G.subN2, G.fineWidth2 (G.fineRowIdx J l) := by rfl

/-- Strict positivity of `coarseWidth1`. -/
lemma coarseWidth1_pos (I : Fin G.coarseN1) : 0 < G.coarseWidth1 I :=
  Finset.sum_pos (fun k _ ↦ G.fineWidth1_pos (G.fineColIdx I k)) Finset.univ_nonempty

/-- Strict positivity of `coarseWidth2`. -/
lemma coarseWidth2_pos (J : Fin G.coarseN2) : 0 < G.coarseWidth2 J :=
  Finset.sum_pos (fun l _ ↦ G.fineWidth2_pos (G.fineRowIdx J l)) Finset.univ_nonempty

/-- Fine-grid realization as a canonical `PaperLib.NumericalAnalysis.TPFA.CartesianGrid 2`. -/
def toFineCartesianGrid : PaperLib.NumericalAnalysis.TPFA.CartesianGrid 2 where
  dim_pos := by decide
  nCells k := if k = 0 then G.fineN1 else G.fineN2
  nCells_pos k := by fin_cases k <;> [exact G.fineN1_pos; exact G.fineN2_pos]
  width k i := match k with | ⟨0, _⟩ => G.fineWidth1 i | ⟨1, _⟩ => G.fineWidth2 i
  width_pos k i := by fin_cases k <;> [exact G.fineWidth1_pos i; exact G.fineWidth2_pos i]
  isDirichlet := G.isDirichlet

/-- Coarse-grid realization as a canonical `PaperLib.NumericalAnalysis.TPFA.CartesianGrid 2`. -/
def toCoarseCartesianGrid : PaperLib.NumericalAnalysis.TPFA.CartesianGrid 2 where
  dim_pos := by decide
  nCells k := if k = 0 then G.coarseN1 else G.coarseN2
  nCells_pos k := by fin_cases k <;> [exact G.coarseN1_pos; exact G.coarseN2_pos]
  width k i := match k with | ⟨0, _⟩ => G.coarseWidth1 i | ⟨1, _⟩ => G.coarseWidth2 i
  width_pos k i := by fin_cases k <;> [exact G.coarseWidth1_pos i; exact G.coarseWidth2_pos i]
  isDirichlet := G.isDirichlet

/-- Cumulative fine-grid x-node $x_i = \sum_{m < i} h_{1,m}$. -/
def fineNode1 (i : Fin (G.fineN1 + 1)) : ℝ :=
  ∑ m ∈ Finset.univ.filter (fun m : Fin G.fineN1 ↦ m.1 < i.1), G.fineWidth1 m

lemma fineNode1_def (i : Fin (G.fineN1 + 1)) :
    G.fineNode1 i =
      ∑ m ∈ Finset.univ.filter (fun m : Fin G.fineN1 ↦ m.1 < i.1), G.fineWidth1 m := by rfl

/-- Cumulative fine-grid y-node $y_j = \sum_{l < j} h_{2,l}$. -/
def fineNode2 (j : Fin (G.fineN2 + 1)) : ℝ :=
  ∑ l ∈ Finset.univ.filter (fun l : Fin G.fineN2 ↦ l.1 < j.1), G.fineWidth2 l

lemma fineNode2_def (j : Fin (G.fineN2 + 1)) :
    G.fineNode2 j =
      ∑ l ∈ Finset.univ.filter (fun l : Fin G.fineN2 ↦ l.1 < j.1), G.fineWidth2 l := by rfl

/-- Cumulative coarse-grid x-node $X_I = \sum_{M < I} H_{1,M}$. -/
def coarseNode1 (I : Fin (G.coarseN1 + 1)) : ℝ :=
  ∑ M ∈ Finset.univ.filter (fun M : Fin G.coarseN1 ↦ M.1 < I.1), G.coarseWidth1 M

lemma coarseNode1_def (I : Fin (G.coarseN1 + 1)) :
    G.coarseNode1 I =
      ∑ M ∈ Finset.univ.filter (fun M : Fin G.coarseN1 ↦ M.1 < I.1), G.coarseWidth1 M := by rfl

/-- Cumulative coarse-grid y-node $Y_J = \sum_{L < J} H_{2,L}$. -/
def coarseNode2 (J : Fin (G.coarseN2 + 1)) : ℝ :=
  ∑ L ∈ Finset.univ.filter (fun L : Fin G.coarseN2 ↦ L.1 < J.1), G.coarseWidth2 L

lemma coarseNode2_def (J : Fin (G.coarseN2 + 1)) :
    G.coarseNode2 J =
      ∑ L ∈ Finset.univ.filter (fun L : Fin G.coarseN2 ↦ L.1 < J.1), G.coarseWidth2 L := by rfl

@[simp, grind =] lemma fineNode1_zero : G.fineNode1 0 = 0 := by simp [fineNode1]

@[simp, grind =] lemma fineNode2_zero : G.fineNode2 0 = 0 := by simp [fineNode2]

lemma fineNode1_succ (i : Fin G.fineN1) :
    G.fineNode1 i.succ = G.fineNode1 i.castSucc + G.fineWidth1 i := by
  have hset : Finset.univ.filter (fun m : Fin G.fineN1 ↦ m.1 < i.1 + 1) =
      insert i (Finset.univ.filter (fun m : Fin G.fineN1 ↦ m.1 < i.1)) := by
    ext m; simp [le_iff_eq_or_lt, Fin.ext_iff]
  have hnot : i ∉ Finset.univ.filter (fun m : Fin G.fineN1 ↦ m.1 < i.1) := by simp
  simp only [fineNode1, Fin.val_succ, Fin.val_castSucc, hset, Finset.sum_insert hnot]; ring

lemma fineNode2_succ (j : Fin G.fineN2) :
    G.fineNode2 j.succ = G.fineNode2 j.castSucc + G.fineWidth2 j := by
  have hset : Finset.univ.filter (fun l : Fin G.fineN2 ↦ l.1 < j.1 + 1) =
      insert j (Finset.univ.filter (fun l : Fin G.fineN2 ↦ l.1 < j.1)) := by
    ext l; simp [le_iff_eq_or_lt, Fin.ext_iff]
  have hnot : j ∉ Finset.univ.filter (fun l : Fin G.fineN2 ↦ l.1 < j.1) := by simp
  simp only [fineNode2, Fin.val_succ, Fin.val_castSucc, hset, Finset.sum_insert hnot]; ring

lemma fineNode1_strictMono : StrictMono G.fineNode1 := by
  intro ⟨a, ha⟩ ⟨b, hb⟩ hab; change a < b at hab
  induction b with
  | zero => exact absurd hab (Nat.not_lt_zero _)
  | succ b ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hab with hlt | rfl
    · exact (ih (Nat.lt_of_succ_lt hb) hlt).trans (by
        simpa [Fin.castSucc, Fin.succ] using G.fineNode1_succ ⟨b, Nat.lt_of_succ_lt_succ hb⟩ ▸
          lt_add_of_pos_right _ (G.fineWidth1_pos ⟨b, Nat.lt_of_succ_lt_succ hb⟩))
    · simpa [Fin.castSucc, Fin.succ] using G.fineNode1_succ ⟨a, Nat.lt_of_succ_lt_succ hb⟩ ▸
        lt_add_of_pos_right _ (G.fineWidth1_pos ⟨a, Nat.lt_of_succ_lt_succ hb⟩)

lemma fineNode2_strictMono : StrictMono G.fineNode2 := by
  intro ⟨a, ha⟩ ⟨b, hb⟩ hab; change a < b at hab
  induction b with
  | zero => exact absurd hab (Nat.not_lt_zero _)
  | succ b ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hab with hlt | rfl
    · exact (ih (Nat.lt_of_succ_lt hb) hlt).trans (by
        simpa [Fin.castSucc, Fin.succ] using G.fineNode2_succ ⟨b, Nat.lt_of_succ_lt_succ hb⟩ ▸
          lt_add_of_pos_right _ (G.fineWidth2_pos ⟨b, Nat.lt_of_succ_lt_succ hb⟩))
    · simpa [Fin.castSucc, Fin.succ] using G.fineNode2_succ ⟨a, Nat.lt_of_succ_lt_succ hb⟩ ▸
        lt_add_of_pos_right _ (G.fineWidth2_pos ⟨a, Nat.lt_of_succ_lt_succ hb⟩)

/-- Nestedness: every coarse x-node coincides with a fine x-node. -/
theorem coarseNode1_eq_fineNode1 (I : Fin (G.coarseN1 + 1)) :
    G.coarseNode1 I = G.fineNode1 ⟨I.1 * G.subN1, by nlinarith [I.2, G.subN1_pos]⟩ := by
  classical
  have heq : (Finset.univ.filter (fun m : Fin G.fineN1 ↦ m.1 < I.1 * G.subN1)) =
      (Finset.univ.filter (fun M : Fin G.coarseN1 ↦ M.1 < I.1)).biUnion
        (fun M ↦ Finset.univ.image (G.fineColIdx M)) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_image, fineColIdx]
    constructor
    · intro hm
      refine ⟨⟨m.1 / G.subN1, (Nat.div_lt_iff_lt_mul G.subN1_pos).2 m.2⟩,
        (Nat.div_lt_iff_lt_mul G.subN1_pos).2 hm,
        ⟨m.1 % G.subN1, Nat.mod_lt _ G.subN1_pos⟩, Fin.ext ?_⟩
      dsimp; have := Nat.div_add_mod m.1 G.subN1; linarith
    · rintro ⟨M, hMI, k, rfl⟩; dsimp; nlinarith [hMI, k.2]
  rw [coarseNode1, fineNode1, heq, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun M _ ↦ ?_
    rw [coarseWidth1, Finset.sum_image]
    intro k₁ _ k₂ _ hk
    have hv := congrArg Fin.val hk
    dsimp [fineColIdx] at hv
    exact Fin.ext (by omega)
  · intro M₁ _ M₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro m h₁ h₂
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at h₁ h₂
    obtain ⟨k₁, hk₁⟩ := h₁; obtain ⟨k₂, hk₂⟩ := h₂
    have hv1 := congrArg Fin.val hk₁; have hv2 := congrArg Fin.val hk₂
    dsimp [fineColIdx] at hv1 hv2
    have hq : M₁.1 = M₂.1 := by
      have h1 : (G.subN1 * M₁.1 + k₁.1) / G.subN1 = (G.subN1 * M₂.1 + k₂.1) / G.subN1 := by
        rw [mul_comm G.subN1 M₁.1, mul_comm G.subN1 M₂.1, hv1, hv2]
      rwa [Nat.mul_add_div G.subN1_pos, Nat.mul_add_div G.subN1_pos,
        Nat.div_eq_of_lt k₁.2, Nat.div_eq_of_lt k₂.2, add_zero, add_zero] at h1
    exact hne (Fin.ext hq)

/-- Nestedness: every coarse y-node coincides with a fine y-node. -/
theorem coarseNode2_eq_fineNode2 (J : Fin (G.coarseN2 + 1)) :
    G.coarseNode2 J = G.fineNode2 ⟨J.1 * G.subN2, by nlinarith [J.2, G.subN2_pos]⟩ := by
  classical
  have heq : (Finset.univ.filter (fun l : Fin G.fineN2 ↦ l.1 < J.1 * G.subN2)) =
      (Finset.univ.filter (fun L : Fin G.coarseN2 ↦ L.1 < J.1)).biUnion
        (fun L ↦ Finset.univ.image (G.fineRowIdx L)) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_image, fineRowIdx]
    constructor
    · intro hl
      refine ⟨⟨l.1 / G.subN2, (Nat.div_lt_iff_lt_mul G.subN2_pos).2 l.2⟩,
        (Nat.div_lt_iff_lt_mul G.subN2_pos).2 hl,
        ⟨l.1 % G.subN2, Nat.mod_lt _ G.subN2_pos⟩, Fin.ext ?_⟩
      dsimp; have := Nat.div_add_mod l.1 G.subN2; linarith
    · rintro ⟨L, hLJ, k, rfl⟩; dsimp; nlinarith [hLJ, k.2]
  rw [coarseNode2, fineNode2, heq, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun L _ ↦ ?_
    rw [coarseWidth2, Finset.sum_image]
    intro k₁ _ k₂ _ hk
    have hv := congrArg Fin.val hk
    dsimp [fineRowIdx] at hv
    exact Fin.ext (by omega)
  · intro L₁ _ L₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro l h₁ h₂
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at h₁ h₂
    obtain ⟨k₁, hk₁⟩ := h₁; obtain ⟨k₂, hk₂⟩ := h₂
    have hv1 := congrArg Fin.val hk₁; have hv2 := congrArg Fin.val hk₂
    dsimp [fineRowIdx] at hv1 hv2
    have hq : L₁.1 = L₂.1 := by
      have h1 : (G.subN2 * L₁.1 + k₁.1) / G.subN2 = (G.subN2 * L₂.1 + k₂.1) / G.subN2 := by
        rw [mul_comm G.subN2 L₁.1, mul_comm G.subN2 L₂.1, hv1, hv2]
      rwa [Nat.mul_add_div G.subN2_pos, Nat.mul_add_div G.subN2_pos,
        Nat.div_eq_of_lt k₁.2, Nat.div_eq_of_lt k₂.2, add_zero, add_zero] at h1
    exact hne (Fin.ext hq)

@[simp, grind =] lemma coarseNode1_zero : G.coarseNode1 0 = 0 := by simp [coarseNode1]

@[simp, grind =] lemma coarseNode2_zero : G.coarseNode2 0 = 0 := by simp [coarseNode2]

lemma coarseNode1_succ (I : Fin G.coarseN1) :
    G.coarseNode1 I.succ = G.coarseNode1 I.castSucc + G.coarseWidth1 I := by
  have hset : Finset.univ.filter (fun M : Fin G.coarseN1 ↦ M.1 < I.1 + 1) =
      insert I (Finset.univ.filter (fun M : Fin G.coarseN1 ↦ M.1 < I.1)) := by
    ext M; simp [le_iff_eq_or_lt, Fin.ext_iff]
  have hnot : I ∉ Finset.univ.filter (fun M : Fin G.coarseN1 ↦ M.1 < I.1) := by simp
  simp only [coarseNode1, Fin.val_succ, Fin.val_castSucc, hset, Finset.sum_insert hnot]; ring

lemma coarseNode2_succ (J : Fin G.coarseN2) :
    G.coarseNode2 J.succ = G.coarseNode2 J.castSucc + G.coarseWidth2 J := by
  have hset : Finset.univ.filter (fun L : Fin G.coarseN2 ↦ L.1 < J.1 + 1) =
      insert J (Finset.univ.filter (fun L : Fin G.coarseN2 ↦ L.1 < J.1)) := by
    ext L; simp [le_iff_eq_or_lt, Fin.ext_iff]
  have hnot : J ∉ Finset.univ.filter (fun L : Fin G.coarseN2 ↦ L.1 < J.1) := by simp
  simp only [coarseNode2, Fin.val_succ, Fin.val_castSucc, hset, Finset.sum_insert hnot]; ring

lemma coarseNode1_strictMono : StrictMono G.coarseNode1 := by
  intro a b hab
  rw [G.coarseNode1_eq_fineNode1 a, G.coarseNode1_eq_fineNode1 b]
  exact G.fineNode1_strictMono (Nat.mul_lt_mul_of_pos_right hab G.subN1_pos)

lemma coarseNode2_strictMono : StrictMono G.coarseNode2 := by
  intro a b hab
  rw [G.coarseNode2_eq_fineNode2 a, G.coarseNode2_eq_fineNode2 b]
  exact G.fineNode2_strictMono (Nat.mul_lt_mul_of_pos_right hab G.subN2_pos)

/-- Total domain length along axis 0. -/
def length1 : ℝ := G.fineNode1 (Fin.last G.fineN1)

lemma length1_def : G.length1 = G.fineNode1 (Fin.last G.fineN1) := by rfl

/-- Total domain length along axis 1. -/
def length2 : ℝ := G.fineNode2 (Fin.last G.fineN2)

lemma length2_def : G.length2 = G.fineNode2 (Fin.last G.fineN2) := by rfl

@[simp, grind =] lemma fineNode1_last : G.fineNode1 (Fin.last G.fineN1) = G.length1 := by rfl

@[simp, grind =] lemma fineNode2_last : G.fineNode2 (Fin.last G.fineN2) = G.length2 := by rfl

@[simp, grind =] lemma coarseNode1_last : G.coarseNode1 (Fin.last G.coarseN1) = G.length1 :=
  G.coarseNode1_eq_fineNode1 (Fin.last G.coarseN1)

@[simp, grind =] lemma coarseNode2_last : G.coarseNode2 (Fin.last G.coarseN2) = G.length2 :=
  G.coarseNode2_eq_fineNode2 (Fin.last G.coarseN2)

lemma length1_pos : 0 < G.length1 :=
  G.fineNode1_zero ▸ G.fineNode1_strictMono (G.fineN1_pos : (0 : Fin (G.fineN1 + 1)) < Fin.last _)

lemma length2_pos : 0 < G.length2 :=
  G.fineNode2_zero ▸ G.fineNode2_strictMono (G.fineN2_pos : (0 : Fin (G.fineN2 + 1)) < Fin.last _)

lemma sum_coarseWidth1 : ∑ I : Fin G.coarseN1, G.coarseWidth1 I = G.length1 := by
  have h := G.coarseNode1_last
  rw [coarseNode1_def] at h
  simpa [Fin.last, fun I : Fin G.coarseN1 ↦ I.2] using h

lemma sum_coarseWidth2 : ∑ J : Fin G.coarseN2, G.coarseWidth2 J = G.length2 := by
  have h := G.coarseNode2_last
  rw [coarseNode2_def] at h
  simpa [Fin.last, fun J : Fin G.coarseN2 ↦ J.2] using h

lemma coarseWidth1_le_length1 (I : Fin G.coarseN1) : G.coarseWidth1 I ≤ G.length1 := by
  rw [← G.sum_coarseWidth1]
  exact Finset.single_le_sum (fun M _ ↦ (G.coarseWidth1_pos M).le) (Finset.mem_univ I)

lemma coarseWidth2_le_length2 (J : Fin G.coarseN2) : G.coarseWidth2 J ≤ G.length2 := by
  rw [← G.sum_coarseWidth2]
  exact Finset.single_le_sum (fun L _ ↦ (G.coarseWidth2_pos L).le) (Finset.mem_univ J)

/-- Area $|K^h_{i,j}| = h_{1,i} h_{2,j}$ of fine cell `(i, j)`. -/
def cellArea (i : Fin G.fineN1) (j : Fin G.fineN2) : ℝ := G.fineWidth1 i * G.fineWidth2 j

lemma cellArea_def (i : Fin G.fineN1) (j : Fin G.fineN2) :
    G.cellArea i j = G.fineWidth1 i * G.fineWidth2 j := by rfl

lemma cellArea_pos (i : Fin G.fineN1) (j : Fin G.fineN2) : 0 < G.cellArea i j :=
  mul_pos (G.fineWidth1_pos i) (G.fineWidth2_pos j)

/-- Fine-cell index inside `G.toFineCartesianGrid.CellIdx`. -/
def fineCellIdx (i : Fin G.fineN1) (j : Fin G.fineN2) : G.toFineCartesianGrid.CellIdx
  | ⟨0, _⟩ => i
  | ⟨1, _⟩ => j

/-- Open rectangle $(x_i, x_{i+1}) \times (y_j, y_{j+1}) \subset \mathbb{R}^2$. -/
def fineCellSet (i : Fin G.fineN1) (j : Fin G.fineN2) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Ioo (G.fineNode1 i.castSucc) (G.fineNode1 i.succ) ∧
    x 1 ∈ Ioo (G.fineNode2 j.castSucc) (G.fineNode2 j.succ)}

lemma fineCellSet_def (i : Fin G.fineN1) (j : Fin G.fineN2) :
    G.fineCellSet i j = {x | x 0 ∈ Ioo (G.fineNode1 i.castSucc) (G.fineNode1 i.succ) ∧
      x 1 ∈ Ioo (G.fineNode2 j.castSucc) (G.fineNode2 j.succ)} := by rfl

@[simp, grind =] lemma mem_fineCellSet_iff {i : Fin G.fineN1} {j : Fin G.fineN2}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ G.fineCellSet i j ↔ x 0 ∈ Ioo (G.fineNode1 i.castSucc) (G.fineNode1 i.succ) ∧
      x 1 ∈ Ioo (G.fineNode2 j.castSucc) (G.fineNode2 j.succ) := Iff.rfl

/-- Open domain $\Omega = (0, L_1) \times (0, L_2) \subset \mathbb{R}^2$. -/
def domain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Ioo (0 : ℝ) G.length1 ∧ x 1 ∈ Ioo (0 : ℝ) G.length2}

lemma domain_def :
    G.domain = {x | x 0 ∈ Ioo (0 : ℝ) G.length1 ∧ x 1 ∈ Ioo (0 : ℝ) G.length2} := by rfl

@[simp, grind =] lemma mem_domain_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ G.domain ↔ x 0 ∈ Ioo (0 : ℝ) G.length1 ∧ x 1 ∈ Ioo (0 : ℝ) G.length2 := Iff.rfl

/-- Maximum coarse mesh width $H = \max(\max_I H_{1,I}, \max_J H_{2,J})$. -/
def coarseMeshSize : ℝ :=
  max (Finset.univ.sup' Finset.univ_nonempty G.coarseWidth1)
    (Finset.univ.sup' Finset.univ_nonempty G.coarseWidth2)

/-- Minimum coarse mesh width $H_{\min} = \min(\min_I H_{1,I}, \min_J H_{2,J})$. -/
def coarseMinWidth : ℝ :=
  min (Finset.univ.inf' Finset.univ_nonempty G.coarseWidth1)
    (Finset.univ.inf' Finset.univ_nonempty G.coarseWidth2)

/-- Minimum fine mesh width $h_{\min} = \min(\min_i h_{1,i}, \min_j h_{2,j})$. -/
def fineMinWidth : ℝ :=
  min (Finset.univ.inf' Finset.univ_nonempty G.fineWidth1)
    (Finset.univ.inf' Finset.univ_nonempty G.fineWidth2)

/-- Maximum fine mesh width $h = \max(\max_i h_{1,i}, \max_j h_{2,j})$. -/
def fineMeshSize : ℝ :=
  max (Finset.univ.sup' Finset.univ_nonempty G.fineWidth1)
    (Finset.univ.sup' Finset.univ_nonempty G.fineWidth2)

lemma coarseWidth1_le_coarseMeshSize (I : Fin G.coarseN1) :
    G.coarseWidth1 I ≤ G.coarseMeshSize := by
  rw [coarseMeshSize]
  exact (Finset.le_sup' G.coarseWidth1 (Finset.mem_univ I)).trans (le_max_left _ _)

lemma coarseWidth2_le_coarseMeshSize (J : Fin G.coarseN2) :
    G.coarseWidth2 J ≤ G.coarseMeshSize := by
  rw [coarseMeshSize]
  exact (Finset.le_sup' G.coarseWidth2 (Finset.mem_univ J)).trans (le_max_right _ _)

lemma coarseMinWidth_le_coarseWidth1 (I : Fin G.coarseN1) :
    G.coarseMinWidth ≤ G.coarseWidth1 I := by
  rw [coarseMinWidth]
  exact (min_le_left _ _).trans (Finset.inf'_le G.coarseWidth1 (Finset.mem_univ I))

lemma coarseMinWidth_le_coarseWidth2 (J : Fin G.coarseN2) :
    G.coarseMinWidth ≤ G.coarseWidth2 J := by
  rw [coarseMinWidth]
  exact (min_le_right _ _).trans (Finset.inf'_le G.coarseWidth2 (Finset.mem_univ J))

lemma coarseMinWidth_pos : 0 < G.coarseMinWidth := by
  rw [coarseMinWidth]
  exact lt_min ((Finset.lt_inf'_iff Finset.univ_nonempty).2 fun _ _ ↦ G.coarseWidth1_pos _)
    ((Finset.lt_inf'_iff Finset.univ_nonempty).2 fun _ _ ↦ G.coarseWidth2_pos _)

lemma coarseMeshSize_pos : 0 < G.coarseMeshSize :=
  (G.coarseWidth1_pos ⟨0, G.coarseN1_pos⟩).trans_le (G.coarseWidth1_le_coarseMeshSize _)

/-- Minimum coarse width does not exceed maximum coarse mesh size. -/
theorem coarseMinWidth_le_coarseMeshSize : G.coarseMinWidth ≤ G.coarseMeshSize :=
  (G.coarseMinWidth_le_coarseWidth1 ⟨0, G.coarseN1_pos⟩).trans
    (G.coarseWidth1_le_coarseMeshSize _)

/-- Coarse mesh size does not exceed the maximum domain side length $\max(L_1, L_2)$. -/
theorem coarseMeshSize_le_max_length : G.coarseMeshSize ≤ max G.length1 G.length2 := by
  rw [coarseMeshSize]
  exact max_le_max
    ((Finset.sup'_le_iff Finset.univ_nonempty _).2 fun I _ ↦ G.coarseWidth1_le_length1 I)
    ((Finset.sup'_le_iff Finset.univ_nonempty _).2 fun J _ ↦ G.coarseWidth2_le_length2 J)

lemma fineMinWidth_le_width1 (i : Fin G.fineN1) : G.fineMinWidth ≤ G.fineWidth1 i := by
  rw [fineMinWidth]
  exact (min_le_left _ _).trans (Finset.inf'_le G.fineWidth1 (Finset.mem_univ i))

lemma fineMinWidth_le_width2 (j : Fin G.fineN2) : G.fineMinWidth ≤ G.fineWidth2 j := by
  rw [fineMinWidth]
  exact (min_le_right _ _).trans (Finset.inf'_le G.fineWidth2 (Finset.mem_univ j))

lemma fineMinWidth_pos : 0 < G.fineMinWidth := by
  rw [fineMinWidth]
  exact lt_min ((Finset.lt_inf'_iff Finset.univ_nonempty).2 fun _ _ ↦ G.fineWidth1_pos _)
    ((Finset.lt_inf'_iff Finset.univ_nonempty).2 fun _ _ ↦ G.fineWidth2_pos _)

/-- Every horizontal fine-cell width is bounded above by `G.fineMeshSize`. -/
theorem fineWidth1_le_fineMeshSize (i : Fin G.fineN1) : G.fineWidth1 i ≤ G.fineMeshSize := by
  rw [fineMeshSize]
  exact (Finset.le_sup' G.fineWidth1 (Finset.mem_univ i)).trans (le_max_left _ _)

/-- Every vertical fine-cell width is bounded above by `G.fineMeshSize`. -/
theorem fineWidth2_le_fineMeshSize (j : Fin G.fineN2) : G.fineWidth2 j ≤ G.fineMeshSize := by
  rw [fineMeshSize]
  exact (Finset.le_sup' G.fineWidth2 (Finset.mem_univ j)).trans (le_max_right _ _)

/-- Strict positivity of the maximum fine mesh width `G.fineMeshSize`. -/
theorem fineMeshSize_pos : 0 < G.fineMeshSize :=
  (G.fineWidth1_pos ⟨0, G.fineN1_pos⟩).trans_le (G.fineWidth1_le_fineMeshSize _)

lemma fineMinWidth_le_fineMeshSize : G.fineMinWidth ≤ G.fineMeshSize :=
  (G.fineMinWidth_le_width1 ⟨0, G.fineN1_pos⟩).trans (G.fineWidth1_le_fineMeshSize _)

/-- All fine cells in the grid. -/
def fullCells : Finset (Fin G.fineN1 × Fin G.fineN2) := Finset.univ

@[simp, grind =] lemma fullCells_eq_univ : G.fullCells = Finset.univ := by rfl

end NestedGrid2D

/-! ### 2. Rectangular Sub-Patches, Coarse Blocks, and Oversampled Patches -/

/-- Grid-aligned rectangular fine-cell patch `[i0, i1) × [j0, j1)` in `G`. -/
@[ext]
structure FineSubRect (G : NestedGrid2D) where
  /-- Lower x-cell index. -/
  i0 : ℕ
  /-- Upper exclusive x-cell index. -/
  i1 : ℕ
  /-- Lower y-cell index. -/
  j0 : ℕ
  /-- Upper exclusive y-cell index. -/
  j1 : ℕ
  /-- Nonempty x-range. -/
  hi0 : i0 < i1
  /-- Upper x-bound inside `G.fineN1`. -/
  hi1 : i1 ≤ G.fineN1
  /-- Nonempty y-range. -/
  hj0 : j0 < j1
  /-- Upper y-bound inside `G.fineN2`. -/
  hj1 : j1 ≤ G.fineN2

namespace FineSubRect

variable {G : NestedGrid2D}

/-- Fine cells contained in sub-rectangle `S`. -/
def cells (S : FineSubRect G) : Finset (Fin G.fineN1 × Fin G.fineN2) :=
  Finset.univ.filter fun p ↦ S.i0 ≤ p.1.1 ∧ p.1.1 < S.i1 ∧ S.j0 ≤ p.2.1 ∧ p.2.1 < S.j1

lemma cells_def (S : FineSubRect G) :
    S.cells =
      Finset.univ.filter fun p ↦ S.i0 ≤ p.1.1 ∧ p.1.1 < S.i1 ∧ S.j0 ≤ p.2.1 ∧ p.2.1 < S.j1 := by
  rfl

@[simp, grind =] lemma mem_cells_iff {S : FineSubRect G} {p : Fin G.fineN1 × Fin G.fineN2} :
    p ∈ S.cells ↔ S.i0 ≤ p.1.1 ∧ p.1.1 < S.i1 ∧ S.j0 ≤ p.2.1 ∧ p.2.1 < S.j1 := by
  simp [cells]

lemma cells_mono {S₁ S₂ : FineSubRect G}
    (hx0 : S₂.i0 ≤ S₁.i0) (hx1 : S₁.i1 ≤ S₂.i1) (hy0 : S₂.j0 ≤ S₁.j0) (hy1 : S₁.j1 ≤ S₂.j1) :
    S₁.cells ⊆ S₂.cells := by
  intro p hp
  simp only [mem_cells_iff] at hp ⊢
  omega

/-- Horizontal extent of sub-rectangle `S`. -/
def xWidth (S : FineSubRect G) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin G.fineN1 ↦ S.i0 ≤ i.1 ∧ i.1 < S.i1), G.fineWidth1 i

lemma xWidth_def (S : FineSubRect G) :
    S.xWidth =
      ∑ i ∈ Finset.univ.filter (fun i : Fin G.fineN1 ↦ S.i0 ≤ i.1 ∧ i.1 < S.i1),
        G.fineWidth1 i := by rfl

/-- Vertical extent of sub-rectangle `S`. -/
def yWidth (S : FineSubRect G) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin G.fineN2 ↦ S.j0 ≤ j.1 ∧ j.1 < S.j1), G.fineWidth2 j

lemma yWidth_def (S : FineSubRect G) :
    S.yWidth =
      ∑ j ∈ Finset.univ.filter (fun j : Fin G.fineN2 ↦ S.j0 ≤ j.1 ∧ j.1 < S.j1),
        G.fineWidth2 j := by rfl

lemma xWidth_pos (S : FineSubRect G) : 0 < S.xWidth :=
  Finset.sum_pos (fun i _ ↦ G.fineWidth1_pos i)
    ⟨⟨S.i0, lt_of_lt_of_le S.hi0 S.hi1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl, S.hi0⟩⟩

lemma yWidth_pos (S : FineSubRect G) : 0 < S.yWidth :=
  Finset.sum_pos (fun j _ ↦ G.fineWidth2_pos j)
    ⟨⟨S.j0, lt_of_lt_of_le S.hj0 S.hj1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl, S.hj0⟩⟩

/-- Euclidean diameter `√(xWidth² + yWidth²)` of sub-rectangle `S`. -/
def diam (S : FineSubRect G) : ℝ := Real.sqrt (S.xWidth ^ 2 + S.yWidth ^ 2)

lemma diam_def (S : FineSubRect G) : S.diam = Real.sqrt (S.xWidth ^ 2 + S.yWidth ^ 2) := by rfl

lemma diam_pos (S : FineSubRect G) : 0 < S.diam :=
  Real.sqrt_pos.2 (add_pos (sq_pos_of_pos S.xWidth_pos) (sq_pos_of_pos S.yWidth_pos))

end FineSubRect

namespace NestedGrid2D

variable (G : NestedGrid2D)

/-- Global rectangle covering the whole grid. -/
def fullRect : FineSubRect G where
  i0 := 0
  i1 := G.fineN1
  j0 := 0
  j1 := G.fineN2
  hi0 := G.fineN1_pos
  hi1 := le_rfl
  hj0 := G.fineN2_pos
  hj1 := le_rfl

@[simp, grind =] lemma fullRect_cells : G.fullRect.cells = G.fullCells := by
  ext p; simp [fullRect, fullCells, p.1.2, p.2.2]

/-- Single coarse block $K_{I,J}$ as a `FineSubRect G`. -/
def coarseRect (I : Fin G.coarseN1) (J : Fin G.coarseN2) : FineSubRect G where
  i0 := I.1 * G.subN1
  i1 := (I.1 + 1) * G.subN1
  j0 := J.1 * G.subN2
  j1 := (J.1 + 1) * G.subN2
  hi0 := by nlinarith [G.subN1_pos]
  hi1 := by nlinarith [I.2]
  hj0 := by nlinarith [G.subN2_pos]
  hj1 := by nlinarith [J.2]

/-- Oversampled patch $K_{I,J,\ell}$ extending coarse block `(I, J)` by `ℓ` coarse layers. -/
def patchRect (I : Fin G.coarseN1) (J : Fin G.coarseN2) (ℓ : ℕ) : FineSubRect G where
  i0 := (I.1 - ℓ) * G.subN1
  i1 := min (I.1 + ℓ + 1) G.coarseN1 * G.subN1
  j0 := (J.1 - ℓ) * G.subN2
  j1 := min (J.1 + ℓ + 1) G.coarseN2 * G.subN2
  hi0 := Nat.mul_lt_mul_of_pos_right (lt_min (by omega) (lt_of_le_of_lt (Nat.sub_le _ _) I.2))
    G.subN1_pos
  hi1 := Nat.mul_le_mul_right _ (min_le_right _ _)
  hj0 := Nat.mul_lt_mul_of_pos_right (lt_min (by omega) (lt_of_le_of_lt (Nat.sub_le _ _) J.2))
    G.subN2_pos
  hj1 := Nat.mul_le_mul_right _ (min_le_right _ _)

/-- Zero-layer oversampling coincides with the underlying coarse block. -/
@[simp] theorem patchRect_zero (I : Fin G.coarseN1) (J : Fin G.coarseN2) :
    G.patchRect I J 0 = G.coarseRect I J := by
  ext <;> simp [patchRect, coarseRect]

/-- Sufficiently many oversampling layers cover the entire domain rectangle. -/
theorem patchRect_full (I : Fin G.coarseN1) (J : Fin G.coarseN2) {ℓ : ℕ}
    (h1 : G.coarseN1 ≤ ℓ) (h2 : G.coarseN2 ≤ ℓ) : G.patchRect I J ℓ = G.fullRect := by
  ext <;> simp [patchRect, fullRect] <;> omega

lemma coarseRect_xWidth (I : Fin G.coarseN1) (J : Fin G.coarseN2) :
    (G.coarseRect I J).xWidth = G.coarseWidth1 I := by
  classical
  have hset : (Finset.univ.filter fun i : Fin G.fineN1 ↦
      I.1 * G.subN1 ≤ i.1 ∧ i.1 < (I.1 + 1) * G.subN1) =
      Finset.univ.image (G.fineColIdx I) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, fineColIdx]
    constructor
    · rintro ⟨hlo, hhi⟩
      have hsub : i.1 - I.1 * G.subN1 < G.subN1 := by
        have : i.1 < I.1 * G.subN1 + G.subN1 := by linarith
        omega
      refine ⟨⟨i.1 - I.1 * G.subN1, hsub⟩, Fin.ext ?_⟩
      dsimp; omega
    · rintro ⟨k, rfl⟩; dsimp; exact ⟨Nat.le_add_right _ _, by nlinarith [k.2]⟩
  rw [FineSubRect.xWidth, coarseRect, hset, Finset.sum_image]
  · rfl
  · intro k₁ _ k₂ _ hk
    have hv := congrArg Fin.val hk; dsimp [fineColIdx] at hv
    exact Fin.ext (by omega)

lemma coarseRect_yWidth (I : Fin G.coarseN1) (J : Fin G.coarseN2) :
    (G.coarseRect I J).yWidth = G.coarseWidth2 J := by
  classical
  have hset : (Finset.univ.filter fun j : Fin G.fineN2 ↦
      J.1 * G.subN2 ≤ j.1 ∧ j.1 < (J.1 + 1) * G.subN2) =
      Finset.univ.image (G.fineRowIdx J) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, fineRowIdx]
    constructor
    · rintro ⟨hlo, hhi⟩
      have hsub : j.1 - J.1 * G.subN2 < G.subN2 := by
        have : j.1 < J.1 * G.subN2 + G.subN2 := by linarith
        omega
      refine ⟨⟨j.1 - J.1 * G.subN2, hsub⟩, Fin.ext ?_⟩
      dsimp; omega
    · rintro ⟨l, rfl⟩; dsimp; exact ⟨Nat.le_add_right _ _, by nlinarith [l.2]⟩
  rw [FineSubRect.yWidth, coarseRect, hset, Finset.sum_image]
  · rfl
  · intro l₁ _ l₂ _ hl
    have hv := congrArg Fin.val hl; dsimp [fineRowIdx] at hl hv
    exact Fin.ext (by omega)

lemma fullRect_xWidth : G.fullRect.xWidth = G.length1 := by
  simp [FineSubRect.xWidth, fullRect, length1, fineNode1]

lemma fullRect_yWidth : G.fullRect.yWidth = G.length2 := by
  simp [FineSubRect.yWidth, fullRect, length2, fineNode2]

@[simp, grind =] lemma fullRect_i0 : G.fullRect.i0 = 0 := by rfl

@[simp, grind =] lemma fullRect_i1 : G.fullRect.i1 = G.fineN1 := by rfl

@[simp, grind =] lemma fullRect_j0 : G.fullRect.j0 = 0 := by rfl

@[simp, grind =] lemma fullRect_j1 : G.fullRect.j1 = G.fineN2 := by rfl

@[simp, grind =] lemma coarseRect_i0 (I : Fin G.coarseN1) (J : Fin G.coarseN2) :
    (G.coarseRect I J).i0 = I.1 * G.subN1 := by rfl

@[simp, grind =] lemma coarseRect_i1 (I : Fin G.coarseN1) (J : Fin G.coarseN2) :
    (G.coarseRect I J).i1 = (I.1 + 1) * G.subN1 := by rfl

@[simp, grind =] lemma coarseRect_j0 (I : Fin G.coarseN1) (J : Fin G.coarseN2) :
    (G.coarseRect I J).j0 = J.1 * G.subN2 := by rfl

@[simp, grind =] lemma coarseRect_j1 (I : Fin G.coarseN1) (J : Fin G.coarseN2) :
    (G.coarseRect I J).j1 = (J.1 + 1) * G.subN2 := by rfl

@[simp, grind =] lemma patchRect_i0 (I : Fin G.coarseN1) (J : Fin G.coarseN2) (ℓ : ℕ) :
    (G.patchRect I J ℓ).i0 = (I.1 - ℓ) * G.subN1 := by rfl

@[simp, grind =] lemma patchRect_i1 (I : Fin G.coarseN1) (J : Fin G.coarseN2) (ℓ : ℕ) :
    (G.patchRect I J ℓ).i1 = min (I.1 + ℓ + 1) G.coarseN1 * G.subN1 := by rfl

@[simp, grind =] lemma patchRect_j0 (I : Fin G.coarseN1) (J : Fin G.coarseN2) (ℓ : ℕ) :
    (G.patchRect I J ℓ).j0 = (J.1 - ℓ) * G.subN2 := by rfl

@[simp, grind =] lemma patchRect_j1 (I : Fin G.coarseN1) (J : Fin G.coarseN2) (ℓ : ℕ) :
    (G.patchRect I J ℓ).j1 = min (J.1 + ℓ + 1) G.coarseN2 * G.subN2 := by rfl

lemma patchRect_i0_anti {I : Fin G.coarseN1} {J : Fin G.coarseN2} {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    (G.patchRect I J ℓ₂).i0 ≤ (G.patchRect I J ℓ₁).i0 := by
  simp only [patchRect_i0]
  exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_left h _)

lemma patchRect_i1_mono {I : Fin G.coarseN1} {J : Fin G.coarseN2} {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    (G.patchRect I J ℓ₁).i1 ≤ (G.patchRect I J ℓ₂).i1 := by
  simp only [patchRect_i1]
  exact Nat.mul_le_mul_right _ (min_le_min_right _ (by omega))

lemma patchRect_j0_anti {I : Fin G.coarseN1} {J : Fin G.coarseN2} {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    (G.patchRect I J ℓ₂).j0 ≤ (G.patchRect I J ℓ₁).j0 := by
  simp only [patchRect_j0]
  exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_left h _)

lemma patchRect_j1_mono {I : Fin G.coarseN1} {J : Fin G.coarseN2} {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    (G.patchRect I J ℓ₁).j1 ≤ (G.patchRect I J ℓ₂).j1 := by
  simp only [patchRect_j1]
  exact Nat.mul_le_mul_right _ (min_le_min_right _ (by omega))

lemma patchRect_cells_mono {I : Fin G.coarseN1} {J : Fin G.coarseN2} {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    (G.patchRect I J ℓ₁).cells ⊆ (G.patchRect I J ℓ₂).cells :=
  FineSubRect.cells_mono (G.patchRect_i0_anti h) (G.patchRect_i1_mono h)
    (G.patchRect_j0_anti h) (G.patchRect_j1_mono h)

/-- Monotonicity of oversampled patch index bounds and fine-cell sets in the layer count `ℓ`. -/
theorem patchRect_mono {I : Fin G.coarseN1} {J : Fin G.coarseN2} {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    (G.patchRect I J ℓ₂).i0 ≤ (G.patchRect I J ℓ₁).i0 ∧
    (G.patchRect I J ℓ₁).i1 ≤ (G.patchRect I J ℓ₂).i1 ∧
    (G.patchRect I J ℓ₂).j0 ≤ (G.patchRect I J ℓ₁).j0 ∧
    (G.patchRect I J ℓ₁).j1 ≤ (G.patchRect I J ℓ₂).j1 ∧
    (G.patchRect I J ℓ₁).cells ⊆ (G.patchRect I J ℓ₂).cells :=
  ⟨G.patchRect_i0_anti h, G.patchRect_i1_mono h, G.patchRect_j0_anti h, G.patchRect_j1_mono h,
    G.patchRect_cells_mono h⟩

lemma coarseRect_cells_subset_patchRect (I : Fin G.coarseN1) (J : Fin G.coarseN2) (ℓ : ℕ) :
    (G.coarseRect I J).cells ⊆ (G.patchRect I J ℓ).cells := by
  rw [← G.patchRect_zero I J]
  exact G.patchRect_cells_mono (Nat.zero_le ℓ)

/-- Distinct coarse blocks contain disjoint sets of fine cells. -/
theorem coarseRect_cells_disjoint {p₁ p₂ : Fin G.coarseN1 × Fin G.coarseN2} (hne : p₁ ≠ p₂) :
    Disjoint (G.coarseRect p₁.1 p₁.2).cells (G.coarseRect p₂.1 p₂.2).cells := by
  rw [Finset.disjoint_left]
  intro c hc₁ hc₂
  simp only [FineSubRect.mem_cells_iff, coarseRect] at hc₁ hc₂
  have hI : p₁.1.1 = p₂.1.1 := by
    have := (Nat.le_div_iff_mul_le G.subN1_pos).2 hc₁.1
    have := (Nat.div_lt_iff_lt_mul G.subN1_pos).2 hc₁.2.1
    have := (Nat.le_div_iff_mul_le G.subN1_pos).2 hc₂.1
    have := (Nat.div_lt_iff_lt_mul G.subN1_pos).2 hc₂.2.1; omega
  have hJ : p₁.2.1 = p₂.2.1 := by
    have := (Nat.le_div_iff_mul_le G.subN2_pos).2 hc₁.2.2.1
    have := (Nat.div_lt_iff_lt_mul G.subN2_pos).2 hc₁.2.2.2
    have := (Nat.le_div_iff_mul_le G.subN2_pos).2 hc₂.2.2.1
    have := (Nat.div_lt_iff_lt_mul G.subN2_pos).2 hc₂.2.2.2; omega
  exact hne (Prod.ext (Fin.ext hI) (Fin.ext hJ))

/-- The coarse blocks partition the entire set of fine cells `G.fullCells`. -/
theorem biUnion_coarseRect_cells :
    Finset.univ.biUnion (fun p : Fin G.coarseN1 × Fin G.coarseN2 ↦
      (G.coarseRect p.1 p.2).cells) = G.fullCells := by
  ext ⟨i, j⟩
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, FineSubRect.mem_cells_iff,
    coarseRect, fullCells, iff_true]
  refine ⟨(⟨i.1 / G.subN1, (Nat.div_lt_iff_lt_mul G.subN1_pos).2 i.2⟩,
    ⟨j.1 / G.subN2, (Nat.div_lt_iff_lt_mul G.subN2_pos).2 j.2⟩),
    Nat.div_mul_le_self _ _, ?_, Nat.div_mul_le_self _ _, ?_⟩
  · have := Nat.mod_lt i.1 G.subN1_pos; have := Nat.div_add_mod i.1 G.subN1; nlinarith
  · have := Nat.mod_lt j.1 G.subN2_pos; have := Nat.div_add_mod j.1 G.subN2; nlinarith

end NestedGrid2D

end FiniteElement.MixedCEM
