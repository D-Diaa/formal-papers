/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteVolume.TPFA.Mesh

import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Non-Uniform Cartesian Grid Realization of Admissible TPFA Meshes

Constructs an admissible $d$-dimensional TPFA polyhedral finite-volume mesh (`AdmissibleMesh`) on
a rectangular domain $\Omega = \prod_{k=1}^d (0, y_{k, N_k})$ from arbitrary positive grid widths
$w_{k, j} > 0$ ($0 \le j < N_k$) and any Dirichlet/Neumann selection on the $2d$ coordinate sides,
together with a concrete 2D non-uniform mixed-boundary nontrivial witness (`cartesianWitness2D`).

## Main declarations

* `PaperLib.NumericalAnalysis.TPFA.CartesianGrid`: specification of a $d$-dimensional non-uniform
  Cartesian grid with positive widths and Dirichlet/Neumann side selection.
* `PaperLib.NumericalAnalysis.TPFA.CartesianGrid.node`, `CartesianGrid.domain`,
  `CartesianGrid.dirBoundary`, `CartesianGrid.neuBoundary`, `CartesianGrid.toAdmissibleMesh`
* `PaperLib.NumericalAnalysis.TPFA.cartesianWitness2D`,
  `PaperLib.NumericalAnalysis.TPFA.exists_nontrivial_admissibleMesh_2D`
-/

public section

noncomputable section

open Bornology MeasureTheory Metric Module Set TauCeti
open scoped ENNReal RealInnerProductSpace

namespace PaperLib.NumericalAnalysis.TPFA

/-! ### 1. Non-Uniform $d$-Dimensional Cartesian Grid Specification -/

/-- Specification of a $d$-dimensional non-uniform Cartesian grid with positive widths along each
coordinate axis and a boolean Dirichlet/Neumann selection on each of the `2d` box sides
(`false` = lower side `x_k = 0`, `true` = upper side `x_k = L_k`). -/
structure CartesianGrid (d : ℕ) where
  /-- Positive ambient spatial dimension `d ≥ 1`. -/
  dim_pos : 0 < d
  /-- Number of subdivisions `N_k ≥ 1` along coordinate axis `k`. -/
  nCells : Fin d → ℕ
  /-- Every axis has at least one cell. -/
  nCells_pos : ∀ k, 0 < nCells k
  /-- Cell widths along axis `k`. -/
  width : ∀ k : Fin d, Fin (nCells k) → ℝ
  /-- Every cell width is strictly positive. -/
  width_pos : ∀ k j, 0 < width k j
  /-- Side selector: `isDirichlet k s = true` marks side `(k, s)` as Dirichlet,
  otherwise Neumann. -/
  isDirichlet : Fin d → Bool → Bool

namespace CartesianGrid

variable {d : ℕ} (G : CartesianGrid d)

/-- Cumulative grid node $y_{k, j} = \sum_{m < j} w_{k, m}$ along axis `k` for
`j : Fin (N_k + 1)`. -/
@[expose]
def node (k : Fin d) (j : Fin (G.nCells k + 1)) : ℝ :=
  ∑ m ∈ (Finset.univ : Finset (Fin (G.nCells k))).filter (fun m ↦ m.1 < j.1), G.width k m

/-- Total domain length $L_k = y_{k, N_k}$ along axis `k`. -/
@[expose]
def length (k : Fin d) : ℝ := G.node k (Fin.last (G.nCells k))

@[simp]
theorem node_zero (k : Fin d) : G.node k 0 = 0 := by simp [node]

theorem node_succ (k : Fin d) (j : Fin (G.nCells k)) :
    G.node k j.succ = G.node k j.castSucc + G.width k j := by
  classical
  have hset : (Finset.univ.filter fun m : Fin (G.nCells k) ↦ m.1 < j.1 + 1) =
      insert j (Finset.univ.filter fun m : Fin (G.nCells k) ↦ m.1 < j.1) := by
    ext m; simp [le_iff_eq_or_lt, Fin.ext_iff]
  have hnot : j ∉ Finset.univ.filter (fun m : Fin (G.nCells k) ↦ m.1 < j.1) := by simp
  simp only [node, Fin.val_succ, Fin.val_castSucc, hset, Finset.sum_insert hnot]; ring

theorem node_strictMono (k : Fin d) : StrictMono (G.node k) := by
  have hstep : ∀ n (hn : n < G.nCells k),
      G.node k ⟨n, Nat.lt_succ_of_lt hn⟩ < G.node k ⟨n + 1, Nat.succ_lt_succ hn⟩ := fun n hn ↦ by
    have hsucc := G.node_succ k ⟨n, hn⟩
    have hpos := G.width_pos k ⟨n, hn⟩
    change G.node k (⟨n, hn⟩ : Fin (G.nCells k)).castSucc <
      G.node k (⟨n, hn⟩ : Fin (G.nCells k)).succ
    linarith
  intro a b hab
  obtain ⟨a, ha⟩ := a; obtain ⟨b, hb⟩ := b; change a < b at hab
  induction b with
  | zero => exact absurd hab (Nat.not_lt_zero _)
  | succ b ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hab with hlt | rfl
    · exact (ih (Nat.lt_of_succ_lt hb) hlt).trans (hstep b (Nat.lt_of_succ_lt_succ hb))
    · exact hstep a (Nat.lt_of_succ_lt_succ hb)

theorem node_nonneg (k : Fin d) (j : Fin (G.nCells k + 1)) : 0 ≤ G.node k j :=
  Finset.sum_nonneg fun m _ ↦ (G.width_pos k m).le

theorem node_le_length (k : Fin d) (j : Fin (G.nCells k + 1)) : G.node k j ≤ G.length k :=
  (G.node_strictMono k).monotone (Fin.le_last j)

theorem length_pos (k : Fin d) : 0 < G.length k := by
  have hlt : (0 : Fin (G.nCells k + 1)) < Fin.last (G.nCells k) := G.nCells_pos k
  have hmono := G.node_strictMono k hlt
  rwa [G.node_zero k] at hmono

theorem node_castSucc_lt_succ (k : Fin d) (j : Fin (G.nCells k)) :
    G.node k j.castSucc < G.node k j.succ :=
  G.node_strictMono k (Fin.castSucc_lt_succ (i := j))

/-- Open rectangular domain $\Omega = \prod_{k=1}^d (0, L_k)$. -/
@[expose]
def domain : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ k, x k ∈ Ioo (0 : ℝ) (G.length k)}

/-- Closed rectangular box $\overline{\Omega} = \prod_{k=1}^d [0, L_k]$. -/
@[expose]
def closedDomain : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ k, x k ∈ Icc (0 : ℝ) (G.length k)}

/-- Boundary side `(k, s)` of `G.closedDomain` (`false` = `x_k = 0`, `true` = `x_k = L_k`). -/
@[expose]
def sideSet (k : Fin d) (s : Bool) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ G.closedDomain | x k = if s then G.length k else 0}

/-- Dirichlet boundary $\Gamma^{\mathrm{D}}$. -/
@[expose]
def dirBoundary : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ (k : Fin d) (s : Bool) (_ : G.isDirichlet k s = true), G.sideSet k s

/-- Neumann boundary $\Gamma^{\mathrm{N}}$. -/
@[expose]
def neuBoundary : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ (k : Fin d) (s : Bool) (_ : G.isDirichlet k s = false), G.sideSet k s

/-- Cell index type: multi-indices `(j_0, ..., j_{d-1})`. -/
abbrev CellIdx : Type := ∀ k : Fin d, Fin (G.nCells k)

/-- Face index type: axis `k`, slice index `i : Fin (N_k + 1)`, and transverse cell indices on
axes `m ≠ k`. -/
structure FaceIdx where
  /-- Normal coordinate axis `k`. -/
  axis : Fin d
  /-- Slice coordinate index along `axis`. -/
  slice : Fin (G.nCells axis + 1)
  /-- Transverse cell indices on all coordinates `m ≠ axis`. -/
  trans : ∀ m : Fin d, m ≠ axis → Fin (G.nCells m)

instance instDecidableEqFaceIdx : DecidableEq G.FaceIdx := fun a b ↦ by
  cases a with | mk ax₁ sl₁ tr₁ =>
  cases b with | mk ax₂ sl₂ tr₂ =>
  by_cases hax : ax₁ = ax₂
  · subst hax
    by_cases hsl : sl₁ = sl₂
    · subst hsl
      by_cases htr : tr₁ = tr₂
      · subst htr; exact isTrue rfl
      · exact isFalse fun h ↦ htr (by cases h; rfl)
    · exact isFalse fun h ↦ hsl (by cases h; rfl)
  · exact isFalse fun h ↦ hax (by cases h; rfl)

instance instFintypeFaceIdx : Fintype G.FaceIdx :=
  Fintype.ofEquiv (Σ k : Fin d, Fin (G.nCells k + 1) × (∀ m : Fin d, m ≠ k → Fin (G.nCells m)))
    { toFun := fun ⟨k, sl, tr⟩ ↦ ⟨k, sl, tr⟩
      invFun := fun f ↦ ⟨f.axis, f.slice, f.trans⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- Open cell box `K`. -/
@[expose]
def cellSet (K : G.CellIdx) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ k, x k ∈ Ioo (G.node k (K k).castSucc) (G.node k (K k).succ)}

/-- Closed cell box $\overline{K}$. -/
@[expose]
def closedCellSet (K : G.CellIdx) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ k, x k ∈ Icc (G.node k (K k).castSucc) (G.node k (K k).succ)}

/-- Closed rectangular face `σ`. -/
@[expose]
def faceSet (σ : G.FaceIdx) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | x σ.axis = G.node σ.axis σ.slice ∧
    ∀ m (hm : m ≠ σ.axis),
      x m ∈ Icc (G.node m (σ.trans m hm).castSucc) (G.node m (σ.trans m hm).succ)}

/-- Face of cell `K` on axis `k` and side `s` (`false` = lower, `true` = upper). -/
@[expose]
def cellSideFace (K : G.CellIdx) (k : Fin d) (s : Bool) : G.FaceIdx :=
  ⟨k, if s then (K k).succ else (K k).castSucc, fun m _ ↦ K m⟩

/-- Finite set of the `2d` faces bounding cell `K`. -/
@[expose]
def cellFacesFinset (K : G.CellIdx) : Finset G.FaceIdx :=
  (Finset.univ : Finset (Fin d × Bool)).image fun p ↦ G.cellSideFace K p.1 p.2

/-- Cell center (geometric midpoint of box `K`). -/
@[expose]
def cellCenter (K : G.CellIdx) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun k ↦
    (G.node k (K k).castSucc + G.node k (K k).succ) / 2

private lemma cellCenter_apply (K : G.CellIdx) (k : Fin d) :
    G.cellCenter K k = (G.node k (K k).castSucc + G.node k (K k).succ) / 2 := rfl

/-- Standard basis vector $e_k \in \mathbb{R}^d$. -/
@[expose]
def basisVec (k : Fin d) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single k (1 : ℝ)

/-- Coordinate evaluation of `basisVec k`. -/
theorem basisVec_apply (k m : Fin d) : basisVec k m = if m = k then 1 else 0 := by
  simp [basisVec, PiLp.single_apply]

/-- Inner product with `basisVec k` extracts the `k`-th coordinate. -/
theorem inner_basisVec (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    ⟪x, basisVec k⟫ = x k := by
  rw [basisVec, EuclideanSpace.inner_single_right]; simp

/-- Every standard basis vector `basisVec k` has unit Euclidean norm. -/
theorem norm_basisVec (k : Fin d) : ‖basisVec (d := d) k‖ = 1 := by
  simp [basisVec, PiLp.norm_single]

/-- Outward unit normal to face `σ` from cell `K` (`+e_k` on upper side, `-e_k` on lower side). -/
@[expose]
def cellOutNormal (K : G.CellIdx) (σ : G.FaceIdx) : EuclideanSpace ℝ (Fin d) :=
  if σ.slice = (K σ.axis).succ then basisVec σ.axis else -basisVec σ.axis

/-- Predicate distinguishing internal faces `0 < slice < N_k`. -/
@[expose]
def isInternalFace (σ : G.FaceIdx) : Prop :=
  0 < σ.slice.1 ∧ σ.slice.1 < G.nCells σ.axis

/-- Predicate distinguishing Dirichlet boundary faces. -/
@[expose]
def isDirFace (σ : G.FaceIdx) : Prop :=
  (σ.slice.1 = 0 ∧ G.isDirichlet σ.axis false = true) ∨
    (σ.slice.1 = G.nCells σ.axis ∧ G.isDirichlet σ.axis true = true)

/-- Predicate distinguishing Neumann boundary faces. -/
@[expose]
def isNeuFace (σ : G.FaceIdx) : Prop :=
  (σ.slice.1 = 0 ∧ G.isDirichlet σ.axis false = false) ∨
    (σ.slice.1 = G.nCells σ.axis ∧ G.isDirichlet σ.axis true = false)

instance instDecidablePredIsInternalFace : DecidablePred G.isInternalFace := fun _ ↦
  inferInstanceAs (Decidable (_ ∧ _))

instance instDecidablePredIsDirFace : DecidablePred G.isDirFace := fun _ ↦
  inferInstanceAs (Decidable (_ ∨ _))

instance instDecidablePredIsNeuFace : DecidablePred G.isNeuFace := fun _ ↦
  inferInstanceAs (Decidable (_ ∨ _))

/-- Internal faces finset. -/
@[expose]
def intFacesFinset : Finset G.FaceIdx := Finset.univ.filter G.isInternalFace

/-- Dirichlet faces finset. -/
@[expose]
def dirFacesFinset : Finset G.FaceIdx := Finset.univ.filter G.isDirFace

/-- Neumann faces finset. -/
@[expose]
def neuFacesFinset : Finset G.FaceIdx := Finset.univ.filter G.isNeuFace

/-! ### 2. Box Topology, Hyperplane Measure, and Ridge Nullity Helpers -/

private lemma box_closure_eq {a b : Fin d → ℝ} (hab : ∀ k, a k < b k) :
    closure {x : EuclideanSpace ℝ (Fin d) | ∀ k, x k ∈ Ioo (a k) (b k)} =
      {x | ∀ k, x k ∈ Icc (a k) (b k)} := by
  have heq : {x : EuclideanSpace ℝ (Fin d) | ∀ k, x k ∈ Ioo (a k) (b k)} =
      (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph ⁻¹' Set.univ.pi (fun k ↦ Ioo (a k) (b k)) := by
    ext x; simp
  have hceq : {x : EuclideanSpace ℝ (Fin d) | ∀ k, x k ∈ Icc (a k) (b k)} =
      (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph ⁻¹' Set.univ.pi (fun k ↦ Icc (a k) (b k)) := by
    ext x; simp only [mem_ofPred_eq, mem_preimage, mem_univ_pi, mem_Icc]; rfl
  rw [heq, hceq, ← Homeomorph.preimage_closure, closure_pi_set]
  congr 1; ext x; simp only [mem_univ_pi]
  exact forall_congr' fun k ↦ by rw [closure_Ioo (hab k).ne]

private lemma box_isOpen {a b : Fin d → ℝ} :
    IsOpen {x : EuclideanSpace ℝ (Fin d) | ∀ k, x k ∈ Ioo (a k) (b k)} := by
  have heq : {x : EuclideanSpace ℝ (Fin d) | ∀ k, x k ∈ Ioo (a k) (b k)} =
      (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph ⁻¹' Set.univ.pi (fun k ↦ Ioo (a k) (b k)) := by
    ext x; simp
  rw [heq]
  exact (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.continuous

private lemma box_frontier_eq {a b : Fin d → ℝ} (hab : ∀ k, a k < b k) :
    frontier {x : EuclideanSpace ℝ (Fin d) | ∀ k, x k ∈ Ioo (a k) (b k)} =
      {x | (∀ k, x k ∈ Icc (a k) (b k)) ∧ ∃ k, x k = a k ∨ x k = b k} := by
  rw [frontier, box_closure_eq hab, box_isOpen.interior_eq]
  ext x; simp only [mem_sdiff, mem_ofPred_eq, not_forall, mem_Ioo, mem_Icc]
  constructor
  · rintro ⟨hcc, k, hk⟩
    refine ⟨hcc, k, ?_⟩
    rcases (hcc k).1.eq_or_lt with h1 | h1
    · exact Or.inl h1.symm
    · rcases (hcc k).2.eq_or_lt with h2 | h2
      · exact Or.inr h2
      · exact absurd ⟨h1, h2⟩ hk
  · rintro ⟨hcc, k, h1 | h2⟩
    · exact ⟨hcc, k, fun h ↦ by linarith [h.1]⟩
    · exact ⟨hcc, k, fun h ↦ by linarith [h.2]⟩

/-- Any axis-aligned closed box in `ℝ^d` is bounded. -/
theorem box_isBounded {a b : Fin d → ℝ} :
    Bornology.IsBounded {x : EuclideanSpace ℝ (Fin d) | ∀ k, x k ∈ Icc (a k) (b k)} := by
  have hcomp : IsCompact {x : EuclideanSpace ℝ (Fin d) | ∀ k, x k ∈ Icc (a k) (b k)} := by
    have heq : {x : EuclideanSpace ℝ (Fin d) | ∀ k, x k ∈ Icc (a k) (b k)} =
        (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.symm ''
          Set.univ.pi (fun k ↦ Icc (a k) (b k)) := by
      ext x; constructor
      · intro hx; exact ⟨(EuclideanSpace.equiv (Fin d) ℝ) x, fun k _ ↦ hx k, by simp⟩
      · rintro ⟨y, hy, rfl⟩ k; simpa using hy k trivial
    rw [heq]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.symm.continuous
  exact hcomp.isBounded

private lemma hausdorff_codimTwo_eq_zero {k₁ k₂ : Fin d} (hne : k₁ ≠ k₂) (c₁ c₂ : ℝ) :
    μHE[d - 1] {x : EuclideanSpace ℝ (Fin d) | x k₁ = c₁ ∧ x k₂ = c₂} = 0 := by
  set ν := basisVec (d := d) k₁
  have hν : ‖ν‖ = 1 := norm_basisVec k₁
  have hsub : {x : EuclideanSpace ℝ (Fin d) | x k₁ = c₁ ∧ x k₂ = c₂} ⊆
      {x : EuclideanSpace ℝ (Fin d) | ⟪x, ν⟫ = c₁} := fun x hx ↦ by
    simpa [ν, inner_basisVec] using hx.1
  have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | x k₁ = c₁ ∧ x k₂ = c₂} :=
    ((isClosed_eq (EuclideanSpace.proj k₁).continuous continuous_const).inter
      (isClosed_eq (EuclideanSpace.proj k₂).continuous continuous_const)).measurableSet
  have hmap := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦
      μ {x | x k₁ = c₁ ∧ x k₂ = c₂})
    (TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq hν c₁)
  rw [finrank_euclideanSpace_fin, Measure.restrict_apply hm, inter_eq_left.2 hsub,
    Measure.map_apply (TauCeti.isometry_smul_add_coe c₁).continuous.measurable hm] at hmap
  rw [hmap]
  let w : (ℝ ∙ ν)ᗮ := ⟨basisVec k₂, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_basisVec, basisVec_apply]
    simp [hne]⟩
  have hw : ‖w‖ = 1 := norm_basisVec k₂
  have hpre : (fun u : (ℝ ∙ ν)ᗮ ↦ c₁ • ν + (u : EuclideanSpace ℝ (Fin d))) ⁻¹'
      {x | x k₁ = c₁ ∧ x k₂ = c₂} ⊆ {u : (ℝ ∙ ν)ᗮ | ⟪u, w⟫ = c₂} := fun u hu ↦ by
    have h2 : (c₁ • ν + (u : EuclideanSpace ℝ (Fin d))) k₂ = c₂ := hu.2
    have hν2 : ν k₂ = 0 := by simp [ν, basisVec_apply, hne.symm]
    change ⟪(u : EuclideanSpace ℝ (Fin d)), basisVec k₂⟫ = c₂
    rw [inner_basisVec]; simpa [hν2] using h2
  refine measure_mono_null hpre ?_
  have hm2 : MeasurableSet {u : (ℝ ∙ ν)ᗮ | ⟪u, w⟫ = c₂} :=
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
  rw [TauCeti.volume_eq_lintegral_volume_hyperplaneSection w hw hm2.nullMeasurableSet]
  refine (lintegral_congr_ae <| (by
    rw [ae_iff]; simp only [not_ne_iff, ofPred_eq_eq_singleton, Real.volume_singleton] :
      ∀ᵐ t : ℝ ∂volume, t ≠ c₂).mono fun t ht ↦ ?_).trans lintegral_zero
  have h0 : {y : (ℝ ∙ w)ᗮ | (y : (ℝ ∙ ν)ᗮ) + t • w ∈ {u | ⟪u, w⟫ = c₂}} = ∅ := by
    ext y
    have hyw : ⟪(y : (ℝ ∙ ν)ᗮ), w⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.1 y.2
    have hww : ⟪w, w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, inner_add_left,
      real_inner_smul_left, hyw, hww, mul_one, zero_add]
    exact ht
  change volume _ = 0; rw [h0, measure_empty]

/-- Every Cartesian face set is closed. -/
theorem faceSet_isClosed (σ : G.FaceIdx) : IsClosed (G.faceSet σ) := by
  have heq : G.faceSet σ =
      {x : EuclideanSpace ℝ (Fin d) | (EuclideanSpace.proj σ.axis) x = G.node σ.axis σ.slice} ∩
      ⋂ (m : Fin d) (hm : m ≠ σ.axis),
        (EuclideanSpace.proj m) ⁻¹'
          Icc (G.node m (σ.trans m hm).castSucc) (G.node m (σ.trans m hm).succ) := by
    ext x; simp [faceSet]
  rw [heq]
  exact (isClosed_eq (EuclideanSpace.proj σ.axis).continuous continuous_const).inter <|
    isClosed_iInter fun m ↦ isClosed_iInter fun _ ↦
      isClosed_Icc.preimage (EuclideanSpace.proj m).continuous

/-- Every Cartesian face has strictly positive `(d - 1)`-dimensional Euclidean Hausdorff measure. -/
theorem hausdorff_face_pos (σ : G.FaceIdx) : 0 < μHE[d - 1] (G.faceSet σ) := by
  set ν := basisVec (d := d) σ.axis; set c := G.node σ.axis σ.slice
  have hν : ‖ν‖ = 1 := norm_basisVec σ.axis
  have hsub : G.faceSet σ ⊆ {x | ⟪x, ν⟫ = c} := fun x hx ↦ by
    simpa [ν, c, inner_basisVec] using hx.1
  have hclosed := G.faceSet_isClosed σ
  have hmap := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ (G.faceSet σ))
    (TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq hν c)
  rw [finrank_euclideanSpace_fin, Measure.restrict_apply hclosed.measurableSet,
    inter_eq_left.2 hsub, Measure.map_apply
      (TauCeti.isometry_smul_add_coe c).continuous.measurable hclosed.measurableSet] at hmap
  rw [hmap]
  let u₀ : (ℝ ∙ ν)ᗮ := ⟨(EuclideanSpace.equiv (Fin d) ℝ).symm fun m ↦
      if hm : m = σ.axis then 0
      else (G.node m (σ.trans m hm).castSucc + G.node m (σ.trans m hm).succ) / 2, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_basisVec]; simp⟩
  let U : Set (ℝ ∙ ν)ᗮ :=
    ⋂ (m : Fin d) (hm : m ≠ σ.axis),
      ((EuclideanSpace.proj m) ∘ Subtype.val) ⁻¹'
        Ioo (G.node m (σ.trans m hm).castSucc) (G.node m (σ.trans m hm).succ)
  have hUo : IsOpen U := isOpen_iInter_of_finite fun m ↦ isOpen_iInter_of_finite fun _ ↦
    isOpen_Ioo.preimage ((EuclideanSpace.proj m).continuous.comp continuous_subtype_val)
  have hu₀ : u₀ ∈ U := by
    simp only [U, mem_iInter, mem_preimage, Function.comp_apply]
    intro m hm
    have hlt := G.node_castSucc_lt_succ m (σ.trans m hm)
    change (if hm' : m = σ.axis then (0 : ℝ) else
      (G.node m (σ.trans m hm').castSucc + G.node m (σ.trans m hm').succ) / 2) ∈
      Ioo (G.node m (σ.trans m hm).castSucc) (G.node m (σ.trans m hm).succ)
    rw [dite_eq_right hm]; exact ⟨by linarith, by linarith⟩
  have hUsub : U ⊆ (fun u : (ℝ ∙ ν)ᗮ ↦ c • ν + (u : EuclideanSpace ℝ (Fin d))) ⁻¹'
      G.faceSet σ := fun u hu ↦ by
    have hu_ax : (u : EuclideanSpace ℝ (Fin d)) σ.axis = 0 := by
      simpa [ν, inner_basisVec] using Submodule.mem_orthogonal_singleton_iff_inner_left.1 u.2
    refine ⟨by simp [c, ν, basisVec_apply, hu_ax], fun m hm ↦ ?_⟩
    have hνm : ν m = 0 := by simp [ν, basisVec_apply, hm]
    have hum : (u : EuclideanSpace ℝ (Fin d)) m ∈
        Ioo (G.node m (σ.trans m hm).castSucc) (G.node m (σ.trans m hm).succ) :=
      mem_iInter.1 (mem_iInter.1 hu m) hm
    simpa [hνm, mem_Icc] using ⟨hum.1.le, hum.2.le⟩
  exact (hUo.measure_pos volume ⟨u₀, hu₀⟩).trans_le (measure_mono hUsub)

/-! ### 3. Combinatorial and Geometric Lemmas for the Cartesian Mesh -/

private lemma exists_interval_mem (k : Fin d) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) (G.length k)) :
    ∃ j : Fin (G.nCells k), r ∈ Icc (G.node k j.castSucc) (G.node k j.succ) := by
  have hind : ∀ n (hn : n ≤ G.nCells k), r ≤ G.node k ⟨n, Nat.lt_succ_of_le hn⟩ →
      0 < n → ∃ j : Fin (G.nCells k), r ∈ Icc (G.node k j.castSucc) (G.node k j.succ) := by
    intro n
    induction n with
    | zero => intro _ _ h0; exact absurd h0 (lt_irrefl 0)
    | succ n ih =>
      intro hn hrn _
      by_cases hle : G.node k ⟨n, Nat.lt_succ_of_le (Nat.le_of_succ_le hn)⟩ ≤ r
      · exact ⟨⟨n, hn⟩, hle, hrn⟩
      · have hlt : r < G.node k ⟨n, Nat.lt_succ_of_le (Nat.le_of_succ_le hn)⟩ := not_le.1 hle
        have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
          subst h0; change r < G.node k 0 at hlt; rw [G.node_zero k] at hlt; linarith [hr.1]
        exact ih (Nat.le_of_succ_le hn) hlt.le hn_pos
  exact hind (G.nCells k) le_rfl hr.2 (G.nCells_pos k)

private lemma mem_cellFacesFinset_iff {K : G.CellIdx} {σ : G.FaceIdx} :
    σ ∈ G.cellFacesFinset K ↔
      (σ.slice = (K σ.axis).castSucc ∨ σ.slice = (K σ.axis).succ) ∧
      (∀ m (hm : m ≠ σ.axis), σ.trans m hm = K m) := by
  simp only [cellFacesFinset, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨k, s, h⟩
    cases σ with | mk ax sl tr =>
    simp only [cellSideFace, FaceIdx.mk.injEq] at h
    rcases h with ⟨rfl, hsl, htr⟩
    refine ⟨by cases s <;> simp_all,
      fun m hm ↦ congrFun (congrFun (eq_of_heq htr) m) hm |>.symm⟩
  · rintro ⟨hsl, htr⟩
    cases σ with | mk ax sl tr =>
    rcases hsl with hsl | hsl
    · refine ⟨ax, false, ?_⟩
      simp only [cellSideFace, Bool.false_eq_true, ↓reduceIte, FaceIdx.mk.injEq, true_and]
      exact ⟨heq_of_eq hsl.symm, heq_of_eq (funext fun m ↦ funext fun hm ↦ (htr m hm).symm)⟩
    · refine ⟨ax, true, ?_⟩
      simp only [cellSideFace, ↓reduceIte, FaceIdx.mk.injEq, true_and]
      exact ⟨heq_of_eq hsl.symm, heq_of_eq (funext fun m ↦ funext fun hm ↦ (htr m hm).symm)⟩

private lemma cellSet_closure (K : G.CellIdx) : closure (G.cellSet K) = G.closedCellSet K :=
  box_closure_eq fun k ↦ G.node_castSucc_lt_succ k (K k)

private lemma domain_closure : closure G.domain = G.closedDomain :=
  box_closure_eq G.length_pos

/-- Distinct Cartesian cells are disjoint. -/
theorem cell_disjoint {K L : G.CellIdx} (hKL : K ≠ L) :
    Disjoint (G.cellSet K) (G.cellSet L) := by
  rw [Set.disjoint_left]; intro x hxK hxL
  obtain ⟨k, hk⟩ : ∃ k, K k ≠ L k := Function.ne_iff.1 hKL
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · have hle : (K k).succ ≤ (L k).castSucc := Nat.succ_le_of_lt hlt
    have hmono := (G.node_strictMono k).monotone hle
    linarith [(hxK k).2, (hxL k).1]
  · have hle : (L k).succ ≤ (K k).castSucc := Nat.succ_le_of_lt hgt
    have hmono := (G.node_strictMono k).monotone hle
    linarith [(hxL k).2, (hxK k).1]

/-- Every Cartesian cell admits a unit-normal open polyhedron presentation with `2d` facets. -/
theorem cell_polyhedral (K : G.CellIdx) :
    ∃ (ι : Type) (_ : Fintype ι) (ν : ι → EuclideanSpace ℝ (Fin d)) (c : ι → ℝ),
      (∀ j, ‖ν j‖ = 1) ∧ Pairwise (fun i j ↦ ν i ≠ ν j) ∧ G.cellSet K = openPolyhedron ν c := by
  refine ⟨Fin d × Bool, inferInstance,
    fun p ↦ if p.2 then basisVec p.1 else -basisVec p.1,
    fun p ↦ if p.2 then G.node p.1 (K p.1).succ else -G.node p.1 (K p.1).castSucc,
    fun ⟨k, s⟩ ↦ by cases s <;> simp [norm_basisVec], ?_, ?_⟩
  · intro ⟨k₁, s₁⟩ ⟨k₂, s₂⟩ hne heq
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v k₁) heq
    by_cases hk : k₁ = k₂
    · subst hk; cases s₁ <;> cases s₂
      · exact hne rfl
      · simp only [Bool.false_eq_true, ↓reduceIte, PiLp.neg_apply, basisVec_apply] at hval
        norm_num at hval
      · simp only [↓reduceIte, Bool.false_eq_true, PiLp.neg_apply, basisVec_apply] at hval
        norm_num at hval
      · exact hne rfl
    · cases s₁ <;> cases s₂ <;> simp [PiLp.neg_apply, basisVec_apply, hk] at hval
  · ext x; simp only [cellSet, mem_openPolyhedron_iff, mem_ofPred_eq, mem_Ioo, Prod.forall,
      Bool.forall_bool]
    exact ⟨fun hx k ↦ ⟨by simpa [inner_neg_right, inner_basisVec] using (hx k).1,
        by simpa [inner_basisVec] using (hx k).2⟩,
      fun hx k ↦ ⟨by simpa [inner_neg_right, inner_basisVec] using (hx k).1,
        by simpa [inner_basisVec] using (hx k).2⟩⟩

private lemma inter_Icc_node_eq {k : Fin d} {j₁ j₂ : Fin (G.nCells k)} (hne : j₁ ≠ j₂)
    {r : ℝ} (h₁ : r ∈ Icc (G.node k j₁.castSucc) (G.node k j₁.succ))
    (h₂ : r ∈ Icc (G.node k j₂.castSucc) (G.node k j₂.succ)) :
    (j₁.1 + 1 = j₂.1 ∧ r = G.node k j₁.succ) ∨ (j₂.1 + 1 = j₁.1 ∧ r = G.node k j₂.succ) := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hle : j₁.succ ≤ j₂.castSucc := Nat.succ_le_of_lt hlt
    have heq : G.node k j₁.succ = G.node k j₂.castSucc :=
      le_antisymm ((G.node_strictMono k).monotone hle) (h₂.1.trans h₁.2)
    exact Or.inl ⟨congrArg Fin.val ((G.node_strictMono k).injective heq),
      le_antisymm h₁.2 (heq ▸ h₂.1)⟩
  · have hle : j₂.succ ≤ j₁.castSucc := Nat.succ_le_of_lt hgt
    have heq : G.node k j₂.succ = G.node k j₁.castSucc :=
      le_antisymm ((G.node_strictMono k).monotone hle) (h₁.1.trans h₂.2)
    exact Or.inr ⟨congrArg Fin.val ((G.node_strictMono k).injective heq),
      le_antisymm h₂.2 (heq ▸ h₁.1)⟩

/-- Distinct Cartesian faces intersect in a `μHE[d - 1]`-null set. -/
theorem face_pairwise_null : Pairwise fun σ σ' : G.FaceIdx ↦
    μHE[d - 1] (G.faceSet σ ∩ G.faceSet σ') = 0 := by
  intro σ σ' hne
  by_cases hax : σ.axis = σ'.axis
  · by_cases hsl : σ.slice.1 = σ'.slice.1
    · have hm : ∃ m, ∃ hm₁ : m ≠ σ.axis, ∃ hm₂ : m ≠ σ'.axis,
          σ.trans m hm₁ ≠ σ'.trans m hm₂ := by
        by_contra hall; push Not at hall; apply hne
        cases σ with | mk ax₁ sl₁ tr₁ =>
        cases σ' with | mk ax₂ sl₂ tr₂ =>
        dsimp at hax hsl hall; subst hax
        obtain rfl : sl₁ = sl₂ := Fin.ext hsl
        congr 1; funext m hm; exact hall m hm hm
      obtain ⟨m, hm₁, hm₂, htrne⟩ := hm
      have hsub : G.faceSet σ ∩ G.faceSet σ' ⊆
          {x | x σ.axis = G.node σ.axis σ.slice ∧ x m = G.node m (σ.trans m hm₁).succ} ∪
          {x | x σ.axis = G.node σ.axis σ.slice ∧ x m = G.node m (σ'.trans m hm₂).succ} :=
        fun x ⟨hx₁, hx₂⟩ ↦
          (G.inter_Icc_node_eq htrne (hx₁.2 m hm₁) (hx₂.2 m hm₂)).elim
            (fun h ↦ Or.inl ⟨hx₁.1, h.2⟩) (fun h ↦ Or.inr ⟨hx₁.1, h.2⟩)
      exact measure_mono_null hsub <| measure_union_null
        (hausdorff_codimTwo_eq_zero hm₁.symm _ _) (hausdorff_codimTwo_eq_zero hm₁.symm _ _)
    · have hempty : G.faceSet σ ∩ G.faceSet σ' = ∅ := by
        ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]; rintro ⟨hx₁, hx₂⟩
        cases σ with | mk ax₁ sl₁ tr₁ =>
        cases σ' with | mk ax₂ sl₂ tr₂ =>
        dsimp at hax hsl; subst hax
        exact hsl (congrArg Fin.val ((G.node_strictMono ax₁).injective (hx₁.1.symm.trans hx₂.1)))
      rw [hempty, measure_empty]
  · exact measure_mono_null (t := {x | x σ.axis = G.node σ.axis σ.slice ∧
        x σ'.axis = G.node σ'.axis σ'.slice}) (fun x ⟨hx₁, hx₂⟩ ↦ ⟨hx₁.1, hx₂.1⟩)
      (hausdorff_codimTwo_eq_zero hax (G.node σ.axis σ.slice) (G.node σ'.axis σ'.slice))

private lemma inter_closedCells_eq_or_null {K L : G.CellIdx} (hKL : K ≠ L) :
    (∃ σ ∈ G.intFacesFinset, G.closedCellSet K ∩ G.closedCellSet L = G.faceSet σ) ∨
      μHE[d - 1] (G.closedCellSet K ∩ G.closedCellSet L) = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, K k ≠ L k := Function.ne_iff.1 hKL
  by_cases hother : ∃ m, m ≠ k ∧ K m ≠ L m
  · right
    obtain ⟨m, hmk, hm⟩ := hother
    have hsub : G.closedCellSet K ∩ G.closedCellSet L ⊆
        ({x | x k = G.node k (K k).succ} ∪ {x | x k = G.node k (L k).succ}) ∩
        ({x | x m = G.node m (K m).succ} ∪ {x | x m = G.node m (L m).succ}) := fun x ⟨hxK, hxL⟩ ↦
      ⟨(G.inter_Icc_node_eq hk (hxK k) (hxL k)).elim (Or.inl ·.2) (Or.inr ·.2),
       (G.inter_Icc_node_eq hm (hxK m) (hxL m)).elim (Or.inl ·.2) (Or.inr ·.2)⟩
    refine measure_mono_null hsub ?_
    rw [union_inter_distrib_right, inter_union_distrib_left, inter_union_distrib_left]
    exact measure_union_null
      (measure_union_null (hausdorff_codimTwo_eq_zero hmk.symm _ _)
        (hausdorff_codimTwo_eq_zero hmk.symm _ _))
      (measure_union_null (hausdorff_codimTwo_eq_zero hmk.symm _ _)
        (hausdorff_codimTwo_eq_zero hmk.symm _ _))
  · push Not at hother
    have hadj {A B : G.CellIdx} (hAB : (A k).1 + 1 = (B k).1)
        (hrest : ∀ m ≠ k, A m = B m) :
        ∃ σ ∈ G.intFacesFinset, G.closedCellSet A ∩ G.closedCellSet B = G.faceSet σ := by
      let σ : G.FaceIdx := ⟨k, (A k).succ, fun m _ ↦ A m⟩
      refine ⟨σ, Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.succ_pos _, by
        change (A k).1 + 1 < G.nCells k; omega⟩, ?_⟩
      ext x; simp only [mem_inter_iff, closedCellSet, faceSet, σ, mem_ofPred_eq]
      constructor
      · rintro ⟨hxA, hxB⟩
        have hneAB : A k ≠ B k := fun h ↦ by have := congrArg Fin.val h; omega
        have hxk := (G.inter_Icc_node_eq hneAB (hxA k) (hxB k)).resolve_right (by omega)
        exact ⟨hxk.2, fun m _ ↦ hxA m⟩
      · rintro ⟨hxk, hxm⟩
        refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
        · by_cases hm : m = k
          · subst hm; rw [hxk]; exact ⟨(G.node_castSucc_lt_succ m (A m)).le, le_rfl⟩
          · exact hxm m hm
        · by_cases hm : m = k
          · subst hm; rw [hxk, show (A m).succ = (B m).castSucc from Fin.ext hAB]
            exact ⟨le_rfl, (G.node_castSucc_lt_succ m (B m)).le⟩
          · rw [← hrest m hm]; exact hxm m hm
    by_cases h1 : (K k).1 + 1 = (L k).1
    · exact Or.inl (hadj h1 hother)
    by_cases h2 : (L k).1 + 1 = (K k).1
    · obtain ⟨σ, hσ, heq⟩ := hadj h2 (fun m hm ↦ (hother m hm).symm)
      exact Or.inl ⟨σ, hσ, inter_comm _ _ ▸ heq⟩
    · right
      have hempty : G.closedCellSet K ∩ G.closedCellSet L = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun x ⟨hxK, hxL⟩ ↦
          (G.inter_Icc_node_eq hk (hxK k) (hxL k)).elim (fun h ↦ h1 h.1) (fun h ↦ h2 h.1)
      rw [hempty, measure_empty]

private lemma neuBoundary_isClosed : IsClosed G.neuBoundary := by
  refine isClosed_iUnion_of_finite fun k ↦ isClosed_iUnion_of_finite fun s ↦
    isClosed_iUnion_of_finite fun _ ↦ ?_
  have hcl : IsClosed G.closedDomain := by
    rw [show G.closedDomain = ⋂ m : Fin d, (EuclideanSpace.proj m) ⁻¹' Icc 0 (G.length m) by
      ext x; simp [closedDomain]]
    exact isClosed_iInter fun m ↦ isClosed_Icc.preimage (EuclideanSpace.proj m).continuous
  exact hcl.inter (isClosed_eq (EuclideanSpace.proj k).continuous continuous_const)

private def faceNeighbor (σ : G.FaceIdx) (i : Fin (G.nCells σ.axis)) : G.CellIdx :=
  fun m ↦ if hm : m = σ.axis then hm ▸ i else σ.trans m hm

private lemma faceNeighbor_axis (σ : G.FaceIdx) (i : Fin (G.nCells σ.axis)) :
    G.faceNeighbor σ i σ.axis = i := by simp [faceNeighbor]

private lemma faceNeighbor_ne (σ : G.FaceIdx) (i : Fin (G.nCells σ.axis)) {m : Fin d}
    (hm : m ≠ σ.axis) : G.faceNeighbor σ i m = σ.trans m hm := by simp [faceNeighbor, hm]

private lemma boundary_face_spec_aux (σ : G.FaceIdx) (s : Bool)
    (hs : σ.slice.1 = if s then G.nCells σ.axis else 0) :
    (∃! K : G.CellIdx, σ ∈ G.cellFacesFinset K) ∧
      G.faceSet σ ⊆ frontier G.domain ∧ G.faceSet σ ⊆ G.sideSet σ.axis s := by
  have hpos := G.nCells_pos σ.axis
  let i₀ : Fin (G.nCells σ.axis) := if s then ⟨G.nCells σ.axis - 1, by omega⟩ else ⟨0, hpos⟩
  let K : G.CellIdx := G.faceNeighbor σ i₀
  have hKax : K σ.axis = i₀ := G.faceNeighbor_axis σ i₀
  have hKmem : σ ∈ G.cellFacesFinset K := by
    rw [G.mem_cellFacesFinset_iff]
    refine ⟨?_, fun m hm ↦ (G.faceNeighbor_ne σ i₀ hm).symm⟩
    cases s
    · left; rw [hKax]; exact Fin.ext (by simpa [i₀] using hs)
    · right; rw [hKax]
      exact Fin.ext (by
        simp only [i₀, ↓reduceIte, Fin.val_succ]; simp only [↓reduceIte] at hs; omega)
  have huniq : ∀ M : G.CellIdx, σ ∈ G.cellFacesFinset M → M = K := fun M hM ↦ by
    rw [G.mem_cellFacesFinset_iff] at hM; funext m
    by_cases hm : m = σ.axis
    · subst hm; rw [hKax]
      cases s
      · simp only [Bool.false_eq_true, ↓reduceIte] at hs
        have hi₀ : i₀.1 = 0 := by simp [i₀]
        rcases hM.1 with h | h
        · exact Fin.ext (by have hv : σ.slice.1 = (M σ.axis).1 := congrArg Fin.val h; omega)
        · exact absurd (congrArg Fin.val h) (by change σ.slice.1 ≠ (M σ.axis).1 + 1; omega)
      · simp only [↓reduceIte] at hs
        have hi₀ : i₀.1 = G.nCells σ.axis - 1 := by simp [i₀]
        rcases hM.1 with h | h
        · exact absurd (congrArg Fin.val h)
            (by have := (M σ.axis).2; change σ.slice.1 ≠ (M σ.axis).1; omega)
        · exact Fin.ext (by have hv : σ.slice.1 = (M σ.axis).1 + 1 := congrArg Fin.val h; omega)
    · change M m = G.faceNeighbor σ i₀ m
      rw [G.faceNeighbor_ne σ i₀ hm]; exact (hM.2 m hm).symm
  have hnode : G.node σ.axis σ.slice = if s then G.length σ.axis else 0 := by
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢
      rw [show σ.slice = 0 from Fin.ext hs, G.node_zero]
    · simp only [↓reduceIte] at hs ⊢
      rw [show σ.slice = Fin.last (G.nCells σ.axis) from Fin.ext hs]; rfl
  have hdom : ∀ x ∈ G.faceSet σ, x ∈ G.closedDomain := fun x hx m ↦ by
    by_cases hm : m = σ.axis
    · subst hm; rw [hx.1]; exact ⟨G.node_nonneg _ _, G.node_le_length _ _⟩
    · exact ⟨(G.node_nonneg m _).trans (hx.2 m hm).1,
        (hx.2 m hm).2.trans (G.node_le_length m _)⟩
  refine ⟨⟨K, hKmem, huniq⟩, fun x hx ↦ ?_, fun x hx ↦ ⟨hdom x hx, hx.1.trans hnode⟩⟩
  rw [domain, box_frontier_eq G.length_pos]
  refine ⟨hdom x hx, σ.axis, ?_⟩
  cases s
  · left; exact hx.1.trans (by simpa using hnode)
  · right; exact hx.1.trans (by simpa using hnode)

/-- The union of boundary faces selected by side flag `b` equals the union of the corresponding
box boundary sides. -/
theorem iUnion_sideFaces_eq (b : Bool) :
    (⋃ σ ∈ Finset.univ.filter (fun σ : G.FaceIdx ↦
        (σ.slice.1 = 0 ∧ G.isDirichlet σ.axis false = b) ∨
        (σ.slice.1 = G.nCells σ.axis ∧ G.isDirichlet σ.axis true = b)), G.faceSet σ) =
      ⋃ (k : Fin d) (s : Bool) (_ : G.isDirichlet k s = b), G.sideSet k s := by
  refine subset_antisymm (iUnion₂_subset fun σ hσ ↦ ?_) fun x hx ↦ ?_
  · rw [Finset.mem_filter] at hσ
    rcases hσ.2 with ⟨h0, hb⟩ | ⟨hN, hb⟩
    · exact (G.boundary_face_spec_aux σ false h0).2.2.trans fun x hx ↦
        mem_iUnion.2 ⟨σ.axis, mem_iUnion.2 ⟨false, mem_iUnion.2 ⟨hb, hx⟩⟩⟩
    · exact (G.boundary_face_spec_aux σ true hN).2.2.trans fun x hx ↦
        mem_iUnion.2 ⟨σ.axis, mem_iUnion.2 ⟨true, mem_iUnion.2 ⟨hb, hx⟩⟩⟩
  · simp only [mem_iUnion, sideSet, mem_ofPred_eq] at hx
    obtain ⟨k, s, hb, hxdom, hxs⟩ := hx
    choose j hj using fun m ↦ G.exists_interval_mem m (hxdom m)
    let sl : Fin (G.nCells k + 1) := if s then Fin.last (G.nCells k) else 0
    refine mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      (show x ∈ G.faceSet ⟨k, sl, fun m _ ↦ j m⟩ from ⟨?_, fun m _ ↦ hj m⟩)
    · cases s
      · exact Or.inl ⟨rfl, hb⟩
      · exact Or.inr ⟨rfl, hb⟩
    · cases s
      · change x k = G.node k 0; rw [G.node_zero k]; simpa using hxs
      · simpa [sl, length] using hxs

/-! ### 4. Construction of `AdmissibleMesh` on a Non-Uniform Cartesian Grid -/

/-- Realize the non-uniform Cartesian grid `G` as a canonical `AdmissibleMesh` on
`(G.domain, G.dirBoundary, G.neuBoundary)`. -/
@[expose]
def toAdmissibleMesh : AdmissibleMesh.{0, 0} d G.domain G.dirBoundary G.neuBoundary where
  Cell := G.CellIdx
  Face := G.FaceIdx
  cellFintype := inferInstance
  faceFintype := inferInstance
  cellNonempty := ⟨fun k ↦ ⟨0, G.nCells_pos k⟩⟩
  dim_pos := G.dim_pos
  cell := G.cellSet
  cell_nonempty K := ⟨G.cellCenter K, fun k ↦ by
    have hlt := G.node_castSucc_lt_succ k (K k)
    rw [G.cellCenter_apply K k]; exact ⟨by linarith, by linarith⟩⟩
  cell_isBounded K := box_isBounded.subset fun x hx k ↦ ⟨(hx k).1.le, (hx k).2.le⟩
  cell_polyhedral := G.cell_polyhedral
  cell_subset K x hx k :=
    ⟨(G.node_nonneg k _).trans_lt (hx k).1, (hx k).2.trans_le (G.node_le_length k _)⟩
  cell_pairwise_disjoint _ _ hKL := G.cell_disjoint hKL
  iUnion_closure_cell := by
    simp_rw [G.cellSet_closure, G.domain_closure]
    refine subset_antisymm (iUnion_subset fun K x hx k ↦
      ⟨(G.node_nonneg k _).trans (hx k).1, (hx k).2.trans (G.node_le_length k _)⟩) fun x hx ↦ ?_
    choose j hj using fun k ↦ G.exists_interval_mem k (hx k)
    exact mem_iUnion.2 ⟨j, hj⟩
  face := G.faceSet
  faceNormal σ := basisVec σ.axis
  faceOffset σ := G.node σ.axis σ.slice
  faceNormal_norm σ := norm_basisVec σ.axis
  face_subset_hyperplane σ x hx := by simpa [inner_basisVec] using hx.1
  face_isClosed := G.faceSet_isClosed
  face_isBounded σ := box_isBounded (a := fun _ ↦ 0) (b := G.length) |>.subset fun x hx m ↦ by
    by_cases hm : m = σ.axis
    · subst hm; rw [hx.1]; exact ⟨G.node_nonneg _ _, G.node_le_length _ _⟩
    · exact ⟨(G.node_nonneg m _).trans (hx.2 m hm).1, (hx.2 m hm).2.trans (G.node_le_length m _)⟩
  face_convex σ x hx y hy a b ha hb hab := by
    refine ⟨?_, fun m hm ↦ convex_Icc _ _ (hx.2 m hm) (hy.2 m hm) ha hb hab⟩
    change a * x σ.axis + b * y σ.axis = G.node σ.axis σ.slice
    rw [hx.1, hy.1, ← add_mul, hab, one_mul]
  face_hausdorff_pos := G.hausdorff_face_pos
  face_pairwise_null := G.face_pairwise_null
  cellFaces := G.cellFacesFinset
  frontier_cell_eq K := by
    rw [cellSet, box_frontier_eq fun k ↦ G.node_castSucc_lt_succ k (K k)]
    ext x; simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hcc, k, hlow | hhi⟩
      · refine ⟨G.cellSideFace K k false,
          Finset.mem_image.2 ⟨(k, false), Finset.mem_univ _, rfl⟩, ?_⟩
        exact ⟨by simpa [cellSideFace] using hlow, fun m _ ↦ hcc m⟩
      · refine ⟨G.cellSideFace K k true,
          Finset.mem_image.2 ⟨(k, true), Finset.mem_univ _, rfl⟩, ?_⟩
        exact ⟨by simpa [cellSideFace] using hhi, fun m _ ↦ hcc m⟩
    · rintro ⟨σ, hσ, hx⟩
      rw [G.mem_cellFacesFinset_iff] at hσ
      refine ⟨fun m ↦ ?_, σ.axis, ?_⟩
      · by_cases hm : m = σ.axis
        · subst hm; rw [hx.1]
          rcases hσ.1 with h | h <;> rw [h]
          · exact ⟨le_rfl, (G.node_castSucc_lt_succ σ.axis (K σ.axis)).le⟩
          · exact ⟨(G.node_castSucc_lt_succ σ.axis (K σ.axis)).le, le_rfl⟩
        · simpa [hσ.2 m hm] using hx.2 m hm
      · rcases hσ.1 with h | h
        · exact Or.inl (hx.1.trans (by rw [h]))
        · exact Or.inr (hx.1.trans (by rw [h]))
  iUnion_cellFaces := by
    ext σ; simp only [mem_iUnion, Finset.mem_coe, mem_univ, iff_true]
    by_cases h0 : σ.slice.1 < G.nCells σ.axis
    · refine ⟨G.faceNeighbor σ ⟨σ.slice.1, h0⟩, G.mem_cellFacesFinset_iff.2
        ⟨Or.inl (by rw [G.faceNeighbor_axis]; exact Fin.ext rfl),
         fun m hm ↦ (G.faceNeighbor_ne σ _ hm).symm⟩⟩
    · have hpos : 0 < σ.slice.1 := by have := G.nCells_pos σ.axis; omega
      refine ⟨G.faceNeighbor σ ⟨σ.slice.1 - 1, by omega⟩, G.mem_cellFacesFinset_iff.2
        ⟨Or.inr (by rw [G.faceNeighbor_axis]; exact Fin.ext (by simp; omega)),
         fun m hm ↦ (G.faceNeighbor_ne σ _ hm).symm⟩⟩
  outNormal := G.cellOutNormal
  outNormal_norm K σ _ := by
    unfold cellOutNormal; split_ifs <;> simp [norm_basisVec]
  outNormal_parallel K σ _ := by
    unfold cellOutNormal; split_ifs <;> simp
  outNormal_strict_outward K σ hσ x hx y hy := by
    rw [G.mem_cellFacesFinset_iff] at hσ; unfold cellOutNormal
    split_ifs with hhi
    · rw [inner_sub_left, inner_basisVec, inner_basisVec, hy.1, hhi]; linarith [(hx σ.axis).2]
    · have hlo : σ.slice = (K σ.axis).castSucc := hσ.1.resolve_right hhi
      rw [inner_neg_right, inner_sub_left, inner_basisVec, inner_basisVec, hy.1, hlo]
      linarith [(hx σ.axis).1]
  intFaces := G.intFacesFinset
  dirFaces := G.dirFacesFinset
  neuFaces := G.neuFacesFinset
  disjoint_int_dir := Finset.disjoint_filter.2 fun σ _ hI hD ↦ by
    obtain ⟨h0, hN⟩ := hI; rcases hD with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  disjoint_int_neu := Finset.disjoint_filter.2 fun σ _ hI hN ↦ by
    obtain ⟨h0, hM⟩ := hI; rcases hN with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  disjoint_dir_neu := Finset.disjoint_filter.2 fun σ _ hD hN ↦ by
    have hpos := G.nCells_pos σ.axis
    rcases hD with ⟨h0, hd⟩ | ⟨hM, hd⟩ <;> rcases hN with ⟨h0', hn⟩ | ⟨hM', hn⟩ <;>
      first | omega | (rw [hd] at hn; cases hn)
  faces_partition := by
    ext σ; simp only [mem_union, Finset.mem_coe, intFacesFinset, dirFacesFinset, neuFacesFinset,
      Finset.mem_filter, Finset.mem_univ, true_and, mem_univ, iff_true, isInternalFace, isDirFace,
      isNeuFace]
    by_cases h0 : σ.slice.1 = 0
    · cases hb : G.isDirichlet σ.axis false
      · exact Or.inr (Or.inl ⟨h0, rfl⟩)
      · exact Or.inl (Or.inr (Or.inl ⟨h0, rfl⟩))
    · by_cases hN : σ.slice.1 = G.nCells σ.axis
      · cases hb : G.isDirichlet σ.axis true
        · exact Or.inr (Or.inr ⟨hN, rfl⟩)
        · exact Or.inl (Or.inr (Or.inr ⟨hN, rfl⟩))
      · exact Or.inl (Or.inl ⟨Nat.pos_of_ne_zero h0,
          Nat.lt_of_le_of_ne (Nat.le_of_lt_succ σ.slice.2) hN⟩)
  intFaces_spec σ hσ := by
    rw [intFacesFinset, Finset.mem_filter] at hσ; obtain ⟨h0, hN⟩ := hσ.2
    let K : G.CellIdx := G.faceNeighbor σ ⟨σ.slice.1 - 1, by omega⟩
    let L : G.CellIdx := G.faceNeighbor σ ⟨σ.slice.1, hN⟩
    have hKax : K σ.axis = ⟨σ.slice.1 - 1, by omega⟩ := G.faceNeighbor_axis σ _
    have hLax : L σ.axis = ⟨σ.slice.1, hN⟩ := G.faceNeighbor_axis σ _
    have hKL : K ≠ L := fun heq ↦ by
      have := congrArg Fin.val (congrFun heq σ.axis); rw [hKax, hLax] at this; dsimp at this; omega
    have hKs : (K σ.axis).succ = σ.slice := by rw [hKax]; exact Fin.ext (by simp; omega)
    have hLc : (L σ.axis).castSucc = σ.slice := by rw [hLax]; exact Fin.ext rfl
    refine ⟨K, L, hKL, fun M ↦ ?_, ?_⟩
    · rw [G.mem_cellFacesFinset_iff]; constructor
      · rintro ⟨hsl, htr⟩
        rcases hsl with h | h
        · right; funext m; by_cases hm : m = σ.axis
          · subst hm; rw [hLax]; exact Fin.ext (congrArg Fin.val h).symm
          · change M m = G.faceNeighbor σ _ m
            rw [G.faceNeighbor_ne σ _ hm]; exact (htr m hm).symm
        · left; funext m; by_cases hm : m = σ.axis
          · subst hm; rw [hKax]
            have hv : σ.slice.1 = (M σ.axis).1 + 1 := congrArg Fin.val h
            exact Fin.ext (by dsimp; omega)
          · change M m = G.faceNeighbor σ _ m
            rw [G.faceNeighbor_ne σ _ hm]; exact (htr m hm).symm
      · rintro (rfl | rfl)
        · exact ⟨Or.inr hKs.symm, fun m hm ↦ (G.faceNeighbor_ne σ _ hm).symm⟩
        · exact ⟨Or.inl hLc.symm, fun m hm ↦ (G.faceNeighbor_ne σ _ hm).symm⟩
    · rw [G.cellSet_closure, G.cellSet_closure]
      ext x; simp only [mem_inter_iff, closedCellSet, faceSet, mem_ofPred_eq]
      constructor
      · rintro ⟨hxK, hxL⟩
        have h1 := (hxK σ.axis).2; rw [hKs] at h1
        have h2 := (hxL σ.axis).1; rw [hLc] at h2
        exact ⟨le_antisymm h1 h2, fun m hm ↦ by simpa [K, G.faceNeighbor_ne σ _ hm] using hxK m⟩
      · rintro ⟨hxax, hxm⟩
        refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
        · by_cases hm : m = σ.axis
          · subst hm; rw [hxax, ← hKs]; exact ⟨(G.node_castSucc_lt_succ _ _).le, le_rfl⟩
          · simpa [K, G.faceNeighbor_ne σ _ hm] using hxm m hm
        · by_cases hm : m = σ.axis
          · subst hm; rw [hxax, ← hLc]; exact ⟨le_rfl, (G.node_castSucc_lt_succ _ _).le⟩
          · simpa [L, G.faceNeighbor_ne σ _ hm] using hxm m hm
  inter_closure_cells_eq_or_null K L hKL := by
    rw [G.cellSet_closure, G.cellSet_closure]; exact G.inter_closedCells_eq_or_null hKL
  dirFaces_spec σ hσ := by
    rw [dirFacesFinset, Finset.mem_filter] at hσ
    rcases hσ.2 with ⟨h0, hd⟩ | ⟨hN, hd⟩
    · obtain ⟨hu, hfr, hside⟩ := G.boundary_face_spec_aux σ false h0
      exact ⟨hu, hfr, hside.trans fun x hx ↦
        mem_iUnion.2 ⟨σ.axis, mem_iUnion.2 ⟨false, mem_iUnion.2 ⟨hd, hx⟩⟩⟩⟩
    · obtain ⟨hu, hfr, hside⟩ := G.boundary_face_spec_aux σ true hN
      exact ⟨hu, hfr, hside.trans fun x hx ↦
        mem_iUnion.2 ⟨σ.axis, mem_iUnion.2 ⟨true, mem_iUnion.2 ⟨hd, hx⟩⟩⟩⟩
  neuFaces_spec σ hσ := by
    rw [neuFacesFinset, Finset.mem_filter] at hσ
    rcases hσ.2 with ⟨h0, hn⟩ | ⟨hN, hn⟩
    · obtain ⟨hu, hfr, hside⟩ := G.boundary_face_spec_aux σ false h0
      exact ⟨hu, hfr, hside.trans fun x hx ↦ subset_closure <|
        mem_iUnion.2 ⟨σ.axis, mem_iUnion.2 ⟨false, mem_iUnion.2 ⟨hn, hx⟩⟩⟩⟩
    · obtain ⟨hu, hfr, hside⟩ := G.boundary_face_spec_aux σ true hN
      exact ⟨hu, hfr, hside.trans fun x hx ↦ subset_closure <|
        mem_iUnion.2 ⟨σ.axis, mem_iUnion.2 ⟨true, mem_iUnion.2 ⟨hn, hx⟩⟩⟩⟩
  iUnion_dirFaces := G.iUnion_sideFaces_eq true
  iUnion_neuFaces := by rw [G.neuBoundary_isClosed.closure_eq]; exact G.iUnion_sideFaces_eq false
  center := G.cellCenter
  center_injective K L heq := by
    funext k; by_contra hne
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v k) heq
    rw [G.cellCenter_apply K k, G.cellCenter_apply L k] at hval
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have h1 := G.node_castSucc_lt_succ k (K k)
      have hle : (K k).succ ≤ (L k).castSucc := Nat.succ_le_of_lt hlt
      have h2 := (G.node_strictMono k).monotone hle
      have h3 := G.node_castSucc_lt_succ k (L k); linarith
    · have h1 := G.node_castSucc_lt_succ k (L k)
      have hle : (L k).succ ≤ (K k).castSucc := Nat.succ_le_of_lt hgt
      have h2 := (G.node_strictMono k).monotone hle
      have h3 := G.node_castSucc_lt_succ k (K k); linarith
  center_mem K k := by
    have hlt := G.node_castSucc_lt_succ k (K k)
    rw [G.cellCenter_apply K k]; exact ⟨by linarith, by linarith⟩
  int_orthogonal σ _ K L _ hK hL := by
    rw [G.mem_cellFacesFinset_iff] at hK hL
    have heq_other : ∀ m ≠ σ.axis, K m = L m := fun m hm ↦ (hK.2 m hm).symm.trans (hL.2 m hm)
    unfold cellOutNormal
    split_ifs with hhi
    · refine ⟨G.cellCenter L σ.axis - G.cellCenter K σ.axis, ?_⟩
      ext m; by_cases hm : m = σ.axis
      · subst hm; simp [basisVec_apply]
      · simp [basisVec_apply, hm, G.cellCenter_apply, heq_other m hm]
    · refine ⟨G.cellCenter K σ.axis - G.cellCenter L σ.axis, ?_⟩
      ext m; by_cases hm : m = σ.axis
      · subst hm; simp [basisVec_apply]
      · simp [basisVec_apply, hm, G.cellCenter_apply, heq_other m hm]
  boundary_orthogonal σ _ K hK := by
    rw [G.mem_cellFacesFinset_iff] at hK
    let xσ : EuclideanSpace ℝ (Fin d) :=
      (EuclideanSpace.equiv (Fin d) ℝ).symm fun m ↦
        if m = σ.axis then G.node σ.axis σ.slice else G.cellCenter K m
    refine ⟨xσ, ⟨by simp [xσ], fun m hm ↦ ?_⟩, ?_⟩
    · have hlt := G.node_castSucc_lt_succ m (K m)
      change (if m = σ.axis then G.node σ.axis σ.slice else G.cellCenter K m) ∈
        Icc (G.node m (σ.trans m hm).castSucc) (G.node m (σ.trans m hm).succ)
      rw [ite_eq_right hm, hK.2 m hm, G.cellCenter_apply K m]; exact ⟨by linarith, by linarith⟩
    · unfold cellOutNormal
      split_ifs with hhi
      · refine ⟨G.node σ.axis σ.slice - G.cellCenter K σ.axis, ?_⟩
        ext m; by_cases hm : m = σ.axis
        · subst hm; simp [xσ, basisVec_apply]
        · simp [xσ, basisVec_apply, hm]
      · refine ⟨G.cellCenter K σ.axis - G.node σ.axis σ.slice, ?_⟩
        ext m; by_cases hm : m = σ.axis
        · subst hm; simp [xσ, basisVec_apply]
        · simp [xσ, basisVec_apply, hm]

end CartesianGrid

/-! ### 5. Concrete 2D Non-Uniform Mixed-Boundary Nontrivial Witness -/

/-- Concrete 2D non-uniform `2 × 2` Cartesian grid with widths `(1, 1/10)` along both axes,
Dirichlet boundaries on the `x₀`-sides, and Neumann boundaries on the `x₁`-sides. -/
@[expose]
def cartesianWitness2D : CartesianGrid 2 where
  dim_pos := by decide
  nCells _ := 2
  nCells_pos _ := by decide
  width _ j := if j.1 = 0 then 1 else 1 / 10
  width_pos _ j := by split_ifs <;> norm_num
  isDirichlet k _ := decide (k = 0)

/-- Non-vacuity witness: there exists a nontrivial 2D admissible TPFA mesh on a non-uniform grid
with nonempty internal, Dirichlet, and Neumann face families and `Nontrivial` cell type. -/
theorem exists_nontrivial_admissibleMesh_2D :
    ∃ (Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin 2))) (M : AdmissibleMesh.{0, 0} 2 Ω ΓD ΓN),
      Nontrivial M.Cell ∧ M.intFaces.Nonempty ∧ M.dirFaces.Nonempty ∧ M.neuFaces.Nonempty := by
  let G := cartesianWitness2D
  let M := G.toAdmissibleMesh
  refine ⟨G.domain, G.dirBoundary, G.neuBoundary, M, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨fun _ ↦ (0 : Fin 2), fun _ ↦ (1 : Fin 2), fun h ↦ ?_⟩⟩
    exact absurd (congrFun h 0) (by decide)
  · refine ⟨⟨0, ⟨1, by decide⟩, fun _ _ ↦ (0 : Fin 2)⟩,
      @Finset.mem_filter _ _ G.instDecidablePredIsInternalFace _ _ |>.2 ⟨Finset.mem_univ _, ?_⟩⟩
    exact ⟨by decide, by decide⟩
  · refine ⟨⟨0, ⟨0, by decide⟩, fun _ _ ↦ (0 : Fin 2)⟩,
      @Finset.mem_filter _ _ G.instDecidablePredIsDirFace _ _ |>.2 ⟨Finset.mem_univ _, ?_⟩⟩
    exact Or.inl ⟨rfl, rfl⟩
  · refine ⟨⟨1, ⟨0, by decide⟩, fun _ _ ↦ (0 : Fin 2)⟩,
      @Finset.mem_filter _ _ G.instDecidablePredIsNeuFace _ _ |>.2 ⟨Finset.mem_univ _, ?_⟩⟩
    exact Or.inl ⟨rfl, rfl⟩

end PaperLib.NumericalAnalysis.TPFA
