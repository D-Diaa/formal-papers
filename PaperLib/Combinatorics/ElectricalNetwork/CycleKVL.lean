/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ElectricalNetwork.SusceptancePTDF
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Cycle Incidence Matrices, Circulation Subspaces, and Kirchhoff's Voltage Law

Algebraic graph-theoretic and linear-algebraic duality between nodal phase-angle (`B`–`θ`) DC
equations and cycle-based Kirchhoff's voltage law (KVL) on directed networks `(V, E, u, v)` with
finite edge set `E` and vertex–edge incidence matrix `ElectricalNetwork.directedIncidenceMatrix`:
circulations and cycle-basis matrices, orthogonal complementarity of coboundary and circulation
subspaces, exact equivalence between cycle-basis KVL and nodal phase-angle DC equations with flow
uniqueness and angle-bound transfer, and canonical acyclic feeder and three-bus triangle witnesses.

## Main declarations

- `ElectricalNetwork.IsCirculation`, `ElectricalNetwork.circulationSubmodule`,
  `ElectricalNetwork.isCirculation_iff_forall`,
  `ElectricalNetwork.isCirculation_iff_sum_toNode_eq_sum_fromNode`,
  `ElectricalNetwork.IsCycleMatrix`, `ElectricalNetwork.isCycleMatrix_iff_forall_col_isCirculation`,
  `ElectricalNetwork.IsCycleBasisMatrix`, `ElectricalNetwork.IsIndepCycleBasisMatrix`,
  `ElectricalNetwork.IsIndepCycleBasisMatrix.existsUnique_mulVec_of_isCirculation`,
  `ElectricalNetwork.IsIndepCycleBasisMatrix.finrank_circulationSubmodule_eq_card`.
- `ElectricalNetwork.potentialDiffLin`, `ElectricalNetwork.coboundarySubmodule`,
  `ElectricalNetwork.dotProduct_potentialDiffLin`,
  `ElectricalNetwork.dotProduct_potentialDiffLin_of_isCirculation`,
  `ElectricalNetwork.mulVec_transpose_potentialDiffLin_eq_zero`,
  `ElectricalNetwork.finrank_coboundarySubmodule_add_finrank_circulationSubmodule`,
  `ElectricalNetwork.mem_coboundarySubmodule_iff_forall_isCirculation`,
  `ElectricalNetwork.exists_potential_iff_forall_isCirculation`,
  `ElectricalNetwork.isCirculation_iff_forall_potentialDiffLin`,
  `ElectricalNetwork.isCompl_coboundarySubmodule_circulationSubmodule`,
  `ElectricalNetwork.exists_potential_of_cycleBasis_orthog`,
  `ElectricalNetwork.exists_potential_iff_sum_cycleMat_mul_eq_zero`.
- `ElectricalNetwork.IsCycleKVL`, `ElectricalNetwork.isCycleKVL_iff_mulVec_eq_zero`,
  `ElectricalNetwork.isCycleKVL_of_potential`, `ElectricalNetwork.isCycleKVL_of_potential_div`,
  `ElectricalNetwork.isCycleKVL_iff_exists_potential_mul`,
  `ElectricalNetwork.isCycleKVL_iff_exists_potential`,
  `ElectricalNetwork.isCycleKVL_iff_exists_lineSusceptanceMatrix_mulVec`,
  `ElectricalNetwork.exists_potential_dc_balance_iff_cycleKVL`,
  `ElectricalNetwork.eq_of_dc_balance_and_cycleKVL`,
  `ElectricalNetwork.abs_flow_le_iff_abs_potential_diff_le`,
  `ElectricalNetwork.exists_potential_with_angle_bounds_iff_cycleKVL`.
- `ElectricalNetwork.isIndepCycleBasisMatrix_of_circulationSubmodule_eq_bot`,
  `ElectricalNetwork.circulationSubmodule_radial_eq_bot`,
  `ElectricalNetwork.radial_acyclic_cycleKVL_witness`,
  `ElectricalNetwork.triangle_isCirculation_iff`,
  `ElectricalNetwork.triangle_isIndepCycleBasisMatrix`,
  `ElectricalNetwork.triangle_feasible_flow_witness`,
  `ElectricalNetwork.triangle_circulation_sharpness_witness`.
-/

@[expose] public section

open Matrix

namespace ElectricalNetwork

/-! ### 1. Circulations, Cycle Incidence Matrices, and Cycle Bases -/

section Circulation

variable {V E : Type*} [Fintype E] [DecidableEq V]

/-- An edge vector `w : E → ℝ` is a circulation on the directed network `(fromNode, toNode)` if it
lies in the kernel of `directedIncidenceMatrix fromNode toNode`, i.e., `A *ᵥ w = 0`. -/
def IsCirculation (fromNode toNode : E → V) (w : E → ℝ) : Prop :=
  directedIncidenceMatrix fromNode toNode *ᵥ w = 0

theorem isCirculation_def (fromNode toNode : E → V) (w : E → ℝ) :
    IsCirculation fromNode toNode w = (directedIncidenceMatrix fromNode toNode *ᵥ w = 0) := rfl

@[simp, grind =]
theorem isCirculation_iff (fromNode toNode : E → V) (w : E → ℝ) :
    IsCirculation fromNode toNode w ↔ directedIncidenceMatrix fromNode toNode *ᵥ w = 0 := Iff.rfl

/-- Pointwise vertex characterization of a circulation: for every vertex `n : V`, the net incoming
minus outgoing flow vanishes. -/
theorem isCirculation_iff_forall (fromNode toNode : E → V) (w : E → ℝ) :
    IsCirculation fromNode toNode w ↔
      ∀ n : V, ∑ l : E,
        ((if n = toNode l then (1 : ℝ) else 0) -
          (if n = fromNode l then 1 else 0)) * w l = 0 := by
  rw [isCirculation_iff, funext_iff]
  exact forall_congr' fun n ↦ by simp only [mulVec, dotProduct, directedIncidenceMatrix_apply,
    Pi.zero_apply]

/-- Flow-conservation characterization of a circulation: at every vertex `n : V`, total incoming
edge flow equals total outgoing edge flow. -/
theorem isCirculation_iff_sum_toNode_eq_sum_fromNode (fromNode toNode : E → V) (w : E → ℝ) :
    IsCirculation fromNode toNode w ↔
      ∀ n : V, (∑ l : E with toNode l = n, w l) = ∑ l : E with fromNode l = n, w l := by
  rw [isCirculation_iff_forall]
  refine forall_congr' fun n ↦ ?_
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, eq_comm (a := n),
    Finset.sum_filter, sub_eq_zero]

/-- The zero edge flow is a circulation. -/
theorem isCirculation_zero (fromNode toNode : E → V) : IsCirculation fromNode toNode 0 := by simp

/-- Circulations are closed under addition. -/
theorem IsCirculation.add {fromNode toNode : E → V} {w₁ w₂ : E → ℝ}
    (h₁ : IsCirculation fromNode toNode w₁) (h₂ : IsCirculation fromNode toNode w₂) :
    IsCirculation fromNode toNode (w₁ + w₂) := by
  rw [isCirculation_iff] at h₁ h₂ ⊢; rw [mulVec_add, h₁, h₂, add_zero]

/-- Circulations are closed under negation. -/
theorem IsCirculation.neg {fromNode toNode : E → V} {w : E → ℝ}
    (hw : IsCirculation fromNode toNode w) : IsCirculation fromNode toNode (-w) := by
  rw [isCirculation_iff] at hw ⊢; rw [mulVec_neg, hw, neg_zero]

/-- Circulations are closed under subtraction. -/
theorem IsCirculation.sub {fromNode toNode : E → V} {w₁ w₂ : E → ℝ}
    (h₁ : IsCirculation fromNode toNode w₁) (h₂ : IsCirculation fromNode toNode w₂) :
    IsCirculation fromNode toNode (w₁ - w₂) := by
  rw [isCirculation_iff] at h₁ h₂ ⊢; rw [mulVec_sub, h₁, h₂, sub_self]

/-- Circulations are closed under real scalar multiplication. -/
theorem IsCirculation.smul {fromNode toNode : E → V} {w : E → ℝ}
    (hw : IsCirculation fromNode toNode w) (r : ℝ) : IsCirculation fromNode toNode (r • w) := by
  rw [isCirculation_iff] at hw ⊢; rw [mulVec_smul, hw, smul_zero]

/-- A circulation has zero net outgoing nodal injection `-A *ᵥ w = 0`. -/
theorem IsCirculation.neg_mulVec_eq_zero {fromNode toNode : E → V} {w : E → ℝ}
    (hw : IsCirculation fromNode toNode w) : -directedIncidenceMatrix fromNode toNode *ᵥ w = 0 := by
  rw [isCirculation_iff] at hw; rw [neg_mulVec, hw, neg_zero]

/-- Two edge flows have the same nodal divergence iff their difference is a circulation. -/
theorem isCirculation_sub_iff (fromNode toNode : E → V) (f g : E → ℝ) :
    IsCirculation fromNode toNode (f - g) ↔
      directedIncidenceMatrix fromNode toNode *ᵥ f =
        directedIncidenceMatrix fromNode toNode *ᵥ g := by
  rw [isCirculation_iff, mulVec_sub, sub_eq_zero]

/-- Any flow concentrated on a self-loop edge (`fromNode l = toNode l`) is a circulation. -/
theorem isCirculation_single_of_fromNode_eq_toNode [DecidableEq E] {fromNode toNode : E → V}
    {l : E} (hloop : fromNode l = toNode l) (r : ℝ) :
    IsCirculation fromNode toNode (Pi.single l r) := by
  rw [isCirculation_iff]; ext n; simp [mulVec_single, hloop]

/-- The circulation subspace `ker(A) ≤ (E → ℝ)` of edge flows with zero nodal divergence. -/
def circulationSubmodule (fromNode toNode : E → V) : Submodule ℝ (E → ℝ) :=
  LinearMap.ker (directedIncidenceMatrix fromNode toNode).mulVecLin

theorem circulationSubmodule_def (fromNode toNode : E → V) :
    circulationSubmodule fromNode toNode =
      LinearMap.ker (directedIncidenceMatrix fromNode toNode).mulVecLin := rfl

@[simp, grind =]
theorem mem_circulationSubmodule_iff (fromNode toNode : E → V) (w : E → ℝ) :
    w ∈ circulationSubmodule fromNode toNode ↔ IsCirculation fromNode toNode w := Iff.rfl
end Circulation

private lemma mulVec_eq_sum_smul_col {E C : Type*} [Fintype C] (cycleMat : Matrix E C ℝ)
    (z : C → ℝ) : cycleMat *ᵥ z = ∑ c : C, z c • fun l : E ↦ cycleMat l c := by
  ext l; simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

section CycleMatrix

variable {V E C : Type*} [Fintype E] [DecidableEq V]

/-- A matrix `cycleMat : Matrix E C ℝ` is a cycle incidence matrix for `(fromNode, toNode)` if
`directedIncidenceMatrix fromNode toNode * cycleMat = 0`. -/
def IsCycleMatrix (fromNode toNode : E → V) (cycleMat : Matrix E C ℝ) : Prop :=
  directedIncidenceMatrix fromNode toNode * cycleMat = 0

theorem isCycleMatrix_def (fromNode toNode : E → V) (cycleMat : Matrix E C ℝ) :
    IsCycleMatrix fromNode toNode cycleMat =
      (directedIncidenceMatrix fromNode toNode * cycleMat = 0) := rfl

@[simp, grind =]
theorem isCycleMatrix_iff (fromNode toNode : E → V) (cycleMat : Matrix E C ℝ) :
    IsCycleMatrix fromNode toNode cycleMat ↔
      directedIncidenceMatrix fromNode toNode * cycleMat = 0 := Iff.rfl

/-- Columnwise characterization: `cycleMat` is a cycle matrix iff each of its columns is a
circulation on `(fromNode, toNode)`. -/
theorem isCycleMatrix_iff_forall_col_isCirculation (fromNode toNode : E → V)
    (cycleMat : Matrix E C ℝ) :
    IsCycleMatrix fromNode toNode cycleMat ↔
      ∀ c : C, IsCirculation fromNode toNode (fun l ↦ cycleMat l c) := by
  rw [isCycleMatrix_iff]
  simp only [isCirculation_iff, ← Matrix.ext_iff, funext_iff, Matrix.mul_apply, Matrix.zero_apply,
    mulVec, dotProduct, Pi.zero_apply]
  exact ⟨fun h c n ↦ h n c, fun h n c ↦ h c n⟩

/-- Every column of a cycle matrix is a circulation. -/
theorem IsCycleMatrix.col_isCirculation {fromNode toNode : E → V} {cycleMat : Matrix E C ℝ}
    (hC : IsCycleMatrix fromNode toNode cycleMat) (c : C) :
    IsCirculation fromNode toNode (fun l ↦ cycleMat l c) :=
  (isCycleMatrix_iff_forall_col_isCirculation fromNode toNode cycleMat).mp hC c

/-- Every linear combination `cycleMat *ᵥ z` of columns of a cycle matrix is a circulation. -/
theorem IsCycleMatrix.mulVec_isCirculation [Fintype C] {fromNode toNode : E → V}
    {cycleMat : Matrix E C ℝ} (hC : IsCycleMatrix fromNode toNode cycleMat) (z : C → ℝ) :
    IsCirculation fromNode toNode (cycleMat *ᵥ z) := by
  rw [isCycleMatrix_iff] at hC; rw [isCirculation_iff, mulVec_mulVec, hC, zero_mulVec]

/-- The column space of a cycle matrix is contained in `circulationSubmodule`. -/
theorem IsCycleMatrix.range_mulVecLin_le [Fintype C] {fromNode toNode : E → V}
    {cycleMat : Matrix E C ℝ} (hC : IsCycleMatrix fromNode toNode cycleMat) :
    LinearMap.range cycleMat.mulVecLin ≤ circulationSubmodule fromNode toNode := by
  rintro _ ⟨z, rfl⟩; exact hC.mulVec_isCirculation z

/-- When `C` is finite, `cycleMat` is a cycle matrix iff its column space lies inside
`circulationSubmodule`. -/
theorem isCycleMatrix_iff_range_mulVecLin_le [Fintype C] (fromNode toNode : E → V)
    (cycleMat : Matrix E C ℝ) :
    IsCycleMatrix fromNode toNode cycleMat ↔
      LinearMap.range cycleMat.mulVecLin ≤ circulationSubmodule fromNode toNode := by
  refine ⟨IsCycleMatrix.range_mulVecLin_le, fun hle ↦ ?_⟩
  classical
  rw [isCycleMatrix_iff_forall_col_isCirculation]; intro c
  have hcol : (fun l ↦ cycleMat l c) = cycleMat.mulVecLin (Pi.single c 1) := by
    ext l; simp [mulVec_single]
  rw [← mem_circulationSubmodule_iff, hcol]; exact hle ⟨Pi.single c 1, rfl⟩

/-- The zero `E × C` matrix is always a cycle matrix. -/
theorem isCycleMatrix_zero (fromNode toNode : E → V) :
    IsCycleMatrix fromNode toNode (0 : Matrix E C ℝ) := by simp

/-- Any matrix indexed by an empty cycle set is a cycle matrix. -/
theorem isCycleMatrix_of_isEmpty [IsEmpty C] (fromNode toNode : E → V) (cycleMat : Matrix E C ℝ) :
    IsCycleMatrix fromNode toNode cycleMat :=
  (isCycleMatrix_iff_forall_col_isCirculation fromNode toNode cycleMat).mpr
    fun c ↦ IsEmpty.elim ‹IsEmpty C› c

/-- A matrix `cycleMat : Matrix E C ℝ` (`C` finite) is a cycle-basis matrix for `(fromNode, toNode)`
if `A * cycleMat = 0` and its columns span `circulationSubmodule fromNode toNode`. -/
def IsCycleBasisMatrix [Fintype C] (fromNode toNode : E → V) (cycleMat : Matrix E C ℝ) : Prop :=
  IsCycleMatrix fromNode toNode cycleMat ∧
    LinearMap.range cycleMat.mulVecLin = circulationSubmodule fromNode toNode

theorem isCycleBasisMatrix_def [Fintype C] (fromNode toNode : E → V) (cycleMat : Matrix E C ℝ) :
    IsCycleBasisMatrix fromNode toNode cycleMat =
      (IsCycleMatrix fromNode toNode cycleMat ∧
        LinearMap.range cycleMat.mulVecLin = circulationSubmodule fromNode toNode) := rfl

@[simp, grind =]
theorem isCycleBasisMatrix_iff [Fintype C] (fromNode toNode : E → V) (cycleMat : Matrix E C ℝ) :
    IsCycleBasisMatrix fromNode toNode cycleMat ↔
      IsCycleMatrix fromNode toNode cycleMat ∧
        LinearMap.range cycleMat.mulVecLin = circulationSubmodule fromNode toNode := Iff.rfl

/-- Every cycle-basis matrix is a cycle matrix. -/
theorem IsCycleBasisMatrix.isCycleMatrix [Fintype C] {fromNode toNode : E → V}
    {cycleMat : Matrix E C ℝ} (hC : IsCycleBasisMatrix fromNode toNode cycleMat) :
    IsCycleMatrix fromNode toNode cycleMat := hC.1

/-- The column space of a cycle-basis matrix equals `circulationSubmodule`. -/
theorem IsCycleBasisMatrix.range_mulVecLin_eq [Fintype C] {fromNode toNode : E → V}
    {cycleMat : Matrix E C ℝ} (hC : IsCycleBasisMatrix fromNode toNode cycleMat) :
    LinearMap.range cycleMat.mulVecLin = circulationSubmodule fromNode toNode := hC.2

/-- Exact column-space criterion: `cycleMat` is a cycle-basis matrix iff its column space equals
`circulationSubmodule fromNode toNode`. -/
theorem isCycleBasisMatrix_iff_range_eq [Fintype C] (fromNode toNode : E → V)
    (cycleMat : Matrix E C ℝ) :
    IsCycleBasisMatrix fromNode toNode cycleMat ↔
      LinearMap.range cycleMat.mulVecLin = circulationSubmodule fromNode toNode :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨(isCycleMatrix_iff_range_mulVecLin_le fromNode toNode cycleMat).mpr h.le,
    h⟩⟩

/-- Under a cycle-basis matrix, `w` is a circulation iff `w = cycleMat *ᵥ z` for some `z`. -/
theorem IsCycleBasisMatrix.exists_mulVec_iff_isCirculation [Fintype C] {fromNode toNode : E → V}
    {cycleMat : Matrix E C ℝ} (hC : IsCycleBasisMatrix fromNode toNode cycleMat) (w : E → ℝ) :
    (∃ z : C → ℝ, cycleMat *ᵥ z = w) ↔ IsCirculation fromNode toNode w := by
  simpa [LinearMap.mem_range] using SetLike.ext_iff.mp hC.2 w

/-- An independent cycle-basis matrix is a cycle-basis matrix with linearly independent columns. -/
def IsIndepCycleBasisMatrix [Fintype C] (fromNode toNode : E → V) (cycleMat : Matrix E C ℝ) :
    Prop :=
  IsCycleBasisMatrix fromNode toNode cycleMat ∧
    LinearIndependent ℝ (fun c : C ↦ fun l : E ↦ cycleMat l c)

theorem isIndepCycleBasisMatrix_def [Fintype C] (fromNode toNode : E → V)
    (cycleMat : Matrix E C ℝ) :
    IsIndepCycleBasisMatrix fromNode toNode cycleMat =
      (IsCycleBasisMatrix fromNode toNode cycleMat ∧
        LinearIndependent ℝ (fun c : C ↦ fun l : E ↦ cycleMat l c)) := rfl

@[simp, grind =]
theorem isIndepCycleBasisMatrix_iff [Fintype C] (fromNode toNode : E → V)
    (cycleMat : Matrix E C ℝ) :
    IsIndepCycleBasisMatrix fromNode toNode cycleMat ↔
      IsCycleBasisMatrix fromNode toNode cycleMat ∧
        LinearIndependent ℝ (fun c : C ↦ fun l : E ↦ cycleMat l c) := Iff.rfl

/-- Every independent cycle-basis matrix is a cycle-basis matrix. -/
theorem IsIndepCycleBasisMatrix.isCycleBasisMatrix [Fintype C] {fromNode toNode : E → V}
    {cycleMat : Matrix E C ℝ} (hC : IsIndepCycleBasisMatrix fromNode toNode cycleMat) :
    IsCycleBasisMatrix fromNode toNode cycleMat := hC.1

/-- The columns of an independent cycle-basis matrix are linearly independent over `ℝ`. -/
theorem IsIndepCycleBasisMatrix.linearIndependent [Fintype C] {fromNode toNode : E → V}
    {cycleMat : Matrix E C ℝ} (hC : IsIndepCycleBasisMatrix fromNode toNode cycleMat) :
    LinearIndependent ℝ (fun c : C ↦ fun l : E ↦ cycleMat l c) := hC.2

/-- For an independent cycle-basis matrix, `cycleMat.mulVecLin` is injective. -/
theorem IsIndepCycleBasisMatrix.injective_mulVecLin [Fintype C] {fromNode toNode : E → V}
    {cycleMat : Matrix E C ℝ} (hC : IsIndepCycleBasisMatrix fromNode toNode cycleMat) :
    Function.Injective cycleMat.mulVecLin := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro z hz
  rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_eq_sum_smul_col] at hz
  exact funext (Fintype.linearIndependent_iff.mp hC.2 z hz)

/-- Under an independent cycle-basis matrix, every circulation `w` admits a unique `z : C → ℝ`
with `cycleMat *ᵥ z = w`. -/
theorem IsIndepCycleBasisMatrix.existsUnique_mulVec_of_isCirculation [Fintype C]
    {fromNode toNode : E → V} {cycleMat : Matrix E C ℝ}
    (hC : IsIndepCycleBasisMatrix fromNode toNode cycleMat) {w : E → ℝ}
    (hw : IsCirculation fromNode toNode w) : ∃! z : C → ℝ, cycleMat *ᵥ z = w := by
  obtain ⟨z, hz⟩ := (hC.1.exists_mulVec_iff_isCirculation w).mpr hw
  exact ⟨z, hz, fun z' hz' ↦ hC.injective_mulVecLin (hz'.trans hz.symm)⟩

/-- For an independent cycle-basis matrix, `finrank(circulationSubmodule) = card C`. -/
theorem IsIndepCycleBasisMatrix.finrank_circulationSubmodule_eq_card [Fintype C]
    {fromNode toNode : E → V} {cycleMat : Matrix E C ℝ}
    (hC : IsIndepCycleBasisMatrix fromNode toNode cycleMat) :
    Module.finrank ℝ (circulationSubmodule fromNode toNode) = Fintype.card C := by
  rw [← hC.1.2, LinearMap.finrank_range_of_inj hC.injective_mulVecLin, Module.finrank_pi]
end CycleMatrix

/-! ### 2. Orthogonal Complementarity of Coboundaries and Circulations -/

section CoboundaryDefs

variable {V E : Type*}

/-- The edge potential-difference (coboundary) linear map `D : (V → ℝ) →ₗ[ℝ] (E → ℝ)` sending a
nodal potential `θ` to `fun l ↦ θ (fromNode l) - θ (toNode l)`. -/
def potentialDiffLin (fromNode toNode : E → V) : (V → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun θ l := θ (fromNode l) - θ (toNode l)
  map_add' θ₁ θ₂ := by ext l; simp only [Pi.add_apply]; ring
  map_smul' r θ := by ext l; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem potentialDiffLin_def (fromNode toNode : E → V) :
    potentialDiffLin fromNode toNode =
      { toFun θ l := θ (fromNode l) - θ (toNode l)
        map_add' _ _ := by ext l; simp only [Pi.add_apply]; ring
        map_smul' _ _ := by ext; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring } :=
  rfl

@[simp, grind =]
theorem potentialDiffLin_apply (fromNode toNode : E → V) (θ : V → ℝ) (l : E) :
    potentialDiffLin fromNode toNode θ l = θ (fromNode l) - θ (toNode l) := rfl

/-- On a finite vertex set `V`, `potentialDiffLin` equals `-((directedIncidenceMatrix)ᵀ *ᵥ θ)`. -/
theorem potentialDiffLin_eq_neg_transpose_mulVec [Fintype V] [DecidableEq V]
    (fromNode toNode : E → V) (θ : V → ℝ) :
    potentialDiffLin fromNode toNode θ = -((directedIncidenceMatrix fromNode toNode)ᵀ *ᵥ θ) := by
  ext l; simp [directedIncidenceMatrix_transpose_mulVec_apply]

/-- Constant nodal potentials have zero edge potential difference. -/
theorem potentialDiffLin_const (fromNode toNode : E → V) (c : ℝ) :
    potentialDiffLin fromNode toNode (fun _ ↦ c) = 0 := by ext l; simp

/-- Shifting all nodal potentials by a constant leaves `potentialDiffLin` unchanged. -/
theorem potentialDiffLin_add_const (fromNode toNode : E → V) (θ : V → ℝ) (c : ℝ) :
    potentialDiffLin fromNode toNode (fun n ↦ θ n + c) = potentialDiffLin fromNode toNode θ := by
  ext l; simp only [potentialDiffLin_apply]; ring

/-- Subtracting a uniform constant from all nodal potentials leaves `potentialDiffLin` unchanged. -/
theorem potentialDiffLin_sub_const (fromNode toNode : E → V) (θ : V → ℝ) (c : ℝ) :
    potentialDiffLin fromNode toNode (fun n ↦ θ n - c) = potentialDiffLin fromNode toNode θ := by
  ext l; simp only [potentialDiffLin_apply]; ring

/-- The coboundary subspace `im(potentialDiffLin) ≤ (E → ℝ)` of edge potential differences. -/
def coboundarySubmodule (fromNode toNode : E → V) : Submodule ℝ (E → ℝ) :=
  LinearMap.range (potentialDiffLin fromNode toNode)

theorem coboundarySubmodule_def (fromNode toNode : E → V) :
    coboundarySubmodule fromNode toNode = LinearMap.range (potentialDiffLin fromNode toNode) := rfl

@[simp, grind =]
theorem mem_coboundarySubmodule_iff (fromNode toNode : E → V) (δ : E → ℝ) :
    δ ∈ coboundarySubmodule fromNode toNode ↔
      ∃ θ : V → ℝ, potentialDiffLin fromNode toNode θ = δ := Iff.rfl

/-- Pointwise membership criterion for `coboundarySubmodule`. -/
theorem mem_coboundarySubmodule_iff_forall (fromNode toNode : E → V) (δ : E → ℝ) :
    δ ∈ coboundarySubmodule fromNode toNode ↔
      ∃ θ : V → ℝ, ∀ l : E, δ l = θ (fromNode l) - θ (toNode l) := by
  rw [mem_coboundarySubmodule_iff]
  exact exists_congr fun θ ↦ by rw [funext_iff]; exact forall_congr' fun l ↦ eq_comm
end CoboundaryDefs

section Orthogonality

private def dotAnnihilator {α : Type*} [Fintype α] (S : Submodule ℝ (α → ℝ)) :
    Submodule ℝ (α → ℝ) where
  carrier := {x | ∀ y ∈ S, x ⬝ᵥ y = 0}
  zero_mem' y _ := zero_dotProduct y
  add_mem' h₁ h₂ y hy := by rw [add_dotProduct, h₁ y hy, h₂ y hy, add_zero]
  smul_mem' _ {_} hx y hy := by rw [smul_dotProduct, hx y hy, smul_eq_mul, mul_zero]

private lemma mem_dotAnnihilator_iff {α : Type*} [Fintype α] {S : Submodule ℝ (α → ℝ)}
    {x : α → ℝ} : x ∈ dotAnnihilator S ↔ ∀ y ∈ S, x ⬝ᵥ y = 0 := Iff.rfl

private lemma eq_zero_of_self_dotProduct_eq_zero {α : Type*} [Fintype α] {x : α → ℝ}
    (hx : x ⬝ᵥ x = 0) : x = 0 :=
  have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (x i)).mp hx
  funext fun i ↦ mul_self_eq_zero.mp (hsq i (Finset.mem_univ i))

private lemma finrank_add_finrank_dotAnnihilator {α : Type*} [Fintype α]
    (S : Submodule ℝ (α → ℝ)) :
    Module.finrank ℝ S + Module.finrank ℝ (dotAnnihilator S) = Module.finrank ℝ (α → ℝ) := by
  let Φ : (α → ℝ) →ₗ[ℝ] Module.Dual ℝ S :=
    { toFun x := { toFun y := x ⬝ᵥ y.1, map_add' _ _ := dotProduct_add _ _ _,
                   map_smul' _ _ := by simp [dotProduct_smul] }
      map_add' _ _ := by ext; simp [add_dotProduct]
      map_smul' _ _ := by ext; simp [smul_dotProduct] }
  have hker : LinearMap.ker Φ = dotAnnihilator S := by
    ext x; simp only [LinearMap.mem_ker, LinearMap.ext_iff, Subtype.forall, LinearMap.zero_apply,
      mem_dotAnnihilator_iff]; rfl
  have hinj : Function.Injective (Φ.comp S.subtype) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro ⟨y, hy⟩ h0
    exact Subtype.ext (eq_zero_of_self_dotProduct_eq_zero
      (congrArg (fun f : Module.Dual ℝ S ↦ f ⟨y, hy⟩) (LinearMap.mem_ker.mp h0)))
  have hsurj : Function.Surjective Φ := fun f ↦
    let ⟨y, hy⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ℝ) (V := S)).symm).mp hinj f
    ⟨y.1, hy⟩
  have hrn := Φ.finrank_range_add_finrank_ker
  rwa [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hker] at hrn

/-- Discrete Green–Tellegen pairing for `potentialDiffLin` on a finite vertex set `V`:
`(potentialDiffLin θ) ⬝ᵥ w = -(θ ⬝ᵥ (A *ᵥ w))`. -/
theorem dotProduct_potentialDiffLin {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (θ : V → ℝ) (w : E → ℝ) :
    potentialDiffLin fromNode toNode θ ⬝ᵥ w =
      -(θ ⬝ᵥ (directedIncidenceMatrix fromNode toNode *ᵥ w)) := by
  rw [potentialDiffLin_eq_neg_transpose_mulVec, neg_dotProduct, Matrix.mulVec_transpose,
    dotProduct_mulVec]

private def endpointFinset {V E : Type*} [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) : Finset V :=
  Finset.univ.image fromNode ∪ Finset.univ.image toNode

private def restrictFrom {V E : Type*} [Fintype E] [DecidableEq V] (fromNode toNode : E → V)
    (l : E) : endpointFinset fromNode toNode :=
  ⟨fromNode l, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))⟩

private def restrictTo {V E : Type*} [Fintype E] [DecidableEq V] (fromNode toNode : E → V)
    (l : E) : endpointFinset fromNode toNode :=
  ⟨toNode l, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))⟩

private lemma isCirculation_restrict_iff {V E : Type*} [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (w : E → ℝ) :
    IsCirculation (restrictFrom fromNode toNode) (restrictTo fromNode toNode) w ↔
      IsCirculation fromNode toNode w := by
  have hsum_eq : ∀ (n : V) (hn : n ∈ endpointFinset fromNode toNode),
      (directedIncidenceMatrix (restrictFrom fromNode toNode) (restrictTo fromNode toNode) *ᵥ w)
        ⟨n, hn⟩ = (directedIncidenceMatrix fromNode toNode *ᵥ w) n := fun n hn ↦ by
    simp only [mulVec, dotProduct, directedIncidenceMatrix_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases h1 : n = toNode l <;> by_cases h2 : n = fromNode l <;>
      simp [Subtype.ext_iff, restrictTo, restrictFrom, h1, h2]
  simp only [isCirculation_iff, funext_iff, Subtype.forall, Pi.zero_apply, hsum_eq]
  refine ⟨fun h n ↦ ?_, fun h n _ ↦ h n⟩
  by_cases hn : n ∈ endpointFinset fromNode toNode
  · exact h n hn
  · simp only [mulVec, dotProduct, directedIncidenceMatrix_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have h1 : n ≠ toNode l := fun heq ↦ hn (heq ▸ (restrictTo fromNode toNode l).2)
    have h2 : n ≠ fromNode l := fun heq ↦ hn (heq ▸ (restrictFrom fromNode toNode l).2)
    simp [h1, h2]

private lemma circulationSubmodule_restrict_eq {V E : Type*} [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) :
    circulationSubmodule (restrictFrom fromNode toNode) (restrictTo fromNode toNode) =
      circulationSubmodule fromNode toNode := by
  ext w; exact isCirculation_restrict_iff fromNode toNode w

private lemma coboundarySubmodule_restrict_eq {V E : Type*} [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) :
    coboundarySubmodule (restrictFrom fromNode toNode) (restrictTo fromNode toNode) =
      coboundarySubmodule fromNode toNode := by
  ext δ; simp only [mem_coboundarySubmodule_iff_forall]
  refine ⟨fun ⟨θ₀, hθ₀⟩ ↦
    ⟨fun n ↦ if hn : n ∈ endpointFinset fromNode toNode then θ₀ ⟨n, hn⟩ else 0, fun l ↦ ?_⟩,
    fun ⟨θ, hθ⟩ ↦ ⟨fun x ↦ θ x.1, fun l ↦ hθ l⟩⟩
  have hf : fromNode l ∈ endpointFinset fromNode toNode := (restrictFrom fromNode toNode l).2
  have ht : toNode l ∈ endpointFinset fromNode toNode := (restrictTo fromNode toNode l).2
  simp only [hf, ht, ↓reduceDIte]; exact hθ₀ l

variable {V E C : Type*} [Fintype E] [DecidableEq V]

/-- **Tellegen orthogonality**: every edge potential difference `potentialDiffLin θ` is orthogonal
to every circulation `w`. -/
theorem dotProduct_potentialDiffLin_of_isCirculation {fromNode toNode : E → V} (θ : V → ℝ)
    {w : E → ℝ} (hw : IsCirculation fromNode toNode w) :
    potentialDiffLin fromNode toNode θ ⬝ᵥ w = 0 := by
  have hw₀ := (isCirculation_restrict_iff fromNode toNode w).mpr hw
  have hpair := dotProduct_potentialDiffLin (restrictFrom fromNode toNode)
    (restrictTo fromNode toNode) (fun x ↦ θ x.1) w
  rw [isCirculation_iff] at hw₀; rw [hw₀, dotProduct_zero, neg_zero] at hpair; exact hpair

/-- Symmetric form of Tellegen orthogonality: `w ⬝ᵥ potentialDiffLin θ = 0` for circulations. -/
theorem dotProduct_of_isCirculation_potentialDiffLin {fromNode toNode : E → V} {w : E → ℝ}
    (hw : IsCirculation fromNode toNode w) (θ : V → ℝ) :
    w ⬝ᵥ potentialDiffLin fromNode toNode θ = 0 := by
  rw [dotProduct_comm, dotProduct_potentialDiffLin_of_isCirculation θ hw]

/-- For any cycle matrix `cycleMat`, `cycleMatᵀ *ᵥ potentialDiffLin θ = 0`. -/
theorem mulVec_transpose_potentialDiffLin_eq_zero {fromNode toNode : E → V}
    {cycleMat : Matrix E C ℝ} (hC : IsCycleMatrix fromNode toNode cycleMat) (θ : V → ℝ) :
    cycleMatᵀ *ᵥ potentialDiffLin fromNode toNode θ = 0 :=
  funext fun c ↦ dotProduct_of_isCirculation_potentialDiffLin (hC.col_isCirculation c) θ

/-- Fundamental dimension identity: `finrank(coboundarySubmodule) + finrank(circulationSubmodule) =
card E`. -/
theorem finrank_coboundarySubmodule_add_finrank_circulationSubmodule (fromNode toNode : E → V) :
    Module.finrank ℝ (coboundarySubmodule fromNode toNode) +
      Module.finrank ℝ (circulationSubmodule fromNode toNode) = Fintype.card E := by
  rw [← coboundarySubmodule_restrict_eq, ← circulationSubmodule_restrict_eq]
  set u₀ := restrictFrom fromNode toNode; set v₀ := restrictTo fromNode toNode
  have hkerD : LinearMap.ker (potentialDiffLin u₀ v₀) =
      dotAnnihilator (LinearMap.range (directedIncidenceMatrix u₀ v₀).mulVecLin) := by
    ext θ; rw [LinearMap.mem_ker, mem_dotAnnihilator_iff]
    simp only [LinearMap.mem_range, forall_exists_index, forall_apply_eq_imp_iff, mulVecLin_apply]
    refine ⟨fun h0 w ↦ ?_, fun horth ↦ eq_zero_of_self_dotProduct_eq_zero ?_⟩
    · have hpair := dotProduct_potentialDiffLin u₀ v₀ θ w
      rw [h0, zero_dotProduct] at hpair; linarith
    · rw [dotProduct_potentialDiffLin, horth, neg_zero]
  have hrnD := (potentialDiffLin u₀ v₀).finrank_range_add_finrank_ker
  have hannV := finrank_add_finrank_dotAnnihilator
    (LinearMap.range (directedIncidenceMatrix u₀ v₀).mulVecLin)
  rw [← hkerD] at hannV
  have hrnA := (directedIncidenceMatrix u₀ v₀).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hrnA; rw [coboundarySubmodule_def, circulationSubmodule_def]; omega

/-- **Exact orthogonal complementarity of coboundaries and circulations**: `δ ∈ coboundarySubmodule`
iff `δ ⬝ᵥ w = 0` for every circulation `w`. -/
theorem mem_coboundarySubmodule_iff_forall_isCirculation (fromNode toNode : E → V) (δ : E → ℝ) :
    δ ∈ coboundarySubmodule fromNode toNode ↔
      ∀ w : E → ℝ, IsCirculation fromNode toNode w → δ ⬝ᵥ w = 0 := by
  have hle : coboundarySubmodule fromNode toNode ≤
      dotAnnihilator (circulationSubmodule fromNode toNode) := by
    rintro _ ⟨θ, rfl⟩ w hw; exact dotProduct_potentialDiffLin_of_isCirculation θ hw
  have heq : coboundarySubmodule fromNode toNode =
      dotAnnihilator (circulationSubmodule fromNode toNode) := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have h1 := finrank_coboundarySubmodule_add_finrank_circulationSubmodule fromNode toNode
    have h2 := finrank_add_finrank_dotAnnihilator (circulationSubmodule fromNode toNode)
    rw [Module.finrank_pi] at h2; omega
  exact SetLike.ext_iff.mp heq δ

/-- Pointwise Fredholm / Tellegen solvability criterion: `δ` is realized as nodal potential
differences iff `δ ⬝ᵥ w = 0` for every circulation `w`. -/
theorem exists_potential_iff_forall_isCirculation (fromNode toNode : E → V) (δ : E → ℝ) :
    (∃ θ : V → ℝ, ∀ l : E, δ l = θ (fromNode l) - θ (toNode l)) ↔
      ∀ w : E → ℝ, IsCirculation fromNode toNode w → δ ⬝ᵥ w = 0 := by
  rw [← mem_coboundarySubmodule_iff_forall, mem_coboundarySubmodule_iff_forall_isCirculation]

/-- Dual orthogonal characterization: `w` is a circulation iff `(potentialDiffLin θ) ⬝ᵥ w = 0` for
every `θ : V → ℝ`. -/
theorem isCirculation_iff_forall_potentialDiffLin (fromNode toNode : E → V) (w : E → ℝ) :
    IsCirculation fromNode toNode w ↔
      ∀ θ : V → ℝ, potentialDiffLin fromNode toNode θ ⬝ᵥ w = 0 := by
  refine ⟨fun hw θ ↦ dotProduct_potentialDiffLin_of_isCirculation θ hw, fun horth ↦ ?_⟩
  rw [isCirculation_iff]; ext n
  have h := horth (fun v ↦ if v = n then 1 else 0)
  have hsum : potentialDiffLin fromNode toNode (fun v ↦ if v = n then (1 : ℝ) else 0) ⬝ᵥ w =
      -((directedIncidenceMatrix fromNode toNode *ᵥ w) n) := by
    simp only [dotProduct, potentialDiffLin_apply, mulVec, directedIncidenceMatrix_apply,
      ← Finset.sum_neg_distrib, eq_comm (a := n)]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rwa [hsum, neg_eq_zero] at h

/-- The coboundary and circulation subspaces intersect trivially (`{0}`). -/
theorem inf_coboundarySubmodule_circulationSubmodule (fromNode toNode : E → V) :
    coboundarySubmodule fromNode toNode ⊓ circulationSubmodule fromNode toNode = ⊥ := by
  rw [Submodule.eq_bot_iff]; rintro x ⟨hB, hZ⟩
  exact eq_zero_of_self_dotProduct_eq_zero
    ((mem_coboundarySubmodule_iff_forall_isCirculation fromNode toNode x).mp hB x hZ)

/-- The coboundary and circulation subspaces span `(E → ℝ)`. -/
theorem sup_coboundarySubmodule_circulationSubmodule (fromNode toNode : E → V) :
    coboundarySubmodule fromNode toNode ⊔ circulationSubmodule fromNode toNode = ⊤ := by
  refine Submodule.eq_top_of_finrank_eq ?_
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (coboundarySubmodule fromNode toNode) (circulationSubmodule fromNode toNode)
  rwa [inf_coboundarySubmodule_circulationSubmodule, finrank_bot, add_zero,
    finrank_coboundarySubmodule_add_finrank_circulationSubmodule, ← Module.finrank_pi (R := ℝ)]
    at hsup

/-- Orthogonal Hodge–Fredholm direct-sum decomposition of `(E → ℝ)` into coboundary and circulation
subspaces. -/
theorem isCompl_coboundarySubmodule_circulationSubmodule (fromNode toNode : E → V) :
    IsCompl (coboundarySubmodule fromNode toNode) (circulationSubmodule fromNode toNode) :=
  ⟨disjoint_iff.mpr (inf_coboundarySubmodule_circulationSubmodule fromNode toNode),
    codisjoint_iff.mpr (sup_coboundarySubmodule_circulationSubmodule fromNode toNode)⟩

/-- **Cycle-basis exactness theorem**: under a cycle-basis matrix `cycleMat`, `δ` is realized by a
nodal potential `θ : V → ℝ` iff `cycleMatᵀ *ᵥ δ = 0`. -/
theorem exists_potential_of_cycleBasis_orthog [Fintype C] {fromNode toNode : E → V}
    {cycleMat : Matrix E C ℝ} (hC : IsCycleBasisMatrix fromNode toNode cycleMat) (δ : E → ℝ) :
    (∃ θ : V → ℝ, ∀ l : E, δ l = θ (fromNode l) - θ (toNode l)) ↔ cycleMatᵀ *ᵥ δ = 0 := by
  refine ⟨fun ⟨θ, hθ⟩ ↦ ?_, fun h0 ↦ ?_⟩
  · rw [show δ = potentialDiffLin fromNode toNode θ from funext hθ]
    exact mulVec_transpose_potentialDiffLin_eq_zero hC.1 θ
  · rw [exists_potential_iff_forall_isCirculation]; intro w hw
    obtain ⟨z, rfl⟩ := (hC.exists_mulVec_iff_isCirculation w).mpr hw
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, h0, zero_dotProduct]

/-- Coordinatewise cycle-basis exactness: under `IsCycleBasisMatrix`, `δ` is a coboundary iff
`∑ l, cycleMat l c * δ l = 0` around every basis cycle `c : C`. -/
theorem exists_potential_iff_sum_cycleMat_mul_eq_zero [Fintype C] {fromNode toNode : E → V}
    {cycleMat : Matrix E C ℝ} (hC : IsCycleBasisMatrix fromNode toNode cycleMat) (δ : E → ℝ) :
    (∃ θ : V → ℝ, ∀ l : E, δ l = θ (fromNode l) - θ (toNode l)) ↔
      ∀ c : C, ∑ l : E, cycleMat l c * δ l = 0 := by
  rw [exists_potential_of_cycleBasis_orthog hC, funext_iff]; rfl

/-- Submodule form of cycle-basis exactness: `δ ∈ coboundarySubmodule ↔ cycleMatᵀ *ᵥ δ = 0`. -/
theorem mem_coboundarySubmodule_iff_cycleBasis_mulVec_eq_zero [Fintype C]
    {fromNode toNode : E → V} {cycleMat : Matrix E C ℝ}
    (hC : IsCycleBasisMatrix fromNode toNode cycleMat) (δ : E → ℝ) :
    δ ∈ coboundarySubmodule fromNode toNode ↔ cycleMatᵀ *ᵥ δ = 0 := by
  rw [mem_coboundarySubmodule_iff_forall, exists_potential_of_cycleBasis_orthog hC]
end Orthogonality

/-! ### 3. Cycle-Based Kirchhoff's Voltage Law (KVL) and `B`–`θ` DC Equivalence -/

section CycleKVLDefs

variable {E C : Type*} [Fintype E]

/-- Cycle-based Kirchhoff's voltage law (KVL): `∑ l, cycleMat l c * x l * p l = 0` for all `c`. -/
def IsCycleKVL (cycleMat : Matrix E C ℝ) (x p : E → ℝ) : Prop :=
  ∀ c : C, ∑ l : E, cycleMat l c * x l * p l = 0

theorem isCycleKVL_def (cycleMat : Matrix E C ℝ) (x p : E → ℝ) :
    IsCycleKVL cycleMat x p = ∀ c : C, ∑ l : E, cycleMat l c * x l * p l = 0 := rfl

@[simp, grind =]
theorem isCycleKVL_iff (cycleMat : Matrix E C ℝ) (x p : E → ℝ) :
    IsCycleKVL cycleMat x p ↔ ∀ c : C, ∑ l : E, cycleMat l c * x l * p l = 0 := Iff.rfl

/-- Matrix form of cycle-based KVL: `IsCycleKVL cycleMat x p ↔ cycleMatᵀ *ᵥ (x * p) = 0`. -/
theorem isCycleKVL_iff_mulVec_eq_zero (cycleMat : Matrix E C ℝ) (x p : E → ℝ) :
    IsCycleKVL cycleMat x p ↔ cycleMatᵀ *ᵥ (fun l ↦ x l * p l) = 0 := by
  rw [isCycleKVL_iff, funext_iff]
  exact forall_congr' fun c ↦ by simp only [mulVec, dotProduct, transpose_apply, Pi.zero_apply,
    mul_assoc]

/-- The zero branch flow satisfies cycle KVL for any cycle matrix and reactance vector. -/
theorem isCycleKVL_zero (cycleMat : Matrix E C ℝ) (x : E → ℝ) : IsCycleKVL cycleMat x 0 := by simp

/-- Cycle KVL is closed under addition of branch flows. -/
theorem IsCycleKVL.add {cycleMat : Matrix E C ℝ} {x p₁ p₂ : E → ℝ}
    (h₁ : IsCycleKVL cycleMat x p₁) (h₂ : IsCycleKVL cycleMat x p₂) :
    IsCycleKVL cycleMat x (p₁ + p₂) := by
  rw [isCycleKVL_iff] at h₁ h₂ ⊢; intro c
  have hc : ∑ l : E, cycleMat l c * x l * (p₁ l + p₂ l) =
      (∑ l : E, cycleMat l c * x l * p₁ l) + ∑ l : E, cycleMat l c * x l * p₂ l := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ mul_add _ _ _
  simp only [Pi.add_apply, hc, h₁ c, h₂ c, add_zero]

/-- Cycle KVL is closed under negation of branch flows. -/
theorem IsCycleKVL.neg {cycleMat : Matrix E C ℝ} {x p : E → ℝ}
    (hp : IsCycleKVL cycleMat x p) : IsCycleKVL cycleMat x (-p) := by
  rw [isCycleKVL_iff] at hp ⊢; intro c
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hp c, neg_zero]

/-- Cycle KVL is closed under subtraction of branch flows. -/
theorem IsCycleKVL.sub {cycleMat : Matrix E C ℝ} {x p₁ p₂ : E → ℝ}
    (h₁ : IsCycleKVL cycleMat x p₁) (h₂ : IsCycleKVL cycleMat x p₂) :
    IsCycleKVL cycleMat x (p₁ - p₂) := by simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Cycle KVL is closed under scalar multiplication of branch flows. -/
theorem IsCycleKVL.smul {cycleMat : Matrix E C ℝ} {x p : E → ℝ}
    (hp : IsCycleKVL cycleMat x p) (r : ℝ) : IsCycleKVL cycleMat x (r • p) := by
  rw [isCycleKVL_iff] at hp ⊢; intro c
  have hc : ∑ l : E, cycleMat l c * x l * (r * p l) = r * ∑ l : E, cycleMat l c * x l * p l := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [Pi.smul_apply, smul_eq_mul, hc, hp c, mul_zero]
end CycleKVLDefs

section CycleKVLEquiv

variable {V E C : Type*} [Fintype E] [DecidableEq V]

/-- **Forward KVL validity**: for any cycle matrix `cycleMat`, if `x l * p l = θ (fromNode l) -
θ (toNode l)` on every edge, then `IsCycleKVL cycleMat x p`. -/
theorem isCycleKVL_of_potential {fromNode toNode : E → V} {cycleMat : Matrix E C ℝ}
    (hC : IsCycleMatrix fromNode toNode cycleMat) {x p : E → ℝ} {θ : V → ℝ}
    (hp : ∀ l : E, x l * p l = θ (fromNode l) - θ (toNode l)) : IsCycleKVL cycleMat x p := by
  rw [isCycleKVL_iff_mulVec_eq_zero,
    show (fun l ↦ x l * p l) = potentialDiffLin fromNode toNode θ from funext hp]
  exact mulVec_transpose_potentialDiffLin_eq_zero hC θ

/-- Forward KVL validity in `B`–`θ` quotient form when `∀ l, x l ≠ 0`. -/
theorem isCycleKVL_of_potential_div {fromNode toNode : E → V} {cycleMat : Matrix E C ℝ}
    (hC : IsCycleMatrix fromNode toNode cycleMat) {x p : E → ℝ} (hx : ∀ l : E, x l ≠ 0)
    {θ : V → ℝ} (hp : ∀ l : E, p l = (θ (fromNode l) - θ (toNode l)) / x l) :
    IsCycleKVL cycleMat x p :=
  isCycleKVL_of_potential hC fun l ↦ by rw [hp l, mul_div_cancel₀ _ (hx l)]

/-- Any DC flow `lineSusceptanceMatrix fromNode toNode x⁻¹ *ᵥ θ` (`x l ≠ 0`) satisfies `IsCycleKVL`.
-/
theorem isCycleKVL_lineSusceptanceMatrix_mulVec [Fintype V] [DecidableEq E]
    {fromNode toNode : E → V} {cycleMat : Matrix E C ℝ}
    (hC : IsCycleMatrix fromNode toNode cycleMat) {x : E → ℝ} (hx : ∀ l : E, x l ≠ 0)
    (θ : V → ℝ) :
    IsCycleKVL cycleMat x (lineSusceptanceMatrix fromNode toNode (fun l ↦ (x l)⁻¹) *ᵥ θ) :=
  isCycleKVL_of_potential hC fun l ↦ by
    rw [lineSusceptanceMatrix_mulVec_apply, ← mul_assoc, mul_inv_cancel₀ (hx l), one_mul]

/-- **Exact reactance-drop cycle-KVL equivalence** (requiring no nonvanishing hypothesis on `x`):
under `IsCycleBasisMatrix`, `IsCycleKVL cycleMat x p ↔ ∃ θ, ∀ l, x l * p l = θ (fromNode l) -
θ (toNode l)`. -/
theorem isCycleKVL_iff_exists_potential_mul [Fintype C] {fromNode toNode : E → V}
    {cycleMat : Matrix E C ℝ} (hC : IsCycleBasisMatrix fromNode toNode cycleMat) (x p : E → ℝ) :
    IsCycleKVL cycleMat x p ↔
      ∃ θ : V → ℝ, ∀ l : E, x l * p l = θ (fromNode l) - θ (toNode l) := by
  rw [isCycleKVL_iff_mulVec_eq_zero, ← exists_potential_of_cycleBasis_orthog hC]

/-- **Exact `B`–`θ` cycle-KVL equivalence**: under `IsCycleBasisMatrix` and `∀ l, x l ≠ 0`,
`IsCycleKVL cycleMat x p ↔ ∃ θ, ∀ l, p l = (θ (fromNode l) - θ (toNode l)) / x l`. -/
theorem isCycleKVL_iff_exists_potential [Fintype C] {fromNode toNode : E → V}
    {cycleMat : Matrix E C ℝ} (hC : IsCycleBasisMatrix fromNode toNode cycleMat) {x : E → ℝ}
    (hx : ∀ l : E, x l ≠ 0) (p : E → ℝ) :
    IsCycleKVL cycleMat x p ↔
      ∃ θ : V → ℝ, ∀ l : E, p l = (θ (fromNode l) - θ (toNode l)) / x l := by
  rw [isCycleKVL_iff_exists_potential_mul hC]
  exact exists_congr fun θ ↦ forall_congr' fun l ↦ by rw [eq_div_iff (hx l), mul_comm]

/-- Matrix `lineSusceptanceMatrix` form of the `B`–`θ` cycle-KVL equivalence (`∀ l, x l ≠ 0`). -/
theorem isCycleKVL_iff_exists_lineSusceptanceMatrix_mulVec [Fintype V] [Fintype C]
    [DecidableEq E] {fromNode toNode : E → V} {cycleMat : Matrix E C ℝ}
    (hC : IsCycleBasisMatrix fromNode toNode cycleMat) {x : E → ℝ} (hx : ∀ l : E, x l ≠ 0)
    (p : E → ℝ) :
    IsCycleKVL cycleMat x p ↔
      ∃ θ : V → ℝ, lineSusceptanceMatrix fromNode toNode (fun l ↦ (x l)⁻¹) *ᵥ θ = p := by
  rw [isCycleKVL_iff_exists_potential hC hx]
  refine exists_congr fun θ ↦ ?_; rw [funext_iff]
  exact forall_congr' fun l ↦ by rw [lineSusceptanceMatrix_mulVec_apply, div_eq_inv_mul, eq_comm]

/-- **Full DC network flow equivalence**: under a cycle-basis matrix `cycleMat` and `∀ l, x l ≠ 0`,
`-A *ᵥ p = inj` and `IsCycleKVL cycleMat x p` hold iff `p = B_line(x⁻¹) *ᵥ θ` and
`B_bus(x⁻¹) *ᵥ θ = inj` for some `θ : V → ℝ`. -/
theorem exists_potential_dc_balance_iff_cycleKVL [Fintype V] [Fintype C] [DecidableEq E]
    {fromNode toNode : E → V} {cycleMat : Matrix E C ℝ}
    (hC : IsCycleBasisMatrix fromNode toNode cycleMat) {x : E → ℝ} (hx : ∀ l : E, x l ≠ 0)
    (p : E → ℝ) (inj : V → ℝ) :
    (-directedIncidenceMatrix fromNode toNode *ᵥ p = inj ∧ IsCycleKVL cycleMat x p) ↔
      ∃ θ : V → ℝ, p = lineSusceptanceMatrix fromNode toNode (fun l ↦ (x l)⁻¹) *ᵥ θ ∧
        busSusceptanceMatrix fromNode toNode (fun l ↦ (x l)⁻¹) *ᵥ θ = inj := by
  refine ⟨fun ⟨hbal, hkvl⟩ ↦ ?_, fun ⟨θ, hp, hbus⟩ ↦ ?_⟩
  · obtain ⟨θ, hθ⟩ := (isCycleKVL_iff_exists_lineSusceptanceMatrix_mulVec hC hx p).mp hkvl
    refine ⟨θ, hθ.symm, ?_⟩; rw [busSusceptanceMatrix_def, ← mulVec_mulVec, hθ, hbal]
  · refine ⟨?_, (isCycleKVL_iff_exists_lineSusceptanceMatrix_mulVec hC hx p).mpr ⟨θ, hp.symm⟩⟩
    rw [hp, mulVec_mulVec, ← busSusceptanceMatrix_def, hbus]

/-- **Uniqueness of DC branch flows under positive reactances**: when `cycleMat` is a cycle-basis
matrix and `0 < x l` on every edge, at most one flow `p` satisfies `-A *ᵥ p = inj` and
`IsCycleKVL cycleMat x p`. -/
theorem eq_of_dc_balance_and_cycleKVL [Fintype C] {fromNode toNode : E → V}
    {cycleMat : Matrix E C ℝ} (hC : IsCycleBasisMatrix fromNode toNode cycleMat) {x : E → ℝ}
    (hx : ∀ l : E, 0 < x l) {p₁ p₂ : E → ℝ} {inj : V → ℝ}
    (hbal₁ : -directedIncidenceMatrix fromNode toNode *ᵥ p₁ = inj)
    (hkvl₁ : IsCycleKVL cycleMat x p₁)
    (hbal₂ : -directedIncidenceMatrix fromNode toNode *ᵥ p₂ = inj)
    (hkvl₂ : IsCycleKVL cycleMat x p₂) : p₁ = p₂ := by
  have hcirc : IsCirculation fromNode toNode (p₁ - p₂) := by
    rw [isCirculation_sub_iff]; rw [neg_mulVec] at hbal₁ hbal₂
    exact neg_injective (hbal₁.trans hbal₂.symm)
  obtain ⟨θ₁, hθ₁⟩ := (isCycleKVL_iff_exists_potential_mul hC x p₁).mp hkvl₁
  obtain ⟨θ₂, hθ₂⟩ := (isCycleKVL_iff_exists_potential_mul hC x p₂).mp hkvl₂
  have horth := dotProduct_potentialDiffLin_of_isCirculation (θ₁ - θ₂) hcirc
  have hsum : potentialDiffLin fromNode toNode (θ₁ - θ₂) ⬝ᵥ (p₁ - p₂) =
      ∑ l : E, x l * (p₁ l - p₂ l) ^ 2 :=
    Finset.sum_congr rfl fun l _ ↦ by
      have hsub : (θ₁ - θ₂) (fromNode l) - (θ₁ - θ₂) (toNode l) = x l * (p₁ l - p₂ l) := by
        simp only [Pi.sub_apply]; linarith [hθ₁ l, hθ₂ l]
      simp only [potentialDiffLin_apply, Pi.sub_apply] at *; rw [hsub]; ring
  rw [hsum] at horth
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦
    mul_nonneg (hx l).le (sq_nonneg (p₁ l - p₂ l))).mp horth
  ext l; rcases mul_eq_zero.mp (hzero l (Finset.mem_univ l)) with hxl | hsq
  · exact absurd hxl (hx l).ne'
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
end CycleKVLEquiv

section AngleBounds

/-- **Phase-angle difference bound transfer**: when `0 < x l` and `x l * p l = θ (fromNode l) -
θ (toNode l)`, `|p l| ≤ θMax / x l ↔ |θ (fromNode l) - θ (toNode l)| ≤ θMax`. -/
theorem abs_flow_le_iff_abs_potential_diff_le {V E : Type*} {fromNode toNode : E → V}
    {x p : E → ℝ} {θ : V → ℝ} {l : E} (hxl : 0 < x l)
    (hp : x l * p l = θ (fromNode l) - θ (toNode l)) (θMax : ℝ) :
    |p l| ≤ θMax / x l ↔ |θ (fromNode l) - θ (toNode l)| ≤ θMax := by
  rw [le_div_iff₀ hxl]
  have habs : |p l| * x l = |θ (fromNode l) - θ (toNode l)| := by
    rw [← abs_of_pos hxl, ← abs_mul, mul_comm, hp]
  rw [habs]

/-- Network-wide equivalence between cycle-KVL flow bounds `|p l| ≤ θMax l / x l` and nodal
phase-angle difference bounds `|θ (fromNode l) - θ (toNode l)| ≤ θMax l` when `0 < x l`. -/
theorem exists_potential_with_angle_bounds_iff_cycleKVL {V E C : Type*} [Fintype E]
    [Fintype C] [DecidableEq V] {fromNode toNode : E → V} {cycleMat : Matrix E C ℝ}
    (hC : IsCycleBasisMatrix fromNode toNode cycleMat) {x : E → ℝ} (hx : ∀ l : E, 0 < x l)
    (p θMax : E → ℝ) :
    (IsCycleKVL cycleMat x p ∧ ∀ l : E, |p l| ≤ θMax l / x l) ↔
      ∃ θ : V → ℝ, (∀ l : E, p l = (θ (fromNode l) - θ (toNode l)) / x l) ∧
        ∀ l : E, |θ (fromNode l) - θ (toNode l)| ≤ θMax l := by
  refine ⟨fun ⟨hkvl, hbnd⟩ ↦ ?_, fun ⟨θ, hp, hbnd⟩ ↦ ?_⟩
  · obtain ⟨θ, hθ⟩ := (isCycleKVL_iff_exists_potential hC (fun l ↦ (hx l).ne') p).mp hkvl
    refine ⟨θ, hθ, fun l ↦ (abs_flow_le_iff_abs_potential_diff_le (hx l) ?_ (θMax l)).mp (hbnd l)⟩
    rw [hθ l, mul_div_cancel₀ _ (hx l).ne']
  · refine ⟨isCycleKVL_of_potential_div hC.1 (fun l ↦ (hx l).ne') hp, fun l ↦
      (abs_flow_le_iff_abs_potential_diff_le (hx l) ?_ (θMax l)).mpr (hbnd l)⟩
    rw [hp l, mul_div_cancel₀ _ (hx l).ne']
end AngleBounds

/-! ### 4. Acyclic Feeders, Directed Triangle Benchmarks, and Sharpness -/

section Witnesses

/-- On an acyclic network (`circulationSubmodule = ⊥`), the `E × C` zero matrix over any empty
`[IsEmpty C]` is an independent cycle-basis matrix. -/
theorem isIndepCycleBasisMatrix_of_circulationSubmodule_eq_bot {V E C : Type*} [Fintype E]
    [Fintype C] [IsEmpty C] [DecidableEq V] {fromNode toNode : E → V}
    (hacyc : circulationSubmodule fromNode toNode = ⊥) :
    IsIndepCycleBasisMatrix fromNode toNode (0 : Matrix E C ℝ) := by
  refine ⟨⟨isCycleMatrix_zero fromNode toNode, ?_⟩, linearIndependent_empty_type⟩
  rw [hacyc, LinearMap.range_eq_bot]; ext z l; simp

/-- Over an empty cycle index type `[IsEmpty C]`, every branch flow `p` satisfies `IsCycleKVL`. -/
theorem isCycleKVL_of_isEmpty {E C : Type*} [Fintype E] [IsEmpty C] (cycleMat : Matrix E C ℝ)
    (x p : E → ℝ) : IsCycleKVL cycleMat x p := fun c ↦ IsEmpty.elim ‹IsEmpty C› c

/-- On an acyclic network (`circulationSubmodule = ⊥`), `coboundarySubmodule` equals `⊤`. -/
theorem coboundarySubmodule_eq_top_of_circulationSubmodule_eq_bot {V E : Type*}
    [Fintype E] [DecidableEq V] {fromNode toNode : E → V}
    (hacyc : circulationSubmodule fromNode toNode = ⊥) :
    coboundarySubmodule fromNode toNode = ⊤ := by
  have hsup := sup_coboundarySubmodule_circulationSubmodule fromNode toNode
  rwa [hacyc, sup_bot_eq] at hsup

/-- On an acyclic network (`circulationSubmodule = ⊥`) with nonzero reactances `∀ l, x l ≠ 0`,
every branch flow `p : E → ℝ` admits a nodal phase-angle vector `θ : V → ℝ` with
`p = B_line(x⁻¹) *ᵥ θ`. -/
theorem exists_potential_of_circulationSubmodule_eq_bot {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {fromNode toNode : E → V}
    (hacyc : circulationSubmodule fromNode toNode = ⊥) {x : E → ℝ} (hx : ∀ l : E, x l ≠ 0)
    (p : E → ℝ) :
    ∃ θ : V → ℝ, lineSusceptanceMatrix fromNode toNode (fun l ↦ (x l)⁻¹) *ᵥ θ = p :=
  (isCycleKVL_iff_exists_lineSusceptanceMatrix_mulVec
    (isIndepCycleBasisMatrix_of_circulationSubmodule_eq_bot (C := Fin 0) hacyc).1 hx p).mp
    (isCycleKVL_of_isEmpty 0 x p)

/-- The `(n + 1)`-bus radial feeder `Fin.castSucc → Fin.succ` (`0 → 1 → ⋯ → n`) has trivial
circulation subspace `circulationSubmodule = ⊥` for every `n : ℕ`. -/
theorem circulationSubmodule_radial_eq_bot (n : ℕ) :
    circulationSubmodule (Fin.castSucc : Fin n → Fin (n + 1)) Fin.succ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro w hw
  rw [mem_circulationSubmodule_iff, isCirculation_iff_forall] at hw
  suffices hall : ∀ m (hm : m < n), w ⟨m, hm⟩ = 0 by ext ⟨m, hm⟩; exact hall m hm
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    have hnode := hw (Fin.castSucc ⟨m, hm⟩)
    simp only [sub_mul, Finset.sum_sub_distrib] at hnode
    have hin : ∑ l : Fin n,
        (if Fin.castSucc ⟨m, hm⟩ = l.succ then (1 : ℝ) else 0) * w l = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by
        split_ifs with heq
        · have hval : m = l.1 + 1 := by simpa [Fin.ext_iff] using heq
          rw [one_mul, ih l.1 (by omega) l.2]
        · exact zero_mul (w l)
    have hout : ∑ l : Fin n,
        (if Fin.castSucc ⟨m, hm⟩ = l.castSucc then (1 : ℝ) else 0) * w l = w ⟨m, hm⟩ := by
      simp only [ite_mul, one_mul, zero_mul, Fin.castSucc_inj, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
    linarith

/-- **Canonical acyclic radial-feeder benchmark**: on the `(n + 1)`-bus radial feeder
`Fin.castSucc → Fin.succ` (`n : ℕ`, specializing at `n = 1` to the two-bus line `0 → 1`), the
empty `Fin n × Fin 0` cycle matrix is an independent cycle-basis matrix, and whenever
`∀ l, x l ≠ 0`, every flow `p : Fin n → ℝ` satisfies `IsCycleKVL` and admits nodal phase angles. -/
theorem radial_acyclic_cycleKVL_witness (n : ℕ) {x : Fin n → ℝ} (hx : ∀ l : Fin n, x l ≠ 0)
    (p : Fin n → ℝ) :
    let fromNode : Fin n → Fin (n + 1) := Fin.castSucc; let toNode : Fin n → Fin (n + 1) := Fin.succ
    let cycleMat : Matrix (Fin n) (Fin 0) ℝ := 0
    IsIndepCycleBasisMatrix fromNode toNode cycleMat ∧ IsCycleKVL cycleMat x p ∧
      ∃ θ : Fin (n + 1) → ℝ,
        lineSusceptanceMatrix fromNode toNode (fun l ↦ (x l)⁻¹) *ᵥ θ = p := by
  intro fromNode toNode cycleMat; have hbot := circulationSubmodule_radial_eq_bot n
  exact ⟨isIndepCycleBasisMatrix_of_circulationSubmodule_eq_bot hbot,
    isCycleKVL_of_isEmpty cycleMat x p, exists_potential_of_circulationSubmodule_eq_bot hbot hx p⟩

/-- On the three-bus directed triangle (`0 → 1 → 2 → 0`), an edge vector `w : Fin 3 → ℝ` is a
circulation iff `w 0 = w 1 ∧ w 1 = w 2` (uniform loop flow). -/
theorem triangle_isCirculation_iff (w : Fin 3 → ℝ) :
    IsCirculation (![0, 1, 2] : Fin 3 → Fin 3) ![1, 2, 0] w ↔ w 0 = w 1 ∧ w 1 = w 2 := by
  rw [isCirculation_iff_forall]
  refine ⟨fun h ↦ ?_, fun ⟨h01, h12⟩ n ↦ ?_⟩
  · have h0 := h 0; have h1 := h 1
    simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h0 h1
    norm_num at h0 h1; exact ⟨by linarith, by linarith⟩
  · fin_cases n <;> simp [Fin.sum_univ_three, h01, h12]

/-- On the three-bus directed triangle (`0 → 1 → 2 → 0`), `Matrix.of fun _ _ ↦ 1` is an
independent cycle-basis matrix and `finrank(circulationSubmodule) = 1`. -/
theorem triangle_isIndepCycleBasisMatrix :
    let fromNode : Fin 3 → Fin 3 := ![0, 1, 2]; let toNode : Fin 3 → Fin 3 := ![1, 2, 0]
    let cycleMat : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    IsIndepCycleBasisMatrix fromNode toNode cycleMat ∧
      Module.finrank ℝ (circulationSubmodule fromNode toNode) = 1 := by
  intro fromNode toNode cycleMat
  have hind : IsIndepCycleBasisMatrix fromNode toNode cycleMat := by
    refine ⟨(isCycleBasisMatrix_iff_range_eq fromNode toNode cycleMat).mpr ?_, ?_⟩
    · ext w; rw [LinearMap.mem_range, mem_circulationSubmodule_iff, triangle_isCirculation_iff]
      refine ⟨fun ⟨z, hz⟩ ↦ by rw [← hz]; simp [mulVec, dotProduct, cycleMat],
        fun ⟨h01, h12⟩ ↦ ⟨fun _ ↦ w 0, by ext l; fin_cases l <;> simp [mulVec, dotProduct,
          cycleMat, h01, h12]⟩⟩
    · rw [Fintype.linearIndependent_iff]; intro g hg c
      fin_cases c; simpa [cycleMat] using congrFun hg 0
  exact ⟨hind, (hind.finrank_circulationSubmodule_eq_card).trans (by simp)⟩

/-- **Three-bus directed triangle feasible-flow benchmark**: on `0 → 1 → 2 → 0` with `x = 1`, the
nonzero flow `p = ![1, 1, -2]` satisfies `IsCycleKVL` and is realized by `θ = ![2, 1, 0]`. -/
theorem triangle_feasible_flow_witness :
    let fromNode : Fin 3 → Fin 3 := ![0, 1, 2]; let toNode : Fin 3 → Fin 3 := ![1, 2, 0]
    let cycleMat : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let x : Fin 3 → ℝ := fun _ ↦ 1; let p : Fin 3 → ℝ := ![1, 1, -2]
    let θ : Fin 3 → ℝ := ![2, 1, 0]
    p ≠ 0 ∧ IsCycleKVL cycleMat x p ∧
      lineSusceptanceMatrix fromNode toNode (fun l ↦ (x l)⁻¹) *ᵥ θ = p ∧
      -directedIncidenceMatrix fromNode toNode *ᵥ p = ![3, 0, -3] ∧
      busSusceptanceMatrix fromNode toNode (fun l ↦ (x l)⁻¹) *ᵥ θ = ![3, 0, -3] := by
  intro fromNode toNode cycleMat x p θ
  refine ⟨fun h0 ↦ by simpa [p] using congrFun h0 0, ?_, ?_, ?_, ?_⟩
  · intro c; fin_cases c; simp [Fin.sum_univ_three, cycleMat, x, p]; norm_num
  · ext l; rw [lineSusceptanceMatrix_mulVec_apply]
    fin_cases l <;> (simp only [fromNode, toNode, x, p, θ, Fin.isValue]; norm_num)
  · rw [neg_mulVec]; ext n; fin_cases n <;>
      (simp only [Pi.neg_apply, mulVec, dotProduct, Fin.sum_univ_three,
        directedIncidenceMatrix_apply, fromNode, toNode, p, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; norm_num)
  · ext n; rw [busSusceptanceMatrix_mulVec_apply]; fin_cases n <;>
      (simp only [Fin.sum_univ_three, fromNode, toNode, x, θ, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; norm_num)

/-- **Three-bus directed triangle KVL and cycle-spanning sharpness counterexample**: on
`0 → 1 → 2 → 0` with `x = 1`, the uniform loop flow `p = 1` satisfies KCL (`IsCirculation`), yet
violates `IsCycleKVL` (`∑ l, 1 = 3 ≠ 0`) and admits no nodal angle vector `θ`, whereas the empty
`3 × 0` cycle matrix satisfies `IsCycleMatrix` and `IsCycleKVL` without `IsCycleBasisMatrix`. -/
theorem triangle_circulation_sharpness_witness :
    let fromNode : Fin 3 → Fin 3 := ![0, 1, 2]; let toNode : Fin 3 → Fin 3 := ![1, 2, 0]
    let cycleMat : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let emptyMat : Matrix (Fin 3) (Fin 0) ℝ := 0
    let x : Fin 3 → ℝ := fun _ ↦ 1; let p : Fin 3 → ℝ := fun _ ↦ 1
    IsCirculation fromNode toNode p ∧ -directedIncidenceMatrix fromNode toNode *ᵥ p = 0 ∧
      ∑ l : Fin 3, cycleMat l 0 * x l * p l = 3 ∧ ¬ IsCycleKVL cycleMat x p ∧
      (¬ ∃ θ : Fin 3 → ℝ, ∀ l : Fin 3, x l * p l = θ (fromNode l) - θ (toNode l)) ∧
      (¬ ∃ θ : Fin 3 → ℝ, ∀ l : Fin 3, p l = (θ (fromNode l) - θ (toNode l)) / x l) ∧
      IsCycleMatrix fromNode toNode emptyMat ∧ IsCycleKVL emptyMat x p ∧
      ¬ IsCycleBasisMatrix fromNode toNode emptyMat := by
  intro fromNode toNode cycleMat emptyMat x p
  have hcirc : IsCirculation fromNode toNode p := (triangle_isCirculation_iff p).mpr ⟨rfl, rfl⟩
  have hsum3 : ∑ l : Fin 3, cycleMat l 0 * x l * p l = 3 := by simp [cycleMat, x, p]
  have hnot_kvl : ¬ IsCycleKVL cycleMat x p := fun hkvl ↦ by have h0 := hkvl 0; linarith
  have hbasis : IsCycleBasisMatrix fromNode toNode cycleMat := triangle_isIndepCycleBasisMatrix.1.1
  have hno_mul : ¬ ∃ θ : Fin 3 → ℝ, ∀ l : Fin 3, x l * p l = θ (fromNode l) - θ (toNode l) :=
    fun hex ↦ hnot_kvl ((isCycleKVL_iff_exists_potential_mul hbasis x p).mpr hex)
  have hno_div : ¬ ∃ θ : Fin 3 → ℝ, ∀ l : Fin 3, p l = (θ (fromNode l) - θ (toNode l)) / x l :=
    fun hex ↦ hnot_kvl ((isCycleKVL_iff_exists_potential hbasis (fun _ ↦ one_ne_zero) p).mpr hex)
  have hnot_basis_empty : ¬ IsCycleBasisMatrix fromNode toNode emptyMat := fun hempty ↦
    hno_mul ((isCycleKVL_iff_exists_potential_mul hempty x p).mp
      (isCycleKVL_of_isEmpty emptyMat x p))
  exact ⟨hcirc, hcirc.neg_mulVec_eq_zero, hsum3, hnot_kvl, hno_mul, hno_div,
    isCycleMatrix_zero fromNode toNode, isCycleKVL_of_isEmpty emptyMat x p, hnot_basis_empty⟩

end Witnesses

end ElectricalNetwork
