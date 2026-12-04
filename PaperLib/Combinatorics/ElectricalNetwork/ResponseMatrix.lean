/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Positivity

/-!
# Dirichlet-to-Neumann Response Matrix and Kron Reduction of Resistor Networks

Given a finite undirected resistor network `N : ElectricalNetwork.ResistorNetwork V` and a
boundary subset `B : Set V` with complementary interior `Bᶜ`, partitioning `N.laplacianMatrix`
along `B` and `Bᶜ` yields blocks `A = L_{B,B}`, `B_0 = L_{B,Bᶜ}`, and `C = L_{Bᶜ,Bᶜ}`. Grounding
`B` makes `C` symmetric positive semidefinite, and strictly positive definite (hence invertible)
if and only if every interior vertex can reach some boundary vertex in `N.supportGraph`.
Eliminating interior potentials at equilibrium gives the Schur-complement **Dirichlet-to-Neumann
response matrix** `M_R = A - B_0 C⁻¹ B_0ᵀ : Matrix B B ℝ`, mapping boundary potentials `u : B → ℝ`
to equilibrium boundary net currents, minimizing Dirichlet energy over extensions of `u`, having
nonpositive off-diagonal entries by the discrete minimum principle, and coinciding with the
Laplacian of the Kron-reduced boundary resistor network. All results are proved under standard
Lean axioms.

## Main declarations

- **Kirchhoff Laplacian blocks & grounded interior invertibility**:
  `ResistorNetwork.kirchhoffBlockA`, `ResistorNetwork.kirchhoffBlockB`,
  `ResistorNetwork.kirchhoffBlockC`, `ResistorNetwork.kirchhoffBlockA_transpose`,
  `ResistorNetwork.kirchhoffBlockC_transpose`, `ResistorNetwork.submatrix_compl_kirchhoffBlockB`,
  `ResistorNetwork.extendZero`, `ResistorNetwork.dotProduct_kirchhoffBlockC_mulVec`,
  `ResistorNetwork.posSemidef_kirchhoffBlockC`, `ResistorNetwork.posDef_kirchhoffBlockC`,
  `ResistorNetwork.posDef_kirchhoffBlockC_iff`, `ResistorNetwork.isUnit_det_kirchhoffBlockC`,
  `ResistorNetwork.isUnit_kirchhoffBlockC`, `ResistorNetwork.isUnit_kirchhoffBlockC_iff`.
- **Schur-complement response matrix**:
  `ResistorNetwork.responseMatrix`, `ResistorNetwork.responseMatrix_of_isEmpty_compl`,
  `ResistorNetwork.responseMatrix_univ`, `ResistorNetwork.responseMatrix_transpose`,
  `ResistorNetwork.isHermitian_responseMatrix`.
- **Harmonic extension, Dirichlet-to-Neumann map, energy minimization & Kron reduction**:
  `ResistorNetwork.harmonicExtension`, `ResistorNetwork.isHarmonicOn_compl_harmonicExtension`,
  `ResistorNetwork.existsUnique_isHarmonicOn_compl`,
  `ResistorNetwork.netCurrent_eq_responseMatrix_mulVec_of_isHarmonicOn_compl`,
  `ResistorNetwork.netCurrent_harmonicExtension_eq_responseMatrix_mulVec`,
  `ResistorNetwork.responseMatrix_mulVec_const`, `ResistorNetwork.sum_responseMatrix_row`,
  `ResistorNetwork.sum_responseMatrix_col`, `ResistorNetwork.dotProduct_responseMatrix_mulVec`,
  `ResistorNetwork.posSemidef_responseMatrix`,
  `ResistorNetwork.dirichletEnergy_eq_add_sub_harmonicExtension`,
  `ResistorNetwork.dotProduct_responseMatrix_mulVec_le_dirichletEnergy`,
  `ResistorNetwork.le_of_isHarmonicOn_compl`, `ResistorNetwork.isHarmonicOn_compl_le`,
  `ResistorNetwork.responseMatrix_offDiag_nonpos`, `ResistorNetwork.responseMatrix_diag_nonneg`,
  `ResistorNetwork.kronReduction`, `ResistorNetwork.laplacianMatrix_kronReduction`.
- **Concrete series-reduction & sharpness witnesses**:
  `ResistorNetwork.responseMatrix_pathGraph_three`,
  `ResistorNetwork.not_isUnit_kirchhoffBlockC_bot_fin_two`.
-/

public section

open scoped Matrix

namespace ElectricalNetwork.ResistorNetwork

/-! ### 1. Kirchhoff Laplacian Blocks & Partitioned Net Current -/

section KirchhoffBlocks

private lemma sum_eq_sum_subtype_add_compl {V : Type*} [Fintype V] (B : Set V)
    [DecidablePred (· ∈ B)] (f : V → ℝ) :
    ∑ k : V, f k = (∑ k : B, f k.1) + ∑ k : (Bᶜ : Set V), f k.1 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ B) f]
  congr 1
  · exact Finset.sum_subtype (Finset.univ.filter (· ∈ B)) (fun _ ↦ by simp) f
  · exact Finset.sum_subtype (Finset.univ.filter (· ∉ B)) (p := (· ∈ (Bᶜ : Set V)))
      (fun _ ↦ by simp) f

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Boundary-to-boundary block `L_{B,B}` of the Kirchhoff Laplacian `N.laplacianMatrix`. -/
def kirchhoffBlockA (N : ResistorNetwork V) (B : Set V) : Matrix B B ℝ :=
  N.laplacianMatrix.submatrix Subtype.val Subtype.val

theorem kirchhoffBlockA_def (N : ResistorNetwork V) (B : Set V) :
    N.kirchhoffBlockA B = N.laplacianMatrix.submatrix Subtype.val Subtype.val := by rfl

@[simp, grind =]
theorem kirchhoffBlockA_apply (N : ResistorNetwork V) (B : Set V) (i j : B) :
    N.kirchhoffBlockA B i j = N.laplacianMatrix i.1 j.1 := by rfl

/-- Diagonal entries of `N.kirchhoffBlockA B` equal total vertex conductances in `N`. -/
theorem kirchhoffBlockA_apply_diag (N : ResistorNetwork V) (B : Set V) (i : B) :
    N.kirchhoffBlockA B i i = ∑ k : V, N.conductance i.1 k := by
  simp [kirchhoffBlockA_apply, laplacianMatrix_apply]

/-- Off-diagonal entries of `N.kirchhoffBlockA B` equal `-N.conductance i.1 j.1`. -/
theorem kirchhoffBlockA_apply_ne (N : ResistorNetwork V) (B : Set V) {i j : B} (hij : i ≠ j) :
    N.kirchhoffBlockA B i j = -N.conductance i.1 j.1 := by
  have hval : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
  simp [kirchhoffBlockA_apply, laplacianMatrix_apply, hval]

/-- Boundary-to-interior coupling block `L_{B,Bᶜ}` of `N.laplacianMatrix`. -/
def kirchhoffBlockB (N : ResistorNetwork V) (B : Set V) : Matrix B (Bᶜ : Set V) ℝ :=
  N.laplacianMatrix.submatrix Subtype.val Subtype.val

theorem kirchhoffBlockB_def (N : ResistorNetwork V) (B : Set V) :
    N.kirchhoffBlockB B = N.laplacianMatrix.submatrix Subtype.val Subtype.val := by rfl

@[simp, grind =]
theorem kirchhoffBlockB_apply (N : ResistorNetwork V) (B : Set V) (i : B) (j : (Bᶜ : Set V)) :
    N.kirchhoffBlockB B i j = N.laplacianMatrix i.1 j.1 := by rfl

/-- Every entry of `N.kirchhoffBlockB B` equals `-N.conductance i.1 j.1`. -/
theorem kirchhoffBlockB_eq_neg_conductance (N : ResistorNetwork V) (B : Set V)
    (i : B) (j : (Bᶜ : Set V)) :
    N.kirchhoffBlockB B i j = -N.conductance i.1 j.1 := by
  have hne : i.1 ≠ j.1 := fun h ↦ j.2 (h ▸ i.2)
  simp [kirchhoffBlockB_apply, laplacianMatrix_apply, hne]

/-- Grounded interior-to-interior block `L_{Bᶜ,Bᶜ}` of `N.laplacianMatrix`. -/
def kirchhoffBlockC (N : ResistorNetwork V) (B : Set V) : Matrix (Bᶜ : Set V) (Bᶜ : Set V) ℝ :=
  N.laplacianMatrix.submatrix Subtype.val Subtype.val

theorem kirchhoffBlockC_def (N : ResistorNetwork V) (B : Set V) :
    N.kirchhoffBlockC B = N.laplacianMatrix.submatrix Subtype.val Subtype.val := by rfl

@[simp, grind =]
theorem kirchhoffBlockC_apply (N : ResistorNetwork V) (B : Set V) (i j : (Bᶜ : Set V)) :
    N.kirchhoffBlockC B i j = N.laplacianMatrix i.1 j.1 := by rfl

/-- Diagonal entries of `N.kirchhoffBlockC B` equal total vertex conductances in `N`. -/
theorem kirchhoffBlockC_apply_diag (N : ResistorNetwork V) (B : Set V) (i : (Bᶜ : Set V)) :
    N.kirchhoffBlockC B i i = ∑ k : V, N.conductance i.1 k := by
  simp [kirchhoffBlockC_apply, laplacianMatrix_apply]

/-- Off-diagonal entries of `N.kirchhoffBlockC B` equal `-N.conductance i.1 j.1`. -/
theorem kirchhoffBlockC_apply_ne (N : ResistorNetwork V) (B : Set V)
    {i j : (Bᶜ : Set V)} (hij : i ≠ j) :
    N.kirchhoffBlockC B i j = -N.conductance i.1 j.1 := by
  have hval : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
  simp [kirchhoffBlockC_apply, laplacianMatrix_apply, hval]

/-- The boundary block `N.kirchhoffBlockA B` is symmetric. -/
@[simp]
theorem kirchhoffBlockA_transpose (N : ResistorNetwork V) (B : Set V) :
    (N.kirchhoffBlockA B)ᵀ = N.kirchhoffBlockA B := by
  ext i j; exact congr_fun (congr_fun N.laplacianMatrix_transpose i.1) j.1

/-- The boundary block `N.kirchhoffBlockA B` is Hermitian. -/
theorem isHermitian_kirchhoffBlockA (N : ResistorNetwork V) (B : Set V) :
    (N.kirchhoffBlockA B).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, kirchhoffBlockA_transpose]

/-- The interior block `N.kirchhoffBlockC B` is symmetric. -/
@[simp]
theorem kirchhoffBlockC_transpose (N : ResistorNetwork V) (B : Set V) :
    (N.kirchhoffBlockC B)ᵀ = N.kirchhoffBlockC B := by
  ext i j; exact congr_fun (congr_fun N.laplacianMatrix_transpose i.1) j.1

/-- The interior block `N.kirchhoffBlockC B` is Hermitian. -/
theorem isHermitian_kirchhoffBlockC (N : ResistorNetwork V) (B : Set V) :
    (N.kirchhoffBlockC B).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, kirchhoffBlockC_transpose]

/-- The interior-to-boundary submatrix `L_{Bᶜ,B}` equals `(N.kirchhoffBlockB B)ᵀ`. -/
theorem submatrix_compl_kirchhoffBlockB (N : ResistorNetwork V) (B : Set V) :
    N.laplacianMatrix.submatrix (Subtype.val : (Bᶜ : Set V) → V) (Subtype.val : B → V) =
      (N.kirchhoffBlockB B)ᵀ := by
  ext x b; exact congr_fun (congr_fun N.laplacianMatrix_transpose b.1) x.1

/-- Block expansion of net current at a boundary vertex `b : B`. -/
theorem netCurrent_mem_eq_kirchhoffBlocks (N : ResistorNetwork V) (B : Set V)
    [DecidablePred (· ∈ B)] (φ : V → ℝ) (b : B) :
    N.netCurrent φ b.1 =
      ((N.kirchhoffBlockA B).mulVec (fun j : B ↦ φ j.1) +
        (N.kirchhoffBlockB B).mulVec (fun x : (Bᶜ : Set V) ↦ φ x.1)) b := by
  rw [← congr_fun (N.laplacianMatrix_mulVec_eq_netCurrent φ) b.1]
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply,
    kirchhoffBlockA_apply, kirchhoffBlockB_apply]
  exact sum_eq_sum_subtype_add_compl B (fun k ↦ N.laplacianMatrix b.1 k * φ k)

/-- Block expansion of net current at an interior vertex `x : Bᶜ`. -/
theorem netCurrent_notMem_eq_kirchhoffBlocks (N : ResistorNetwork V) (B : Set V)
    [DecidablePred (· ∈ B)] (φ : V → ℝ) (x : (Bᶜ : Set V)) :
    N.netCurrent φ x.1 =
      (((N.kirchhoffBlockB B)ᵀ).mulVec (fun j : B ↦ φ j.1) +
        (N.kirchhoffBlockC B).mulVec (fun y : (Bᶜ : Set V) ↦ φ y.1)) x := by
  rw [← congr_fun (N.laplacianMatrix_mulVec_eq_netCurrent φ) x.1]
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Matrix.transpose_apply,
    kirchhoffBlockB_apply, kirchhoffBlockC_apply]
  rw [sum_eq_sum_subtype_add_compl B (fun k ↦ N.laplacianMatrix x.1 k * φ k)]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsym : N.laplacianMatrix x.1 j.1 = N.laplacianMatrix j.1 x.1 := by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun N.laplacianMatrix_transpose j.1) x.1
  rw [hsym]

/-- A potential `φ : V → ℝ` is harmonic on `Bᶜ` iff `C φ_{Bᶜ} = -B_0ᵀ φ_B`. -/
theorem isHarmonicOn_compl_iff_kirchhoffBlockC_mulVec (N : ResistorNetwork V) (B : Set V)
    [DecidablePred (· ∈ B)] (φ : V → ℝ) :
    N.IsHarmonicOn Bᶜ φ ↔
      (N.kirchhoffBlockC B).mulVec (fun y : (Bᶜ : Set V) ↦ φ y.1) =
        -((N.kirchhoffBlockB B)ᵀ).mulVec (fun j : B ↦ φ j.1) := by
  rw [isHarmonicOn_iff, funext_iff]
  refine ⟨fun h x ↦ ?_, fun h v hv ↦ ?_⟩
  · have hx := h x.1 x.2
    rw [N.netCurrent_notMem_eq_kirchhoffBlocks B φ x, Pi.add_apply] at hx
    linarith [Pi.neg_apply (((N.kirchhoffBlockB B)ᵀ).mulVec (fun j : B ↦ φ j.1)) x]
  · have hx := h ⟨v, hv⟩
    rw [N.netCurrent_notMem_eq_kirchhoffBlocks B φ ⟨v, hv⟩, Pi.add_apply, hx, Pi.neg_apply]
    ring

end KirchhoffBlocks

/-! ### 2. Grounded Interior Positive Definiteness & Invertibility -/

section GroundedInterior

variable {V : Type*}

/-- Extend an interior vector `w : Bᶜ → ℝ` to `V` by grounding `B` to `0`. -/
def extendZero (B : Set V) [DecidablePred (· ∈ B)] (w : (Bᶜ : Set V) → ℝ) (v : V) : ℝ :=
  if hv : v ∈ B then 0 else w ⟨v, hv⟩

theorem extendZero_def (B : Set V) [DecidablePred (· ∈ B)] (w : (Bᶜ : Set V) → ℝ) :
    extendZero B w = fun v ↦ if hv : v ∈ B then 0 else w ⟨v, hv⟩ := by rfl

@[simp, grind =]
theorem extendZero_apply_of_mem (B : Set V) [DecidablePred (· ∈ B)] (w : (Bᶜ : Set V) → ℝ)
    {v : V} (hv : v ∈ B) : extendZero B w v = 0 := by simp [extendZero_def, hv]

@[simp, grind =]
theorem extendZero_apply_of_notMem (B : Set V) [DecidablePred (· ∈ B)] (w : (Bᶜ : Set V) → ℝ)
    {v : V} (hv : v ∉ B) : extendZero B w v = w ⟨v, hv⟩ := by simp [extendZero_def, hv]

/-- `extendZero B w` vanishes at every boundary subtype element `b : B`. -/
theorem extendZero_coe_boundary (B : Set V) [DecidablePred (· ∈ B)] (w : (Bᶜ : Set V) → ℝ)
    (b : B) : extendZero B w b.1 = 0 := extendZero_apply_of_mem B w b.2

/-- `extendZero B w` restricts to `w` on `Bᶜ`. -/
@[simp]
theorem extendZero_coe_compl (B : Set V) [DecidablePred (· ∈ B)] (w : (Bᶜ : Set V) → ℝ)
    (x : (Bᶜ : Set V)) : extendZero B w x.1 = w x := extendZero_apply_of_notMem B w x.2

/-- Extending the zero interior vector yields `0`. -/
@[simp]
theorem extendZero_zero (B : Set V) [DecidablePred (· ∈ B)] :
    extendZero B (0 : (Bᶜ : Set V) → ℝ) = 0 := by
  funext v; by_cases hv : v ∈ B <;> simp [hv]

/-- `extendZero B w` vanishes everywhere if and only if `w = 0`. -/
theorem extendZero_eq_zero_iff (B : Set V) [DecidablePred (· ∈ B)] (w : (Bᶜ : Set V) → ℝ) :
    extendZero B w = 0 ↔ w = 0 :=
  ⟨fun h ↦ funext fun x ↦ by simpa using congr_fun h x.1, fun h ↦ h ▸ extendZero_zero B⟩

/-- On a connected network with nonempty boundary `B`, every interior vertex can reach `B`. -/
theorem reachable_boundary_of_connected {N : ResistorNetwork V} (hconn : N.Connected)
    {B : Set V} (hB : B.Nonempty) :
    ∀ x : (Bᶜ : Set V), ∃ b ∈ B, N.supportGraph.Reachable x.1 b := by
  rcases hB with ⟨b, hb⟩; exact fun x ↦ ⟨b, hb, hconn.preconnected x.1 b⟩

variable [Fintype V] [DecidableEq V]

/-- The quadratic form of `N.kirchhoffBlockC B` on `w : Bᶜ → ℝ` equals the Dirichlet energy of
its zero-grounded extension `extendZero B w` (`N.dirichletEnergy φ = φ ⬝ᵥ L_N φ`). -/
theorem dotProduct_kirchhoffBlockC_mulVec (N : ResistorNetwork V) (B : Set V)
    [DecidablePred (· ∈ B)] (w : (Bᶜ : Set V) → ℝ) :
    w ⬝ᵥ (N.kirchhoffBlockC B).mulVec w = N.dirichletEnergy (extendZero B w) := by
  rw [← N.dotProduct_laplacianMatrix_mulVec (extendZero B w),
    laplacianMatrix_mulVec_eq_netCurrent]
  simp only [dotProduct]
  rw [sum_eq_sum_subtype_add_compl B]
  have hB : ∑ k : B, extendZero B w k.1 * N.netCurrent (extendZero B w) k.1 = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp
  rw [hB, zero_add]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [extendZero_coe_compl, N.netCurrent_notMem_eq_kirchhoffBlocks B (extendZero B w) x]
  have hzero : (fun j : B ↦ extendZero B w j.1) = 0 := funext fun j ↦ by simp
  have hcompl : (fun y : (Bᶜ : Set V) ↦ extendZero B w y.1) = w := funext fun y ↦ by simp
  rw [hzero, hcompl, Matrix.mulVec_zero, zero_add]

/-- Explicit edge-difference expansion of `w ⬝ᵥ (N.kirchhoffBlockC B).mulVec w`. -/
theorem dotProduct_kirchhoffBlockC_mulVec_eq_half_sum_sq (N : ResistorNetwork V) (B : Set V)
    [DecidablePred (· ∈ B)] (w : (Bᶜ : Set V) → ℝ) :
    w ⬝ᵥ (N.kirchhoffBlockC B).mulVec w =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        N.conductance i j * (extendZero B w i - extendZero B w j) ^ 2 := by
  rw [dotProduct_kirchhoffBlockC_mulVec, dirichletEnergy_eq_half_sum_sq]

/-- The grounded interior block `N.kirchhoffBlockC B` is positive semidefinite for any `B`. -/
theorem posSemidef_kirchhoffBlockC (N : ResistorNetwork V) (B : Set V) :
    (N.kirchhoffBlockC B).PosSemidef := by
  classical
  exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (N.isHermitian_kirchhoffBlockC B) fun w ↦ by
    simpa [dotProduct_kirchhoffBlockC_mulVec] using N.dirichletEnergy_nonneg (extendZero B w)

/-- The boundary block `N.kirchhoffBlockA B` is positive semidefinite for any `B`. -/
theorem posSemidef_kirchhoffBlockA (N : ResistorNetwork V) (B : Set V) :
    (N.kirchhoffBlockA B).PosSemidef :=
  N.posSemidef_laplacianMatrix.submatrix Subtype.val

private lemma exists_kirchhoffBlockC_mulVec_eq_zero_of_not_reachable (N : ResistorNetwork V)
    (B : Set V) [DecidablePred (· ∈ B)]
    (hnot : ¬ ∀ x : (Bᶜ : Set V), ∃ b ∈ B, N.supportGraph.Reachable x.1 b) :
    ∃ w : (Bᶜ : Set V) → ℝ, w ≠ 0 ∧ (N.kirchhoffBlockC B).mulVec w = 0 := by
  classical
  push Not at hnot
  rcases hnot with ⟨x₀, hx₀⟩
  let w : (Bᶜ : Set V) → ℝ := fun x ↦ if N.supportGraph.Reachable x₀.1 x.1 then 1 else 0
  have hw_ne : w ≠ 0 := fun h0 ↦ by simpa [w] using congr_fun h0 x₀
  have hext : ∀ v : V, extendZero B w v = if N.supportGraph.Reachable x₀.1 v then 1 else 0 :=
    fun v ↦ by by_cases hv : v ∈ B <;> simp [hv, w, hx₀ v]
  have hcur : ∀ v : V, N.netCurrent (extendZero B w) v = 0 := by
    rw [N.netCurrent_eq_zero_iff_forall_adj]
    intro u v huv
    have hadj : N.supportGraph.Adj u v := huv
    have hiff : N.supportGraph.Reachable x₀.1 u ↔ N.supportGraph.Reachable x₀.1 v :=
      ⟨fun h ↦ h.trans hadj.reachable, fun h ↦ h.trans hadj.symm.reachable⟩
    simp [hext u, hext v, hiff]
  refine ⟨w, hw_ne, funext fun x ↦ ?_⟩
  have hx := hcur x.1
  rw [N.netCurrent_notMem_eq_kirchhoffBlocks B (extendZero B w) x] at hx
  have hzero : (fun j : B ↦ extendZero B w j.1) = 0 := funext fun j ↦ by simp
  have hcompl : (fun y : (Bᶜ : Set V) ↦ extendZero B w y.1) = w := funext fun y ↦ by simp
  rwa [hzero, hcompl, Matrix.mulVec_zero, zero_add] at hx

/-- If every interior vertex `x : Bᶜ` can reach some boundary vertex `b ∈ B` in `N.supportGraph`,
then `N.kirchhoffBlockC B` is strictly positive definite. -/
theorem posDef_kirchhoffBlockC {N : ResistorNetwork V} {B : Set V}
    (hreach : ∀ x : (Bᶜ : Set V), ∃ b ∈ B, N.supportGraph.Reachable x.1 b) :
    (N.kirchhoffBlockC B).PosDef := by
  classical
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (N.isHermitian_kirchhoffBlockC B) fun w hw ↦ ?_
  rw [star_trivial, dotProduct_kirchhoffBlockC_mulVec]
  refine lt_of_le_of_ne (N.dirichletEnergy_nonneg (extendZero B w)) fun h0 ↦ hw ?_
  have hconst := (N.dirichletEnergy_eq_zero_iff_forall_reachable (extendZero B w)).mp h0.symm
  funext x
  rcases hreach x with ⟨b, hb, hxb⟩
  simpa [hb] using hconst x.1 b hxb

/-- On a connected network with nonempty boundary `B`, `N.kirchhoffBlockC B` is strictly positive
definite. -/
theorem posDef_kirchhoffBlockC_of_connected {N : ResistorNetwork V} (hconn : N.Connected)
    {B : Set V} (hB : B.Nonempty) : (N.kirchhoffBlockC B).PosDef :=
  posDef_kirchhoffBlockC (reachable_boundary_of_connected hconn hB)

/-- Exact characterization: `N.kirchhoffBlockC B` is strictly positive definite if and only if
every interior vertex can reach some boundary vertex in `N.supportGraph`. -/
theorem posDef_kirchhoffBlockC_iff (N : ResistorNetwork V) (B : Set V) :
    (N.kirchhoffBlockC B).PosDef ↔
      ∀ x : (Bᶜ : Set V), ∃ b ∈ B, N.supportGraph.Reachable x.1 b := by
  classical
  refine ⟨fun hpd ↦ by_contra fun hnot ↦ ?_, posDef_kirchhoffBlockC⟩
  rcases exists_kirchhoffBlockC_mulVec_eq_zero_of_not_reachable N B hnot with ⟨w, hw_ne, hw0⟩
  have hpos := hpd.dotProduct_mulVec_pos hw_ne
  rw [hw0, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- If every interior vertex can reach `B`, then `det (N.kirchhoffBlockC B)` is a unit in `ℝ`. -/
theorem isUnit_det_kirchhoffBlockC {N : ResistorNetwork V} {B : Set V} [DecidablePred (· ∈ B)]
    (hreach : ∀ x : (Bᶜ : Set V), ∃ b ∈ B, N.supportGraph.Reachable x.1 b) :
    IsUnit (N.kirchhoffBlockC B).det :=
  isUnit_iff_ne_zero.mpr (posDef_kirchhoffBlockC hreach).det_pos.ne'

/-- If every interior vertex can reach `B`, then `N.kirchhoffBlockC B` is an invertible matrix. -/
theorem isUnit_kirchhoffBlockC {N : ResistorNetwork V} {B : Set V} [DecidablePred (· ∈ B)]
    (hreach : ∀ x : (Bᶜ : Set V), ∃ b ∈ B, N.supportGraph.Reachable x.1 b) :
    IsUnit (N.kirchhoffBlockC B) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_kirchhoffBlockC hreach)

/-- Exact characterization: `N.kirchhoffBlockC B` is invertible if and only if every interior
vertex can reach some boundary vertex in `N.supportGraph`. -/
theorem isUnit_kirchhoffBlockC_iff (N : ResistorNetwork V) (B : Set V) [DecidablePred (· ∈ B)] :
    IsUnit (N.kirchhoffBlockC B) ↔
      ∀ x : (Bᶜ : Set V), ∃ b ∈ B, N.supportGraph.Reachable x.1 b := by
  refine ⟨fun hu ↦ by_contra fun hnot ↦ ?_, isUnit_kirchhoffBlockC⟩
  rcases exists_kirchhoffBlockC_mulVec_eq_zero_of_not_reachable N B hnot with ⟨w, hw_ne, hw0⟩
  have hdet : IsUnit (N.kirchhoffBlockC B).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  refine hw_ne ?_
  calc
    w = (1 : Matrix (Bᶜ : Set V) (Bᶜ : Set V) ℝ).mulVec w := (Matrix.one_mulVec w).symm
    _ = ((N.kirchhoffBlockC B)⁻¹ * N.kirchhoffBlockC B).mulVec w := by
      rw [Matrix.nonsing_inv_mul _ hdet]
    _ = (N.kirchhoffBlockC B)⁻¹.mulVec ((N.kirchhoffBlockC B).mulVec w) := by
      rw [Matrix.mulVec_mulVec]
    _ = 0 := by rw [hw0, Matrix.mulVec_zero]

/-- Right inverse cancellation `(N.kirchhoffBlockC B) * (N.kirchhoffBlockC B)⁻¹ = 1` when every
interior vertex can reach `B`. -/
theorem kirchhoffBlockC_mul_inv {N : ResistorNetwork V} {B : Set V} [DecidablePred (· ∈ B)]
    (hreach : ∀ x : (Bᶜ : Set V), ∃ b ∈ B, N.supportGraph.Reachable x.1 b) :
    N.kirchhoffBlockC B * (N.kirchhoffBlockC B)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_det_kirchhoffBlockC hreach)

/-- Left inverse cancellation `(N.kirchhoffBlockC B)⁻¹ * (N.kirchhoffBlockC B) = 1` when every
interior vertex can reach `B`. -/
theorem inv_mul_kirchhoffBlockC {N : ResistorNetwork V} {B : Set V} [DecidablePred (· ∈ B)]
    (hreach : ∀ x : (Bᶜ : Set V), ∃ b ∈ B, N.supportGraph.Reachable x.1 b) :
    (N.kirchhoffBlockC B)⁻¹ * N.kirchhoffBlockC B = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_det_kirchhoffBlockC hreach)

end GroundedInterior

/-! ### 3. Schur-Complement Dirichlet-to-Neumann Response Matrix -/

section ResponseMatrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The Dirichlet-to-Neumann **response matrix** (Kron reduction / Schur complement of the
Kirchhoff Laplacian with respect to the interior `Bᶜ`),
`M_R = L_{B,B} - L_{B,Bᶜ} L_{Bᶜ,Bᶜ}⁻¹ L_{B,Bᶜ}ᵀ : Matrix B B ℝ`. -/
noncomputable def responseMatrix (N : ResistorNetwork V) (B : Set V) [DecidablePred (· ∈ B)] :
    Matrix B B ℝ :=
  N.kirchhoffBlockA B - N.kirchhoffBlockB B * (N.kirchhoffBlockC B)⁻¹ * (N.kirchhoffBlockB B)ᵀ

theorem responseMatrix_def (N : ResistorNetwork V) (B : Set V) [DecidablePred (· ∈ B)] :
    N.responseMatrix B =
      N.kirchhoffBlockA B -
        N.kirchhoffBlockB B * (N.kirchhoffBlockC B)⁻¹ * (N.kirchhoffBlockB B)ᵀ := by rfl

@[grind =]
theorem responseMatrix_apply (N : ResistorNetwork V) (B : Set V) [DecidablePred (· ∈ B)]
    (i j : B) :
    N.responseMatrix B i j =
      N.kirchhoffBlockA B i j -
        (N.kirchhoffBlockB B * (N.kirchhoffBlockC B)⁻¹ * (N.kirchhoffBlockB B)ᵀ) i j := by rfl

/-- When the interior `Bᶜ` is empty, `N.responseMatrix B` equals `N.kirchhoffBlockA B`. -/
theorem responseMatrix_of_isEmpty_compl (N : ResistorNetwork V) (B : Set V)
    [DecidablePred (· ∈ B)] [IsEmpty (Bᶜ : Set V)] :
    N.responseMatrix B = N.kirchhoffBlockA B := by
  ext i j; simp [responseMatrix_apply, Matrix.mul_apply]

/-- When `B = Set.univ`, `N.responseMatrix Set.univ` equals `N.kirchhoffBlockA Set.univ`. -/
@[simp]
theorem responseMatrix_univ (N : ResistorNetwork V) [DecidablePred (· ∈ (Set.univ : Set V))] :
    N.responseMatrix Set.univ = N.kirchhoffBlockA Set.univ := by
  have : IsEmpty ((Set.univ : Set V)ᶜ : Set V) := ⟨fun x ↦ x.2 (Set.mem_univ x.1)⟩
  exact N.responseMatrix_of_isEmpty_compl Set.univ

/-- When `B = ∅`, `N.responseMatrix ∅ = 0`. -/
@[simp]
theorem responseMatrix_empty (N : ResistorNetwork V) [DecidablePred (· ∈ (∅ : Set V))] :
    N.responseMatrix ∅ = 0 := by
  ext ⟨_, h⟩ _; exact False.elim h

/-- Unconditional symmetry of the response matrix: `(N.responseMatrix B)ᵀ = N.responseMatrix B`
without any connectivity or invertibility hypotheses. -/
@[simp]
theorem responseMatrix_transpose (N : ResistorNetwork V) (B : Set V) [DecidablePred (· ∈ B)] :
    (N.responseMatrix B)ᵀ = N.responseMatrix B := by
  rw [responseMatrix_def, Matrix.transpose_sub, kirchhoffBlockA_transpose]
  congr 1
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, kirchhoffBlockC_transpose, Matrix.mul_assoc]

/-- Unconditional Hermitian property of `N.responseMatrix B`. -/
theorem isHermitian_responseMatrix (N : ResistorNetwork V) (B : Set V) [DecidablePred (· ∈ B)] :
    (N.responseMatrix B).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, responseMatrix_transpose]

end ResponseMatrix

/-! ### 4. Harmonic Extension, Dirichlet-to-Neumann Law, Energy Minimization & Kron Reduction -/

section HarmonicAndKron

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Interior harmonic extension of boundary potentials `u : B → ℝ` to `V → ℝ`, equal to `u` on
`B` and `-L_{Bᶜ,Bᶜ}⁻¹ L_{B,Bᶜ}ᵀ u` on `Bᶜ`. -/
noncomputable def harmonicExtension (N : ResistorNetwork V) (B : Set V) [DecidablePred (· ∈ B)]
    (u : B → ℝ) (v : V) : ℝ :=
  if hv : v ∈ B then u ⟨v, hv⟩
  else -((N.kirchhoffBlockC B)⁻¹.mulVec (((N.kirchhoffBlockB B)ᵀ).mulVec u)) ⟨v, hv⟩

theorem harmonicExtension_def (N : ResistorNetwork V) (B : Set V) [DecidablePred (· ∈ B)]
    (u : B → ℝ) :
    N.harmonicExtension B u = fun v ↦
      if hv : v ∈ B then u ⟨v, hv⟩
      else -((N.kirchhoffBlockC B)⁻¹.mulVec (((N.kirchhoffBlockB B)ᵀ).mulVec u)) ⟨v, hv⟩ := by rfl

@[simp, grind =]
theorem harmonicExtension_apply_of_mem (N : ResistorNetwork V) (B : Set V)
    [DecidablePred (· ∈ B)] (u : B → ℝ) {v : V} (hv : v ∈ B) :
    N.harmonicExtension B u v = u ⟨v, hv⟩ := by simp [harmonicExtension_def, hv]

@[simp, grind =]
theorem harmonicExtension_apply_of_notMem (N : ResistorNetwork V) (B : Set V)
    [DecidablePred (· ∈ B)] (u : B → ℝ) {v : V} (hv : v ∉ B) :
    N.harmonicExtension B u v =
      -((N.kirchhoffBlockC B)⁻¹.mulVec (((N.kirchhoffBlockB B)ᵀ).mulVec u)) ⟨v, hv⟩ := by
  simp [harmonicExtension_def, hv]

/-- `N.harmonicExtension B u` agrees with `u` on `B`. -/
theorem harmonicExtension_coe_boundary (N : ResistorNetwork V) (B : Set V)
    [DecidablePred (· ∈ B)] (u : B → ℝ) (b : B) :
    N.harmonicExtension B u b.1 = u b := N.harmonicExtension_apply_of_mem B u b.2

/-- Evaluation of `N.harmonicExtension B u` at an interior vertex `x : Bᶜ`. -/
theorem harmonicExtension_coe_compl (N : ResistorNetwork V) (B : Set V)
    [DecidablePred (· ∈ B)] (u : B → ℝ) (x : (Bᶜ : Set V)) :
    N.harmonicExtension B u x.1 =
      -((N.kirchhoffBlockC B)⁻¹.mulVec (((N.kirchhoffBlockB B)ᵀ).mulVec u)) x :=
  N.harmonicExtension_apply_of_notMem B u x.2

/-- Harmonic extension of `0` is `0`. -/
@[simp]
theorem harmonicExtension_zero (N : ResistorNetwork V) (B : Set V) [DecidablePred (· ∈ B)] :
    N.harmonicExtension B 0 = 0 := by
  funext v; by_cases hv : v ∈ B <;> simp [hv]

/-- Harmonic extension is additive in boundary data `u`. -/
theorem harmonicExtension_add (N : ResistorNetwork V) (B : Set V) [DecidablePred (· ∈ B)]
    (u₁ u₂ : B → ℝ) :
    N.harmonicExtension B (u₁ + u₂) = N.harmonicExtension B u₁ + N.harmonicExtension B u₂ := by
  funext v
  by_cases hv : v ∈ B
  · simp [hv]
  · simp only [N.harmonicExtension_apply_of_notMem B _ hv, Matrix.mulVec_add, Pi.add_apply]
    ring

/-- Harmonic extension commutes with scalar multiplication. -/
theorem harmonicExtension_smul (N : ResistorNetwork V) (B : Set V) [DecidablePred (· ∈ B)]
    (c : ℝ) (u : B → ℝ) :
    N.harmonicExtension B (c • u) = c • N.harmonicExtension B u := by
  funext v
  by_cases hv : v ∈ B
  · simp [hv]
  · simp [hv, Matrix.mulVec_smul, Pi.smul_apply, mul_neg]

/-- When every interior vertex can reach `B`, `N.harmonicExtension B u` is harmonic on `Bᶜ`. -/
theorem isHarmonicOn_compl_harmonicExtension {N : ResistorNetwork V} {B : Set V}
    [DecidablePred (· ∈ B)]
    (hreach : ∀ x : (Bᶜ : Set V), ∃ b ∈ B, N.supportGraph.Reachable x.1 b) (u : B → ℝ) :
    N.IsHarmonicOn Bᶜ (N.harmonicExtension B u) := by
  rw [isHarmonicOn_compl_iff_kirchhoffBlockC_mulVec]
  have hB : (fun j : B ↦ N.harmonicExtension B u j.1) = u := funext fun j ↦ by simp
  have hC : (fun y : (Bᶜ : Set V) ↦ N.harmonicExtension B u y.1) =
      -(N.kirchhoffBlockC B)⁻¹.mulVec (((N.kirchhoffBlockB B)ᵀ).mulVec u) :=
    funext fun y ↦ N.harmonicExtension_coe_compl B u y
  rw [hB, hC, Matrix.mulVec_neg, Matrix.mulVec_mulVec, kirchhoffBlockC_mul_inv hreach,
    Matrix.one_mulVec]

/-- Uniqueness of the interior harmonic extension: if every interior vertex can reach `B`, any
potential `φ : V → ℝ` agreeing with `u` on `B` and harmonic on `Bᶜ` equals
`N.harmonicExtension B u`. -/
theorem eq_harmonicExtension_of_isHarmonicOn_compl {N : ResistorNetwork V} {B : Set V}
    [DecidablePred (· ∈ B)]
    (hreach : ∀ x : (Bᶜ : Set V), ∃ b ∈ B, N.supportGraph.Reachable x.1 b)
    {φ : V → ℝ} {u : B → ℝ} (hB : ∀ b : B, φ b.1 = u b) (hharm : N.IsHarmonicOn Bᶜ φ) :
    φ = N.harmonicExtension B u := by
  have hB' : (fun j : B ↦ φ j.1) = u := funext hB
  have hC_eq := (N.isHarmonicOn_compl_iff_kirchhoffBlockC_mulVec B φ).mp hharm
  rw [hB'] at hC_eq
  have hφI : (fun y : (Bᶜ : Set V) ↦ φ y.1) =
      -(N.kirchhoffBlockC B)⁻¹.mulVec (((N.kirchhoffBlockB B)ᵀ).mulVec u) := by
    calc
      (fun y : (Bᶜ : Set V) ↦ φ y.1)
          = (1 : Matrix (Bᶜ : Set V) (Bᶜ : Set V) ℝ).mulVec (fun y : (Bᶜ : Set V) ↦ φ y.1) :=
        (Matrix.one_mulVec _).symm
      _ = ((N.kirchhoffBlockC B)⁻¹ * N.kirchhoffBlockC B).mulVec
            (fun y : (Bᶜ : Set V) ↦ φ y.1) := by rw [inv_mul_kirchhoffBlockC hreach]
      _ = (N.kirchhoffBlockC B)⁻¹.mulVec
            ((N.kirchhoffBlockC B).mulVec (fun y : (Bᶜ : Set V) ↦ φ y.1)) := by
        rw [Matrix.mulVec_mulVec]
      _ = -(N.kirchhoffBlockC B)⁻¹.mulVec (((N.kirchhoffBlockB B)ᵀ).mulVec u) := by
        rw [hC_eq, Matrix.mulVec_neg]
  funext v
  by_cases hv : v ∈ B
  · rw [N.harmonicExtension_apply_of_mem B u hv, hB ⟨v, hv⟩]
  · rw [N.harmonicExtension_apply_of_notMem B u hv]; exact congr_fun hφI ⟨v, hv⟩

/-- Reconstructing an interior-harmonic potential from its boundary values. -/
theorem harmonicExtension_restrict_eq_self {N : ResistorNetwork V} {B : Set V}
    [DecidablePred (· ∈ B)]
    (hreach : ∀ x : (Bᶜ : Set V), ∃ b ∈ B, N.supportGraph.Reachable x.1 b)
    {φ : V → ℝ} (hharm : N.IsHarmonicOn Bᶜ φ) :
    N.harmonicExtension B (fun b : B ↦ φ b.1) = φ :=
  (eq_harmonicExtension_of_isHarmonicOn_compl hreach (fun _ ↦ rfl) hharm).symm

omit [DecidableEq V] in
/-- **Existence and uniqueness of the Dirichlet problem**: when every interior vertex can reach
`B`, there exists a unique potential agreeing with `u` on `B` and harmonic on `Bᶜ`. -/
theorem existsUnique_isHarmonicOn_compl {N : ResistorNetwork V} {B : Set V}
    (hreach : ∀ x : (Bᶜ : Set V), ∃ b ∈ B, N.supportGraph.Reachable x.1 b) (u : B → ℝ) :
    ∃! φ : V → ℝ, (∀ b : B, φ b.1 = u b) ∧ N.IsHarmonicOn Bᶜ φ := by
  classical
  exact ⟨N.harmonicExtension B u,
    ⟨N.harmonicExtension_coe_boundary B u, isHarmonicOn_compl_harmonicExtension hreach u⟩,
    fun _ ⟨hB, hharm⟩ ↦ eq_harmonicExtension_of_isHarmonicOn_compl hreach hB hharm⟩

/-- Constant boundary potentials extend to constant potentials on `V`. -/
@[simp]
theorem harmonicExtension_const {N : ResistorNetwork V} {B : Set V} [DecidablePred (· ∈ B)]
    (hreach : ∀ x : (Bᶜ : Set V), ∃ b ∈ B, N.supportGraph.Reachable x.1 b) (c : ℝ) :
    N.harmonicExtension B (fun _ ↦ c) = fun _ ↦ c :=
  (eq_harmonicExtension_of_isHarmonicOn_compl hreach (fun _ ↦ rfl)
    ((N.isHarmonicOn_iff Bᶜ _).mpr fun x _ ↦ N.netCurrent_const c x)).symm

/-- **Dirichlet-to-Neumann identity**: for any potential `φ : V → ℝ` harmonic on `Bᶜ`, its
boundary net-current vector equals `(N.responseMatrix B).mulVec (φ|_B)`. -/
theorem netCurrent_eq_responseMatrix_mulVec_of_isHarmonicOn_compl {N : ResistorNetwork V}
    {B : Set V} [DecidablePred (· ∈ B)]
    (hreach : ∀ x : (Bᶜ : Set V), ∃ b ∈ B, N.supportGraph.Reachable x.1 b)
    {φ : V → ℝ} (hharm : N.IsHarmonicOn Bᶜ φ) :
    (fun b : B ↦ N.netCurrent φ b.1) = (N.responseMatrix B).mulVec (fun b : B ↦ φ b.1) := by
  have hφ := harmonicExtension_restrict_eq_self hreach hharm
  let u : B → ℝ := fun b ↦ φ b.1
  have hI : (fun x : (Bᶜ : Set V) ↦ φ x.1) =
      -(N.kirchhoffBlockC B)⁻¹.mulVec (((N.kirchhoffBlockB B)ᵀ).mulVec u) := by
    funext x; rw [← hφ]; exact N.harmonicExtension_coe_compl B u x
  funext b
  rw [N.netCurrent_mem_eq_kirchhoffBlocks B φ b, hI, responseMatrix_def, Matrix.sub_mulVec,
    Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rfl

/-- Equilibrium boundary currents of `N.harmonicExtension B u` equal
`(N.responseMatrix B).mulVec u`. -/
theorem netCurrent_harmonicExtension_eq_responseMatrix_mulVec {N : ResistorNetwork V}
    {B : Set V} [DecidablePred (· ∈ B)]
    (hreach : ∀ x : (Bᶜ : Set V), ∃ b ∈ B, N.supportGraph.Reachable x.1 b) (u : B → ℝ) :
    (fun b : B ↦ N.netCurrent (N.harmonicExtension B u) b.1) =
      (N.responseMatrix B).mulVec u := by
  have h := netCurrent_eq_responseMatrix_mulVec_of_isHarmonicOn_compl hreach
    (isHarmonicOn_compl_harmonicExtension hreach u)
  have hB : (fun b : B ↦ N.harmonicExtension B u b.1) = u := funext fun b ↦ by simp
  rwa [hB] at h

/-- Constant vectors lie in the kernel of `N.responseMatrix B`. -/
@[simp]
theorem responseMatrix_mulVec_const {N : ResistorNetwork V} {B : Set V} [DecidablePred (· ∈ B)]
    (hreach : ∀ x : (Bᶜ : Set V), ∃ b ∈ B, N.supportGraph.Reachable x.1 b) (c : ℝ) :
    (N.responseMatrix B).mulVec (fun _ ↦ c) = 0 := by
  rw [← netCurrent_eq_responseMatrix_mulVec_of_isHarmonicOn_compl hreach
    ((N.isHarmonicOn_iff Bᶜ (fun _ ↦ c)).mpr fun x _ ↦ N.netCurrent_const c x)]
  funext b; exact N.netCurrent_const c b.1

/-- The all-ones vector lies in the kernel of `N.responseMatrix B`. -/
theorem responseMatrix_mulVec_one {N : ResistorNetwork V} {B : Set V} [DecidablePred (· ∈ B)]
    (hreach : ∀ x : (Bᶜ : Set V), ∃ b ∈ B, N.supportGraph.Reachable x.1 b) :
    (N.responseMatrix B).mulVec (fun _ ↦ (1 : ℝ)) = 0 :=
  responseMatrix_mulVec_const hreach 1

/-- Every row of `N.responseMatrix B` sums to zero. -/
theorem sum_responseMatrix_row {N : ResistorNetwork V} {B : Set V} [DecidablePred (· ∈ B)]
    (hreach : ∀ x : (Bᶜ : Set V), ∃ b ∈ B, N.supportGraph.Reachable x.1 b) (i : B) :
    ∑ j : B, N.responseMatrix B i j = 0 := by
  simpa only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply] using
    congr_fun (responseMatrix_mulVec_one hreach) i

/-- Every column of `N.responseMatrix B` sums to zero. -/
theorem sum_responseMatrix_col {N : ResistorNetwork V} {B : Set V} [DecidablePred (· ∈ B)]
    (hreach : ∀ x : (Bᶜ : Set V), ∃ b ∈ B, N.supportGraph.Reachable x.1 b) (j : B) :
    ∑ i : B, N.responseMatrix B i j = 0 := by
  have htr : ∀ i : B, N.responseMatrix B j i = N.responseMatrix B i j := fun i ↦
    congr_fun (congr_fun (N.responseMatrix_transpose B) i) j
  simpa only [htr] using sum_responseMatrix_row hreach j

/-- Boundary equilibrium currents sum to zero: `∑ i : B, (M_R u)_i = 0`. -/
theorem sum_responseMatrix_mulVec_eq_zero {N : ResistorNetwork V} {B : Set V}
    [DecidablePred (· ∈ B)]
    (hreach : ∀ x : (Bᶜ : Set V), ∃ b ∈ B, N.supportGraph.Reachable x.1 b) (u : B → ℝ) :
    ∑ i : B, ((N.responseMatrix B).mulVec u) i = 0 := by
  rw [← netCurrent_harmonicExtension_eq_responseMatrix_mulVec hreach u]
  have htot := N.sum_netCurrent_eq_zero (N.harmonicExtension B u)
  rw [sum_eq_sum_subtype_add_compl B] at htot
  have hcompl : ∑ x : (Bᶜ : Set V), N.netCurrent (N.harmonicExtension B u) x.1 = 0 :=
    Finset.sum_eq_zero fun x _ ↦
      (N.isHarmonicOn_iff Bᶜ _).mp (isHarmonicOn_compl_harmonicExtension hreach u) x.1 x.2
  linarith

/-- Quadratic form of the response matrix: `u ⬝ᵥ (N.responseMatrix B).mulVec u` equals the
Dirichlet energy of `N.harmonicExtension B u`. -/
theorem dotProduct_responseMatrix_mulVec {N : ResistorNetwork V} {B : Set V}
    [DecidablePred (· ∈ B)]
    (hreach : ∀ x : (Bᶜ : Set V), ∃ b ∈ B, N.supportGraph.Reachable x.1 b) (u : B → ℝ) :
    u ⬝ᵥ (N.responseMatrix B).mulVec u = N.dirichletEnergy (N.harmonicExtension B u) := by
  rw [dirichletEnergy_def, dirichletForm_eq_sum_mul_netCurrent, sum_eq_sum_subtype_add_compl B]
  have hcompl : ∑ x : (Bᶜ : Set V),
      N.harmonicExtension B u x.1 * N.netCurrent (N.harmonicExtension B u) x.1 = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      rw [(N.isHarmonicOn_iff Bᶜ _).mp (isHarmonicOn_compl_harmonicExtension hreach u) x.1 x.2,
        mul_zero]
  rw [hcompl, add_zero, ← netCurrent_harmonicExtension_eq_responseMatrix_mulVec hreach u,
    dotProduct]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [harmonicExtension_coe_boundary]

/-- Explicit edge-difference expansion of `u ⬝ᵥ (N.responseMatrix B).mulVec u`. -/
theorem dotProduct_responseMatrix_mulVec_eq_half_sum_sq {N : ResistorNetwork V} {B : Set V}
    [DecidablePred (· ∈ B)]
    (hreach : ∀ x : (Bᶜ : Set V), ∃ b ∈ B, N.supportGraph.Reachable x.1 b) (u : B → ℝ) :
    u ⬝ᵥ (N.responseMatrix B).mulVec u =
      (1 / 2 : ℝ) * ∑ x : V, ∑ y : V,
        N.conductance x y * (N.harmonicExtension B u x - N.harmonicExtension B u y) ^ 2 := by
  rw [dotProduct_responseMatrix_mulVec hreach, dirichletEnergy_eq_half_sum_sq]

/-- Under interior-to-boundary reachability, `N.responseMatrix B` is symmetric positive
semidefinite. -/
theorem posSemidef_responseMatrix {N : ResistorNetwork V} {B : Set V} [DecidablePred (· ∈ B)]
    (hreach : ∀ x : (Bᶜ : Set V), ∃ b ∈ B, N.supportGraph.Reachable x.1 b) :
    (N.responseMatrix B).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (N.isHermitian_responseMatrix B) fun u ↦ by
    rw [star_trivial, dotProduct_responseMatrix_mulVec hreach]
    exact N.dirichletEnergy_nonneg (N.harmonicExtension B u)

/-- **Orthogonal Dirichlet energy decomposition**: for any potential `ψ : V → ℝ` agreeing with `u`
on `B`, `E(ψ) = E(harmonicExtension B u) + E(ψ - harmonicExtension B u)`. -/
theorem dirichletEnergy_eq_add_sub_harmonicExtension {N : ResistorNetwork V} {B : Set V}
    [DecidablePred (· ∈ B)]
    (hreach : ∀ x : (Bᶜ : Set V), ∃ b ∈ B, N.supportGraph.Reachable x.1 b)
    {u : B → ℝ} {ψ : V → ℝ} (hψ : ∀ b : B, ψ b.1 = u b) :
    N.dirichletEnergy ψ =
      N.dirichletEnergy (N.harmonicExtension B u) +
        N.dirichletEnergy (ψ - N.harmonicExtension B u) := by
  let φ := N.harmonicExtension B u
  let η := ψ - φ
  have horth : N.dirichletForm η φ = 0 := by
    rw [dirichletForm_eq_sum_mul_netCurrent, sum_eq_sum_subtype_add_compl B]
    have h1 : ∑ b : B, η b.1 * N.netCurrent φ b.1 = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by simp [η, φ, hψ b]
    have h2 : ∑ x : (Bᶜ : Set V), η x.1 * N.netCurrent φ x.1 = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        rw [(N.isHarmonicOn_iff Bᶜ φ).mp (isHarmonicOn_compl_harmonicExtension hreach u) x.1 x.2,
          mul_zero]
    rw [h1, h2, add_zero]
  have horth' : N.dirichletForm φ η = 0 := by rw [dirichletForm_symm, horth]
  have hsum : ψ = φ + η := funext fun v ↦ by simp [η]
  have hexpand : N.dirichletEnergy (φ + η) =
      N.dirichletEnergy φ + N.dirichletForm φ η + N.dirichletForm η φ + N.dirichletEnergy η := by
    simp only [dirichletEnergy_def, dirichletForm_eq_sum_mul_netCurrent, ← laplacianLin_apply,
      map_add, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
    ring
  conv_lhs => rw [hsum]
  rw [hexpand, horth, horth']
  ring

/-- **Dirichlet's principle**: `N.harmonicExtension B u` minimizes `N.dirichletEnergy` among all
potentials `ψ : V → ℝ` agreeing with `u` on `B`. -/
theorem dirichletEnergy_harmonicExtension_le {N : ResistorNetwork V} {B : Set V}
    [DecidablePred (· ∈ B)]
    (hreach : ∀ x : (Bᶜ : Set V), ∃ b ∈ B, N.supportGraph.Reachable x.1 b)
    {u : B → ℝ} {ψ : V → ℝ} (hψ : ∀ b : B, ψ b.1 = u b) :
    N.dirichletEnergy (N.harmonicExtension B u) ≤ N.dirichletEnergy ψ := by
  rw [dirichletEnergy_eq_add_sub_harmonicExtension hreach hψ]
  linarith [N.dirichletEnergy_nonneg (ψ - N.harmonicExtension B u)]

/-- Variational characterization of the response quadratic form: for any `ψ : V → ℝ` agreeing
with `u` on `B`, `u ⬝ᵥ (N.responseMatrix B).mulVec u ≤ N.dirichletEnergy ψ`. -/
theorem dotProduct_responseMatrix_mulVec_le_dirichletEnergy {N : ResistorNetwork V} {B : Set V}
    [DecidablePred (· ∈ B)]
    (hreach : ∀ x : (Bᶜ : Set V), ∃ b ∈ B, N.supportGraph.Reachable x.1 b)
    {u : B → ℝ} {ψ : V → ℝ} (hψ : ∀ b : B, ψ b.1 = u b) :
    u ⬝ᵥ (N.responseMatrix B).mulVec u ≤ N.dirichletEnergy ψ := by
  rw [dotProduct_responseMatrix_mulVec hreach]
  exact dirichletEnergy_harmonicExtension_le hreach hψ

/-- Equality in Dirichlet's principle holds if and only if `ψ = N.harmonicExtension B u`. -/
theorem dirichletEnergy_eq_harmonicExtension_iff {N : ResistorNetwork V} {B : Set V}
    [DecidablePred (· ∈ B)]
    (hreach : ∀ x : (Bᶜ : Set V), ∃ b ∈ B, N.supportGraph.Reachable x.1 b)
    {u : B → ℝ} {ψ : V → ℝ} (hψ : ∀ b : B, ψ b.1 = u b) :
    N.dirichletEnergy ψ = N.dirichletEnergy (N.harmonicExtension B u) ↔
      ψ = N.harmonicExtension B u := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hsub : N.dirichletEnergy (ψ - N.harmonicExtension B u) = 0 := by
    linarith [dirichletEnergy_eq_add_sub_harmonicExtension hreach hψ]
  have hconst :=
    (N.dirichletEnergy_eq_zero_iff_forall_reachable (ψ - N.harmonicExtension B u)).mp hsub
  funext v
  by_cases hv : v ∈ B
  · rw [N.harmonicExtension_apply_of_mem B u hv, hψ ⟨v, hv⟩]
  · rcases hreach ⟨v, hv⟩ with ⟨b, hb, hvb⟩
    have hdiff := hconst v b hvb
    simp only [Pi.sub_apply, N.harmonicExtension_apply_of_mem B u hb, hψ ⟨b, hb⟩, sub_self]
      at hdiff
    linarith

omit [DecidableEq V] in
private lemma walk_min_reaches_boundary {N : ResistorNetwork V} {B : Set V} {φ : V → ℝ}
    (hharm : N.IsHarmonicOn Bᶜ φ) {x b : V} (p : N.supportGraph.Walk x b) (hb : b ∈ B)
    (hmin : ∀ w : V, φ x ≤ φ w) :
    ∃ b' ∈ B, ∀ w : V, φ b' ≤ φ w := by
  induction p with
  | nil => exact ⟨_, hb, hmin⟩
  | @cons u y w₀ hadj p ih =>
    by_cases hu : u ∈ B
    · exact ⟨u, hu, hmin⟩
    · have hcur : N.netCurrent φ u = 0 := (N.isHarmonicOn_iff Bᶜ φ).mp hharm u hu
      have hsum : ∑ z : V, N.conductance u z * (φ z - φ u) = 0 := by
        have hneg : ∑ z : V, N.conductance u z * (φ z - φ u) = -N.netCurrent φ u := by
          rw [netCurrent_apply, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun z _ ↦ by ring
        rw [hneg, hcur, neg_zero]
      have hnn : ∀ z ∈ (Finset.univ : Finset V), 0 ≤ N.conductance u z * (φ z - φ u) :=
        fun z _ ↦ mul_nonneg (N.conductance_nonneg u z) (sub_nonneg.mpr (hmin z))
      have hy0 : N.conductance u y * (φ y - φ u) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum y (Finset.mem_univ y)
      have hc_pos : 0 < N.conductance u y := hadj
      have hy_eq : φ y = φ u := by
        rcases mul_eq_zero.mp hy0 with hc0 | hdiff <;> linarith
      exact ih hb fun w ↦ by rw [hy_eq]; exact hmin w

omit [DecidableEq V] in
/-- **Discrete minimum principle**: if every interior vertex can reach `B`, then any potential
`φ : V → ℝ` harmonic on `Bᶜ` with `c ≤ φ` on `B` satisfies `c ≤ φ` everywhere on `V`. -/
theorem le_of_isHarmonicOn_compl {N : ResistorNetwork V} {B : Set V}
    (hreach : ∀ x : (Bᶜ : Set V), ∃ b ∈ B, N.supportGraph.Reachable x.1 b)
    {φ : V → ℝ} (hharm : N.IsHarmonicOn Bᶜ φ) {c : ℝ} (hB : ∀ b : B, c ≤ φ b.1) (v : V) :
    c ≤ φ v := by
  obtain ⟨v₀, _, hv₀⟩ := Finset.exists_min_image Finset.univ φ ⟨v, Finset.mem_univ v⟩
  have hmin : ∀ w : V, φ v₀ ≤ φ w := fun w ↦ hv₀ w (Finset.mem_univ w)
  by_cases hv₀B : v₀ ∈ B
  · exact (hB ⟨v₀, hv₀B⟩).trans (hmin v)
  · rcases hreach ⟨v₀, hv₀B⟩ with ⟨b, hb, ⟨p⟩⟩
    rcases walk_min_reaches_boundary hharm p hb hmin with ⟨b', hb', hb'min⟩
    exact (hB ⟨b', hb'⟩).trans (hb'min v)

omit [DecidableEq V] in
/-- **Discrete maximum principle**: if every interior vertex can reach `B`, then any potential
`φ : V → ℝ` harmonic on `Bᶜ` with `φ ≤ c` on `B` satisfies `φ ≤ c` everywhere on `V`. -/
theorem isHarmonicOn_compl_le {N : ResistorNetwork V} {B : Set V}
    (hreach : ∀ x : (Bᶜ : Set V), ∃ b ∈ B, N.supportGraph.Reachable x.1 b)
    {φ : V → ℝ} (hharm : N.IsHarmonicOn Bᶜ φ) {c : ℝ} (hB : ∀ b : B, φ b.1 ≤ c) (v : V) :
    φ v ≤ c := by
  have hneg : N.IsHarmonicOn Bᶜ (-φ) := by
    rw [isHarmonicOn_iff] at hharm ⊢
    intro x hx
    rw [← laplacianLin_apply, map_neg, Pi.neg_apply, laplacianLin_apply, hharm x hx, neg_zero]
  have hle := le_of_isHarmonicOn_compl hreach hneg (c := -c) (fun b ↦ neg_le_neg (hB b)) v
  rw [Pi.neg_apply] at hle
  linarith

/-- Nonnegativity of `N.harmonicExtension B u` for nonnegative boundary data `0 ≤ u`. -/
theorem harmonicExtension_nonneg {N : ResistorNetwork V} {B : Set V} [DecidablePred (· ∈ B)]
    (hreach : ∀ x : (Bᶜ : Set V), ∃ b ∈ B, N.supportGraph.Reachable x.1 b)
    {u : B → ℝ} (hu : ∀ b : B, 0 ≤ u b) (v : V) :
    0 ≤ N.harmonicExtension B u v :=
  le_of_isHarmonicOn_compl hreach (isHarmonicOn_compl_harmonicExtension hreach u)
    (fun b ↦ by simpa using hu b) v

/-- Upper bound `N.harmonicExtension B u v ≤ c` when `u ≤ c` on `B`. -/
theorem harmonicExtension_le {N : ResistorNetwork V} {B : Set V} [DecidablePred (· ∈ B)]
    (hreach : ∀ x : (Bᶜ : Set V), ∃ b ∈ B, N.supportGraph.Reachable x.1 b)
    {u : B → ℝ} {c : ℝ} (hu : ∀ b : B, u b ≤ c) (v : V) :
    N.harmonicExtension B u v ≤ c :=
  isHarmonicOn_compl_le hreach (isHarmonicOn_compl_harmonicExtension hreach u)
    (fun b ↦ by simpa using hu b) v

/-- **Kron reduction off-diagonal nonpositivity**: when every interior vertex can reach `B`, every
off-diagonal entry `N.responseMatrix B i j` (`i ≠ j`) is nonpositive. -/
theorem responseMatrix_offDiag_nonpos {N : ResistorNetwork V} {B : Set V} [DecidablePred (· ∈ B)]
    (hreach : ∀ x : (Bᶜ : Set V), ∃ b ∈ B, N.supportGraph.Reachable x.1 b)
    {i j : B} (hij : i ≠ j) :
    N.responseMatrix B i j ≤ 0 := by
  let u : B → ℝ := Pi.single j 1
  let h : V → ℝ := N.harmonicExtension B u
  have hu_nonneg : ∀ b : B, 0 ≤ u b := fun b ↦ by by_cases hbj : b = j <;> simp [u, hbj]
  have hh_nonneg : ∀ v : V, 0 ≤ h v := harmonicExtension_nonneg hreach hu_nonneg
  have hi0 : h i.1 = 0 := by simp [h, u, hij]
  have hmul : ((N.responseMatrix B).mulVec u) i = N.responseMatrix B i j := by
    simp [u, Matrix.mulVec_single]
  rw [← hmul, ← congr_fun (netCurrent_harmonicExtension_eq_responseMatrix_mulVec hreach u) i]
  change N.netCurrent h i.1 ≤ 0
  rw [netCurrent_apply, hi0]
  exact Finset.sum_nonpos fun y _ ↦ by nlinarith [N.conductance_nonneg i.1 y, hh_nonneg y]

/-- Diagonal entries of `N.responseMatrix B` are nonnegative when every interior vertex can reach
`B`. -/
theorem responseMatrix_diag_nonneg {N : ResistorNetwork V} {B : Set V} [DecidablePred (· ∈ B)]
    (hreach : ∀ x : (Bᶜ : Set V), ∃ b ∈ B, N.supportGraph.Reachable x.1 b) (i : B) :
    0 ≤ N.responseMatrix B i i := by
  have hrow := sum_responseMatrix_row hreach i
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ N.responseMatrix B i j) (Finset.mem_univ i)]
    at hrow
  have hoff : ∑ j ∈ Finset.univ.erase i, N.responseMatrix B i j ≤ 0 :=
    Finset.sum_nonpos fun j hj ↦
      responseMatrix_offDiag_nonpos hreach (Finset.ne_of_mem_erase hj).symm
  linarith

/-- **Kron-reduced boundary resistor network** on `B`, with off-diagonal conductances
`max 0 (-N.responseMatrix B i j)` (equal to `-N.responseMatrix B i j` under reachability). -/
noncomputable def kronReduction (N : ResistorNetwork V) (B : Set V) [DecidablePred (· ∈ B)] :
    ResistorNetwork B where
  conductance i j := if i = j then 0 else max 0 (-N.responseMatrix B i j)
  conductance_nonneg i j := by
    split_ifs
    · exact le_rfl
    · exact le_max_left 0 _
  conductance_symm i j := by
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij
      have hsymm : N.responseMatrix B i j = N.responseMatrix B j i :=
        congr_fun (congr_fun (N.responseMatrix_transpose B) j) i
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij,
        ite_eq_right_iff.mpr fun h ↦ absurd h hji, hsymm]
  conductance_self i := by simp

theorem kronReduction_conductance_def (N : ResistorNetwork V) (B : Set V)
    [DecidablePred (· ∈ B)] (i j : B) :
    (N.kronReduction B).conductance i j =
      if i = j then 0 else max 0 (-N.responseMatrix B i j) := by rfl

/-- When every interior vertex can reach `B`, the off-diagonal conductances of `N.kronReduction B`
are `-N.responseMatrix B i j`. -/
theorem kronReduction_conductance_of_ne {N : ResistorNetwork V} {B : Set V}
    [DecidablePred (· ∈ B)]
    (hreach : ∀ x : (Bᶜ : Set V), ∃ b ∈ B, N.supportGraph.Reachable x.1 b)
    {i j : B} (hij : i ≠ j) :
    (N.kronReduction B).conductance i j = -N.responseMatrix B i j := by
  rw [kronReduction_conductance_def, ite_eq_right_iff.mpr fun h ↦ absurd h hij, max_eq_right]
  linarith [responseMatrix_offDiag_nonpos hreach hij]

/-- **Closure of resistor Laplacians under Schur complement (Kron reduction)**: when every
interior vertex can reach `B`, `(N.kronReduction B).laplacianMatrix = N.responseMatrix B`. -/
theorem laplacianMatrix_kronReduction {N : ResistorNetwork V} {B : Set V}
    [DecidablePred (· ∈ B)]
    (hreach : ∀ x : (Bᶜ : Set V), ∃ b ∈ B, N.supportGraph.Reachable x.1 b) :
    (N.kronReduction B).laplacianMatrix = N.responseMatrix B := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [laplacianMatrix_apply_diag]
    have hrow := sum_responseMatrix_row hreach i
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ N.responseMatrix B i k) (Finset.mem_univ i)]
      at hrow
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ (N.kronReduction B).conductance i k)
      (Finset.mem_univ i), (N.kronReduction B).conductance_self i, zero_add]
    have hsum : ∑ k ∈ Finset.univ.erase i, (N.kronReduction B).conductance i k =
        -∑ k ∈ Finset.univ.erase i, N.responseMatrix B i k := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k hk ↦
        kronReduction_conductance_of_ne hreach (Finset.ne_of_mem_erase hk).symm
    linarith
  · rw [laplacianMatrix_apply_ne _ hij, kronReduction_conductance_of_ne hreach hij, neg_neg]

/-- Dirichlet energy of `N.kronReduction B` on `u : B → ℝ` equals
`N.dirichletEnergy (N.harmonicExtension B u)`. -/
theorem dirichletEnergy_kronReduction {N : ResistorNetwork V} {B : Set V}
    [DecidablePred (· ∈ B)]
    (hreach : ∀ x : (Bᶜ : Set V), ∃ b ∈ B, N.supportGraph.Reachable x.1 b) (u : B → ℝ) :
    (N.kronReduction B).dirichletEnergy u = N.dirichletEnergy (N.harmonicExtension B u) := by
  rw [← (N.kronReduction B).dotProduct_laplacianMatrix_mulVec u,
    laplacianMatrix_kronReduction hreach, dotProduct_responseMatrix_mulVec hreach]

end HarmonicAndKron

/-! ### 5. Concrete Series-Reduction & Sharpness Witnesses -/

section Witnesses

/-- Concrete 3-vertex unit-conductance path witness (`V = Fin 3`, boundary `B = {0, 2}`, interior
`Bᶜ = {1}`): eliminating the middle vertex produces off-diagonal response entry `-1/2` (series law
`1 / (1 + 1) = 1 / 2`) and diagonal entry `1/2`, strictly differing from `kirchhoffBlockA` (`0`
off-diagonal and `1` diagonal). -/
theorem responseMatrix_pathGraph_three :
    let N : ResistorNetwork (Fin 3) := (SimpleGraph.pathGraph 3).resistorNetwork 1
    let B : Finset (Fin 3) := {0, 2}
    let b₀ : (B : Set (Fin 3)) := ⟨0, by simp [B]⟩
    let b₂ : (B : Set (Fin 3)) := ⟨2, by simp [B]⟩
    (∀ x : ((B : Set (Fin 3))ᶜ : Set (Fin 3)),
      ∃ b ∈ (B : Set (Fin 3)), N.supportGraph.Reachable x.1 b) ∧
    N.kirchhoffBlockA (B : Set (Fin 3)) b₀ b₂ = 0 ∧
    N.kirchhoffBlockA (B : Set (Fin 3)) b₀ b₀ = 1 ∧
    N.responseMatrix (B : Set (Fin 3)) b₀ b₂ = -(1 / 2 : ℝ) ∧
    N.responseMatrix (B : Set (Fin 3)) b₀ b₀ = (1 / 2 : ℝ) ∧
    N.responseMatrix (B : Set (Fin 3)) ≠ N.kirchhoffBlockA (B : Set (Fin 3)) := by
  intro N B b₀ b₂
  have h01 : (SimpleGraph.pathGraph 3).Adj 0 1 := by simp [SimpleGraph.pathGraph_adj]
  have h12 : (SimpleGraph.pathGraph 3).Adj 1 2 := by simp [SimpleGraph.pathGraph_adj]
  have hnot02 : ¬ (SimpleGraph.pathGraph 3).Adj 0 2 := by simp [SimpleGraph.pathGraph_adj]
  have hc01 : N.conductance 0 1 = 1 := by
    simpa [N] using SimpleGraph.resistorNetwork_conductance_of_adj zero_lt_one h01
  have hc10 : N.conductance 1 0 = 1 := by rw [N.conductance_symm, hc01]
  have hc12 : N.conductance 1 2 = 1 := by
    simpa [N] using SimpleGraph.resistorNetwork_conductance_of_adj zero_lt_one h12
  have hc21 : N.conductance 2 1 = 1 := by rw [N.conductance_symm, hc12]
  have hc02 : N.conductance 0 2 = 0 := by
    simpa [N] using SimpleGraph.resistorNetwork_conductance_of_not_adj 1 hnot02
  have hcompl_eq : ∀ x : ((B : Set (Fin 3))ᶜ : Set (Fin 3)), x.1 = 1 := by
    rintro ⟨x, hx⟩
    fin_cases x
    · exact False.elim (hx (by simp [B]))
    · rfl
    · exact False.elim (hx (by simp [B]))
  have hreach : ∀ x : ((B : Set (Fin 3))ᶜ : Set (Fin 3)),
      ∃ b ∈ (B : Set (Fin 3)), N.supportGraph.Reachable x.1 b := fun x ↦ by
    refine ⟨0, by simp [B], ?_⟩
    rw [hcompl_eq x]
    exact SimpleGraph.Adj.reachable (by change 0 < N.conductance 1 0; linarith)
  have hA02 : N.kirchhoffBlockA (B : Set (Fin 3)) b₀ b₂ = 0 := by
    rw [kirchhoffBlockA_apply_ne _ _ (by decide)]; simp [b₀, b₂, hc02]
  have hA00 : N.kirchhoffBlockA (B : Set (Fin 3)) b₀ b₀ = 1 := by
    rw [kirchhoffBlockA_apply_diag, Fin.sum_univ_three]
    simp [b₀, N.conductance_self, hc01, hc02]
  let x₁ : ((B : Set (Fin 3))ᶜ : Set (Fin 3)) := ⟨1, by simp [B]⟩
  have hx_uniq : ∀ x : ((B : Set (Fin 3))ᶜ : Set (Fin 3)), x = x₁ :=
    fun x ↦ Subtype.ext (hcompl_eq x)
  have : Subsingleton ((B : Set (Fin 3))ᶜ : Set (Fin 3)) :=
    ⟨fun a b ↦ (hx_uniq a).trans (hx_uniq b).symm⟩
  have hC11 : N.kirchhoffBlockC (B : Set (Fin 3)) x₁ x₁ = 2 := by
    rw [kirchhoffBlockC_apply_diag, Fin.sum_univ_three]
    linarith [N.conductance_self 1, hc10, hc12]
  have hCinv : (N.kirchhoffBlockC (B : Set (Fin 3)))⁻¹ x₁ x₁ = (1 / 2 : ℝ) := by
    have hmul := congr_fun (congr_fun (kirchhoffBlockC_mul_inv hreach) x₁) x₁
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Fintype.sum_subsingleton _ x₁, hC11] at hmul
    linarith
  have hB01 : N.kirchhoffBlockB (B : Set (Fin 3)) b₀ x₁ = -1 := by
    rw [kirchhoffBlockB_eq_neg_conductance]; simp [b₀, x₁, hc01]
  have hB21 : N.kirchhoffBlockB (B : Set (Fin 3)) b₂ x₁ = -1 := by
    rw [kirchhoffBlockB_eq_neg_conductance]; simp [b₂, x₁, hc21]
  have hR02 : N.responseMatrix (B : Set (Fin 3)) b₀ b₂ = -(1 / 2 : ℝ) := by
    rw [responseMatrix_apply, hA02, Matrix.mul_apply, Fintype.sum_subsingleton _ x₁,
      Matrix.mul_apply, Fintype.sum_subsingleton _ x₁, Matrix.transpose_apply, hB01, hCinv, hB21]
    norm_num
  have hR00 : N.responseMatrix (B : Set (Fin 3)) b₀ b₀ = (1 / 2 : ℝ) := by
    rw [responseMatrix_apply, hA00, Matrix.mul_apply, Fintype.sum_subsingleton _ x₁,
      Matrix.mul_apply, Fintype.sum_subsingleton _ x₁, Matrix.transpose_apply, hB01, hCinv]
    norm_num
  have hne : N.responseMatrix (B : Set (Fin 3)) ≠ N.kirchhoffBlockA (B : Set (Fin 3)) := by
    intro heq; linarith [congr_fun (congr_fun heq b₀) b₂]
  exact ⟨hreach, hA02, hA00, hR02, hR00, hne⟩

/-- Sharpness witness for `posDef_kirchhoffBlockC_iff` and `isUnit_kirchhoffBlockC_iff`: on the
disconnected 2-vertex edgeless network with `B = {0}`, the interior vertex `1` cannot reach `B`,
so `kirchhoffBlockC` is neither positive definite nor invertible. -/
theorem not_isUnit_kirchhoffBlockC_bot_fin_two :
    let N : ResistorNetwork (Fin 2) := (⊥ : SimpleGraph (Fin 2)).resistorNetwork 1
    let B : Finset (Fin 2) := {0}
    ¬ (N.kirchhoffBlockC (B : Set (Fin 2))).PosDef ∧
    ¬ IsUnit (N.kirchhoffBlockC (B : Set (Fin 2))) := by
  intro N B
  have hsupp : N.supportGraph = ⊥ :=
    SimpleGraph.resistorNetwork_supportGraph_of_pos ⊥ zero_lt_one
  have hnot : ¬ ∀ x : ((B : Set (Fin 2))ᶜ : Set (Fin 2)),
      ∃ b ∈ (B : Set (Fin 2)), N.supportGraph.Reachable x.1 b := by
    intro hreach
    rcases hreach ⟨1, by simp [B]⟩ with ⟨b, hb, h1b⟩
    have hb0 : b = 0 := by simpa [B] using hb
    subst hb0
    rw [hsupp, SimpleGraph.reachable_bot] at h1b
    exact absurd h1b (by decide)
  exact ⟨mt (N.posDef_kirchhoffBlockC_iff (B : Set (Fin 2))).mp hnot,
    mt (N.isUnit_kirchhoffBlockC_iff (B : Set (Fin 2))).mp hnot⟩

end Witnesses

end ElectricalNetwork.ResistorNetwork
