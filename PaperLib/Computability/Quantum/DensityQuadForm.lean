/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Computability.Complexity.Classes.BQP
public import CslibFrontier.Computability.Circuit.Quantum.Verifier
public import CslibFrontier.Foundations.Quantum.DensityMatrix

import CslibFrontier.Computability.Circuit.Quantum.Controlled
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Density-Matrix Quadratic Forms and Uniform Quantum Advice (`BQP/qpoly`)

This module develops density-matrix expectation quadratic forms `densityQuadForm`, proves the
Hermitian spectral convex decomposition of arbitrary density matrices into orthonormal pure states
(`exists_convex_pureState_of_isDensityMatrix`), defines uniform polynomial-time quantum computation
with polynomial-size quantum advice (`BQPQPoly`), and proves the equivalence of pure-state and
mixed-state quantum advice (`mem_BQPQPoly_iff_densityMatrix`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Computability.Quantum.densityQuadForm`: outcome expectation
  `Re ∑_{u, v} ρ_{u, v} ⟪L |v⟩, L |u⟩⟫` of a linear map `L` on a matrix `ρ`.
* `PaperLib.Computability.Quantum.verifierAcceptLinearMap`: acceptance linear map of a
  `UniformVerifierFamily`.
* `PaperLib.Computability.Quantum.BQPQPoly`: languages decided with bounded error `(1/3, 2/3)` by a
  polynomial-time uniform quantum verifier family given one unit advice state per input length.

## Main results

* `PaperLib.Computability.Quantum.exists_convex_pureState_of_isDensityMatrix`: spectral convex
  decomposition `ρ = ∑ i, w_i • pureState (b_i)` into orthonormal unit vectors.
* `PaperLib.Computability.Quantum.exists_densityMatrix_ge_iff_exists_unit_pure`: equivalence of pure
  and mixed completeness thresholds.
* `PaperLib.Computability.Quantum.BQP_subset_BQPQPoly`: `BQP ⊆ BQP/qpoly`.
* `PaperLib.Computability.Quantum.mem_BQPQPoly_iff_densityMatrix`: equivalence of pure and mixed
  quantum advice in `BQPQPoly`.

## References

* M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information* (2010), Cambridge
  University Press, 10th Anniversary Edition, ISBN 978-1-107-00217-3.
* S. Aaronson, *QMA/qpoly ⊆ PSPACE/poly: De-Merlinizing Quantum Protocols* (2006), Proceedings of
  the 21st Annual IEEE Conference on Computational Complexity (CCC 2006), 340–354,
  doi:10.1109/CCC.2006.32.

## Tags

density matrices, spectral decomposition, quantum advice, BQP/qpoly
-/

public section

namespace PaperLib.Computability.Quantum

open Cslib Cslib.Complexity Cslib.Quantum Cslib.Quantum.GateCode Finset Matrix
open _root_.Turing.MultiTapeTM (ComputableInPolyTime encBits encUnary)
open scoped InnerProductSpace ComplexOrder

/-! ### 1. Density-matrix quadratic forms and spectral convex decomposition -/

/-- Outcome expectation `Re ∑_{u, v} ρ u v * ⟪L (ket v), L (ket u)⟫_ℂ` of a linear map `L`
applied to a mixed state `ρ` on computational basis `ι`. -/
noncomputable def densityQuadForm {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (L : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ κ) (ρ : Matrix ι ι ℂ) : ℝ :=
  RCLike.re (∑ u : ι, ∑ v : ι, ρ u v * ⟪L (ket v), L (ket u)⟫_ℂ)

/-- On the zero linear map, `densityQuadForm` vanishes identically. -/
@[simp]
theorem densityQuadForm_zero_map {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (ρ : Matrix ι ι ℂ) :
    densityQuadForm (0 : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ κ) ρ = 0 := by
  simp [densityQuadForm]

/-- Post-composing `L` with a linear isometry leaves `densityQuadForm` unchanged. -/
theorem densityQuadForm_comp_linearIsometry {ι κ₁ κ₂ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ₁] [Fintype κ₂]
    (e : EuclideanSpace ℂ κ₁ →ₗᵢ[ℂ] EuclideanSpace ℂ κ₂)
    (L : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ κ₁) (ρ : Matrix ι ι ℂ) :
    densityQuadForm (e.toLinearMap ∘ₗ L) ρ = densityQuadForm L ρ := by
  dsimp [densityQuadForm]
  congr 1
  refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
  simp [LinearIsometry.inner_map_map]

/-- On a pure state `pureState ψ = |ψ⟩⟨ψ|`, `densityQuadForm L` equals `‖L ψ‖ ^ 2`. -/
@[simp]
theorem densityQuadForm_pureState {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (L : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ κ) (ψ : EuclideanSpace ℂ ι) :
    densityQuadForm L (pureState ψ) = ‖L ψ‖ ^ 2 := by
  have hsum :
      (∑ u : ι, ∑ v : ι, pureState ψ u v * ⟪L (ket v), L (ket u)⟫_ℂ) = ⟪L ψ, L ψ⟫_ℂ := by
    conv_rhs => rw [← sum_smul_ket ψ]
    rw [map_sum, sum_inner]
    rw [sum_comm]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [inner_sum]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [map_smul, map_smul, inner_smul_left, inner_smul_right, pureState_apply]
    simp only [Complex.star_def]
    ring
  rw [densityQuadForm, hsum, inner_self_eq_norm_sq]

theorem densityQuadForm_add {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (L : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ κ) (ρ σ : Matrix ι ι ℂ) :
    densityQuadForm L (ρ + σ) = densityQuadForm L ρ + densityQuadForm L σ := by
  simp only [densityQuadForm, Matrix.add_apply, add_mul, sum_add_distrib, map_add]

theorem densityQuadForm_smul_real {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (L : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ κ) (r : ℝ) (ρ : Matrix ι ι ℂ) :
    densityQuadForm L ((r : ℂ) • ρ) = r * densityQuadForm L ρ := by
  rw [densityQuadForm, densityQuadForm]
  set s : ℂ := ∑ u : ι, ∑ v : ι, ρ u v * ⟪L (ket v), L (ket u)⟫_ℂ
  have h : (∑ u : ι, ∑ v : ι, ((r : ℂ) • ρ) u v * ⟪L (ket v), L (ket u)⟫_ℂ) = (r : ℂ) * s := by
    dsimp [s]
    rw [mul_sum]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun v _ ↦ ?_
    exact mul_assoc _ _ _
  rw [h]
  exact Complex.re_ofReal_mul r s

theorem densityQuadForm_sum_real {α ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (L : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ κ) (s : Finset α)
    (w : α → ℝ) (σ : α → Matrix ι ι ℂ) :
    densityQuadForm L (∑ a ∈ s, (w a : ℂ) • σ a) =
      ∑ a ∈ s, w a * densityQuadForm L (σ a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [densityQuadForm]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, densityQuadForm_add, densityQuadForm_smul_real, ih]

/-- **Spectral convex decomposition of density matrices**: every density matrix `ρ` on `ℂ^ι` is a
convex combination `∑ i : ι, (w i : ℂ) • pureState (b i)` of orthonormal unit vectors `b :
OrthonormalBasis ι ℂ _`
with `w i ≥ 0` and `∑ i, w i = 1`. -/
theorem exists_convex_pureState_of_isDensityMatrix {ι : Type*} [Fintype ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    ∃ (w : ι → ℝ) (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      ρ = ∑ i : ι, (w i : ℂ) • pureState (b i) := by
  classical
  have hH := hρ.posSemidef.isHermitian
  have hspec : ρ = ∑ i : ι, (hH.eigenvalues i : ℂ) • pureState (hH.eigenvectorBasis i) := by
    ext u v
    conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Function.comp_apply, mul_ite, mul_zero,
      sum_ite_eq', mem_univ, ↓reduceIte, Matrix.star_eq_conjTranspose, conjTranspose_apply,
      hH.eigenvectorUnitary_apply, Matrix.sum_apply, Matrix.smul_apply, pureState_apply,
      smul_eq_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    change ((hH.eigenvectorBasis i).ofLp u : ℂ) * (hH.eigenvalues i : ℂ) *
        star ((hH.eigenvectorBasis i).ofLp v) =
      (hH.eigenvalues i : ℂ) *
        (((hH.eigenvectorBasis i).ofLp u : ℂ) * star ((hH.eigenvectorBasis i).ofLp v))
    ring
  refine ⟨hH.eigenvalues, hH.eigenvectorBasis, hρ.posSemidef.eigenvalues_nonneg, ?_, hspec⟩
  have htr := congrArg (fun M : Matrix ι ι ℂ ↦ RCLike.re M.trace) hspec
  rw [hρ.trace_eq_one, RCLike.one_re, trace_sum, map_sum] at htr
  refine (sum_congr rfl fun i _ ↦ ?_).trans htr.symm
  rw [trace_smul, smul_eq_mul, trace_pureState, hH.eigenvectorBasis.orthonormal.1 i]
  simp

/-- On any density matrix `ρ`, `densityQuadForm L ρ` is nonnegative. -/
theorem densityQuadForm_nonneg_of_isDensityMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (L : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ κ) {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) : 0 ≤ densityQuadForm L ρ := by
  obtain ⟨w, b, hw, -, rfl⟩ := exists_convex_pureState_of_isDensityMatrix hρ
  rw [densityQuadForm_sum_real]
  exact sum_nonneg fun i _ ↦ by rw [densityQuadForm_pureState]; positivity [hw i]

/-- Pointwise comparison of pure-state squared norms lifts to `densityQuadForm` on all density
matrices. -/
theorem densityQuadForm_le_of_isDensityMatrix {ι κ₁ κ₂ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ₁] [Fintype κ₂]
    (L₁ : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ κ₁)
    (L₂ : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ κ₂)
    (hle : ∀ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 → ‖L₁ ψ‖ ^ 2 ≤ ‖L₂ ψ‖ ^ 2)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    densityQuadForm L₁ ρ ≤ densityQuadForm L₂ ρ := by
  obtain ⟨w, b, hw, -, rfl⟩ := exists_convex_pureState_of_isDensityMatrix hρ
  rw [densityQuadForm_sum_real, densityQuadForm_sum_real]
  refine sum_le_sum fun i _ ↦ ?_
  rw [densityQuadForm_pureState, densityQuadForm_pureState]
  exact mul_le_mul_of_nonneg_left (hle (b i) (b.orthonormal.1 i)) (hw i)

/-- Upper bound `densityQuadForm L ρ ≤ s` from a pure-state upper bound `‖L ψ‖^2 ≤ s`. -/
theorem densityQuadForm_le_const_of_isDensityMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (L : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ κ) {s : ℝ}
    (hs : ∀ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 → ‖L ψ‖ ^ 2 ≤ s)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    densityQuadForm L ρ ≤ s := by
  obtain ⟨w, b, hw, hsum, rfl⟩ := exists_convex_pureState_of_isDensityMatrix hρ
  rw [densityQuadForm_sum_real]
  calc
    ∑ i : ι, w i * densityQuadForm L (pureState (b i))
      ≤ ∑ i : ι, w i * s := sum_le_sum fun i _ ↦ by
        rw [densityQuadForm_pureState]
        exact mul_le_mul_of_nonneg_left (hs (b i) (b.orthonormal.1 i)) (hw i)
    _ = (∑ i : ι, w i) * s := (sum_mul _ _ _).symm
    _ = s := by rw [hsum, one_mul]

/-- Lower bound `c ≤ densityQuadForm L ρ` from a pure-state lower bound `c ≤ ‖L ψ‖^2`. -/
theorem const_le_densityQuadForm_of_isDensityMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (L : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ κ) {c : ℝ}
    (hc : ∀ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 → c ≤ ‖L ψ‖ ^ 2)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    c ≤ densityQuadForm L ρ := by
  obtain ⟨w, b, hw, hsum, rfl⟩ := exists_convex_pureState_of_isDensityMatrix hρ
  rw [densityQuadForm_sum_real]
  calc
    c = (∑ i : ι, w i) * c := by rw [hsum, one_mul]
    _ = ∑ i : ι, w i * c := sum_mul _ _ _
    _ ≤ ∑ i : ι, w i * densityQuadForm L (pureState (b i)) := sum_le_sum fun i _ ↦ by
        rw [densityQuadForm_pureState]
        exact mul_le_mul_of_nonneg_left (hc (b i) (b.orthonormal.1 i)) (hw i)

/-- **Pure vs. mixed completeness**: some density matrix achieves `c ≤ densityQuadForm L ρ` if and
only if some unit vector achieves `c ≤ ‖L ψ‖ ^ 2`. -/
theorem exists_densityMatrix_ge_iff_exists_unit_pure {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (L : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ κ) (c : ℝ) :
    (∃ ρ : Matrix ι ι ℂ, IsDensityMatrix ρ ∧ c ≤ densityQuadForm L ρ) ↔
      ∃ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 ∧ c ≤ ‖L ψ‖ ^ 2 := by
  constructor
  · rintro ⟨ρ, hρ, hc⟩
    obtain ⟨w, b, hw, hsum, rfl⟩ := exists_convex_pureState_of_isDensityMatrix hρ
    rw [densityQuadForm_sum_real] at hc
    have hne : (univ : Finset ι).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty.mp hempty, sum_empty] at hsum
      norm_num at hsum
    obtain ⟨i₀, -, hi₀⟩ := exists_max_image univ (fun i ↦ ‖L (b i)‖ ^ 2) hne
    refine ⟨b i₀, b.orthonormal.1 i₀, hc.trans ?_⟩
    calc
      ∑ i : ι, w i * densityQuadForm L (pureState (b i))
        ≤ ∑ i : ι, w i * ‖L (b i₀)‖ ^ 2 := sum_le_sum fun i _ ↦ by
          rw [densityQuadForm_pureState]
          exact mul_le_mul_of_nonneg_left (hi₀ i (mem_univ i)) (hw i)
      _ = (∑ i : ι, w i) * ‖L (b i₀)‖ ^ 2 := (sum_mul _ _ _).symm
      _ = ‖L (b i₀)‖ ^ 2 := by rw [hsum, one_mul]
  · rintro ⟨ψ, hψ, hc⟩
    exact ⟨pureState ψ, isDensityMatrix_pureState hψ, by rwa [densityQuadForm_pureState]⟩

/-! ### 2. Uniform quantum polynomial time with quantum advice (`BQPQPoly`) -/

/-- Acceptance linear map of a `UniformVerifierFamily` on input `x`. -/
noncomputable def verifierAcceptLinearMap (V : UniformVerifierFamily) (x : List Bool) :
    Qubits (V.witnessLength x.length) →ₗ[ℂ]
      EuclideanSpace ℂ (accepting (V.width x.length)) :=
  restrictOutcomes (accepting (V.width x.length)) ∘ₗ
    (Circuit.eval (Circuit.ofCodes (V.width x.length) (V.gates x.length))).toLinearMap ∘ₗ
    (embedState (V.witnessQubits x.length) (inputState (V.width x.length) x)).toLinearMap

@[simp]
theorem norm_verifierAcceptLinearMap_sq (V : UniformVerifierFamily) (x : List Bool)
    (ψ : Qubits (V.witnessLength x.length)) :
    ‖verifierAcceptLinearMap V x ψ‖ ^ 2 = V.acceptProb x ψ := by
  simp [verifierAcceptLinearMap, UniformVerifierFamily.acceptProb, norm_restrictOutcomes_sq]

/-- **`BQP/qpoly` (`BQPQPoly`)**: bitstring languages decided with bounded error `(1/3, 2/3)` by a
polynomial-time uniform family of quantum verifiers given one unit quantum advice state per input
length. -/
@[expose]
def BQPQPoly : Set (Set (List Bool)) :=
  {L | ∃ (V : UniformVerifierFamily) (advice : (n : ℕ) → Qubits (V.witnessLength n)),
    (∀ n, ‖advice n‖ = 1) ∧
    ∀ x : List Bool,
      (x ∈ L → 2 / 3 ≤ V.acceptProb x (advice x.length)) ∧
      (x ∉ L → V.acceptProb x (advice x.length) ≤ 1 / 3)}

/-- **`BQP ⊆ BQPQPoly`**, ignoring a 0-qubit advice register. -/
theorem BQP_subset_BQPQPoly : BQP encBits ⊆ BQPQPoly := by
  rintro L ⟨F, hF⟩
  refine ⟨UniformVerifierFamily.ofCircuitFamily F, fun _ ↦ ket default, fun _ ↦ norm_ket _,
    fun x ↦ ?_⟩
  rw [UniformVerifierFamily.acceptProb_ofCircuitFamily, norm_ket, one_pow, one_mul]
  exact hF x

/-- **Equivalence of pure-state and mixed-state quantum advice for `BQPQPoly`**. Purifying in a
single
circuit, purifying a mixed advice state `ρ n` on `m` qubits via its spectral decomposition into
`2 * m` qubits (ignoring the second `m` purification qubits) yields a pure unit advice state with
identical acceptance probability on all `2^n` inputs simultaneously. -/
theorem mem_BQPQPoly_iff_densityMatrix {L : Set (List Bool)} :
    L ∈ BQPQPoly ↔
      ∃ (V : UniformVerifierFamily)
        (ρ : (n : ℕ) → Matrix (Fin (V.witnessLength n) → Bool)
          (Fin (V.witnessLength n) → Bool) ℂ),
        (∀ n, IsDensityMatrix (ρ n)) ∧
        ∀ x : List Bool,
          (x ∈ L → 2 / 3 ≤ densityQuadForm (verifierAcceptLinearMap V x) (ρ x.length)) ∧
          (x ∉ L → densityQuadForm (verifierAcceptLinearMap V x) (ρ x.length) ≤ 1 / 3) := by
  constructor
  · rintro ⟨V, ψ, hψ, hL⟩
    refine ⟨V, fun n ↦ pureState (ψ n), fun n ↦ isDensityMatrix_pureState (hψ n), fun x ↦ ?_⟩
    rw [densityQuadForm_pureState, norm_verifierAcceptLinearMap_sq]
    exact hL x
  · rintro ⟨V, ρ, hρ, hL⟩
    -- Map `Fin (V.width n)` into `Fin (V.width n + V.witnessLength n)` keeping
    -- `< n + V.witnessLength n` fixed and shifting `≥ n + V.witnessLength n` up by
    -- `V.witnessLength n`.
    let shiftWire (n w : ℕ) : ℕ :=
      if w < n + V.witnessLength n then w else w + V.witnessLength n
    let shiftGate (n : ℕ) (g : GateCode) : GateCode :=
      (g.1, shiftWire n g.2.1, g.2.2.map (shiftWire n))
    have hm_poly := V.computableInPolyTime_witnessLength
    have hW_poly := V.computableInPolyTime_width
    have hg_poly := V.computableInPolyTime_gates
    have hshift_wf (n : ℕ) {g : GateCode} (hg : WellFormed (V.width n) g) :
        WellFormed (V.width n + V.witnessLength n) (shiftGate n g) := by
      have hinj : Function.Injective (shiftWire n) := by
        intro a b hab; dsimp [shiftWire] at hab; split_ifs at hab <;> omega
      obtain ⟨_ | _, t, cs⟩ := g
      · obtain ⟨hlen, hnd, hlt⟩ := hg
        refine ⟨by simpa [shiftGate] using hlen,
          by simpa [shiftGate] using hnd.map hinj, fun i hi ↦ ?_⟩
        simp only [List.mem_cons, List.mem_map] at hi
        rcases hi with rfl | ⟨c, hc, rfl⟩
        · have := hlt t (List.mem_cons_self ..); dsimp [shiftWire]; split_ifs <;> omega
        · have := hlt c (List.mem_cons_of_mem _ hc); dsimp [shiftWire]; split_ifs <;> omega
      · obtain ⟨ht, rfl⟩ := hg
        exact ⟨by dsimp [shiftGate, shiftWire]; split_ifs <;> omega, rfl⟩
    let V' : UniformVerifierFamily :=
      { width := fun n ↦ V.width n + V.witnessLength n
        gates := fun n ↦ (V.gates n).map (shiftGate n)
        computableInPolyTime_width := by fun_prop
        computableInPolyTime_gates := by
          dsimp [shiftGate, shiftWire]
          fun_prop
        le_width := fun n ↦ (V.le_width n).trans (Nat.le_add_right _ _)
        width_pos := fun n ↦ Nat.lt_of_lt_of_le (V.width_pos n) (Nat.le_add_right _ _)
        wellFormed := fun n g hg ↦ by
          obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
          exact hshift_wf n (V.wellFormed n g₀ hg₀)
        witnessLength := fun n ↦ V.witnessLength n + V.witnessLength n
        computableInPolyTime_witnessLength := by fun_prop
        add_witnessLength_le := fun n ↦ by have := V.add_witnessLength_le n; omega }
    -- Construct the purified advice state `ψ' n` from `ρ n`.
    choose w b hw hsum hρ_eq using fun n ↦ exists_convex_pureState_of_isDensityMatrix (hρ n)
    let embOrig (n : ℕ) : Fin (V.width n) ↪ Fin (V.width n + V.witnessLength n) :=
      ⟨fun q ↦ ⟨shiftWire n q.val, by have := q.2; dsimp [shiftWire]; split_ifs <;> omega⟩,
        fun q₁ q₂ h ↦ Fin.ext (by
          have := congrArg Fin.val h; dsimp [shiftWire] at this; split_ifs at this <;> omega)⟩
    let pairWit (n : ℕ) (z₁ z₂ : Fin (V.witnessLength n) → Bool) :
        Fin (V.witnessLength n + V.witnessLength n) → Bool :=
      fun i ↦ if h : i.val < V.witnessLength n then z₁ ⟨i.val, h⟩
        else z₂ ⟨i.val - V.witnessLength n, by omega⟩
    let liftPair (n : ℕ) (φ : Qubits (V.witnessLength n))
        (idx : Fin (V.witnessLength n) → Bool) :
        Qubits (V.witnessLength n + V.witnessLength n) :=
      ∑ z₁ : Fin (V.witnessLength n) → Bool, φ.ofLp z₁ • ket (pairWit n z₁ idx)
    let ψ' (n : ℕ) : Qubits (V.witnessLength n + V.witnessLength n) :=
      ∑ idx : Fin (V.witnessLength n) → Bool,
        ((Real.sqrt (w n idx) : ℝ) : ℂ) • liftPair n (b n idx) idx
    have hpair_inj (n : ℕ) {z₁ z₁' z₂ z₂' : Fin (V.witnessLength n) → Bool}
        (heq : pairWit n z₁ z₂ = pairWit n z₁' z₂') : z₁ = z₁' ∧ z₂ = z₂' := by
      refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
      · have := congrFun heq ⟨i.val, by omega⟩; simpa [pairWit, i.2] using this
      · have := congrFun heq ⟨V.witnessLength n + i.val, by omega⟩
        simpa [pairWit, show ¬ (V.witnessLength n + i.val < V.witnessLength n) by omega] using this
    have hψ'_norm (n : ℕ) : ‖ψ' n‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
      have hpoint (u : Fin (V.witnessLength n + V.witnessLength n) → Bool) :
          (ψ' n).ofLp u =
            ((Real.sqrt (w n (fun i ↦ u ⟨V.witnessLength n + i.val, by omega⟩)) : ℝ) : ℂ) *
              (b n (fun i ↦ u ⟨V.witnessLength n + i.val, by omega⟩)).ofLp
                (fun i ↦ u ⟨i.val, by omega⟩) := by
        let idx₀ : Fin (V.witnessLength n) → Bool :=
          fun i ↦ u ⟨V.witnessLength n + i.val, by omega⟩
        let z₀ : Fin (V.witnessLength n) → Bool := fun i ↦ u ⟨i.val, by omega⟩
        have hu : u = pairWit n z₀ idx₀ := by
          funext q; dsimp [pairWit, z₀, idx₀]
          split_ifs with h
          · rfl
          · congr 1; ext; dsimp; omega
        simp only [ψ', liftPair, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
          Pi.smul_apply, smul_eq_mul, ket_apply]
        rw [sum_eq_single idx₀ (fun idx _ hne ↦ ?_) (by simp)]
        · congr 1
          rw [sum_eq_single z₀ (fun z _ hzne ↦ ?_) (by simp)]
          · simp only [← hu, ↓reduceIte, mul_one]; rfl
          · have hne_p : u ≠ pairWit n z idx₀ := fun h ↦ hzne (hpair_inj n (hu.symm.trans h)).1.symm
            simp [hne_p]
        · refine mul_eq_zero_of_right _ (sum_eq_zero fun z _ ↦ ?_)
          have hne_p : u ≠ pairWit n z idx := fun h ↦ hne (hpair_inj n (hu.symm.trans h)).2.symm
          simp [hne_p]
      simp_rw [hpoint, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      let splitWit :
          (Fin (V.witnessLength n + V.witnessLength n) → Bool) ≃
            (Fin (V.witnessLength n) → Bool) × (Fin (V.witnessLength n) → Bool) :=
        { toFun := fun u ↦
            (fun i ↦ u ⟨i.val, by omega⟩, fun i ↦ u ⟨V.witnessLength n + i.val, by omega⟩)
          invFun := fun p ↦ pairWit n p.1 p.2
          left_inv := fun u ↦ by
            funext q; dsimp [pairWit]
            split_ifs with h
            · rfl
            · congr 1; ext; dsimp; omega
          right_inv := fun ⟨z₁, z₂⟩ ↦ by
            ext i
            · simp [pairWit, i.2]
            · simp [pairWit, show ¬ (V.witnessLength n + i.val < V.witnessLength n) by omega] }
      refine (Fintype.sum_equiv splitWit
        (fun x ↦ Real.sqrt (w n fun i ↦ x ⟨V.witnessLength n + i.val, by omega⟩) ^ 2 *
          ‖(b n fun i ↦ x ⟨V.witnessLength n + i.val, by omega⟩).ofLp
            (fun i ↦ x ⟨i.val, by omega⟩)‖ ^ 2)
        (fun p ↦ Real.sqrt (w n p.2) ^ 2 * ‖(b n p.2).ofLp p.1‖ ^ 2)
        (fun _ ↦ rfl)).trans ?_
      rw [Fintype.sum_prod_type_right]
      calc
        ∑ idx : Fin (V.witnessLength n) → Bool,
            ∑ z : Fin (V.witnessLength n) → Bool,
              Real.sqrt (w n idx) ^ 2 * ‖(b n idx).ofLp z‖ ^ 2
          = ∑ idx : Fin (V.witnessLength n) → Bool, w n idx * ‖b n idx‖ ^ 2 := by
            refine sum_congr rfl fun idx _ ↦ ?_
            rw [← mul_sum, Real.sq_sqrt (hw n idx), ← EuclideanSpace.norm_sq_eq]
        _ = ∑ idx : Fin (V.witnessLength n) → Bool, w n idx := by
            refine sum_congr rfl fun idx _ ↦ ?_
            rw [(b n).orthonormal.1 idx, one_pow, mul_one]
        _ = 1 := hsum n
    have hprob_eq (x : List Bool) :
        V'.acceptProb x (ψ' x.length) =
          densityQuadForm (verifierAcceptLinearMap V x) (ρ x.length) := by
      set n := x.length
      have hmap_codes :
          Circuit.ofCodes (V.width n + V.witnessLength n) ((V.gates n).map (shiftGate n)) =
            (Circuit.ofCodes (V.width n) (V.gates n)).mapWires (embOrig n) := by
        simp only [Circuit.ofCodes, Circuit.mapWires, List.filterMap_map, List.map_filterMap]
        refine List.filterMap_congr fun g hg ↦ ?_
        have hwf := V.wellFormed n g hg
        have key {ar : ℕ} (U : Gate ar) (A : Fin ar ↪ Fin (V.width n))
            (A' : Fin ar ↪ Fin (V.width n + V.witnessLength n))
            (hA : ∀ i, (A' i : ℕ) = shiftWire n (A i)) :
            (⟨ar, U, A'⟩ : PlacedGate (V.width n + V.witnessLength n)) =
              PlacedGate.mapWires (embOrig n) ⟨ar, U, A⟩ := by
          simp only [PlacedGate.mapWires, PlacedGate.mk.injEq, heq_eq_eq, true_and]
          exact Function.Embedding.ext fun i ↦ Fin.ext (hA i)
        have hwf' := hshift_wf n hwf
        match g, hwf, hwf' with
        | (true, t, []), hwf, hwf' =>
          simp only [Function.comp_apply, shiftGate, toPlacedGate?, hwf.1, hwf'.1, ↓reduceDIte,
            List.map_nil, Option.map_some, Option.some.injEq]
          exact key _ _ _ fun i ↦ by fin_cases i; rfl
        | (true, t, _ :: _), hwf, _ => exact absurd hwf.2 (List.cons_ne_nil _ _)
        | (false, t, []), hwf, hwf' =>
          have ht : t < V.width n := hwf.2.2 t (List.mem_cons_self ..)
          have ht' : shiftWire n t < V.width n + V.witnessLength n :=
            hwf'.2.2 _ (List.mem_cons_self ..)
          simp only [Function.comp_apply, shiftGate, toPlacedGate?, ht, ht', ↓reduceDIte,
            List.map_nil, Option.map_some, Option.some.injEq]
          exact key _ _ _ fun i ↦ by fin_cases i; rfl
        | (false, t, [c]), hwf, hwf' =>
          obtain ⟨-, hnd, hlt⟩ := hwf
          obtain ⟨-, hnd', hlt'⟩ := hwf'
          have ht : t < V.width n := hlt t (by simp)
          have hc : c < V.width n := hlt c (by simp)
          have hct : c ≠ t := Ne.symm (by simpa using hnd)
          have ht' : shiftWire n t < V.width n + V.witnessLength n := hlt' _ (by simp)
          have hc' : shiftWire n c < V.width n + V.witnessLength n := hlt' _ (by simp)
          have hct' : shiftWire n c ≠ shiftWire n t := Ne.symm (by simpa using hnd')
          dsimp only [Function.comp_apply, shiftGate, List.map, toPlacedGate?]
          rw [dite_eq_left ⟨hc', ht', hct'⟩, dite_eq_left ⟨hc, ht, hct⟩, Option.map_some,
            Option.some.injEq]
          exact key _ _ _ fun i ↦ by fin_cases i <;> rfl
        | (false, t, [c₁, c₂]), hwf, hwf' =>
          obtain ⟨-, hnd, hlt⟩ := hwf
          obtain ⟨-, hnd', hlt'⟩ := hwf'
          have ht : t < V.width n := hlt t (by simp)
          have hc₁ : c₁ < V.width n := hlt c₁ (by simp)
          have hc₂ : c₂ < V.width n := hlt c₂ (by simp)
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
            and_true, not_false_eq_true] at hnd
          have hc12 : c₁ ≠ c₂ := hnd.2
          have hc1t : c₁ ≠ t := fun h ↦ hnd.1 (Or.inl h.symm)
          have hc2t : c₂ ≠ t := fun h ↦ hnd.1 (Or.inr h.symm)
          have ht' : shiftWire n t < V.width n + V.witnessLength n := hlt' _ (by simp)
          have hc₁' : shiftWire n c₁ < V.width n + V.witnessLength n := hlt' _ (by simp)
          have hc₂' : shiftWire n c₂ < V.width n + V.witnessLength n := hlt' _ (by simp)
          simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, List.nodup_nil, and_true, not_false_eq_true] at hnd'
          have hc12' : shiftWire n c₁ ≠ shiftWire n c₂ := hnd'.2
          have hc1t' : shiftWire n c₁ ≠ shiftWire n t := fun h ↦ hnd'.1 (Or.inl h.symm)
          have hc2t' : shiftWire n c₂ ≠ shiftWire n t := fun h ↦ hnd'.1 (Or.inr h.symm)
          dsimp only [Function.comp_apply, shiftGate, List.map, toPlacedGate?]
          rw [dite_eq_left ⟨hc₁', hc₂', ht', hc12', hc1t', hc2t'⟩,
            dite_eq_left ⟨hc₁, hc₂, ht, hc12, hc1t, hc2t⟩, Option.map_some, Option.some.injEq]
          exact key _ _ _ fun i ↦ by fin_cases i <;> rfl
        | (false, t, _ :: _ :: _ :: _), hwf, _ => exact absurd hwf.1 (by simp)
      let purAux (idx : Fin (V.witnessLength n) → Bool) :
          Fin (V.width n + V.witnessLength n) → Bool :=
        fun q ↦ if h : n + V.witnessLength n ≤ q.val ∧
            q.val < n + V.witnessLength n + V.witnessLength n then
          idx ⟨q.val - (n + V.witnessLength n), by omega⟩ else false
      have hlift_emb (φ : Qubits (V.witnessLength n)) (idx : Fin (V.witnessLength n) → Bool) :
          embedState (V'.witnessQubits n) (inputState (V'.width n) x) (liftPair n φ idx) =
            embedState (embOrig n) (purAux idx)
              (embedState (V.witnessQubits n) (inputState (V.width n) x) φ) := by
        have hket (z₁ : Fin (V.witnessLength n) → Bool) :
            embedState (V'.witnessQubits n) (inputState (V'.width n) x) (ket (pairWit n z₁ idx)) =
              embedState (embOrig n) (purAux idx)
                (embedState (V.witnessQubits n) (inputState (V.width n) x) (ket z₁)) := by
          simp only [embedState_ket]
          congr 1
          funext q
          have hnm_le := V.add_witnessLength_le n
          have hq_bound : q.val < V.width n + V.witnessLength n := q.2
          by_cases hq1 : q.val < n
          · have hlt_nm : q.val < n + V.witnessLength n := by omega
            have hsub : q = embOrig n ⟨q.val, by omega⟩ :=
              Fin.ext (by change q.val = shiftWire n q.val; dsimp [shiftWire]; simp [hlt_nm])
            have hgl_r :=
              (congrArg (glue (embOrig n)
                (glue (V.witnessQubits n) z₁ (inputState (V.width n) x)) (purAux idx)) hsub).trans
              (glue_apply_emb (embOrig n) _ _ ⟨q.val, by omega⟩)
            rw [hgl_r]
            rw [glue_of_not _ _ _ (fun j hj ↦ by
                have := congrArg Fin.val hj
                simp [V', UniformVerifierFamily.witnessQubits] at this; omega),
              glue_of_not _ _ _ (fun j hj ↦ by
                have := congrArg Fin.val hj
                simp [UniformVerifierFamily.witnessQubits] at this; omega)]
            simp [V', inputState, List.getD_eq_getElem?_getD]
          · by_cases hq2 : q.val < n + V.witnessLength n
            · have hsub1 : q = V'.witnessQubits n ⟨q.val - n, by dsimp [V']; omega⟩ :=
                Fin.ext (by simp [V', UniformVerifierFamily.witnessQubits]; omega)
              have hsub2 : q = embOrig n ⟨q.val, by omega⟩ :=
                Fin.ext (by change q.val = shiftWire n q.val; dsimp [shiftWire]; simp [hq2])
              have hsub3 : (⟨q.val, by omega⟩ : Fin (V.width n)) =
                  V.witnessQubits n ⟨q.val - n, by omega⟩ :=
                Fin.ext (by simp [UniformVerifierFamily.witnessQubits]; omega)
              have hgl_l :=
                (congrArg (glue (V'.witnessQubits n) (pairWit n z₁ idx)
                  (inputState (V'.width n) x)) hsub1).trans
                (glue_apply_emb (V'.witnessQubits n) _ _ ⟨q.val - n, by dsimp [V']; omega⟩)
              have hgl_r1 :=
                (congrArg (glue (embOrig n)
                  (glue (V.witnessQubits n) z₁ (inputState (V.width n) x)) (purAux idx))
                  hsub2).trans
                (glue_apply_emb (embOrig n) _ _ ⟨q.val, by omega⟩)
              have hgl_r2 :=
                (congrArg (glue (V.witnessQubits n) z₁ (inputState (V.width n) x)) hsub3).trans
                (glue_apply_emb (V.witnessQubits n) z₁ _ ⟨q.val - n, by omega⟩)
              rw [hgl_l, hgl_r1, hgl_r2]
              dsimp [pairWit]
              rw [dite_eq_left (show q.val - n < V.witnessLength n by omega)]
            · by_cases hq3 : q.val < n + V.witnessLength n + V.witnessLength n
              · have hsub1 : q = V'.witnessQubits n ⟨q.val - n, by dsimp [V']; omega⟩ :=
                  Fin.ext (by simp [V', UniformVerifierFamily.witnessQubits]; omega)
                have hq_off : ∀ j : Fin (V.width n), embOrig n j ≠ q := by
                  intro j hj
                  have hval : shiftWire n j.val = q.val := congrArg Fin.val hj
                  dsimp [shiftWire] at hval
                  split_ifs at hval <;> omega
                have hgl_l :=
                  (congrArg (glue (V'.witnessQubits n) (pairWit n z₁ idx)
                    (inputState (V'.width n) x)) hsub1).trans
                  (glue_apply_emb (V'.witnessQubits n) _ _ ⟨q.val - n, by dsimp [V']; omega⟩)
                rw [hgl_l, glue_of_not (embOrig n) _ _ hq_off]
                dsimp [pairWit, purAux]
                rw [dite_eq_right (show ¬ (q.val - n < V.witnessLength n) by omega),
                  dite_eq_left (show n + V.witnessLength n ≤ q.val ∧
                    q.val < n + V.witnessLength n + V.witnessLength n from ⟨by omega, hq3⟩)]
                congr 1; ext; dsimp; omega
              · have hnlt : ¬ (q.val - V.witnessLength n < n + V.witnessLength n) := by omega
                have hsub2 : q = embOrig n ⟨q.val - V.witnessLength n, by omega⟩ :=
                  Fin.ext (by
                    change q.val = shiftWire n (q.val - V.witnessLength n)
                    dsimp [shiftWire]
                    simp [hnlt]
                    omega)
                have hgl_r :=
                  (congrArg (glue (embOrig n)
                    (glue (V.witnessQubits n) z₁ (inputState (V.width n) x)) (purAux idx))
                    hsub2).trans
                  (glue_apply_emb (embOrig n) _ _ ⟨q.val - V.witnessLength n, by omega⟩)
                rw [hgl_r]
                rw [glue_of_not _ _ _ (fun j hj ↦ by
                    have := congrArg Fin.val hj
                    simp [V', UniformVerifierFamily.witnessQubits] at this; omega),
                  glue_of_not _ _ _ (fun j hj ↦ by
                    have := congrArg Fin.val hj
                    simp [UniformVerifierFamily.witnessQubits] at this; omega)]
                simp [inputState, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_none (show x.length ≤ q.val by omega),
                  List.getElem?_eq_none (show x.length ≤ q.val - V.witnessLength n by omega)]
        conv_rhs => rw [← sum_smul_ket φ]
        simp only [liftPair, map_sum, map_smul, hket]
      change measureProb
        (Circuit.eval
          (Circuit.ofCodes (V.width n + V.witnessLength n) ((V.gates n).map (shiftGate n)))
          (embedState (V'.witnessQubits n) (inputState (V'.width n) x) (ψ' n)))
        (accepting (V.width n + V.witnessLength n)) = _
      rw [hmap_codes]
      simp only [ψ', map_sum, map_smul, hlift_emb, Circuit.eval_mapWires_embedState]
      have hdisj {idx₁ idx₂ : Fin (V.witnessLength n) → Bool}
          {Y : Fin (V.width n + V.witnessLength n) → Bool}
          (ha1 : AgreeOff (embOrig n) Y (purAux idx₁))
          (ha2 : AgreeOff (embOrig n) Y (purAux idx₂)) : idx₁ = idx₂ := by
        funext i
        let q : Fin (V.width n + V.witnessLength n) := ⟨n + V.witnessLength n + i.val, by
          have := V.add_witnessLength_le n; omega⟩
        have hq_off : ∀ j : Fin (V.width n), embOrig n j ≠ q := by
          intro j hj
          have hval : shiftWire n j.val = q.val := congrArg Fin.val hj
          dsimp [shiftWire, q] at hval; split_ifs at hval <;> omega
        have heq := (ha1 q hq_off).symm.trans (ha2 q hq_off)
        simpa [purAux, q, show n + V.witnessLength n ≤ n + V.witnessLength n + i.val ∧
          n + V.witnessLength n + i.val < n + V.witnessLength n + V.witnessLength n by
          omega] using heq
      rw [measureProb]
      have hpoint (Y : Fin (V.width n + V.witnessLength n) → Bool) :
          ‖(∑ idx : Fin (V.witnessLength n) → Bool,
              ((Real.sqrt (w n idx) : ℝ) : ℂ) •
                embedState (embOrig n) (purAux idx)
                  (Circuit.eval (Circuit.ofCodes (V.width n) (V.gates n))
                    (embedState (V.witnessQubits n) (inputState (V.width n) x)
                      (b n idx)))).ofLp Y‖ ^ 2 =
            ∑ idx : Fin (V.witnessLength n) → Bool,
              w n idx *
                ‖(embedState (embOrig n) (purAux idx)
                  (Circuit.eval (Circuit.ofCodes (V.width n) (V.gates n))
                    (embedState (V.witnessQubits n) (inputState (V.width n) x)
                      (b n idx)))).ofLp Y‖ ^ 2 := by
        by_cases hex : ∃ idx₀, AgreeOff (embOrig n) Y (purAux idx₀)
        · obtain ⟨idx₀, hidx₀⟩ := hex
          rw [WithLp.ofLp_sum, Finset.sum_apply,
            sum_eq_single idx₀ (fun idx _ hne ↦ by
              rw [WithLp.ofLp_smul, Pi.smul_apply, embedState_apply]
              have hna : ¬ AgreeOff (embOrig n) Y (purAux idx) := fun ha ↦ hne (hdisj ha hidx₀)
              simp [hna]) (by simp),
            sum_eq_single idx₀ (fun idx _ hne ↦ by
              rw [embedState_apply]
              have hna : ¬ AgreeOff (embOrig n) Y (purAux idx) := fun ha ↦ hne (hdisj ha hidx₀)
              simp [hna]) (by simp)]
          rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
            Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hw n idx₀)]
        · push Not at hex
          rw [WithLp.ofLp_sum, Finset.sum_apply,
            sum_eq_zero (fun idx _ ↦ by
              rw [WithLp.ofLp_smul, Pi.smul_apply, embedState_apply]
              simp [hex idx]),
            sum_eq_zero (fun idx _ ↦ by
              rw [embedState_apply]
              simp [hex idx]),
            norm_zero, sq, mul_zero]
      simp_rw [hpoint]
      rw [sum_comm, hρ_eq n, densityQuadForm_sum_real]
      refine sum_congr rfl fun idx _ ↦ ?_
      rw [← mul_sum, densityQuadForm_pureState, norm_verifierAcceptLinearMap_sq]
      congr 1
      set Φ := Circuit.eval (Circuit.ofCodes (V.width n) (V.gates n))
        (embedState (V.witnessQubits n) (inputState (V.width n) x) (b n idx))
      have hsum_acc :
          (∑ Y ∈ accepting (V.width n + V.witnessLength n),
            ‖(embedState (embOrig n) (purAux idx) Φ).ofLp Y‖ ^ 2) =
          ∑ Y : Fin (V.width n + V.witnessLength n) → Bool,
            if Y ∈ accepting (V.width n + V.witnessLength n) then
              ‖(embedState (embOrig n) (purAux idx) Φ).ofLp Y‖ ^ 2 else 0 := by
        simp
      rw [hsum_acc]
      have hterm (Y : Fin (V.width n + V.witnessLength n) → Bool) :
          (if Y ∈ accepting (V.width n + V.witnessLength n) then
            ‖(embedState (embOrig n) (purAux idx) Φ).ofLp Y‖ ^ 2 else 0) =
          if AgreeOff (embOrig n) Y (purAux idx) then
            (if (Y ∘ embOrig n) ∈ accepting (V.width n) then ‖Φ.ofLp (Y ∘ embOrig n)‖ ^ 2 else 0)
          else 0 := by
        rw [embedState_apply]
        by_cases ha : AgreeOff (embOrig n) Y (purAux idx)
        · have hacc_iff : Y ∈ accepting (V.width n + V.witnessLength n) ↔
              (Y ∘ embOrig n) ∈ accepting (V.width n) := by
            rw [mem_accepting (Nat.lt_of_lt_of_le (V.width_pos n) (Nat.le_add_right _ _)),
              mem_accepting (V.width_pos n)]
            by_cases hnm0 : n + V.witnessLength n = 0
            · have hm0 : V.witnessLength n = 0 := by omega
              have h0eq : (⟨0, Nat.lt_of_lt_of_le (V.width_pos n) (Nat.le_add_right _ _)⟩ :
                  Fin (V.width n + V.witnessLength n)) = embOrig n ⟨0, V.width_pos n⟩ := by
                ext; change 0 = shiftWire n 0; dsimp [shiftWire]; simp [hm0]
              rw [h0eq]; rfl
            · have h0eq : (⟨0, Nat.lt_of_lt_of_le (V.width_pos n) (Nat.le_add_right _ _)⟩ :
                  Fin (V.width n + V.witnessLength n)) = embOrig n ⟨0, V.width_pos n⟩ := by
                ext; change 0 = shiftWire n 0; dsimp [shiftWire]
                simp [show 0 < n + V.witnessLength n by omega]
              rw [h0eq]; rfl
          simp [ha, hacc_iff]
        · simp [ha]
      simp_rw [hterm]
      rw [sum_agreeOff (embOrig n) (purAux idx)]
      simp only [glue_comp, ← sum_filter, filter_mem_eq_inter, univ_inter]
      rfl
    refine ⟨V', ψ', hψ'_norm, fun x ↦ ?_⟩
    rw [hprob_eq x]
    exact hL x

-- Non-vacuity check: `{x | x.headD false = true}` belongs to `BQPQPoly`.
example : ∃ L : Set (List Bool), L.Nonempty ∧ Lᶜ.Nonempty ∧ L ∈ BQPQPoly := by
  let L : Set (List Bool) := {x | x.headD false = true}
  let F : UniformCircuitFamily :=
    { width := fun n ↦ n + 1
      gates := fun _ ↦ []
      computableInPolyTime_width := by fun_prop
      computableInPolyTime_gates := by fun_prop
      le_width := fun n ↦ Nat.le_succ n
      width_pos := fun n ↦ Nat.succ_pos n
      wellFormed := fun _ _ hg ↦ nomatch hg }
  have hBQP : L ∈ BQP encBits := ⟨F, fun x ↦ by
    simp only [Turing.MultiTapeTM.encBits, Function.Embedding.refl_apply]
    have hprob : F.acceptProb x = if x.headD false = true then 1 else 0 := by
      dsimp [UniformCircuitFamily.acceptProb, F]
      rw [Cslib.Quantum.acceptProb, Circuit.run, Circuit.ofCodes_nil, Circuit.eval_nil,
        measureProb_ket]
      refine if_congr ?_ rfl rfl
      rw [mem_accepting (Nat.succ_pos _)]
      rcases x with _ | ⟨b, xs⟩ <;> rfl
    rw [hprob]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have hx' : x.headD false = true := by simpa [L] using hx
      simp only [hx', ↓reduceIte]; norm_num
    · have hx' : ¬x.headD false = true := by simpa [L] using hx
      simp only [hx']; norm_num⟩
  exact ⟨L, ⟨[true], rfl⟩, ⟨[false], by simp [L]⟩, BQP_subset_BQPQPoly hBQP⟩

end PaperLib.Computability.Quantum
