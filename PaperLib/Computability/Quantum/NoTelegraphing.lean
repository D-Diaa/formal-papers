/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.DensityMatrix.NoCloning
public import CslibFrontier.Foundations.Quantum.POVM.Density

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Quantum No-Cloning, No-Telegraphing, and Approximate Projective Measurements

This module develops finite-dimensional completely positive trace-preserving (CPTP) Kraus channels,
entanglement-free measure-and-prepare (telegraphing) protocols, pure-state overlap fidelity, the
approximate projective measurement transfer inequality, quantitative reductions from telegraphing
to cloning and classical-advice state preparation, and the exact equivalence between perfect
cloning, perfect telegraphing, and ray-orthogonality of pure-state families in
`namespace PaperLib.Computability.Quantum`. All results are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Computability.Quantum.KrausChannel`: finite Kraus CPTP quantum channel from `ℂ^ι` to
  `ℂ^κ`, with evaluation `KrausChannel.eval` and identity channel `KrausChannel.id`.
* `PaperLib.Computability.Quantum.pureFidelity`: pure-state overlap `Re Tr(|ψ⟩⟨ψ| ρ)`.
* `PaperLib.Computability.Quantum.TelegraphProtocol`: entanglement-free measure-and-prepare
  protocol consisting of a finite-outcome POVM and prepared density matrices, with output map
  `TelegraphProtocol.outputState` and induced two-copy CPTP Kraus channel
  `TelegraphProtocol.toCloneChannel`.
* `PaperLib.Computability.Quantum.cloneFidelity`,
  `PaperLib.Computability.Quantum.telegraphFidelity`: pure-state two-copy cloning fidelity and
  telegraphing fidelity.
* `PaperLib.Computability.Quantum.IsRayOrthogonalFamily`: pure-state family whose pairwise squared
  inner products all lie in `{0, 1}`.

## Main results

* `PaperLib.Computability.Quantum.KrausChannel.posSemidef_eval`,
  `PaperLib.Computability.Quantum.KrausChannel.trace_eval`,
  `PaperLib.Computability.Quantum.KrausChannel.isDensityMatrix_eval`: CPTP channels preserve
  positive semidefiniteness, trace, and density matrices.
* `PaperLib.Computability.Quantum.pureFidelity_nonneg`,
  `PaperLib.Computability.Quantum.pureFidelity_le_one`,
  `PaperLib.Computability.Quantum.pureFidelity_pureState`,
  `PaperLib.Computability.Quantum.pureFidelity_eq_one_iff`,
  `PaperLib.Computability.Quantum.pureFidelity_kronecker`: positivity, normalization, definiteness,
  and Kronecker multiplicativity of pure-state overlap fidelity.
* `PaperLib.Computability.Quantum.trace_proj_mul_ge_of_pureFidelity`: projective measurement
  transfer inequality `Re Tr(Π ρ) ≥ p₁ p₂ - 2 √((1 - p₁)(1 - p₂))` for a mixed approximation `ρ`
  to a pure state `|ψ⟩`.
* `PaperLib.Computability.Quantum.telegraph_sq_le_cloneFidelity`,
  `PaperLib.Computability.Quantum.four_div_twenty_seven_mul_pow_three_le_cloneFidelity`,
  `PaperLib.Computability.Quantum.exists_message_pureFidelity_ge_of_telegraphFidelity`:
  quantitative reductions from telegraphing fidelity to two-copy cloning fidelity and classical
  advice preparation.
* `PaperLib.Computability.Quantum.isRayOrthogonalFamily_of_perfect_clone`,
  `PaperLib.Computability.Quantum.isRayOrthogonalFamily_of_perfect_telegraph`,
  `PaperLib.Computability.Quantum.perfect_clone_iff_isRayOrthogonalFamily`,
  `PaperLib.Computability.Quantum.perfect_telegraph_iff_isRayOrthogonalFamily`,
  `PaperLib.Computability.Quantum.perfect_telegraph_iff_perfect_clone`: equivalence of perfect
  cloning, perfect telegraphing, and ray-orthogonality for pure-state families.

## References

* H. P. Yuen, *Amplification of quantum states and noiseless photon amplifiers* (1986), Physics
  Letters A 113(8), 405–407, doi:10.1016/0375-9601(86)90660-2.
* R. F. Werner, *Optimal cloning of pure states* (1998), Physical Review A 58(3), 1827–1832,
  doi:10.1103/PhysRevA.58.1827.
* M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information* (2010), Cambridge
  University Press, Chapters 8 and 9, ISBN 978-1-107-00217-3.
* J. Watrous, *The Theory of Quantum Information* (2018), Cambridge University Press, Chapters 2
  and 3, doi:10.1017/9781316848142, ISBN 978-1-107-18056-7.

## Tags

quantum no-cloning, quantum no-telegraphing, measure-and-prepare channel, Kraus channel,
projective measurement, fidelity
-/

public section

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder

namespace PaperLib.Computability.Quantum

/-! ### 1. Finite Kraus CPTP channels -/

section KrausChannel

/-- A finite completely positive trace-preserving (CPTP) quantum channel from `ℂ^ι` to `ℂ^κ`
represented by Kraus operators `{kraus j}_{j ∈ support}` satisfying
`∑ j ∈ support, (kraus j)ᴴ * kraus j = 1`. -/
@[ext]
structure KrausChannel (α ι κ : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ] where
  /-- The finite index set of active Kraus operators. -/
  support : Finset α
  /-- The Kraus operator matrices mapping `ℂ^ι` to `ℂ^κ`. -/
  kraus : α → Matrix κ ι ℂ
  /-- Trace-preservation completeness relation `∑ j ∈ support, K_jᴴ K_j = 1`. -/
  sum_conjTranspose_mul : ∑ j ∈ support, (kraus j)ᴴ * kraus j = 1

namespace KrausChannel

section Eval

variable {α ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Evaluate a Kraus channel `Φ` on an input operator `ρ : Matrix ι ι ℂ`. -/
noncomputable def eval (Φ : KrausChannel α ι κ) (ρ : Matrix ι ι ℂ) : Matrix κ κ ℂ :=
  ∑ j ∈ Φ.support, Φ.kraus j * ρ * (Φ.kraus j)ᴴ

/-- Evaluating a Kraus channel `Φ` on `ρ` expands as the Kraus sum
`∑ j ∈ Φ.support, Φ.kraus j * ρ * (Φ.kraus j)ᴴ`. -/
theorem eval_eq_sum (Φ : KrausChannel α ι κ) (ρ : Matrix ι ι ℂ) :
    Φ.eval ρ = ∑ j ∈ Φ.support, Φ.kraus j * ρ * (Φ.kraus j)ᴴ := by
  rfl

/-- A Kraus channel preserves positive semidefiniteness. -/
theorem posSemidef_eval (Φ : KrausChannel α ι κ) {ρ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) : (Φ.eval ρ).PosSemidef := by
  exact posSemidef_sum Φ.support fun j _ => hρ.mul_mul_conjTranspose_same (Φ.kraus j)

/-- A Kraus channel preserves matrix trace. -/
theorem trace_eval (Φ : KrausChannel α ι κ) (ρ : Matrix ι ι ℂ) :
    (Φ.eval ρ).trace = ρ.trace := by
  unfold eval
  rw [trace_sum]
  calc
    (∑ j ∈ Φ.support, (Φ.kraus j * ρ * (Φ.kraus j)ᴴ).trace) =
        ∑ j ∈ Φ.support, (((Φ.kraus j)ᴴ * Φ.kraus j) * ρ).trace := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [trace_mul_comm, Matrix.mul_assoc]
    _ = ((∑ j ∈ Φ.support, (Φ.kraus j)ᴴ * Φ.kraus j) * ρ).trace := by
      rw [← trace_sum, Finset.sum_mul]
    _ = ρ.trace := by rw [Φ.sum_conjTranspose_mul, Matrix.one_mul]

/-- A Kraus channel maps density matrices to density matrices. -/
theorem isDensityMatrix_eval (Φ : KrausChannel α ι κ) {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) : IsDensityMatrix (Φ.eval ρ) := by
  exact ⟨Φ.posSemidef_eval hρ.posSemidef, by rw [Φ.trace_eval, hρ.trace_eq_one]⟩

end Eval

/-- The identity CPTP Kraus channel on `ℂ^ι`. -/
def id (α : Type*) [Inhabited α] (ι : Type*) [Fintype ι] [DecidableEq ι] :
    KrausChannel α ι ι where
  support := {default}
  kraus _ := 1
  sum_conjTranspose_mul := by simp

/-- Evaluating the identity Kraus channel returns the input matrix unchanged. -/
@[simp]
theorem eval_id {α ι : Type*} [Inhabited α] [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) :
    (KrausChannel.id α ι).eval ρ = ρ := by
  simp [KrausChannel.id, eval]

end KrausChannel

end KrausChannel

/-! ### 2. Pure-state overlap fidelity -/

section PureFidelity

variable {ι : Type*} [Fintype ι]

/-- Pure-state overlap fidelity `Re Tr(|ψ⟩⟨ψ| ρ) = ⟨ψ|ρ|ψ⟩`. -/
noncomputable def pureFidelity (ψ : EuclideanSpace ℂ ι) (ρ : Matrix ι ι ℂ) : ℝ :=
  (pureState ψ * ρ).trace.re

/-- Pure-state overlap fidelity equals `Re Tr(|ψ⟩⟨ψ| ρ)`. -/
theorem pureFidelity_eq_trace_re (ψ : EuclideanSpace ℂ ι) (ρ : Matrix ι ι ℂ) :
    pureFidelity ψ ρ = (pureState ψ * ρ).trace.re := by
  rfl

/-- Pure-state overlap fidelity of the zero vector with any matrix vanishes. -/
@[simp]
theorem pureFidelity_zero (ρ : Matrix ι ι ℂ) :
    pureFidelity (0 : EuclideanSpace ℂ ι) ρ = 0 := by
  have h0 : pureState (0 : EuclideanSpace ℂ ι) = 0 := by
    ext i j
    simp [pureState_apply]
  rw [pureFidelity_eq_trace_re, h0, Matrix.zero_mul, trace_zero, Complex.zero_re]

omit [Fintype ι] in
private theorem pureState_eq_vecMulVec (ψ : EuclideanSpace ℂ ι) :
    pureState ψ = vecMulVec ψ.ofLp (star ψ.ofLp) := by
  ext i j
  exact pureState_apply ψ i j

private theorem trace_pureState_mul (ψ : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) :
    (pureState ψ * A).trace = star ψ.ofLp ⬝ᵥ (A *ᵥ ψ.ofLp) := by
  rw [trace_mul_comm, pureState_eq_vecMulVec, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec,
    dotProduct_comm]

private theorem pureState_mul_mul_pureState (ψ : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) :
    pureState ψ * A * pureState ψ = (pureState ψ * A).trace • pureState ψ := by
  ext i j
  rw [trace_pureState_mul]
  simp only [Matrix.mul_apply, pureState_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

private theorem pureState_mul_self {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    pureState ψ * pureState ψ = pureState ψ := by
  classical
  have h := pureState_mul_mul_pureState ψ (1 : Matrix ι ι ℂ)
  rw [Matrix.mul_one, trace_pureState, hψ, one_pow, Complex.ofReal_one, one_smul] at h
  exact h

private theorem ofReal_pureFidelity_of_posSemidef (ψ : EuclideanSpace ℂ ι) {ρ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) : ((pureFidelity ψ ρ : ℝ) : ℂ) = (pureState ψ * ρ).trace := by
  have hnn := Complex.nonneg_iff.mp ((posSemidef_pureState ψ).trace_mul_nonneg hρ)
  exact Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im]; exact hnn.2)

/-- Pure-state overlap fidelity with any positive semidefinite matrix is nonnegative. -/
theorem pureFidelity_nonneg (ψ : EuclideanSpace ℂ ι) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    0 ≤ pureFidelity ψ ρ := by
  exact (Complex.nonneg_iff.mp ((posSemidef_pureState ψ).trace_mul_nonneg hρ)).1

/-- For a unit state `ψ` and a density matrix `ρ`, `pureFidelity ψ ρ ≤ 1`. -/
theorem pureFidelity_le_one {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) : pureFidelity ψ ρ ≤ 1 := by
  classical
  let P := pureState ψ
  let Q : Matrix ι ι ℂ := 1 - P
  have hPherm : P.IsHermitian := (posSemidef_pureState ψ).isHermitian
  have hQ2 : Q * Q = Q := by
    dsimp only [Q]
    rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      pureState_mul_self hψ]
    abel
  have hQherm : Q.IsHermitian := isHermitian_one.sub hPherm
  have hQpsd : Q.PosSemidef := by
    have hfac : Q = Qᴴ * Q := by rw [hQherm.eq, hQ2]
    exact hfac ▸ posSemidef_conjTranspose_mul_self Q
  have hQnn : 0 ≤ (Q * ρ).trace.re :=
    (Complex.nonneg_iff.mp (hQpsd.trace_mul_nonneg hρ.posSemidef)).1
  have hsum : (P * ρ).trace.re + (Q * ρ).trace.re = 1 := by
    rw [← Complex.add_re, ← trace_add, ← Matrix.add_mul]
    have hPQ : P + Q = 1 := by dsimp only [Q]; abel
    rw [hPQ, Matrix.one_mul, hρ.trace_eq_one, Complex.one_re]
  unfold pureFidelity
  linarith

/-- Pure-state fidelity between `ψ` and `|φ⟩⟨φ|` equals `‖⟨ψ, φ⟩‖²`. -/
theorem pureFidelity_pureState (ψ φ : EuclideanSpace ℂ ι) :
    pureFidelity ψ (pureState φ) = ‖inner ℂ ψ φ‖ ^ 2 := by
  unfold pureFidelity
  rw [trace_pureState_mul, pureState_eq_vecMulVec]
  have hmul : vecMulVec φ.ofLp (star φ.ofLp) *ᵥ ψ.ofLp =
      (star φ.ofLp ⬝ᵥ ψ.ofLp) • φ.ofLp := by
    ext i
    simp [mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_comm, mul_left_comm]
  have h1 : star φ.ofLp ⬝ᵥ ψ.ofLp = starRingEnd ℂ (inner ℂ ψ φ) := by
    rw [inner_conj_symm φ ψ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have h2 : star ψ.ofLp ⬝ᵥ φ.ofLp = inner ℂ ψ φ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [hmul, dotProduct_smul, smul_eq_mul, h1, h2, mul_comm, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- A unit vector has pure-state fidelity `1` with its own pure-state density matrix. -/
theorem pureFidelity_self {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    pureFidelity ψ (pureState ψ) = 1 := by
  rw [pureFidelity_pureState, inner_self_eq_norm_sq_to_K, hψ]
  norm_num

/-- For a unit vector `ψ` and a density matrix `ρ`, `pureFidelity ψ ρ = 1` if and only if
`ρ = pureState ψ`. -/
theorem pureFidelity_eq_one_iff {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) : pureFidelity ψ ρ = 1 ↔ ρ = pureState ψ := by
  classical
  refine ⟨fun hfid => ?_, fun h => by rw [h]; exact pureFidelity_self hψ⟩
  let P := pureState ψ
  let Q : Matrix ι ι ℂ := 1 - P
  let R := CFC.sqrt ρ
  have hRpsd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  have hRherm : Rᴴ = R := hRpsd.isHermitian.eq
  have hR2 : R * R = ρ := CFC.sqrt_mul_sqrt_self _ hρ.posSemidef.nonneg
  have hPherm : Pᴴ = P := (posSemidef_pureState ψ).isHermitian.eq
  have hQherm : Qᴴ = Q := (isHermitian_one.sub (posSemidef_pureState ψ).isHermitian).eq
  have hQ2 : Q * Q = Q := by
    dsimp only [Q]
    rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      pureState_mul_self hψ]
    abel
  have hQpsd : Q.PosSemidef := by
    have hfac : Q = Qᴴ * Q := by rw [hQherm, hQ2]
    exact hfac ▸ posSemidef_conjTranspose_mul_self Q
  have hQr_re : (Q * ρ).trace.re = 0 := by
    have hsum : (P * ρ).trace.re + (Q * ρ).trace.re = 1 := by
      rw [← Complex.add_re, ← trace_add, ← Matrix.add_mul]
      have hPQ : P + Q = 1 := by dsimp only [Q]; abel
      rw [hPQ, Matrix.one_mul, hρ.trace_eq_one, Complex.one_re]
    change pureFidelity ψ ρ + (Q * ρ).trace.re = 1 at hsum
    linarith
  have hQr_im : (Q * ρ).trace.im = 0 :=
    (Complex.nonneg_iff.mp (hQpsd.trace_mul_nonneg hρ.posSemidef)).2.symm
  have hQr : (Q * ρ).trace = 0 := Complex.ext hQr_re hQr_im
  have hQR_tr : ((Q * R)ᴴ * (Q * R)).trace = 0 := by
    rw [conjTranspose_mul, hRherm, hQherm, Matrix.mul_assoc, ← Matrix.mul_assoc Q Q R, hQ2,
      trace_mul_comm R, Matrix.mul_assoc, hR2, hQr]
  have hQR : Q * R = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hQR_tr
  have hQρ : Q * ρ = 0 := by
    rw [← hR2, ← Matrix.mul_assoc, hQR, Matrix.zero_mul]
  have hPρ : P * ρ = ρ := by
    have : ρ - P * ρ = 0 := by simpa only [Q, sub_mul, Matrix.one_mul] using hQρ
    exact (sub_eq_zero.mp this).symm
  have hρP : ρ * P = ρ := by
    have := congrArg conjTranspose hPρ
    rwa [conjTranspose_mul, hρ.posSemidef.isHermitian.eq, hPherm] at this
  calc
    ρ = P * ρ * P := by rw [hPρ, hρP]
    _ = (P * ρ).trace • P := pureState_mul_mul_pureState ψ ρ
    _ = P := by
      rw [← ofReal_pureFidelity_of_posSemidef ψ hρ.posSemidef, hfid, Complex.ofReal_one, one_smul]

/-- Pure-state fidelity factors across Kronecker products of positive semidefinite matrices. -/
theorem pureFidelity_kronecker {κ : Type*} [Fintype κ] (ψ₁ : EuclideanSpace ℂ ι)
    (ψ₂ : EuclideanSpace ℂ κ) {ρ₁ : Matrix ι ι ℂ} {ρ₂ : Matrix κ κ ℂ}
    (hρ₁ : ρ₁.PosSemidef) (hρ₂ : ρ₂.PosSemidef) :
    pureFidelity (prodState ψ₁ ψ₂) (ρ₁ ⊗ₖ ρ₂) = pureFidelity ψ₁ ρ₁ * pureFidelity ψ₂ ρ₂ := by
  have hprod : pureState (prodState ψ₁ ψ₂) = pureState ψ₁ ⊗ₖ pureState ψ₂ := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [pureState_apply, prodState_apply, kroneckerMap_apply, star_mul']
    ring
  unfold pureFidelity
  rw [hprod, ← mul_kronecker_mul, trace_kronecker,
    ← ofReal_pureFidelity_of_posSemidef ψ₁ hρ₁, ← ofReal_pureFidelity_of_posSemidef ψ₂ hρ₂]
  unfold pureFidelity
  norm_cast

/-- Evaluating pure-state fidelity `pureFidelity φ (Φ.eval (pureState ψ))` expands as the sum of
squared Kraus transition amplitudes. -/
theorem pureFidelity_eval_pureState {α κ : Type*} [DecidableEq ι] [Fintype κ]
    (Φ : KrausChannel α ι κ) (φ : EuclideanSpace ℂ κ) (ψ : EuclideanSpace ℂ ι) :
    pureFidelity φ (Φ.eval (pureState ψ)) =
      ∑ j ∈ Φ.support,
        ‖∑ y : κ, star (φ.ofLp y) * ∑ x : ι, Φ.kraus j y x * ψ.ofLp x‖ ^ 2 := by
  unfold pureFidelity KrausChannel.eval
  rw [Matrix.mul_sum, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  let v : EuclideanSpace ℂ κ :=
    WithLp.toLp 2 fun y => ∑ x : ι, Φ.kraus j y x * ψ.ofLp x
  have hkj : Φ.kraus j * pureState ψ * (Φ.kraus j)ᴴ = pureState v := by
    ext y₁ y₂
    simp only [Matrix.mul_apply, pureState_apply, conjTranspose_apply, v, star_sum, star_mul',
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
    ring
  rw [hkj]
  change pureFidelity φ (pureState v) = _
  rw [pureFidelity_pureState]
  congr 1
  congr 1
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, v]
  exact Finset.sum_congr rfl fun y _ => mul_comm _ _

end PureFidelity

/-! ### 3. Approximate projective measurement transfer -/

section ApproxProjectiveMeasurement

variable {ι : Type*} [Fintype ι]

private theorem abs_re_trace_conjTranspose_mul_le (X Y : Matrix ι ι ℂ) :
    |(Xᴴ * Y).trace.re| ≤
      Real.sqrt (Xᴴ * X).trace.re * Real.sqrt (Yᴴ * Y).trace.re := by
  let x : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 fun ij => X ij.1 ij.2
  let y : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 fun ij => Y ij.1 ij.2
  have hxy : (Xᴴ * Y).trace = inner ℂ x y := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type, Pi.star_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hxx : Real.sqrt (Xᴴ * X).trace.re = ‖x‖ := by
    have hxtr : (Xᴴ * X).trace = inner ℂ x x := by
      simp only [Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type, Pi.star_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hxtr' : (Xᴴ * X).trace.re = ‖x‖ ^ 2 := by
      rw [hxtr, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [hxtr', Real.sqrt_sq (norm_nonneg x)]
  have hyy : Real.sqrt (Yᴴ * Y).trace.re = ‖y‖ := by
    have hytr : (Yᴴ * Y).trace = inner ℂ y y := by
      simp only [Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type, Pi.star_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hytr' : (Yᴴ * Y).trace.re = ‖y‖ ^ 2 := by
      rw [hytr, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [hytr', Real.sqrt_sq (norm_nonneg y)]
  rw [hxy, hxx, hyy]
  exact (RCLike.abs_re_le_norm (inner ℂ x y)).trans (norm_inner_le_norm x y)

/-- **Approximate projective measurement inequality**: if a pure unit state `ψ` has overlap
fidelity at least `p₁ ≥ 0` with a density matrix `ρ` and passes an orthogonal projective
measurement `E` (`E.IsHermitian`, `E * E = E`) with probability at least `p₂ ≥ 0`, then `ρ` passes
`E` with probability at least `p₁ * p₂ - 2 * √((1 - p₁) * (1 - p₂))`. -/
theorem trace_proj_mul_ge_of_pureFidelity {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    {ρ E : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hE_herm : E.IsHermitian)
    (hE_idem : E * E = E) {p₁ p₂ : ℝ} (hp₁_nn : 0 ≤ p₁) (hp₂_nn : 0 ≤ p₂)
    (hp₁ : p₁ ≤ pureFidelity ψ ρ) (hp₂ : p₂ ≤ (E * pureState ψ).trace.re) :
    p₁ * p₂ - 2 * Real.sqrt ((1 - p₁) * (1 - p₂)) ≤ (E * ρ).trace.re := by
  classical
  -- Step 1: Set up orthogonal projections `P = |ψ⟩⟨ψ|`, `Q = 1 - P`, and `R = √ρ`.
  let P := pureState ψ
  let Q : Matrix ι ι ℂ := 1 - P
  let R := CFC.sqrt ρ
  have hP_psd : P.PosSemidef := posSemidef_pureState ψ
  have hP_herm : Pᴴ = P := hP_psd.isHermitian.eq
  have hP2 : P * P = P := pureState_mul_self hψ
  have hQ_herm : Qᴴ = Q := (isHermitian_one.sub hP_psd.isHermitian).eq
  have hQ2 : Q * Q = Q := by
    dsimp only [Q]
    rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hP2]
    abel
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  have hR_herm : Rᴴ = R := hR_psd.isHermitian.eq
  have hR2 : R * R = ρ := CFC.sqrt_mul_sqrt_self _ hρ.posSemidef.nonneg
  have hE_psd : E.PosSemidef := by
    have hfac : E = Eᴴ * E := by rw [hE_herm.eq, hE_idem]
    exact hfac ▸ posSemidef_conjTranspose_mul_self E
  -- Step 2: Bound `a₁ = pureFidelity ψ ρ` and `a₂ = pureFidelity ψ E` in `[0, 1]`.
  set a₁ := pureFidelity ψ ρ
  set a₂ := pureFidelity ψ E
  have ha₁_le : a₁ ≤ 1 := pureFidelity_le_one hψ hρ
  have ha₁_nn : 0 ≤ a₁ := hp₁_nn.trans hp₁
  have ha₂_eq : (E * P).trace.re = a₂ := by
    dsimp only [a₂, P]
    unfold pureFidelity
    rw [trace_mul_comm]
  have hp₂' : p₂ ≤ a₂ := ha₂_eq ▸ hp₂
  have ha₂_nn : 0 ≤ a₂ := hp₂_nn.trans hp₂'
  have ha₂_le : a₂ ≤ 1 := by
    have hIE_idem : (1 - E) * (1 - E) = 1 - E := by
      rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hE_idem]
      abel
    have hIE_psd : (1 - E).PosSemidef := by
      have hfac : 1 - E = (1 - E)ᴴ * (1 - E) := by
        rw [(isHermitian_one.sub hE_herm).eq, hIE_idem]
      exact hfac ▸ posSemidef_conjTranspose_mul_self (1 - E)
    have hnn := pureFidelity_nonneg ψ hIE_psd
    have hsum : a₂ + pureFidelity ψ (1 - E) = 1 := by
      dsimp only [a₂]
      unfold pureFidelity
      rw [← Complex.add_re, ← trace_add, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one,
        trace_pureState, hψ, one_pow, Complex.ofReal_one, Complex.one_re]
    linarith
  -- Step 3: Decompose `E = (P + Q) * E * (P + Q)` into diagonal and off-diagonal blocks.
  have hdecomp : E = P * E * P + Q * E * Q + P * E * Q + Q * E * P := by
    have hPQ : P + Q = 1 := by dsimp only [Q]; abel
    calc
      E = (P + Q) * E * (P + Q) := by rw [hPQ, Matrix.one_mul, Matrix.mul_one]
      _ = P * E * P + Q * E * Q + P * E * Q + Q * E * P := by noncomm_ring
  have hPEP : P * E * P = (a₂ : ℂ) • P := by
    rw [pureState_mul_mul_pureState, ← ofReal_pureFidelity_of_posSemidef ψ hE_psd]
  have hterm1 : (P * E * P * ρ).trace.re = a₁ * a₂ := by
    rw [hPEP, Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    change a₂ * a₁ = a₁ * a₂
    ring
  have hQEQ_psd : (Q * E * Q).PosSemidef := by
    have hfac : Q * E * Q = (E * Q)ᴴ * (E * Q) := by
      rw [conjTranspose_mul, hQ_herm, hE_herm.eq, ← Matrix.mul_assoc, Matrix.mul_assoc Q E E,
        hE_idem]
    exact hfac ▸ posSemidef_conjTranspose_mul_self (E * Q)
  have hterm2 : 0 ≤ (Q * E * Q * ρ).trace.re :=
    (Complex.nonneg_iff.mp (hQEQ_psd.trace_mul_nonneg hρ.posSemidef)).1
  -- Step 4: Express off-diagonal terms via `X = Q * E * P * R` and `Y = Q * R`.
  let X : Matrix ι ι ℂ := Q * E * P * R
  let Y : Matrix ι ι ℂ := Q * R
  have hXY : (Xᴴ * Y).trace = (P * E * Q * ρ).trace := by
    dsimp only [X, Y]
    simp only [conjTranspose_mul, hR_herm, hP_herm, hE_herm.eq, hQ_herm, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q Q R, hQ2, trace_mul_comm R]
    simp only [Matrix.mul_assoc, hR2]
  have hcross2 : (Q * E * P * ρ).trace.re = (P * E * Q * ρ).trace.re := by
    calc
      (Q * E * P * ρ).trace.re = (star (Q * E * P * ρ).trace).re := (Complex.conj_re _).symm
      _ = (Q * E * P * ρ)ᴴ.trace.re := by rw [trace_conjTranspose]
      _ = (ρ * P * E * Q).trace.re := by
        simp only [conjTranspose_mul, hρ.posSemidef.isHermitian.eq, hP_herm, hE_herm.eq, hQ_herm,
          Matrix.mul_assoc]
      _ = (P * E * Q * ρ).trace.re := by
        rw [Matrix.mul_assoc ρ, Matrix.mul_assoc ρ, trace_mul_comm ρ]
  have hXX : (Xᴴ * X).trace.re = a₁ * a₂ * (1 - a₂) := by
    have hmid : P * E * Q * E * P = ((a₂ * (1 - a₂) : ℝ) : ℂ) • P := by
      dsimp only [Q]
      have hsub : P * E * (1 - P) * E * P = P * (E * E) * P - (P * E * P) * (P * E * P) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one]
        congr 1
        · simp only [Matrix.mul_assoc]
        · calc
            P * E * P * E * P = P * E * (P * P) * E * P := by rw [hP2]
            _ = (P * E * P) * (P * E * P) := by simp only [Matrix.mul_assoc]
      rw [hsub, hE_idem, hPEP, smul_mul_smul_comm, hP2, ← sub_smul]
      congr 1
      push_cast
      ring
    have htr : (Xᴴ * X).trace = (P * E * Q * E * P * ρ).trace := by
      dsimp only [X]
      simp only [conjTranspose_mul, hR_herm, hP_herm, hE_herm.eq, hQ_herm, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q Q, hQ2, trace_mul_comm R]
      simp only [Matrix.mul_assoc, hR2]
    rw [htr, hmid, Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    change a₂ * (1 - a₂) * a₁ = a₁ * a₂ * (1 - a₂)
    ring
  have hYY : (Yᴴ * Y).trace.re = 1 - a₁ := by
    have htr : (Yᴴ * Y).trace = (Q * ρ).trace := by
      dsimp only [Y]
      rw [conjTranspose_mul, hR_herm, hQ_herm, Matrix.mul_assoc, ← Matrix.mul_assoc Q Q R, hQ2,
        trace_mul_comm R, Matrix.mul_assoc, hR2]
    rw [htr]
    dsimp only [Q]
    rw [sub_mul, Matrix.one_mul, trace_sub, hρ.trace_eq_one, Complex.sub_re, Complex.one_re]
    rfl
  -- Step 5: Combine Hilbert–Schmidt Cauchy–Schwarz with monotonicity in `p₁ ≤ a₁` and `p₂ ≤ a₂`.
  have hcs := abs_re_trace_conjTranspose_mul_le X Y
  rw [hXY, hXX, hYY] at hcs
  have hprod_le : a₁ * a₂ * (1 - a₂) ≤ 1 - a₂ :=
    mul_le_of_le_one_left (by linarith) (by nlinarith)
  have hsqrt_le : Real.sqrt (a₁ * a₂ * (1 - a₂)) * Real.sqrt (1 - a₁) ≤
      Real.sqrt ((1 - p₁) * (1 - p₂)) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ a₁ * a₂ * (1 - a₂))]
    refine Real.sqrt_le_sqrt ?_
    calc
      a₁ * a₂ * (1 - a₂) * (1 - a₁) ≤ (1 - a₂) * (1 - a₁) :=
        mul_le_mul_of_nonneg_right hprod_le (by linarith)
      _ = (1 - a₁) * (1 - a₂) := mul_comm _ _
      _ ≤ (1 - p₁) * (1 - p₂) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hre_ge : -Real.sqrt ((1 - p₁) * (1 - p₂)) ≤ (P * E * Q * ρ).trace.re := by
    have := neg_abs_le (P * E * Q * ρ).trace.re
    linarith
  have htot : (E * ρ).trace.re = (P * E * P * ρ).trace.re + (Q * E * Q * ρ).trace.re +
      2 * (P * E * Q * ρ).trace.re := by
    conv_lhs => rw [hdecomp]
    simp only [Matrix.add_mul, trace_add, Complex.add_re, hcross2]
    ring
  have hp12_le : p₁ * p₂ ≤ a₁ * a₂ := mul_le_mul hp₁ hp₂' hp₂_nn ha₁_nn
  linarith

end ApproxProjectiveMeasurement

/-! ### 4. Telegraphing protocols, quantitative reductions, and Yuen–Werner equivalence -/

section Telegraphing

/-- An entanglement-free measure-and-prepare (telegraphing) protocol on `ℂ^ι` with finite
classical message alphabet `M`: a POVM `send` producing a classical message `m : M`, followed by
preparation of a density matrix `receive m` on `ℂ^ι`. -/
@[ext]
structure TelegraphProtocol (M ι : Type*) [Fintype M] [Fintype ι] [DecidableEq ι] where
  /-- The sender's POVM measurement producing a classical message `m : M`. -/
  send : POVM M ι
  /-- The receiver's prepared mixed state on message `m : M`. -/
  receive : M → Matrix ι ι ℂ
  /-- Every prepared state `receive m` is a valid density matrix. -/
  isDensityMatrix_receive : ∀ m, IsDensityMatrix (receive m)

namespace TelegraphProtocol

section ProtocolOps

variable {M ι : Type*} [Fintype M] [Fintype ι] [DecidableEq ι]

/-- The mixed output state `∑ m, P.send.densityProb ρ m • P.receive m` of a telegraphing protocol
`P` on input matrix `ρ`. -/
noncomputable def outputState (P : TelegraphProtocol M ι) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ m : M, ((P.send.densityProb ρ m : ℝ) : ℂ) • P.receive m

/-- A telegraphing protocol maps density matrices to density matrices. -/
theorem isDensityMatrix_outputState (P : TelegraphProtocol M ι) {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) : IsDensityMatrix (P.outputState ρ) := by
  refine ⟨posSemidef_sum univ fun m _ => ?_, ?_⟩
  · exact (P.isDensityMatrix_receive m).posSemidef.smul
      (Complex.nonneg_iff.mpr ⟨P.send.densityProb_nonneg hρ.posSemidef m, by simp⟩)
  · unfold outputState
    rw [trace_sum]
    calc
      (∑ m : M, (((P.send.densityProb ρ m : ℝ) : ℂ) • P.receive m).trace) =
          ∑ m : M, ((P.send.densityProb ρ m : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [trace_smul, (P.isDensityMatrix_receive m).trace_eq_one, smul_eq_mul, mul_one]
      _ = ((∑ m : M, P.send.densityProb ρ m : ℝ) : ℂ) := by push_cast; rfl
      _ = 1 := by rw [P.send.sum_densityProb, hρ.trace_eq_one, Complex.one_re, Complex.ofReal_one]

/-- Running the sender's measurement once and preparing two independent copies
`receive m ⊗ₖ receive m` of the receiver's state defines a genuine CPTP `KrausChannel` from
`ℂ^ι` to `ℂ^{ι × ι}`. -/
noncomputable def toCloneChannel (P : TelegraphProtocol M ι) :
    KrausChannel (M × (ι × ι) × ι) ι (ι × ι) where
  support := univ
  kraus mpq r i :=
    CFC.sqrt (P.receive mpq.1 ⊗ₖ P.receive mpq.1) r mpq.2.1 *
      CFC.sqrt (P.send.effect mpq.1) mpq.2.2 i
  sum_conjTranspose_mul := by
    ext i₁ i₂
    rw [Matrix.sum_apply, Fintype.sum_prod_type]
    have hinner (m : M) :
        (∑ pq : (ι × ι) × ι,
          ((Matrix.of fun r i =>
            CFC.sqrt (P.receive m ⊗ₖ P.receive m) r pq.1 *
              CFC.sqrt (P.send.effect m) pq.2 i)ᴴ *
          Matrix.of fun r i =>
            CFC.sqrt (P.receive m ⊗ₖ P.receive m) r pq.1 *
              CFC.sqrt (P.send.effect m) pq.2 i) i₁ i₂) =
          P.send.effect m i₁ i₂ := by
      have hkr_psd : (P.receive m ⊗ₖ P.receive m).PosSemidef := by
        let Q := CFC.sqrt (P.receive m)
        have hQ : Qᴴ = Q :=
          (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
        have hfac : (Q ⊗ₖ Q)ᴴ * (Q ⊗ₖ Q) = P.receive m ⊗ₖ P.receive m := by
          rw [conjTranspose_kronecker, hQ, ← mul_kronecker_mul,
            CFC.sqrt_mul_sqrt_self _ (P.isDensityMatrix_receive m).posSemidef.nonneg]
        exact hfac ▸ posSemidef_conjTranspose_mul_self (Q ⊗ₖ Q)
      let S := CFC.sqrt (P.receive m ⊗ₖ P.receive m)
      let R := CFC.sqrt (P.send.effect m)
      have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
      have hS_herm : Sᴴ = S := hS_psd.isHermitian.eq
      have hS2 : S * S = P.receive m ⊗ₖ P.receive m :=
        CFC.sqrt_mul_sqrt_self _ hkr_psd.nonneg
      have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
      have hR_herm : Rᴴ = R := hR_psd.isHermitian.eq
      have hR2 : R * R = P.send.effect m := CFC.sqrt_mul_sqrt_self _ (P.send.posSemidef m).nonneg
      have hStr : (Sᴴ * S).trace = 1 := by
        rw [hS_herm, hS2, trace_kronecker, (P.isDensityMatrix_receive m).trace_eq_one, mul_one]
      rw [Fintype.sum_prod_type]
      change (∑ p : ι × ι, ∑ q : ι, ∑ r : ι × ι,
        star (S r p * R q i₁) * (S r p * R q i₂)) = P.send.effect m i₁ i₂
      have hfactor : (∑ p : ι × ι, ∑ q : ι, ∑ r : ι × ι,
          star (S r p * R q i₁) * (S r p * R q i₂)) =
          (∑ p : ι × ι, ∑ r : ι × ι, star (S r p) * S r p) *
            (∑ q : ι, star (R q i₁) * R q i₂) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [star_mul']
        ring
      rw [hfactor]
      have hSp : (∑ p : ι × ι, ∑ r : ι × ι, star (S r p) * S r p) = (Sᴴ * S).trace := by
        rfl
      have hRq : (∑ q : ι, star (R q i₁) * R q i₂) = (Rᴴ * R) i₁ i₂ := rfl
      rw [hSp, hStr, one_mul, hRq, hR_herm, hR2]
    calc
      (∑ m : M, ∑ pq : (ι × ι) × ι, _) = ∑ m : M, P.send.effect m i₁ i₂ :=
        Finset.sum_congr rfl fun m _ => hinner m
      _ = (∑ m : M, P.send.effect m) i₁ i₂ := (Matrix.sum_apply _ _ _ _).symm
      _ = (1 : Matrix ι ι ℂ) i₁ i₂ := by rw [P.send.sum_effect]

/-- On any positive semidefinite matrix `ρ`, `P.toCloneChannel.eval ρ` equals the
measure-and-prepare two-copy mixture `∑ m,
  P.send.densityProb ρ m • (P.receive m ⊗ₖ P.receive m)`. -/
theorem eval_toCloneChannel (P : TelegraphProtocol M ι) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    P.toCloneChannel.eval ρ =
      ∑ m : M, ((P.send.densityProb ρ m : ℝ) : ℂ) • (P.receive m ⊗ₖ P.receive m) := by
  ext r₁ r₂
  unfold KrausChannel.eval toCloneChannel
  rw [Matrix.sum_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hkr_psd : (P.receive m ⊗ₖ P.receive m).PosSemidef := by
    let Q := CFC.sqrt (P.receive m)
    have hQ : Qᴴ = Q :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
    have hfac : (Q ⊗ₖ Q)ᴴ * (Q ⊗ₖ Q) = P.receive m ⊗ₖ P.receive m := by
      rw [conjTranspose_kronecker, hQ, ← mul_kronecker_mul,
        CFC.sqrt_mul_sqrt_self _ (P.isDensityMatrix_receive m).posSemidef.nonneg]
    exact hfac ▸ posSemidef_conjTranspose_mul_self (Q ⊗ₖ Q)
  let S := CFC.sqrt (P.receive m ⊗ₖ P.receive m)
  let R := CFC.sqrt (P.send.effect m)
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hS_herm : Sᴴ = S := hS_psd.isHermitian.eq
  have hS2 : S * S = P.receive m ⊗ₖ P.receive m :=
    CFC.sqrt_mul_sqrt_self _ hkr_psd.nonneg
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hR_herm : Rᴴ = R := hR_psd.isHermitian.eq
  have hR2 : R * R = P.send.effect m := CFC.sqrt_mul_sqrt_self _ (P.send.posSemidef m).nonneg
  rw [Fintype.sum_prod_type]
  change (∑ p : ι × ι, ∑ q : ι, ∑ i₂ : ι, (∑ i₁ : ι, (S r₁ p * R q i₁) * ρ i₁ i₂) *
    star (S r₂ p * R q i₂)) =
    (((P.send.densityProb ρ m : ℝ) : ℂ) • (P.receive m ⊗ₖ P.receive m)) r₁ r₂
  have hfactor : (∑ p : ι × ι, ∑ q : ι, ∑ i₂ : ι, (∑ i₁ : ι, (S r₁ p * R q i₁) * ρ i₁ i₂) *
      star (S r₂ p * R q i₂)) =
      (∑ q : ι, ∑ i₂ : ι, ∑ i₁ : ι, R q i₁ * ρ i₁ i₂ * star (R q i₂)) *
        (∑ p : ι × ι, S r₁ p * star (S r₂ p)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₂ _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    simp only [star_mul']
    ring
  rw [hfactor]
  have hSp : (∑ p : ι × ι, S r₁ p * star (S r₂ p)) = (P.receive m ⊗ₖ P.receive m) r₁ r₂ := by
    change (S * Sᴴ) r₁ r₂ = _
    rw [hS_herm, hS2]
  have hRq : (∑ q : ι, ∑ i₂ : ι, ∑ i₁ : ι, R q i₁ * ρ i₁ i₂ * star (R q i₂)) =
      (P.send.effect m * ρ).trace := by
    have h1 : (∑ q : ι, ∑ i₂ : ι, ∑ i₁ : ι, R q i₁ * ρ i₁ i₂ * star (R q i₂)) =
        (R * ρ * Rᴴ).trace := by
      simp only [Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i₂ _ => ?_
      rw [Finset.sum_mul]
    rw [h1, hR_herm, trace_mul_comm, ← Matrix.mul_assoc, hR2]
  have hprob : ((P.send.densityProb ρ m : ℝ) : ℂ) = (P.send.effect m * ρ).trace := by
    have hnn := Complex.nonneg_iff.mp ((P.send.posSemidef m).trace_mul_nonneg hρ)
    exact Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im]; exact hnn.2)
  rw [hSp, hRq, ← hprob, Matrix.smul_apply, smul_eq_mul]

end ProtocolOps

end TelegraphProtocol

section QuantitativeAndEquivalence

variable {α M I ι : Type*} [Fintype M] [Fintype ι] [DecidableEq ι]

/-- Two-copy pure-state cloning fidelity `⟨ψ ⊗ ψ | Φ(|ψ⟩⟨ψ|) | ψ ⊗ ψ⟩` of a CPTP channel `Φ`. -/
noncomputable def cloneFidelity (Φ : KrausChannel α ι (ι × ι)) (ψ : EuclideanSpace ℂ ι) : ℝ :=
  pureFidelity (prodState ψ ψ) (Φ.eval (pureState ψ))

/-- Two-copy cloning fidelity equals `pureFidelity (prodState ψ ψ) (Φ.eval (pureState ψ))`. -/
theorem cloneFidelity_eq_pureFidelity (Φ : KrausChannel α ι (ι × ι)) (ψ : EuclideanSpace ℂ ι) :
    cloneFidelity Φ ψ = pureFidelity (prodState ψ ψ) (Φ.eval (pureState ψ)) := by
  rfl

/-- Pure-state telegraphing fidelity `⟨ψ | P.outputState(|ψ⟩⟨ψ|) | ψ⟩` of a protocol `P`. -/
noncomputable def telegraphFidelity (P : TelegraphProtocol M ι) (ψ : EuclideanSpace ℂ ι) : ℝ :=
  pureFidelity ψ (P.outputState (pureState ψ))

/-- The telegraphing fidelity expands as the expected overlap fidelity over the sender's POVM
outcomes. -/
theorem telegraphFidelity_eq_sum (P : TelegraphProtocol M ι) (ψ : EuclideanSpace ℂ ι) :
    telegraphFidelity P ψ = ∑ m : M, P.send.prob ψ m * pureFidelity ψ (P.receive m) := by
  unfold telegraphFidelity TelegraphProtocol.outputState pureFidelity
  rw [Matrix.mul_sum, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.mul_smul, trace_smul, P.send.densityProb_pureState, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- **Quantitative telegraphing-to-cloning bound (square form)**: on any unit state `ψ`, running the
receiver twice independently achieves two-copy cloning fidelity at least
`(telegraphFidelity P ψ)²`. -/
theorem telegraph_sq_le_cloneFidelity (P : TelegraphProtocol M ι) {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) : (telegraphFidelity P ψ) ^ 2 ≤ cloneFidelity P.toCloneChannel ψ := by
  have hclone : cloneFidelity P.toCloneChannel ψ =
      ∑ m : M, P.send.prob ψ m * (pureFidelity ψ (P.receive m)) ^ 2 := by
    unfold cloneFidelity
    rw [P.eval_toCloneChannel (posSemidef_pureState ψ)]
    unfold pureFidelity
    rw [Matrix.mul_sum, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Matrix.mul_smul, trace_smul, P.send.densityProb_pureState, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    change pureFidelity (prodState ψ ψ) (P.receive m ⊗ₖ P.receive m) = _
    rw [pureFidelity_kronecker ψ ψ (P.isDensityMatrix_receive m).posSemidef
      (P.isDensityMatrix_receive m).posSemidef, sq]
    rfl
  rw [telegraphFidelity_eq_sum, hclone]
  let a : M → ℝ := fun m => Real.sqrt (P.send.prob ψ m)
  let b : M → ℝ := fun m => Real.sqrt (P.send.prob ψ m) * pureFidelity ψ (P.receive m)
  have hsum_ab : (∑ m : M, P.send.prob ψ m * pureFidelity ψ (P.receive m)) =
    ∑ m : M, a m * b m := by
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [a, b]
    rw [← mul_assoc, Real.mul_self_sqrt (P.send.prob_nonneg ψ m)]
  have hsum_a2 : ∑ m : M, a m ^ 2 = 1 := by
    calc
      (∑ m : M, a m ^ 2) = ∑ m : M, P.send.prob ψ m :=
        Finset.sum_congr rfl fun m _ => Real.sq_sqrt (P.send.prob_nonneg ψ m)
      _ = 1 := by rw [P.send.sum_prob, hψ, one_pow]
  have hsum_b2 : (∑ m : M, b m ^ 2) =
      ∑ m : M, P.send.prob ψ m * (pureFidelity ψ (P.receive m)) ^ 2 := by
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [b]
    rw [mul_pow, Real.sq_sqrt (P.send.prob_nonneg ψ m)]
  rw [hsum_ab, ← hsum_b2, ← one_mul (∑ m : M, b m ^ 2), ← hsum_a2]
  exact Finset.sum_mul_sq_le_sq_mul_sq univ a b

/-- **Quantitative telegraphing-to-cloning bound (`(4/27) η³` form)**: if a protocol telegraphs a
unit state `ψ` with fidelity at least `η ≥ 0`, its induced two-copy channel clones `ψ` with
fidelity at least `(4 / 27) * η ^ 3`. -/
theorem four_div_twenty_seven_mul_pow_three_le_cloneFidelity (P : TelegraphProtocol M ι)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) {η : ℝ} (hη_nn : 0 ≤ η)
    (hη : η ≤ telegraphFidelity P ψ) :
    (4 / 27 : ℝ) * η ^ 3 ≤ cloneFidelity P.toCloneChannel ψ := by
  have hle1 : η ≤ 1 := hη.trans (pureFidelity_le_one hψ
    (P.isDensityMatrix_outputState (isDensityMatrix_pureState hψ)))
  have hpoly : (4 / 27 : ℝ) * η ^ 3 ≤ η ^ 2 := by
    have : (0 : ℝ) ≤ η ^ 2 * (1 - (4 / 27 : ℝ) * η) :=
      mul_nonneg (sq_nonneg η) (by linarith)
    linarith
  exact hpoly.trans ((pow_le_pow_left₀ hη_nn hη 2).trans (telegraph_sq_le_cloneFidelity P hψ))

/-- **Telegraphing implies classical-advice preparation**: for any unit state `ψ` and telegraphing
protocol `P`, there exists a classical message `m : M` whose prepared state `P.receive m` achieves
overlap fidelity at least `telegraphFidelity P ψ`. -/
theorem exists_message_pureFidelity_ge_of_telegraphFidelity (P : TelegraphProtocol M ι)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    ∃ m : M, telegraphFidelity P ψ ≤ pureFidelity ψ (P.receive m) := by
  by_contra! hlt
  have hsum_prob : ∑ m : M, P.send.prob ψ m = 1 := by rw [P.send.sum_prob, hψ, one_pow]
  have hne : (univ : Finset M).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum_prob
    norm_num at hsum_prob
  obtain ⟨m₀, _, hm₀⟩ := exists_max_image univ (fun m => pureFidelity ψ (P.receive m)) hne
  have hmax : telegraphFidelity P ψ ≤ pureFidelity ψ (P.receive m₀) := by
    rw [telegraphFidelity_eq_sum]
    calc
      (∑ m : M, P.send.prob ψ m * pureFidelity ψ (P.receive m)) ≤
          ∑ m : M, P.send.prob ψ m * pureFidelity ψ (P.receive m₀) :=
        Finset.sum_le_sum fun m hm =>
          mul_le_mul_of_nonneg_left (hm₀ m hm) (P.send.prob_nonneg ψ m)
      _ = (∑ m : M, P.send.prob ψ m) * pureFidelity ψ (P.receive m₀) := (Finset.sum_mul ..).symm
      _ = pureFidelity ψ (P.receive m₀) := by rw [hsum_prob, one_mul]
  exact (hlt m₀).not_ge hmax

/-- A family of states `{ψ i}_{i : I}` in `ℂ^ι` is **ray-orthogonal** (orthogonal with duplication)
if every pair of states has squared inner product `0` or `1`. -/
def IsRayOrthogonalFamily (ψ : I → EuclideanSpace ℂ ι) : Prop :=
  ∀ i j : I, ‖inner ℂ (ψ i) (ψ j)‖ ^ 2 = 0 ∨ ‖inner ℂ (ψ i) (ψ j)‖ ^ 2 = 1

private theorem exists_perfect_telegraph_of_isRayOrthogonalFamily {ψ : I → EuclideanSpace ℂ ι}
    (hψ : ∀ i, ‖ψ i‖ = 1) (horth : IsRayOrthogonalFamily ψ) :
    ∃ P : TelegraphProtocol ι ι, ∀ i, telegraphFidelity P (ψ i) = 1 := by
  classical
  let E := EuclideanSpace ℂ ι
  let Good (k : ℕ) : Prop :=
    ∃ s : Finset E, (↑s : Set E) ⊆ Set.range ψ ∧ Orthonormal ℂ ((↑) : ↥s → E) ∧ s.card = k
  have hGood_zero : Good 0 :=
    ⟨∅, by simp, ⟨(fun ⟨_, hx⟩ => nomatch hx), (fun ⟨_, hx⟩ => nomatch hx)⟩, rfl⟩
  have hGood_le {k : ℕ} (hk : Good k) : k ≤ Fintype.card ι := by
    obtain ⟨s, _, hs_orth, rfl⟩ := hk
    have hcard := hs_orth.linearIndependent.fintype_card_le_finrank
    rwa [Fintype.card_coe, finrank_euclideanSpace] at hcard
  let kMax := Nat.findGreatest Good (Fintype.card ι)
  have hkMax : Good kMax := Nat.findGreatest_spec (Nat.zero_le _) hGood_zero
  obtain ⟨s₀, hs₀_sub, hs₀_orth, hs₀_card⟩ := hkMax
  have hspan : ∀ i : I, ∃ w ∈ s₀, ‖inner ℂ w (ψ i)‖ ^ 2 = 1 := by
    intro i
    by_contra! hall
    have hall0 : ∀ w ∈ s₀, inner ℂ w (ψ i) = 0 := by
      intro w hw
      obtain ⟨j, rfl⟩ := hs₀_sub hw
      rcases horth j i with h0 | h1
      · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
      · exact absurd h1 (hall (ψ j) hw)
    have hnotmem : ψ i ∉ s₀ := by
      intro hmem
      have hself := hall0 (ψ i) hmem
      rw [inner_self_eq_norm_sq_to_K, hψ i] at hself
      norm_num at hself
    let s₁ := insert (ψ i) s₀
    have hs₁_sub : (↑s₁ : Set E) ⊆ Set.range ψ := by
      rw [Finset.coe_insert]
      exact Set.insert_subset ⟨i, rfl⟩ hs₀_sub
    have hs₁_orth : Orthonormal ℂ ((↑) : ↥s₁ → E) := by
      refine ⟨fun ⟨u, hu⟩ => ?_, fun ⟨u, hu⟩ ⟨v, hv⟩ huv => ?_⟩
      · rcases Finset.mem_insert.mp hu with rfl | hu₀
        · exact hψ i
        · exact hs₀_orth.1 ⟨u, hu₀⟩
      · have hne : u ≠ v := fun h => huv (Subtype.ext h)
        rcases Finset.mem_insert.mp hu with rfl | hu₀ <;>
          rcases Finset.mem_insert.mp hv with rfl | hv₀
        · exact absurd rfl hne
        · dsimp only
          rw [← inner_conj_symm, hall0 v hv₀, map_zero]
        · exact hall0 u hu₀
        · dsimp only
          exact @hs₀_orth.2 ⟨u, hu₀⟩ ⟨v, hv₀⟩ (fun h => hne (congrArg Subtype.val h))
    have hs₁_good : Good (kMax + 1) :=
      ⟨s₁, hs₁_sub, hs₁_orth, by rw [Finset.card_insert_of_notMem hnotmem, hs₀_card]⟩
    have hgt := Nat.le_findGreatest (hGood_le hs₁_good) hs₁_good
    omega
  obtain ⟨u, b₀, hs₀u, hb₀_coe⟩ := hs₀_orth.exists_orthonormalBasis_extension
  have hcard_u : Fintype.card u = Fintype.card ι := by
    have := (Module.finrank_eq_card_basis b₀.toBasis).symm
    rwa [finrank_euclideanSpace] at this
  let e : ↥u ≃ ι := Fintype.equivOfCardEq hcard_u
  let b : OrthonormalBasis ι ℂ E := b₀.reindex e
  have hb_sum : ∑ m : ι, pureState (b m) = 1 := by
    ext p q
    rw [Matrix.sum_apply, Matrix.one_apply]
    have hcomp := b.sum_inner_mul_inner (ket p) (ket q)
    have hket_left (r : ι) (x : E) : inner ℂ (ket r) x = x.ofLp r := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp [ket_apply]
    have hterm (m : ι) :
        inner ℂ (ket p) (b m) * inner ℂ (b m) (ket q) = pureState (b m) p q := by
      have h1 : inner ℂ (ket p) (b m) = (b m).ofLp p := hket_left p (b m)
      have h2 : inner ℂ (b m) (ket q) = star ((b m).ofLp q) := by
        rw [← inner_conj_symm, hket_left q (b m)]
        rfl
      rw [h1, h2, pureState_apply]
    simp_rw [hterm] at hcomp
    rw [hcomp, hket_left p (ket q), ket_apply]
  let M_povm : POVM ι ι :=
    { effect := fun m => pureState (b m)
      posSemidef := fun m => posSemidef_pureState (b m)
      sum_effect := hb_sum }
  let P : TelegraphProtocol ι ι :=
    { send := M_povm
      receive := fun m => pureState (b m)
      isDensityMatrix_receive := fun m => isDensityMatrix_pureState (b.orthonormal.1 m) }
  refine ⟨P, fun i => ?_⟩
  obtain ⟨w, hw_mem, hw_inner⟩ := hspan i
  let m₀ : ι := e ⟨w, hs₀u hw_mem⟩
  have hbm₀ : b m₀ = w := by
    simp only [b, m₀, OrthonormalBasis.reindex_apply, Equiv.symm_apply_apply]
    exact congrFun hb₀_coe ⟨w, hs₀u hw_mem⟩
  have hbm₀_eq_pure : pureState (ψ i) = pureState (b m₀) := by
    apply (pureFidelity_eq_one_iff (b.orthonormal.1 m₀) (isDensityMatrix_pureState (hψ i))).mp
    rw [pureFidelity_pureState, hbm₀]
    exact hw_inner
  have hle1 : telegraphFidelity P (ψ i) ≤ 1 :=
    pureFidelity_le_one (hψ i) (P.isDensityMatrix_outputState (isDensityMatrix_pureState (hψ i)))
  have hge1 : 1 ≤ telegraphFidelity P (ψ i) := by
    rw [telegraphFidelity_eq_sum]
    have hsingle : P.send.prob (ψ i) m₀ * pureFidelity (ψ i) (P.receive m₀) ≤
        ∑ m : ι, P.send.prob (ψ i) m * pureFidelity (ψ i) (P.receive m) :=
      Finset.single_le_sum
        (fun m _ => mul_nonneg (P.send.prob_nonneg (ψ i) m)
          (pureFidelity_nonneg (ψ i) (P.isDensityMatrix_receive m).posSemidef))
        (Finset.mem_univ m₀)
    have hp0 : P.send.prob (ψ i) m₀ = 1 := by
      rw [← P.send.densityProb_pureState]
      change (pureState (b m₀) * pureState (ψ i)).trace.re = 1
      rw [hbm₀_eq_pure]
      exact pureFidelity_self (b.orthonormal.1 m₀)
    have hf0 : pureFidelity (ψ i) (P.receive m₀) = 1 := by
      change pureFidelity (ψ i) (pureState (b m₀)) = 1
      rw [← hbm₀_eq_pure]
      exact pureFidelity_self (hψ i)
    linarith [show P.send.prob (ψ i) m₀ * pureFidelity (ψ i) (P.receive m₀) = 1 by
      rw [hp0, hf0, mul_one]]
  linarith

/-- Any pure-state family of unit vectors in `ℂ^ι` that is perfectly cloned by a CPTP Kraus channel
`Φ` is ray-orthogonal. -/
theorem isRayOrthogonalFamily_of_perfect_clone {ψ : I → EuclideanSpace ℂ ι}
    (hψ : ∀ i, ‖ψ i‖ = 1) {Φ : KrausChannel α ι (ι × ι)} (hΦ : ∀ i, cloneFidelity Φ (ψ i) = 1) :
    IsRayOrthogonalFamily ψ := by
  intro i j
  have heq_clone (k : I) :
      Φ.eval (pureState (ψ k)) = pureState (ψ k) ⊗ₖ pureState (ψ k) := by
    have hprod_norm : ‖prodState (ψ k) (ψ k)‖ = 1 := by
      rw [norm_prodState, hψ k, mul_one]
    have hdm := Φ.isDensityMatrix_eval (isDensityMatrix_pureState (hψ k))
    have heq := (pureFidelity_eq_one_iff hprod_norm hdm).mp (hΦ k)
    rw [heq]
    ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    simp only [pureState_apply, prodState_apply, kroneckerMap_apply, star_mul']
    ring
  rcases mul_eq_zero_or_eq_of_kraus_clone Φ.support Φ.kraus Φ.sum_conjTranspose_mul
    (isDensityMatrix_pureState (hψ i)) (isDensityMatrix_pureState (hψ j))
    (heq_clone i) (heq_clone j) with h0 | heq
  · left
    rw [← pureFidelity_pureState]
    unfold pureFidelity
    rw [h0, trace_zero, Complex.zero_re]
  · right
    rw [← pureFidelity_pureState, ← heq]
    exact pureFidelity_self (hψ i)

/-- Any pure-state family of unit vectors in `ℂ^ι` that is perfectly telegraphed by a
measure-and-prepare protocol `P` is ray-orthogonal. -/
theorem isRayOrthogonalFamily_of_perfect_telegraph {ψ : I → EuclideanSpace ℂ ι}
    (hψ : ∀ i, ‖ψ i‖ = 1) {P : TelegraphProtocol M ι}
    (hP : ∀ i, telegraphFidelity P (ψ i) = 1) : IsRayOrthogonalFamily ψ := by
  refine isRayOrthogonalFamily_of_perfect_clone hψ (Φ := P.toCloneChannel) fun i => ?_
  have hle1 : cloneFidelity P.toCloneChannel (ψ i) ≤ 1 := by
    have hprod_norm : ‖prodState (ψ i) (ψ i)‖ = 1 := by rw [norm_prodState, hψ i, mul_one]
    exact pureFidelity_le_one hprod_norm
      (P.toCloneChannel.isDensityMatrix_eval (isDensityMatrix_pureState (hψ i)))
  have hge1 := telegraph_sq_le_cloneFidelity P (hψ i)
  rw [hP i, one_pow] at hge1
  linarith

/-- **Yuen's No-Cloning Characterization**: a family of unit states `{ψ i}_{i : I}` in `ℂ^ι` can be
perfectly cloned by a CPTP Kraus channel if and only if it is ray-orthogonal. -/
theorem perfect_clone_iff_isRayOrthogonalFamily {ψ : I → EuclideanSpace ℂ ι}
    (hψ : ∀ i, ‖ψ i‖ = 1) :
    (∃ Φ : KrausChannel (ι × (ι × ι) × ι) ι (ι × ι), ∀ i, cloneFidelity Φ (ψ i) = 1) ↔
      IsRayOrthogonalFamily ψ := by
  refine ⟨fun ⟨Φ, hΦ⟩ => isRayOrthogonalFamily_of_perfect_clone hψ hΦ, fun horth => ?_⟩
  obtain ⟨P, hP⟩ := exists_perfect_telegraph_of_isRayOrthogonalFamily hψ horth
  refine ⟨P.toCloneChannel, fun i => ?_⟩
  have hle1 : cloneFidelity P.toCloneChannel (ψ i) ≤ 1 := by
    have hprod_norm : ‖prodState (ψ i) (ψ i)‖ = 1 := by rw [norm_prodState, hψ i, mul_one]
    exact pureFidelity_le_one hprod_norm
      (P.toCloneChannel.isDensityMatrix_eval (isDensityMatrix_pureState (hψ i)))
  have hge1 : 1 ≤ cloneFidelity P.toCloneChannel (ψ i) := by
    have h := telegraph_sq_le_cloneFidelity P (hψ i)
    rw [hP i, one_pow] at h
    exact h
  linarith

/-- **Werner's No-Telegraphing Characterization**: a family of unit states `{ψ i}_{i : I}` in `ℂ^ι`
can be perfectly telegraphed by a measure-and-prepare protocol if and only if it is
ray-orthogonal. -/
theorem perfect_telegraph_iff_isRayOrthogonalFamily {ψ : I → EuclideanSpace ℂ ι}
    (hψ : ∀ i, ‖ψ i‖ = 1) :
    (∃ P : TelegraphProtocol ι ι, ∀ i, telegraphFidelity P (ψ i) = 1) ↔
      IsRayOrthogonalFamily ψ := by
  exact ⟨fun ⟨_, hP⟩ => isRayOrthogonalFamily_of_perfect_telegraph hψ hP,
    exists_perfect_telegraph_of_isRayOrthogonalFamily hψ⟩

/-- **Equivalence of Perfect Telegraphing and Perfect Cloning**: a family of unit states in `ℂ^ι`
can be perfectly telegraphed if and only if it can be perfectly cloned. -/
theorem perfect_telegraph_iff_perfect_clone {ψ : I → EuclideanSpace ℂ ι}
    (hψ : ∀ i, ‖ψ i‖ = 1) :
    (∃ P : TelegraphProtocol ι ι, ∀ i, telegraphFidelity P (ψ i) = 1) ↔
      (∃ Φ : KrausChannel (ι × (ι × ι) × ι) ι (ι × ι), ∀ i, cloneFidelity Φ (ψ i) = 1) := by
  exact (perfect_telegraph_iff_isRayOrthogonalFamily hψ).trans
    (perfect_clone_iff_isRayOrthogonalFamily hψ).symm

end QuantitativeAndEquivalence

end Telegraphing

-- Non-vacuity check on `Bool` (`ℂ^2`): computational basis states are perfectly telegraphable.
example : ∃ P : TelegraphProtocol Bool Bool,
    ∀ b : Bool, telegraphFidelity P (ket b) = 1 := by
  refine (perfect_telegraph_iff_isRayOrthogonalFamily (fun b => norm_ket b)).mpr fun i j => ?_
  by_cases h : i = j
  · subst h
    right
    rw [inner_self_eq_norm_sq_to_K, norm_ket]
    norm_num
  · left
    have h0 : inner ℂ (ket i) (ket j) = 0 := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ket_apply, h]
    rw [h0, norm_zero, zero_pow two_ne_zero]

end PaperLib.Computability.Quantum
