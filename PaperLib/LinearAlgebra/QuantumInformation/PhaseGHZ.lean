/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.QuantumEntropy.Fidelity
public import PaperLib.InformationTheory.Quantum.Measurement.Basic

import TauCeti.Analysis.Matrix.Sqrt

/-!
# N-Qubit Phase-GHZ State and Stabilizer Fidelity Verification

This module formalizes the $N$-qubit phase-GHZ state $|\mathrm{GHZ}\rangle_p$, local Hadamard
basis vectors and POVMs, $Z$-parity and $X$-agreement stabilizer projectors $\Pi_Z$ and $\Pi_X$,
the stabilizer fidelity lower bound
$\mathrm{Re}\,\mathrm{Tr}(\sigma \lvert \mathrm{GHZ} \rangle_p \langle \mathrm{GHZ} \rvert_p)
\ge \mathrm{Re}\,\mathrm{Tr}(\sigma \Pi_Z) + \mathrm{Re}\,\mathrm{Tr}(\sigma \Pi_X) - 1$,
exact Uhlmann–Jozsa quantum fidelity evaluation
$F(\sigma, \lvert \mathrm{GHZ} \rangle_p \langle \mathrm{GHZ} \rvert_p) =
\mathrm{Re}\,\mathrm{Tr}(\sigma \lvert \mathrm{GHZ} \rangle_p \langle \mathrm{GHZ} \rvert_p)$,
and exact state certification under unit stabilizer passing probabilities, proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.QuantumInformation.phaseGHZVec`: normalized $N$-qubit phase-GHZ state vector on
  `Fin N → ZMod 2`.
- `PaperLib.QuantumInformation.phaseGHZState`: rank-one density matrix
  $|\mathrm{GHZ}\rangle_p\langle\mathrm{GHZ}|_p$.
- `PaperLib.QuantumInformation.hadamardVec`, `PaperLib.QuantumInformation.hadamardBasisPOVM`:
  single-qubit Hadamard basis vectors $|+_b\rangle$ and projective POVM
  $\{|+\rangle\langle+|, |-\rangle\langle-|\}$.
- `PaperLib.QuantumInformation.zParityProjector`,
  `PaperLib.QuantumInformation.xAgreeProjector`: $Z$-parity and $X$-agreement stabilizer
  projectors $\Pi_Z$ and $\Pi_X$.

## Main results

- `PaperLib.QuantumInformation.phaseGHZState_isHermitian`,
  `PaperLib.QuantumInformation.phaseGHZState_posSemidef`,
  `PaperLib.QuantumInformation.phaseGHZState_trace`,
  `PaperLib.QuantumInformation.phaseGHZState_isDensityMatrix`,
  `PaperLib.QuantumInformation.phaseGHZState_mul_self`,
  `PaperLib.QuantumInformation.phaseGHZVec_eq_hadamard`.
- `PaperLib.QuantumInformation.zParityProjector_eq_sum_piKronecker`,
  `PaperLib.QuantumInformation.xAgreeProjector_eq_sum_piKronecker`,
  `PaperLib.QuantumInformation.zParityProjector_mul_xAgreeProjector`,
  `PaperLib.QuantumInformation.xAgreeProjector_mul_zParityProjector`.
- `PaperLib.QuantumInformation.phaseGHZState_fidelity_ge_of_stabilizerTests`,
  `PaperLib.QuantumInformation.quantumFidelity_phaseGHZState`,
  `PaperLib.QuantumInformation.phaseGHZState_quantumFidelity_ge_of_stabilizerTests`,
  `PaperLib.QuantumInformation.eq_phaseGHZState_of_stabilizerTests_eq_one`,
  `PaperLib.QuantumInformation.re_trace_phaseGHZState_mul_zParityProjector`,
  `PaperLib.QuantumInformation.re_trace_phaseGHZState_mul_xAgreeProjector`.

## References

- M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, 10th anniversary
  ed., Cambridge University Press, 2010, ISBN 978-1-107-00217-3.
- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018,
  `doi:10.1017/9781316848142`, ISBN 978-1-107-18056-7.
- D. Gottesman, *Stabilizer Codes and Quantum Error Correction*, Caltech Ph.D. thesis, 1997,
  `doi:10.48550/arxiv.quant-ph/9705052`.
- R. Horodecki, P. Horodecki, M. Horodecki, and K. Horodecki, *Quantum entanglement*,
  Rev. Mod. Phys. **81** (2009), 865–942, `doi:10.1103/revmodphys.81.865`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology ComplexOrder MatrixOrder Matrix

namespace PaperLib
namespace QuantumInformation

/-! ### Phase-GHZ State and Local Hadamard Basis -/

section PhaseGHZState

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma sum_erase_zero {N : ℕ} {α : Type*} [AddCommMonoid α] (hN : 1 ≤ N)
    (f : Fin N → α) :
    (∑ i ∈ Finset.univ.erase (⟨0, hN⟩ : Fin N), f i) =
      ∑ k : Fin (N - 1), f ⟨k.1 + 1, by omega⟩ := by
  refine Finset.sum_bij (fun i hi ↦ ⟨i.1 - 1, by
      have hpos : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i₁ hi₁ i₂ hi₂ h ↦ by
      have h1 : i₁.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hi₁).1 (Fin.ext h0)
      have h2 : i₂.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hi₂).1 (Fin.ext h0)
      have hv := congrArg Fin.val h
      dsimp only at hv
      exact Fin.ext (by omega))
    (fun k _ ↦ ⟨⟨k.1 + 1, by omega⟩, Finset.mem_erase.mpr
      ⟨fun h ↦ by simp [Fin.ext_iff] at h, Finset.mem_univ _⟩,
      Fin.ext (by simp)⟩)
    (fun i hi ↦ by
      have hpos : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      exact congrArg f (Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hpos)).symm))

private def zeroSumBitsEquiv (N : ℕ) (hN : 1 ≤ N) :
    {r : Fin N → ZMod 2 // ∑ i : Fin N, r i = 0} ≃ (Fin (N - 1) → ZMod 2) where
  toFun r k := r.1 ⟨k.1 + 1, by omega⟩
  invFun y :=
    ⟨fun i ↦ if _hi : i.1 = 0 then - ∑ k : Fin (N - 1), y k else y ⟨i.1 - 1, by omega⟩, by
      let i₀ : Fin N := ⟨0, hN⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hi₀ : (if _hi : i₀.1 = 0 then - ∑ k : Fin (N - 1), y k else y ⟨i₀.1 - 1, by omega⟩) =
          - ∑ k : Fin (N - 1), y k := by simp [i₀]
      have hrest : (∑ i ∈ Finset.univ.erase i₀,
          if _hi : i.1 = 0 then - ∑ k : Fin (N - 1), y k else y ⟨i.1 - 1, by omega⟩) =
          ∑ k : Fin (N - 1), y k := by
        rw [sum_erase_zero hN]
        refine Finset.sum_congr rfl fun k _ ↦ by simp
      rw [hi₀, hrest, neg_add_cancel]⟩
  left_inv r := by
    refine Subtype.ext (funext fun i ↦ ?_)
    by_cases hi : i.1 = 0
    · have hi0 : i = ⟨0, hN⟩ := Fin.ext hi
      subst hi0
      simp only [↓reduceDIte]
      have hsum : r.1 ⟨0, hN⟩ + ∑ k : Fin (N - 1), r.1 ⟨k.1 + 1, by omega⟩ = 0 := by
        rw [← sum_erase_zero hN r.1,
          Finset.add_sum_erase Finset.univ r.1 (Finset.mem_univ (⟨0, hN⟩ : Fin N))]
        exact r.2
      exact neg_eq_of_add_eq_zero_left hsum
    · simp only [hi, ↓reduceDIte]
      exact congrArg r.1 (Fin.ext (by dsimp only; omega))
  right_inv y := by
    funext k
    simp

private lemma card_zeroSumBits {N : ℕ} (hN : 1 ≤ N) :
    Fintype.card {r : Fin N → ZMod 2 // ∑ i : Fin N, r i = 0} = 2 ^ (N - 1) := by
  rw [Fintype.card_congr (zeroSumBitsEquiv N hN), Fintype.card_pi]
  simp [ZMod.card]

/-- Normalized state vector `|GHZ⟩_p = 2^(-(N - 1)/2) ∑_{∑ r = 0} |r⟩` of the `N`-qubit
phase-GHZ state on `Fin N → ZMod 2`. -/
@[expose]
def phaseGHZVec (N : ℕ) (r : Fin N → ZMod 2) : ℂ :=
  if (∑ i : Fin N, r i) = 0 then (((Real.sqrt (2 ^ (N - 1)))⁻¹ : ℝ) : ℂ) else 0

/-- Definitional unfolding of `phaseGHZVec`. -/
theorem phaseGHZVec_def (N : ℕ) (r : Fin N → ZMod 2) :
    phaseGHZVec N r =
      if (∑ i : Fin N, r i) = 0 then (((Real.sqrt (2 ^ (N - 1)))⁻¹ : ℝ) : ℂ) else 0 := rfl

/-- Evaluation of `phaseGHZVec`. -/
@[simp, grind =]
theorem phaseGHZVec_apply (N : ℕ) (r : Fin N → ZMod 2) :
    phaseGHZVec N r =
      if (∑ i : Fin N, r i) = 0 then (((Real.sqrt (2 ^ (N - 1)))⁻¹ : ℝ) : ℂ) else 0 := rfl

/-- Rank-1 density matrix `|GHZ⟩_p⟨GHZ|_p` of the `N`-qubit phase-GHZ state. -/
@[expose]
def phaseGHZState (N : ℕ) : Matrix (Fin N → ZMod 2) (Fin N → ZMod 2) ℂ :=
  Matrix.of fun r r' ↦ phaseGHZVec N r * star (phaseGHZVec N r')

/-- Definitional unfolding of `phaseGHZState`. -/
theorem phaseGHZState_def (N : ℕ) :
    phaseGHZState N = Matrix.of fun r r' ↦ phaseGHZVec N r * star (phaseGHZVec N r') := rfl

/-- Pointwise matrix entry of `phaseGHZState N`. -/
@[simp, grind =]
theorem phaseGHZState_apply (N : ℕ) (r r' : Fin N → ZMod 2) :
    phaseGHZState N r r' =
      if (∑ i : Fin N, r i) = 0 ∧ (∑ i : Fin N, r' i) = 0 then
        (((2 ^ (N - 1) : ℝ)⁻¹ : ℝ) : ℂ)
      else 0 := by
  by_cases hr : (∑ i : Fin N, r i) = 0 <;> by_cases hr' : (∑ i : Fin N, r' i) = 0
  · simp only [phaseGHZState_def, Matrix.of_apply, phaseGHZVec_apply, hr, hr', ↓reduceIte,
      and_self, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  · simp only [phaseGHZState_def, Matrix.of_apply, phaseGHZVec_apply, hr, hr', ↓reduceIte,
      and_false, star_zero, mul_zero]
  · simp only [phaseGHZState_def, Matrix.of_apply, phaseGHZVec_apply, hr, hr', ↓reduceIte,
      false_and, zero_mul]
  · simp only [phaseGHZState_def, Matrix.of_apply, phaseGHZVec_apply, hr, hr', ↓reduceIte,
      and_self, zero_mul]

/-- `phaseGHZState N` is Hermitian. -/
theorem phaseGHZState_isHermitian (N : ℕ) : (phaseGHZState N).IsHermitian := by
  ext r r'
  simp only [Matrix.conjTranspose_apply, phaseGHZState_apply]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd ⟨h1.2, h1.1⟩ h2
  · exact absurd ⟨h2.2, h2.1⟩ h1
  · simp

/-- `phaseGHZState N` is positive semidefinite. -/
theorem phaseGHZState_posSemidef (N : ℕ) : (phaseGHZState N).PosSemidef := by
  let V : Matrix (Fin N → ZMod 2) Unit ℂ := Matrix.of fun r _ ↦ phaseGHZVec N r
  have hV : phaseGHZState N = V * Vᴴ := by
    ext r r'
    rw [phaseGHZState_def, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_unique]
    rfl
  exact hV ▸ Matrix.posSemidef_self_mul_conjTranspose V

/-- For `1 ≤ N`, `phaseGHZState N` has unit trace. -/
theorem phaseGHZState_trace {N : ℕ} (hN : 1 ≤ N) : (phaseGHZState N).trace = 1 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, phaseGHZState_apply, and_self]
  rw [← Finset.sum_filter]
  have hbij : (∑ r ∈ Finset.univ.filter (fun r : Fin N → ZMod 2 ↦ (∑ i : Fin N, r i) = 0),
      (((2 ^ (N - 1) : ℝ)⁻¹ : ℝ) : ℂ)) =
      ∑ _r : {r : Fin N → ZMod 2 // ∑ i : Fin N, r i = 0},
        (((2 ^ (N - 1) : ℝ)⁻¹ : ℝ) : ℂ) := by
    refine Finset.sum_bij (fun r hr ↦ ⟨r, (Finset.mem_filter.mp hr).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun r _ ↦ ⟨r.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hbij, Finset.sum_const, Finset.card_univ, card_zeroSumBits hN, nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ (pow_ne_zero _ (by norm_num))

/-- For `1 ≤ N`, `phaseGHZState N` is a density matrix (`Matrix.IsDensityMatrix`). -/
theorem phaseGHZState_isDensityMatrix {N : ℕ} (hN : 1 ≤ N) :
    (phaseGHZState N).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨phaseGHZState_posSemidef N, phaseGHZState_trace hN⟩

/-- For `1 ≤ N`, `phaseGHZState N` is idempotent:
`phaseGHZState N * phaseGHZState N = phaseGHZState N`. -/
theorem phaseGHZState_mul_self {N : ℕ} (hN : 1 ≤ N) :
    phaseGHZState N * phaseGHZState N = phaseGHZState N := by
  have hnorm : ∑ r : Fin N → ZMod 2, ‖phaseGHZVec N r‖ ^ 2 = 1 := by
    have htr : (phaseGHZState N).trace =
        ((∑ r : Fin N → ZMod 2, ‖phaseGHZVec N r‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.trace, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Matrix.diag_apply, phaseGHZState_def, Matrix.of_apply, Complex.star_def,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have htr1 := phaseGHZState_trace hN
    rw [htr] at htr1
    exact Complex.ofReal_injective htr1
  have hvec : phaseGHZState N = Matrix.vecMulVec (phaseGHZVec N) (star (phaseGHZVec N)) := by
    ext r r'
    rfl
  rw [hvec, Matrix.vecMulVec_mul_vecMulVec]
  have hdot : star (phaseGHZVec N) ⬝ᵥ phaseGHZVec N = 1 := by
    rw [dotProduct]
    have hsum : (∑ r : Fin N → ZMod 2, star (phaseGHZVec N) r * phaseGHZVec N r) =
        ((∑ r : Fin N → ZMod 2, ‖phaseGHZVec N r‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hsum, hnorm, Complex.ofReal_one]
  rw [hdot, one_smul]

/-- Single-qubit Hadamard (`X`) basis state vector `|+_b⟩` (`b : ZMod 2`). -/
@[expose]
def hadamardVec (b x : ZMod 2) : ℂ :=
  if b = 1 ∧ x = 1 then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

/-- Definitional unfolding of `hadamardVec`. -/
theorem hadamardVec_def (b x : ZMod 2) :
    hadamardVec b x =
      if b = 1 ∧ x = 1 then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := rfl

/-- Single-qubit Hadamard (`X`) basis POVM `{|+⟩⟨+|, |-⟩⟨-|}` on `ZMod 2`. -/
@[expose]
def hadamardBasisPOVM : PaperLib.Matrix.POVM (ZMod 2) (ZMod 2) ℂ where
  op b := Matrix.of fun x y ↦ hadamardVec b x * star (hadamardVec b y)
  posSemidef b := by
    let V : Matrix (ZMod 2) Unit ℂ := Matrix.of fun x _ ↦ hadamardVec b x
    have hV : (Matrix.of fun x y ↦ hadamardVec b x * star (hadamardVec b y)) = V * Vᴴ := by
      ext x y
      simp [V, Matrix.mul_apply]
    exact hV ▸ Matrix.posSemidef_self_mul_conjTranspose V
  sum_eq_one := by
    have hsq : (((Real.sqrt 2 : ℝ) : ℂ) ^ 2) = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      push_cast; rfl
    ext x y
    rw [Matrix.sum_apply, show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
      Finset.sum_pair (by decide)]
    rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;>
      simp [hadamardVec_def, Complex.conj_ofReal] <;>
      ring_nf <;>
      · rw [inv_pow, hsq]; norm_num

/-- Definitional unfolding of `hadamardBasisPOVM`. -/
theorem hadamardBasisPOVM_def :
    hadamardBasisPOVM =
      { op := fun b ↦ Matrix.of fun x y ↦ hadamardVec b x * star (hadamardVec b y)
        posSemidef := hadamardBasisPOVM.posSemidef
        sum_eq_one := hadamardBasisPOVM.sum_eq_one } := rfl

/-- Evaluation of `hadamardBasisPOVM`. -/
@[simp, grind =]
theorem hadamardBasisPOVM_apply (b x y : ZMod 2) :
    hadamardBasisPOVM b x y = hadamardVec b x * star (hadamardVec b y) := rfl

private def zmod2Sign (x : ZMod 2) : ℂ :=
  if x = 1 then -1 else 1

private lemma zmod2Sign_add (a b : ZMod 2) :
    zmod2Sign (a + b) = zmod2Sign a * zmod2Sign b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [zmod2Sign]

private lemma prod_zmod2Sign {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (∏ i ∈ s, zmod2Sign (f i)) = zmod2Sign (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zmod2Sign]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zmod2Sign_add]

private lemma real_sqrt_two_pow (k : ℕ) : Real.sqrt (2 ^ k) = Real.sqrt 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

private lemma prod_hadamardVec_zero {N : ℕ} (x : Fin N → ZMod 2) :
    (∏ i : Fin N, hadamardVec 0 (x i)) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ N := by
  have hterm : ∀ i : Fin N, hadamardVec 0 (x i) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := fun i ↦ by
    simp [hadamardVec_def]
  simp_rw [hterm, Finset.prod_const, Finset.card_fin]

private lemma prod_hadamardVec_one {N : ℕ} (x : Fin N → ZMod 2) :
    (∏ i : Fin N, hadamardVec 1 (x i)) =
      zmod2Sign (∑ i : Fin N, x i) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ N := by
  have hterm : ∀ i : Fin N,
      hadamardVec 1 (x i) = zmod2Sign (x i) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := fun i ↦ by
    by_cases hx : x i = 1 <;> simp [hadamardVec_def, zmod2Sign, hx]
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
    prod_zmod2Sign Finset.univ x]

/-- Hadamard-basis expansion of the phase-GHZ state vector:
`|GHZ⟩_p = 2^(-1/2) (|+⟩^{⊗ N} + |-⟩^{⊗ N})`. -/
theorem phaseGHZVec_eq_hadamard {N : ℕ} (hN : 1 ≤ N) (r : Fin N → ZMod 2) :
    phaseGHZVec N r =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ((∏ i : Fin N, hadamardVec 0 (r i)) + (∏ i : Fin N, hadamardVec 1 (r i))) := by
  rw [prod_hadamardVec_zero r, prod_hadamardVec_one r, phaseGHZVec_apply]
  by_cases hr : (∑ i : Fin N, r i) = 0
  · simp only [hr, ↓reduceIte, zmod2Sign, zero_ne_one, one_mul, Complex.ofReal_inv]
    have hhalf : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      push_cast; rfl
    have hpowN : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ N =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ (N - 1) := by
      conv_lhs => rw [show N = 1 + (N - 1) by omega, pow_add, pow_one]
    have hsqrt_pow : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ (N - 1) =
        ((Real.sqrt (2 ^ (N - 1)) : ℝ) : ℂ)⁻¹ := by
      rw [inv_pow, ← Complex.ofReal_pow, real_sqrt_two_pow]
    refine Eq.symm ?_
    calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ N + ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ N)
        = (2 : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
            ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ (N - 1) := by
          rw [hpowN]; ring
      _ = (2 : ℂ) * (2 : ℂ)⁻¹ * ((Real.sqrt (2 ^ (N - 1)) : ℝ) : ℂ)⁻¹ := by
          rw [hhalf, hsqrt_pow]
      _ = ((Real.sqrt (2 ^ (N - 1)) : ℝ) : ℂ)⁻¹ := by
          rw [mul_inv_cancel₀ (by norm_num), one_mul]
  · have hr1 : (∑ i : Fin N, r i) = 1 := by
      rcases zmod2_cases (∑ i : Fin N, r i) with h | h
      · exact absurd h hr
      · exact h
    simp only [↓reduceIte, hr1, zmod2Sign, one_ne_zero, one_mul, neg_mul, add_neg_cancel,
      mul_zero, Complex.ofReal_inv]

end PhaseGHZState

/-! ### Stabilizer Projectors, Fidelity Bound, and State Verification -/

section StabilizerVerification

private lemma piKronecker_compBasis_apply {N : ℕ} (r σ τ : Fin N → ZMod 2) :
    Matrix.piKronecker (fun i ↦ PaperLib.Matrix.POVM.computationalBasis (ZMod 2) ℂ (r i)) σ τ =
      if σ = r ∧ τ = r then 1 else 0 := by
  rw [Matrix.piKronecker_apply]
  by_cases h : σ = r ∧ τ = r
  · rcases h with ⟨rfl, rfl⟩
    simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ i : Fin N, ¬ (σ i = r i ∧ τ i = r i) := by
      by_contra hall
      push Not at hall
      exact h ⟨funext fun i ↦ (hall i).1, funext fun i ↦ (hall i).2⟩
    obtain ⟨i, hi⟩ := hex
    have hnot : ¬ (r i = σ i ∧ r i = τ i) := fun ⟨h1, h2⟩ ↦ hi ⟨h1.symm, h2.symm⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [PaperLib.Matrix.ketbra_apply, hnot])

private lemma piKronecker_hadamardBasisPOVM_apply {N : ℕ} (b σ τ : Fin N → ZMod 2) :
    Matrix.piKronecker (fun i ↦ hadamardBasisPOVM (b i)) σ τ =
      (∏ i : Fin N, hadamardVec (b i) (σ i)) * star (∏ i : Fin N, hadamardVec (b i) (τ i)) := by
  simp only [Matrix.piKronecker_apply, hadamardBasisPOVM_apply, star_prod,
    ← Finset.prod_mul_distrib]

/-- `Z`-parity stabilizer projector `Π_Z = ∑_{∑ r = 0} |r⟩⟨r|` on `N` qubits. -/
@[expose]
def zParityProjector (N : ℕ) : Matrix (Fin N → ZMod 2) (Fin N → ZMod 2) ℂ :=
  Matrix.of fun r r' ↦ if r = r' ∧ (∑ i : Fin N, r i) = 0 then 1 else 0

/-- Definitional unfolding of `zParityProjector`. -/
theorem zParityProjector_def (N : ℕ) :
    zParityProjector N =
      Matrix.of fun r r' ↦ if r = r' ∧ (∑ i : Fin N, r i) = 0 then (1 : ℂ) else 0 := rfl

/-- Pointwise entry of `zParityProjector N`. -/
@[simp, grind =]
theorem zParityProjector_apply (N : ℕ) (r r' : Fin N → ZMod 2) :
    zParityProjector N r r' = if r = r' ∧ (∑ i : Fin N, r i) = 0 then 1 else 0 := rfl

/-- `zParityProjector N` equals the sum of computational-basis POVM elements over zero-sum binary
vectors. -/
theorem zParityProjector_eq_sum_piKronecker (N : ℕ) :
    zParityProjector N =
      ∑ r : {r : Fin N → ZMod 2 // ∑ i : Fin N, r i = 0},
        Matrix.piKronecker
          (fun i ↦ PaperLib.Matrix.POVM.computationalBasis (ZMod 2) ℂ (r.1 i)) := by
  ext σ τ
  rw [zParityProjector_apply, Matrix.sum_apply]
  simp_rw [piKronecker_compBasis_apply]
  by_cases h : σ = τ ∧ (∑ i : Fin N, σ i) = 0
  · rcases h with ⟨rfl, hsum⟩
    simp only [hsum, and_self, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨σ, hsum⟩]
    · simp
    · intro r' _ hr'
      have hne : σ ≠ r'.1 := fun heq ↦ hr' (Subtype.ext heq.symm)
      simp [hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · simp only [h, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun r' _ ↦ ?_
    have hne : ¬ (σ = r'.1 ∧ τ = r'.1) := fun ⟨h1, h2⟩ ↦ h ⟨h1.trans h2.symm, h1 ▸ r'.2⟩
    simp only [hne, ↓reduceIte]

/-- `X`-agreement stabilizer projector `Π_X = |+⟩⟨+|^{⊗ N} + |-⟩⟨-|^{⊗ N}` on `N` qubits. -/
@[expose]
def xAgreeProjector (N : ℕ) : Matrix (Fin N → ZMod 2) (Fin N → ZMod 2) ℂ :=
  Matrix.of fun r r' ↦
    if (∑ i : Fin N, r i) = (∑ i : Fin N, r' i) then (((2 ^ (N - 1) : ℝ)⁻¹ : ℝ) : ℂ) else 0

/-- Definitional unfolding of `xAgreeProjector`. -/
theorem xAgreeProjector_def (N : ℕ) :
    xAgreeProjector N =
      Matrix.of fun r r' ↦
        if (∑ i : Fin N, r i) = (∑ i : Fin N, r' i) then
          (((2 ^ (N - 1) : ℝ)⁻¹ : ℝ) : ℂ)
        else 0 := rfl

/-- Pointwise entry of `xAgreeProjector N`. -/
@[simp, grind =]
theorem xAgreeProjector_apply (N : ℕ) (r r' : Fin N → ZMod 2) :
    xAgreeProjector N r r' =
      if (∑ i : Fin N, r i) = (∑ i : Fin N, r' i) then
        (((2 ^ (N - 1) : ℝ)⁻¹ : ℝ) : ℂ)
      else 0 := rfl

/-- For `1 ≤ N`, `xAgreeProjector N` equals the sum of Hadamard-basis POVM elements over matching
outcomes `b₀ : ZMod 2`. -/
theorem xAgreeProjector_eq_sum_piKronecker {N : ℕ} (hN : 1 ≤ N) :
    xAgreeProjector N =
      ∑ b₀ : ZMod 2, Matrix.piKronecker (fun _ : Fin N ↦ hadamardBasisPOVM b₀) := by
  have hhalf : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast; rfl
  ext σ τ
  rw [xAgreeProjector_apply, Matrix.sum_apply,
    show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
  simp_rw [piKronecker_hadamardBasisPOVM_apply]
  have hterm0 : (∏ i : Fin N, hadamardVec 0 (σ i)) * star (∏ i : Fin N, hadamardVec 0 (τ i)) =
      (2 : ℂ)⁻¹ ^ N := by
    rw [prod_hadamardVec_zero σ, prod_hadamardVec_zero τ, star_pow, Complex.star_def,
      Complex.conj_ofReal, ← mul_pow, hhalf]
  have hterm1 : (∏ i : Fin N, hadamardVec 1 (σ i)) * star (∏ i : Fin N, hadamardVec 1 (τ i)) =
      zmod2Sign (∑ i : Fin N, σ i) * zmod2Sign (∑ i : Fin N, τ i) * (2 : ℂ)⁻¹ ^ N := by
    have hstar_sign : star (zmod2Sign (∑ i : Fin N, τ i)) = zmod2Sign (∑ i : Fin N, τ i) := by
      by_cases hτ : (∑ i : Fin N, τ i) = 1
      · simp only [zmod2Sign, hτ, ↓reduceIte, star_neg, star_one]
      · simp only [zmod2Sign, hτ, ↓reduceIte, star_one]
    rw [prod_hadamardVec_one σ, prod_hadamardVec_one τ, star_mul, hstar_sign, star_pow,
      Complex.star_def, Complex.conj_ofReal]
    have hpow : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ N * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ N =
        (2 : ℂ)⁻¹ ^ N := by
      rw [← mul_pow, hhalf]
    calc zmod2Sign (∑ i : Fin N, σ i) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ N *
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ N * zmod2Sign (∑ i : Fin N, τ i))
        = zmod2Sign (∑ i : Fin N, σ i) * zmod2Sign (∑ i : Fin N, τ i) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ N * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ N) := by ring
      _ = zmod2Sign (∑ i : Fin N, σ i) * zmod2Sign (∑ i : Fin N, τ i) * (2 : ℂ)⁻¹ ^ N := by
          rw [hpow]
  rw [hterm0, hterm1]
  rcases zmod2_cases (∑ i : Fin N, σ i) with hσ | hσ <;>
    rcases zmod2_cases (∑ i : Fin N, τ i) with hτ | hτ <;>
    simp only [hσ, hτ, ↓reduceIte, zmod2Sign, zero_ne_one, one_ne_zero]
  · have hpowN : (2 : ℂ)⁻¹ ^ N = (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ ^ (N - 1) := by
      conv_lhs => rw [show N = 1 + (N - 1) by omega, pow_add, pow_one]
    rw [hpowN]; push_cast; simp; ring
  · ring
  · ring
  · have hpowN : (2 : ℂ)⁻¹ ^ N = (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ ^ (N - 1) := by
      conv_lhs => rw [show N = 1 + (N - 1) by omega, pow_add, pow_one]
    rw [hpowN]; push_cast; simp; ring

private lemma zParityProjector_isHermitian (N : ℕ) : (zParityProjector N).IsHermitian := by
  ext r r'
  simp only [Matrix.conjTranspose_apply, zParityProjector_apply]
  by_cases h : r = r' ∧ (∑ i : Fin N, r i) = 0
  · rcases h with ⟨rfl, hsum⟩
    simp only [hsum, and_self, ↓reduceIte, star_one]
  · have h' : ¬ (r' = r ∧ (∑ i : Fin N, r' i) = 0) := fun ⟨h1, h2⟩ ↦ h ⟨h1.symm, h1 ▸ h2⟩
    simp only [h, h', ↓reduceIte, star_zero]

private lemma zParityProjector_mul_self (N : ℕ) :
    zParityProjector N * zParityProjector N = zParityProjector N := by
  ext r r'
  simp only [Matrix.mul_apply, zParityProjector_apply]
  by_cases h : r = r' ∧ (∑ i : Fin N, r i) = 0
  · rcases h with ⟨rfl, hsum⟩
    simp only [hsum, and_self, ↓reduceIte]
    rw [Finset.sum_eq_single r]
    · simp only [hsum, and_self, ↓reduceIte, one_mul]
    · intro r'' _ hr''
      simp only [hr''.symm, false_and, ↓reduceIte, zero_mul]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun r'' _ ↦ ?_
    by_cases h1 : r = r'' ∧ (∑ i : Fin N, r i) = 0
    · rcases h1 with ⟨rfl, _hr⟩
      have h2 : ¬ (r = r' ∧ (∑ i : Fin N, r i) = 0) := h
      simp only [h2, ↓reduceIte, mul_zero]
    · simp only [h1, ↓reduceIte, zero_mul]

private lemma xAgreeProjector_isHermitian (N : ℕ) : (xAgreeProjector N).IsHermitian := by
  ext r r'
  simp only [Matrix.conjTranspose_apply, xAgreeProjector_apply]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

private lemma xAgreeProjector_mul_self {N : ℕ} (hN : 1 ≤ N) :
    xAgreeProjector N * xAgreeProjector N = xAgreeProjector N := by
  ext r r'
  simp only [Matrix.mul_apply, xAgreeProjector_apply]
  by_cases h : (∑ i : Fin N, r i) = (∑ i : Fin N, r' i)
  · simp only [h, ↓reduceIte]
    rw [← h]
    have hterm : ∀ r'' : Fin N → ZMod 2,
        (if (∑ i : Fin N, r i) = (∑ i : Fin N, r'' i) then
          (((2 ^ (N - 1) : ℝ)⁻¹ : ℝ) : ℂ) else 0) *
        (if (∑ i : Fin N, r'' i) = (∑ i : Fin N, r i) then
          (((2 ^ (N - 1) : ℝ)⁻¹ : ℝ) : ℂ) else 0) =
        if (∑ i : Fin N, r'' i) = (∑ i : Fin N, r i) then
          (((2 ^ (N - 1) : ℝ)⁻¹ : ℝ) : ℂ) * (((2 ^ (N - 1) : ℝ)⁻¹ : ℝ) : ℂ) else 0 := by
      intro r''
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · exact mul_zero 0
    rw [Finset.sum_congr rfl fun r'' _ ↦ hterm r'']
    rw [← Finset.sum_filter]
    classical
    let e : ↥(Finset.univ.filter (fun r'' : Fin N → ZMod 2 ↦
        (∑ i : Fin N, r'' i) = (∑ i : Fin N, r i))) ≃
        {z : Fin N → ZMod 2 // ∑ i : Fin N, z i = 0} :=
      { toFun := fun r'' ↦ ⟨fun k ↦ r''.1 k - r k, by
          have hr'' : (∑ i : Fin N, r''.1 i) = (∑ i : Fin N, r i) :=
            (Finset.mem_filter.mp r''.2).2
          simp only [Finset.sum_sub_distrib]
          exact sub_eq_zero.mpr hr''⟩
        invFun := fun z ↦ ⟨fun k ↦ z.1 k + r k, by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [Finset.sum_add_distrib, z.2, zero_add]⟩
        left_inv := fun r'' ↦ Subtype.ext (funext fun k ↦ sub_add_cancel (r''.1 k) (r k))
        right_inv := fun z ↦ Subtype.ext (funext fun k ↦ add_sub_cancel_right (z.1 k) (r k)) }
    have hcard : (Finset.univ.filter (fun r'' : Fin N → ZMod 2 ↦
        (∑ i : Fin N, r'' i) = (∑ i : Fin N, r i))).card = 2 ^ (N - 1) := by
      rw [← Fintype.card_coe, Fintype.card_congr e, card_zeroSumBits hN]
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (by norm_num)), one_mul]
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun r'' _ ↦ ?_
    by_cases h1 : (∑ i : Fin N, r i) = (∑ i : Fin N, r'' i)
    · have h2 : (∑ i : Fin N, r'' i) ≠ (∑ i : Fin N, r' i) := fun h2 ↦ h (h1.trans h2)
      simp only [h1, h2, ↓reduceIte, mul_zero]
    · simp only [h1, ↓reduceIte, zero_mul]

/-- Product of the `Z`-parity and `X`-agreement stabilizer projectors equals `phaseGHZState N`. -/
theorem zParityProjector_mul_xAgreeProjector (N : ℕ) :
    zParityProjector N * xAgreeProjector N = phaseGHZState N := by
  ext r r'
  simp only [Matrix.mul_apply, zParityProjector_apply, xAgreeProjector_apply, phaseGHZState_apply]
  by_cases h : (∑ i : Fin N, r i) = 0 ∧ (∑ i : Fin N, r' i) = 0
  · rcases h with ⟨hr, hr'⟩
    simp only [hr, hr', and_self, ↓reduceIte]
    rw [Finset.sum_eq_single r]
    · simp only [hr, and_self, ↓reduceIte, one_mul]
    · intro r'' _ hr''
      simp only [hr''.symm, false_and, ↓reduceIte, zero_mul]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun r'' _ ↦ ?_
    by_cases h1 : r = r'' ∧ (∑ i : Fin N, r i) = 0
    · rcases h1 with ⟨rfl, hr⟩
      have hr' : (∑ i : Fin N, r i) ≠ (∑ i : Fin N, r' i) := fun heq ↦ h ⟨hr, hr ▸ heq.symm⟩
      simp only [hr', ↓reduceIte, mul_zero]
    · simp only [h1, ↓reduceIte, zero_mul]

/-- `xAgreeProjector N` and `zParityProjector N` commute and multiply to `phaseGHZState N`. -/
theorem xAgreeProjector_mul_zParityProjector (N : ℕ) :
    xAgreeProjector N * zParityProjector N = phaseGHZState N := by
  have hconj := congrArg Matrix.conjTranspose (zParityProjector_mul_xAgreeProjector N)
  rwa [Matrix.conjTranspose_mul, (xAgreeProjector_isHermitian N).eq,
    (zParityProjector_isHermitian N).eq, (phaseGHZState_isHermitian N).eq] at hconj

private lemma trace_mul_posSemidef_nonneg {m : Type*} [Fintype m]
    {σ P : Matrix m m ℂ} (hσ : σ.PosSemidef) (hP : P.PosSemidef) :
    0 ≤ Complex.re (σ * P).trace := by
  classical
  let S := CFC.sqrt P
  have hSh : Matrix.conjTranspose S = S :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg P)).isHermitian.eq
  have hmul : S * σ * S = Matrix.conjTranspose S * σ * S := by rw [hSh]
  rw [← Matrix.PosSemidef.trace_sqrt_mul_mul_sqrt hP σ, hmul]
  exact (Complex.nonneg_iff.mp (hσ.conjTranspose_mul_mul_same S).trace_nonneg).1

private lemma eq_zero_of_conjTranspose_mul_self_trace_zero {m : Type*} [Fintype m]
    (A : Matrix m m ℂ) (htr : (Aᴴ * A).trace = 0) : A = 0 := by
  have hre : (∑ i : m, ∑ j : m, Complex.normSq (A j i)) = 0 := by
    have h1 : (Aᴴ * A).trace =
        ∑ i : m, ∑ j : m, ((Complex.normSq (A j i) : ℝ) : ℂ) := by
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
    have h2 := congrArg Complex.re h1
    rw [htr, Complex.zero_re] at h2
    simpa [Complex.ofReal_re] using h2.symm
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Complex.normSq_nonneg _)] at hre
  ext j i
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Complex.normSq_nonneg _)).mp
    (hre i (Finset.mem_univ i)) j (Finset.mem_univ j)
  exact Complex.normSq_eq_zero.mp hj

private lemma re_trace_mul_hermitian_eq {m : Type*} [Fintype m]
    {A B : Matrix m m ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Complex.re (A * B).trace : ℂ) = (A * B).trace := by
  have hherm : (A * B).trace = star (A * B).trace := by
    calc (A * B).trace = (B * A).trace := Matrix.trace_mul_comm A B
      _ = (Bᴴ * Aᴴ).trace := by rw [hB.eq, hA.eq]
      _ = ((A * B)ᴴ).trace := by rw [Matrix.conjTranspose_mul]
      _ = star (A * B).trace := Matrix.trace_conjTranspose (A * B)
  exact Complex.conj_eq_iff_re.mp (by simpa [Complex.star_def] using hherm.symm)

private lemma phaseGHZState_mul_matrix_mul_self (N : ℕ)
    (σ : Matrix (Fin N → ZMod 2) (Fin N → ZMod 2) ℂ) :
    phaseGHZState N * σ * phaseGHZState N = (σ * phaseGHZState N).trace • phaseGHZState N := by
  ext r r'
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, phaseGHZState_def, Matrix.of_apply]
  have hscal : (∑ a : Fin N → ZMod 2, ∑ b : Fin N → ZMod 2,
      (phaseGHZVec N r * star (phaseGHZVec N a) * σ a b) *
        (phaseGHZVec N b * star (phaseGHZVec N r'))) =
      (σ * phaseGHZState N).trace * (phaseGHZVec N r * star (phaseGHZVec N r')) := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, phaseGHZState_def, Matrix.of_apply]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  calc (∑ b : Fin N → ZMod 2, (∑ a : Fin N → ZMod 2,
        phaseGHZVec N r * star (phaseGHZVec N a) * σ a b) *
        (phaseGHZVec N b * star (phaseGHZVec N r')))
      = ∑ b : Fin N → ZMod 2, ∑ a : Fin N → ZMod 2,
          (phaseGHZVec N r * star (phaseGHZVec N a) * σ a b) *
            (phaseGHZVec N b * star (phaseGHZVec N r')) := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_mul]
    _ = ∑ a : Fin N → ZMod 2, ∑ b : Fin N → ZMod 2,
          (phaseGHZVec N r * star (phaseGHZVec N a) * σ a b) *
            (phaseGHZVec N b * star (phaseGHZVec N r')) := Finset.sum_comm
    _ = (σ * phaseGHZState N).trace * (phaseGHZVec N r * star (phaseGHZVec N r')) := hscal

/-- **Stabilizer fidelity lower bound**: for any `N`-qubit density matrix `σ`, its fidelity
`Re Tr(σ |GHZ⟩_p⟨GHZ|_p)` with `phaseGHZState N` is at least
`Re Tr(σ Π_Z) + Re Tr(σ Π_X) - 1`. -/
theorem phaseGHZState_fidelity_ge_of_stabilizerTests {N : ℕ} (hN : 1 ≤ N)
    {σ : Matrix (Fin N → ZMod 2) (Fin N → ZMod 2) ℂ} (hσ : σ.IsDensityMatrix) :
    Complex.re (σ * zParityProjector N).trace + Complex.re (σ * xAgreeProjector N).trace - 1 ≤
      Complex.re (σ * phaseGHZState N).trace := by
  -- Step 1: Verify the complementary stabilizer projectors QZ = 1 - Π_Z and QX = 1 - Π_X commute
  -- and their product is positive semidefinite.
  let QZ : Matrix (Fin N → ZMod 2) (Fin N → ZMod 2) ℂ := 1 - zParityProjector N
  let QX : Matrix (Fin N → ZMod 2) (Fin N → ZMod 2) ℂ := 1 - xAgreeProjector N
  have hQZh : QZᴴ = QZ := by
    simp [QZ, Matrix.conjTranspose_sub, (zParityProjector_isHermitian N).eq]
  have hQXh : QXᴴ = QX := by
    simp [QX, Matrix.conjTranspose_sub, (xAgreeProjector_isHermitian N).eq]
  have hQZ2 : QZ * QZ = QZ := by
    simp only [QZ, sub_mul, mul_sub, one_mul, mul_one, zParityProjector_mul_self]
    abel
  have hQX2 : QX * QX = QX := by
    simp only [QX, sub_mul, mul_sub, one_mul, mul_one, xAgreeProjector_mul_self hN]
    abel
  have hcomm : QZ * QX = QX * QZ := by
    simp only [QZ, QX, sub_mul, mul_sub, one_mul, mul_one,
      zParityProjector_mul_xAgreeProjector N, xAgreeProjector_mul_zParityProjector N]
    abel
  have hprod_eq : (QZ * QX)ᴴ * (QZ * QX) = QZ * QX := by
    calc (QZ * QX)ᴴ * (QZ * QX) = (QXᴴ * QZᴴ) * (QZ * QX) := by
          rw [Matrix.conjTranspose_mul]
      _ = (QX * QZ) * (QZ * QX) := by rw [hQXh, hQZh]
      _ = QX * ((QZ * QZ) * QX) := by simp only [Matrix.mul_assoc]
      _ = (QX * QZ) * QX := by rw [hQZ2, Matrix.mul_assoc]
      _ = (QZ * QX) * QX := by rw [hcomm]
      _ = QZ * (QX * QX) := Matrix.mul_assoc QZ QX QX
      _ = QZ * QX := by rw [hQX2]
  have hpsd : (QZ * QX).PosSemidef := by
    rw [← hprod_eq]
    exact Matrix.posSemidef_conjTranspose_mul_self (QZ * QX)
  -- Step 2: Expand 0 ≤ Re Tr(σ QZ QX) using Π_Z Π_X = phaseGHZState N.
  have hnn := trace_mul_posSemidef_nonneg hσ.posSemidef hpsd
  have hexp : σ * (QZ * QX) =
      σ - σ * zParityProjector N - σ * xAgreeProjector N + σ * phaseGHZState N := by
    have h1 : QZ * QX = 1 - zParityProjector N - xAgreeProjector N + phaseGHZState N := by
      simp only [QZ, QX, sub_mul, mul_sub, one_mul, mul_one,
        zParityProjector_mul_xAgreeProjector N]
      abel
    rw [h1, mul_add, mul_sub, mul_sub, Matrix.mul_one]
  rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Complex.add_re, Complex.sub_re,
    Complex.sub_re, hσ.trace, Complex.one_re] at hnn
  linarith

/-- For any `N`-qubit density matrix `σ` (`1 ≤ N`), the Uhlmann–Jozsa quantum fidelity
`Matrix.quantumFidelity σ (phaseGHZState N)` equals `Complex.re (σ * phaseGHZState N).trace`. -/
theorem quantumFidelity_phaseGHZState {N : ℕ} (hN : 1 ≤ N)
    {σ : Matrix (Fin N → ZMod 2) (Fin N → ZMod 2) ℂ} (hσ : σ.IsDensityMatrix) :
    Matrix.quantumFidelity σ (phaseGHZState N) = Complex.re (σ * phaseGHZState N).trace := by
  classical
  -- Step 1: Identify CFC.sqrt P = P and compress P * σ * P = c • P.
  let P := phaseGHZState N
  have hP_dm : P.IsDensityMatrix := phaseGHZState_isDensityMatrix hN
  have hP2 : P * P = P := phaseGHZState_mul_self hN
  have hsqrtP : CFC.sqrt P = P :=
    CFC.sqrt_unique hP2 hP_dm.posSemidef.nonneg
  set c : ℝ := Complex.re (σ * P).trace
  have hc_nn : 0 ≤ c := trace_mul_posSemidef_nonneg hσ.posSemidef hP_dm.posSemidef
  have hc_real : (c : ℂ) = (σ * P).trace :=
    re_trace_mul_hermitian_eq hσ.isHermitian (phaseGHZState_isHermitian N)
  have hPσP : P * σ * P = (c : ℂ) • P := by
    rw [hc_real]
    exact phaseGHZState_mul_matrix_mul_self N σ
  -- Step 2: Evaluate CFC.sqrt (CFC.sqrt P * σ * CFC.sqrt P) and take its squared trace.
  have hsqrt_conj : CFC.sqrt (CFC.sqrt P * σ * CFC.sqrt P) = (Real.sqrt c) • P := by
    rw [hsqrtP]
    refine CFC.sqrt_unique ?_ (smul_nonneg (Real.sqrt_nonneg c) hP_dm.posSemidef.nonneg)
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP2, ← sq, Real.sq_sqrt hc_nn,
      ← Complex.coe_smul, hPσP]
  rw [Matrix.quantumFidelity_comm, hσ.posSemidef.quantumFidelity_eq_sq_re_trace_sqrt,
    hsqrt_conj, Matrix.trace_smul, hP_dm.trace, Complex.real_smul, mul_one]
  simp [Real.sq_sqrt hc_nn]

/-- **Stabilizer fidelity lower bound in terms of `Matrix.quantumFidelity`**: for any `N`-qubit
density matrix `σ` (`1 ≤ N`),
`Re Tr(σ Π_Z) + Re Tr(σ Π_X) - 1 ≤ Matrix.quantumFidelity σ (phaseGHZState N)`. -/
theorem phaseGHZState_quantumFidelity_ge_of_stabilizerTests {N : ℕ} (hN : 1 ≤ N)
    {σ : Matrix (Fin N → ZMod 2) (Fin N → ZMod 2) ℂ} (hσ : σ.IsDensityMatrix) :
    Complex.re (σ * zParityProjector N).trace + Complex.re (σ * xAgreeProjector N).trace - 1 ≤
      Matrix.quantumFidelity σ (phaseGHZState N) := by
  rw [quantumFidelity_phaseGHZState hN hσ]
  exact phaseGHZState_fidelity_ge_of_stabilizerTests hN hσ

/-- **Exact state verification**: if an `N`-qubit density matrix `σ` (`1 ≤ N`) passes both the
`Z`-parity test and the `X`-agreement test with probability `1`, then `σ = phaseGHZState N`. -/
theorem eq_phaseGHZState_of_stabilizerTests_eq_one {N : ℕ} (hN : 1 ≤ N)
    {σ : Matrix (Fin N → ZMod 2) (Fin N → ZMod 2) ℂ} (hσ : σ.IsDensityMatrix)
    (hz : Complex.re (σ * zParityProjector N).trace = 1)
    (hx : Complex.re (σ * xAgreeProjector N).trace = 1) :
    σ = phaseGHZState N := by
  -- Step 1: Deduce Tr(σ P) = 1 from the stabilizer fidelity lower bound and Tr(σ (1 - P)) ≥ 0.
  have hfid_ge := phaseGHZState_fidelity_ge_of_stabilizerTests hN hσ
  rw [hz, hx] at hfid_ge
  let P := phaseGHZState N
  let Q : Matrix (Fin N → ZMod 2) (Fin N → ZMod 2) ℂ := 1 - P
  have hP2 : P * P = P := phaseGHZState_mul_self hN
  have hQh : Qᴴ = Q := by
    dsimp only [Q, P]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (phaseGHZState_isHermitian N).eq]
  have hQ2 : Q * Q = Q := by
    simp only [Q, sub_mul, mul_sub, one_mul, mul_one, hP2]
    abel
  have hQpsd : Q.PosSemidef := by
    have hqq : Qᴴ * Q = Q := by rw [hQh, hQ2]
    rw [← hqq]
    exact Matrix.posSemidef_conjTranspose_mul_self Q
  have hfid_le : Complex.re (σ * P).trace ≤ 1 := by
    have hnn := trace_mul_posSemidef_nonneg hσ.posSemidef hQpsd
    rw [show σ * Q = σ - σ * P by simp [Q, mul_sub], Matrix.trace_sub, Complex.sub_re,
      hσ.trace, Complex.one_re] at hnn
    linarith
  have hfid_re : Complex.re (σ * P).trace = 1 := le_antisymm hfid_le (by linarith)
  have hfid : (σ * P).trace = 1 := by
    rw [← re_trace_mul_hermitian_eq hσ.isHermitian (phaseGHZState_isHermitian N), hfid_re,
      Complex.ofReal_one]
  -- Step 2: Use Tr((σ^{1/2} Q)ᴴ (σ^{1/2} Q)) = Tr(σ Q) = 0 to obtain P * σ * P = σ.
  let S := CFC.sqrt σ
  have hSh : Sᴴ = S :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg σ)).isHermitian.eq
  have hSS : S * S = σ := CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg
  have hSQ_tr : ((S * Q)ᴴ * (S * Q)).trace = 0 := by
    calc ((S * Q)ᴴ * (S * Q)).trace
        = (Qᴴ * (Sᴴ * S) * Q).trace := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (Q * σ * Q).trace := by rw [hQh, hSh, hSS]
      _ = (Q * (Q * σ)).trace := Matrix.trace_mul_comm (Q * σ) Q
      _ = ((Q * Q) * σ).trace := by rw [Matrix.mul_assoc]
      _ = (Q * σ).trace := by rw [hQ2]
      _ = (σ * Q).trace := Matrix.trace_mul_comm Q σ
      _ = σ.trace - (σ * P).trace := by simp [Q, mul_sub]
      _ = 0 := by rw [hσ.trace, hfid, sub_self]
  have hSQ0 : S * Q = 0 := eq_zero_of_conjTranspose_mul_self_trace_zero (S * Q) hSQ_tr
  have hσQ0 : σ * Q = 0 := by
    calc σ * Q = S * (S * Q) := by rw [← Matrix.mul_assoc, hSS]
      _ = 0 := by rw [hSQ0, Matrix.mul_zero]
  have hσP : σ * P = σ := by
    have hsub : σ - σ * P = 0 := by simpa [Q, mul_sub] using hσQ0
    exact (sub_eq_zero.mp hsub).symm
  have hPσ : P * σ = σ := by
    have hconj := congrArg Matrix.conjTranspose hσP
    rwa [Matrix.conjTranspose_mul, (phaseGHZState_isHermitian N).eq, hσ.isHermitian.eq] at hconj
  have hPσP : P * σ * P = σ := by rw [hPσ, hσP]
  -- Step 3: Conclude σ = P * σ * P = (σ * P).trace • P = P.
  rw [← hPσP, phaseGHZState_mul_matrix_mul_self N σ, hfid, one_smul]

/-- For `1 ≤ N`, `phaseGHZState N` passes the `Z`-parity stabilizer test with probability `1`. -/
theorem re_trace_phaseGHZState_mul_zParityProjector {N : ℕ} (hN : 1 ≤ N) :
    Complex.re (phaseGHZState N * zParityProjector N).trace = 1 := by
  have hmul : phaseGHZState N * zParityProjector N = phaseGHZState N := by
    calc phaseGHZState N * zParityProjector N
        = (xAgreeProjector N * zParityProjector N) * zParityProjector N := by
          rw [xAgreeProjector_mul_zParityProjector]
      _ = xAgreeProjector N * (zParityProjector N * zParityProjector N) := Matrix.mul_assoc _ _ _
      _ = xAgreeProjector N * zParityProjector N := by rw [zParityProjector_mul_self]
      _ = phaseGHZState N := xAgreeProjector_mul_zParityProjector N
  rw [hmul, phaseGHZState_trace hN, Complex.one_re]

/-- For `1 ≤ N`, `phaseGHZState N` passes the `X`-agreement stabilizer test with probability `1`. -/
theorem re_trace_phaseGHZState_mul_xAgreeProjector {N : ℕ} (hN : 1 ≤ N) :
    Complex.re (phaseGHZState N * xAgreeProjector N).trace = 1 := by
  have hmul : phaseGHZState N * xAgreeProjector N = phaseGHZState N := by
    calc phaseGHZState N * xAgreeProjector N
        = (zParityProjector N * xAgreeProjector N) * xAgreeProjector N := by
          rw [zParityProjector_mul_xAgreeProjector]
      _ = zParityProjector N * (xAgreeProjector N * xAgreeProjector N) := Matrix.mul_assoc _ _ _
      _ = zParityProjector N * xAgreeProjector N := by rw [xAgreeProjector_mul_self hN]
      _ = phaseGHZState N := zParityProjector_mul_xAgreeProjector N
  rw [hmul, phaseGHZState_trace hN, Complex.one_re]

private theorem exists_phaseGHZ_stabilizer_witness {N : ℕ} (hN : 1 ≤ N) :
    ∃ σ : Matrix (Fin N → ZMod 2) (Fin N → ZMod 2) ℂ,
      σ.IsDensityMatrix ∧
      Complex.re (σ * zParityProjector N).trace = 1 ∧
      Complex.re (σ * xAgreeProjector N).trace = 1 ∧
      Matrix.quantumFidelity σ (phaseGHZState N) = 1 :=
  ⟨phaseGHZState N, phaseGHZState_isDensityMatrix hN,
    re_trace_phaseGHZState_mul_zParityProjector hN,
    re_trace_phaseGHZState_mul_xAgreeProjector hN,
    (phaseGHZState_isDensityMatrix hN).quantumFidelity_self⟩

end StabilizerVerification

end QuantumInformation
end PaperLib

end
