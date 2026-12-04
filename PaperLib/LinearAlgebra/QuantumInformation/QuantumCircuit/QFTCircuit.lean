module

public import PaperLib.Analysis.Fourier.CircularConvolution2D
public import PaperLib.LinearAlgebra.QuantumInformation.QuantumCircuit.Gates

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unitary DFT Operators, Gate-Level QFT Circuit, and 2D/Tensor-Field QFT

This module lifts the 1D and 2D unitary discrete Fourier transform matrices from
`PaperLib.Analysis.Fourier.CircularConvolution2D` to `EuclideanSpace ℂ` linear isometry
equivalences (`unitaryDFT1DOp`, `unitaryDFT2DOp`, `tensorFieldDFTOp`), constructs the canonical
big-endian bitstring equivalence `bitstringFinEquiv : (Fin n → Bool) ≃ Fin (2 ^ n)`, builds the
explicit gate-by-gate $n$-qubit Quantum Fourier Transform circuit (`qftRotationBlock`,
`qftNoSwapCircuitOp`, `qubitBitReverseOp`, `qftCircuitOp`) from `PaperLib.QuantumCircuit` gates,
and proves the exact equivalence `qftCircuitOp_eq_qftQubitPositiveOp`. It also develops 2D and
tensor-field qubit QFTs (`qft2DCircuitOp`, `tensorFieldQFTCircuitOp`) with channel-wise action and
zero-padded channel preservation.

## Main declarations

- `PaperLib.QuantumCircuit.unitaryDFT1DOp`,
  `PaperLib.QuantumCircuit.unitaryDFT1DOp_symm_eq_qftUnitary`:
  Hilbert-space lifting of `Matrix.unitaryDFT1D` (negative phase $e^{-2\pi i j k / N}$) whose
  adjoint equals `QuantumQuery.qftUnitary` (positive phase $e^{+2\pi i j k / N}$).
- `PaperLib.QuantumCircuit.unitaryDFT2DOp`,
  `PaperLib.QuantumCircuit.unitaryDFT2DOp_eq_tensorLeftOp_trans_tensorRightOp`,
  `PaperLib.QuantumCircuit.tensorFieldDFTOp`: 2D and tensor-field unitary DFT operators.
- `PaperLib.QuantumCircuit.bitstringFinEquiv`, `PaperLib.QuantumCircuit.qftQubitPositiveOp`,
  `PaperLib.QuantumCircuit.qftQubitNegativeOp`: big-endian bitstring indexing and conjugated qubit
  QFTs.
- `PaperLib.QuantumCircuit.seqComposeOp`, `PaperLib.QuantumCircuit.qftRotationBlock`,
  `PaperLib.QuantumCircuit.qftNoSwapCircuitOp`, `PaperLib.QuantumCircuit.qubitBitReverseOp`,
  `PaperLib.QuantumCircuit.qftCircuitOp`: explicit gate-level $n$-qubit QFT circuit and swap
  decomposition.
- `PaperLib.QuantumCircuit.qftCircuitOp_eq_qftQubitPositiveOp`,
  `PaperLib.QuantumCircuit.qftCircuitOp_symm_eq_qftQubitNegativeOp`,
  `PaperLib.QuantumCircuit.qftNoSwapCircuitOp_comp_bitReverse`,
  `PaperLib.QuantumCircuit.qftCircuitOp_two_ne_qftQubitNegativeOp_two`: exact gate-level
  correctness proof, SWAP-free classical reordering theorem, and $n = 2$ phase-sign separation
  witness.
- `PaperLib.QuantumCircuit.qft2DCircuitOp`, `PaperLib.QuantumCircuit.tensorFieldState`,
  `PaperLib.QuantumCircuit.tensorFieldQFTCircuitOp`: 2D product-register and zero-padded
  tensor-field QFTs.

## References

- P. W. Shor, *Polynomial-Time Algorithms for Prime Factorization and Discrete Logarithms on a
  Quantum Computer*, SIAM J. Comput. (1997), doi:10.1137/s0097539795293172.
- R. Cleve, A. Ekert, C. Macchiavello, and M. Mosca, *Quantum algorithms revisited*, Proc. R. Soc.
  Lond. A (1998), doi:10.1098/rspa.1998.0164.
- M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, Cambridge
  University Press, 2010, ISBN 978-1-107-00217-3.
-/

public section

open scoped ComplexConjugate InnerProductSpace Matrix

namespace PaperLib.QuantumCircuit

/-! ### Canonical 1D, 2D, and tensor-field unitary DFT operators -/

section UnitaryDFTOps

/-- Unitarity of `Matrix.unitaryDFT1D N` for all `N : ℕ` (including the vacuous case `N = 0`). -/
lemma unitaryDFT1D_conjTranspose_mul_self (N : ℕ) :
    (Matrix.unitaryDFT1D N)ᴴ * Matrix.unitaryDFT1D N = 1 := by
  by_cases hN : N = 0
  · subst hN; ext i; exact i.elim0
  · have : NeZero N := ⟨hN⟩; exact Matrix.conjTranspose_mul_unitaryDFT1D N

/-- Unitary 1D discrete Fourier transform on `EuclideanSpace ℂ (Fin N)` with negative phase
$e^{-2\pi i k j / N}$, lifting `Matrix.unitaryDFT1D N`. -/
noncomputable def unitaryDFT1DOp (N : ℕ) :
    EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N) :=
  unitaryOfMatrix (Matrix.unitaryDFT1D N) (unitaryDFT1D_conjTranspose_mul_self N)

/-- Definitional expansion of `unitaryDFT1DOp`. -/
lemma unitaryDFT1DOp_def (N : ℕ) :
    unitaryDFT1DOp N =
      unitaryOfMatrix (Matrix.unitaryDFT1D N) (unitaryDFT1D_conjTranspose_mul_self N) := by rfl

/-- Coordinate evaluation of `unitaryDFT1DOp N`. -/
@[simp, grind =] lemma unitaryDFT1DOp_apply (N : ℕ) (v : EuclideanSpace ℂ (Fin N)) (k : Fin N) :
    (unitaryDFT1DOp N v).ofLp k = (Real.sqrt N : ℂ)⁻¹ * ∑ j : Fin N,
      Complex.exp (-(2 * ↑Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (N : ℂ))) *
        v.ofLp j := by
  rw [unitaryDFT1DOp_def, unitaryOfMatrix_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.unitaryDFT1D_apply, mul_assoc, ← Finset.mul_sum]

/-- Adjoint identification: `(unitaryDFT1DOp N).symm = QuantumQuery.qftUnitary hN` (positive phase
$e^{+2\pi i j k / N}$) for all $N \ge 1$. -/
theorem unitaryDFT1DOp_symm_eq_qftUnitary {N : ℕ} (hN : 1 ≤ N) :
    (unitaryDFT1DOp N).symm = QuantumQuery.qftUnitary hN := by
  ext v k
  rw [unitaryDFT1DOp_def, unitaryOfMatrix_symm, unitaryOfMatrix_apply,
    QuantumQuery.qftUnitary_apply, Complex.ofReal_inv]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.conjTranspose_apply, Matrix.unitaryDFT1D_apply, star_mul', star_inv₀,
    Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, Complex.star_def,
    ← Complex.exp_conj, QuantumQuery.qftPhase_def]
  have harg : (starRingEnd ℂ)
      (-(2 * ↑Real.pi * Complex.I * (j.val : ℂ) * (k.val : ℂ) / (N : ℂ))) =
      Complex.I * ((2 * Real.pi * (j.val * k.val : ℤ) : ℝ) / (N : ℝ) : ℂ) := by
    simp only [map_neg, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      map_natCast]
    push_cast; ring
  rw [harg]
  ring

/-- Unitarity of `Matrix.unitaryDFT2D N₁ N₂` for all `N₁ N₂ : ℕ`. -/
lemma unitaryDFT2D_conjTranspose_mul_self (N₁ N₂ : ℕ) :
    (Matrix.unitaryDFT2D N₁ N₂)ᴴ * Matrix.unitaryDFT2D N₁ N₂ = 1 := by
  by_cases h1 : N₁ = 0
  · subst h1; ext ⟨i, _⟩; exact i.elim0
  · by_cases h2 : N₂ = 0
    · subst h2; ext ⟨_, j⟩; exact j.elim0
    · have : NeZero N₁ := ⟨h1⟩; have : NeZero N₂ := ⟨h2⟩
      exact Matrix.conjTranspose_mul_unitaryDFT2D N₁ N₂

/-- Unitary 2D discrete Fourier transform on `EuclideanSpace ℂ (Fin N₁ × Fin N₂)`, lifting
`Matrix.unitaryDFT2D N₁ N₂`. -/
noncomputable def unitaryDFT2DOp (N₁ N₂ : ℕ) :
    EuclideanSpace ℂ (Fin N₁ × Fin N₂) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N₁ × Fin N₂) :=
  unitaryOfMatrix (Matrix.unitaryDFT2D N₁ N₂) (unitaryDFT2D_conjTranspose_mul_self N₁ N₂)

/-- Definitional expansion of `unitaryDFT2DOp`. -/
lemma unitaryDFT2DOp_def (N₁ N₂ : ℕ) :
    unitaryDFT2DOp N₁ N₂ =
      unitaryOfMatrix (Matrix.unitaryDFT2D N₁ N₂) (unitaryDFT2D_conjTranspose_mul_self N₁ N₂) := by
  rfl

/-- Coordinate evaluation of `unitaryDFT2DOp N₁ N₂`. -/
@[simp, grind =] lemma unitaryDFT2DOp_apply (N₁ N₂ : ℕ)
    (v : EuclideanSpace ℂ (Fin N₁ × Fin N₂)) (k : Fin N₁ × Fin N₂) :
    (unitaryDFT2DOp N₁ N₂ v).ofLp k =
      ∑ j : Fin N₁ × Fin N₂, Matrix.unitaryDFT1D N₁ k.1 j.1 *
        Matrix.unitaryDFT1D N₂ k.2 j.2 * v.ofLp j := by
  rw [unitaryDFT2DOp_def, unitaryOfMatrix_apply]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.unitaryDFT2D_apply]

/-- Tensor-factorization of `unitaryDFT2DOp N₁ N₂` as $(F_{N_1} \otimes I_{N_2})$ followed by
$(I_{N_1} \otimes F_{N_2})$. -/
theorem unitaryDFT2DOp_eq_tensorLeftOp_trans_tensorRightOp (N₁ N₂ : ℕ) :
    unitaryDFT2DOp N₁ N₂ =
      (tensorLeftOp (unitaryDFT1DOp N₁)).trans (tensorRightOp (unitaryDFT1DOp N₂)) := by
  ext v ⟨k₁, k₂⟩
  rw [unitaryDFT2DOp_apply, LinearIsometryEquiv.trans_apply, tensorRightOp_apply,
    unitaryDFT1DOp_def, unitaryOfMatrix_apply]
  simp only [Matrix.mulVec, dotProduct]
  have hleft : ∀ j₂ : Fin N₂,
      (tensorLeftOp (unitaryDFT1DOp N₁) v).ofLp (k₁, j₂) =
        ∑ j₁ : Fin N₁, Matrix.unitaryDFT1D N₁ k₁ j₁ * v.ofLp (j₁, j₂) := fun j₂ ↦ by
    rw [tensorLeftOp_apply, unitaryDFT1DOp_def, unitaryOfMatrix_apply]
    simp [Matrix.mulVec, dotProduct]
  simp_rw [hleft, Finset.mul_sum, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  ring

/-- Commuted tensor-factorization of `unitaryDFT2DOp N₁ N₂`: $(I_{N_1} \otimes F_{N_2})$ followed
by $(F_{N_1} \otimes I_{N_2})$. -/
theorem unitaryDFT2DOp_eq_tensorRightOp_trans_tensorLeftOp (N₁ N₂ : ℕ) :
    unitaryDFT2DOp N₁ N₂ =
      (tensorRightOp (unitaryDFT1DOp N₂)).trans (tensorLeftOp (unitaryDFT1DOp N₁)) := by
  ext v ⟨k₁, k₂⟩
  rw [unitaryDFT2DOp_apply, LinearIsometryEquiv.trans_apply, tensorLeftOp_apply,
    unitaryDFT1DOp_def, unitaryOfMatrix_apply]
  simp only [Matrix.mulVec, dotProduct]
  have hright : ∀ j₁ : Fin N₁,
      (tensorRightOp (unitaryDFT1DOp N₂) v).ofLp (j₁, k₂) =
        ∑ j₂ : Fin N₂, Matrix.unitaryDFT1D N₂ k₂ j₂ * v.ofLp (j₁, j₂) := fun j₁ ↦ by
    rw [tensorRightOp_apply, unitaryDFT1DOp_def, unitaryOfMatrix_apply]
    simp [Matrix.mulVec, dotProduct]
  simp_rw [hright, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  ring

private lemma tensorRightOp_symm_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (U : EuclideanSpace ℂ ι₂ ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι₂) :
    (tensorRightOp (ι₁ := ι₁) U).symm = tensorRightOp U.symm := by
  refine LinearIsometryEquiv.ext fun w ↦ (tensorRightOp (ι₁ := ι₁) U).injective ?_
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext ⟨a', b'⟩
  rw [tensorRightOp_apply]
  have hslice : WithLp.toLp 2 (fun b'' : ι₂ ↦
      (tensorRightOp (ι₁ := ι₁) U.symm w).ofLp (a', b'')) =
      U.symm (WithLp.toLp 2 fun b'' ↦ w.ofLp (a', b'')) := by
    ext b''; rw [WithLp.ofLp_toLp, tensorRightOp_apply]
  rw [hslice, LinearIsometryEquiv.apply_symm_apply, WithLp.ofLp_toLp]

/-- Adjoint factorization of `unitaryDFT2DOp N₁ N₂`. -/
theorem unitaryDFT2DOp_symm_eq (N₁ N₂ : ℕ) :
    (unitaryDFT2DOp N₁ N₂).symm =
      (tensorLeftOp (unitaryDFT1DOp N₁).symm).trans (tensorRightOp (unitaryDFT1DOp N₂).symm) := by
  rw [unitaryDFT2DOp_eq_tensorRightOp_trans_tensorLeftOp, LinearIsometryEquiv.symm_trans,
    tensorLeftOp_symm, tensorRightOp_symm_eq]

/-- Tensor-field 2D unitary DFT operator $F_{N_1, N_2} \otimes I_D$ on
`EuclideanSpace ℂ ((Fin N₁ × Fin N₂) × Fin D)`. -/
noncomputable def tensorFieldDFTOp (N₁ N₂ D : ℕ) :
    EuclideanSpace ℂ ((Fin N₁ × Fin N₂) × Fin D) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Fin N₁ × Fin N₂) × Fin D) :=
  tensorLeftOp (ι₂ := Fin D) (unitaryDFT2DOp N₁ N₂)

/-- Definitional expansion of `tensorFieldDFTOp`. -/
lemma tensorFieldDFTOp_def (N₁ N₂ D : ℕ) :
    tensorFieldDFTOp N₁ N₂ D = tensorLeftOp (ι₂ := Fin D) (unitaryDFT2DOp N₁ N₂) := by rfl

/-- Coordinate evaluation of `tensorFieldDFTOp`. -/
@[grind =] lemma tensorFieldDFTOp_apply (N₁ N₂ D : ℕ)
    (v : EuclideanSpace ℂ ((Fin N₁ × Fin N₂) × Fin D)) (p : Fin N₁ × Fin N₂) (d : Fin D) :
    (tensorFieldDFTOp N₁ N₂ D v).ofLp (p, d) =
      (unitaryDFT2DOp N₁ N₂ (WithLp.toLp 2 fun q ↦ v.ofLp (q, d))).ofLp p := by
  rw [tensorFieldDFTOp_def, tensorLeftOp_apply]

end UnitaryDFTOps

/-! ### Big-endian bitstring equivalence and qubit-register QFT operators -/

section BitstringEquiv

/-- Big-endian natural value $\sum_{i=0}^{n-1} x_i 2^{n - 1 - i}$ of a bitstring. -/
def bitstringVal (n : ℕ) (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if x i then 2 ^ (n - 1 - i.val) else 0

/-- Step formula for `bitstringVal` under `Fin.cons`. -/
lemma bitstringVal_cons (n : ℕ) (b : Bool) (x : Fin n → Bool) :
    bitstringVal (n + 1) (Fin.cons b x) = (if b then 2 ^ n else 0) + bitstringVal n x := by
  dsimp only [bitstringVal]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.val_zero, Nat.add_sub_cancel, tsub_zero, Fin.cons_succ,
    Fin.val_succ]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : n - (i.val + 1) = n - 1 - i.val := by omega
  rw [hsub]

/-- Strict upper bound `bitstringVal n x < 2 ^ n`. -/
lemma bitstringVal_lt (n : ℕ) (x : Fin n → Bool) : bitstringVal n x < 2 ^ n := by
  induction n with
  | zero => simp [bitstringVal]
  | succ n ih =>
    have hcons : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
    rw [hcons, bitstringVal_cons]
    have hlt := ih (Fin.tail x)
    cases x 0 <;> simp [Nat.pow_succ] <;> omega

/-- Inverse binary expansion mapping `k : Fin (2 ^ n)` to big-endian bitstring. -/
def finToBitstring (n : ℕ) (k : Fin (2 ^ n)) : Fin n → Bool :=
  fun i ↦ decide ((k.val / 2 ^ (n - 1 - i.val)) % 2 = 1)

private lemma bit_div_pow_mod_two_eq_of_add {a b m q : ℕ} (ha : a = 2 ^ (m + 1) * q + b) :
    (a / 2 ^ m) % 2 = (b / 2 ^ m) % 2 := by
  have h2m : 0 < 2 ^ m := by positivity
  rw [ha, show 2 ^ (m + 1) * q + b = b + (2 * q) * 2 ^ m by rw [Nat.pow_succ]; ring,
    Nat.add_mul_div_right _ _ h2m]
  omega

/-- Left inverse property for `bitstringFinEquiv`. -/
lemma finToBitstring_bitstringVal (n : ℕ) (x : Fin n → Bool) :
    finToBitstring n ⟨bitstringVal n x, bitstringVal_lt n x⟩ = x := by
  induction n with
  | zero => ext i; exact i.elim0
  | succ n ih =>
    have hcons : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
    rw [hcons]
    ext i
    have hval : bitstringVal (n + 1) (Fin.cons (x 0) (Fin.tail x)) =
        (if x 0 then 2 ^ n else 0) + bitstringVal n (Fin.tail x) :=
      bitstringVal_cons n (x 0) (Fin.tail x)
    dsimp only [finToBitstring]
    simp only [hval]
    have hlt : bitstringVal n (Fin.tail x) < 2 ^ n := bitstringVal_lt n (Fin.tail x)
    have hpow : 0 < 2 ^ n := by positivity
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, Nat.add_sub_cancel, tsub_zero, Fin.cons_zero]
      cases x 0
      · simp [Nat.div_eq_of_lt hlt]
      · simp [Nat.add_div_of_dvd_right (dvd_refl (2 ^ n)), Nat.div_self hpow,
          Nat.div_eq_of_lt hlt]
    | succ j =>
      simp only [Fin.val_succ, Nat.add_sub_cancel, Fin.cons_succ]
      have hj := j.isLt
      have hpow_eq : 2 ^ n = 2 ^ ((n - 1 - j.val) + 1) * 2 ^ j.val := by
        rw [← pow_add]; congr 1; omega
      have hmod : (((if x 0 then 2 ^ n else 0) + bitstringVal n (Fin.tail x)) /
          2 ^ (n - 1 - j.val)) % 2 =
          (bitstringVal n (Fin.tail x) / 2 ^ (n - 1 - j.val)) % 2 := by
        cases x 0
        · simp
        · exact bit_div_pow_mod_two_eq_of_add (b := bitstringVal n (Fin.tail x))
            (q := 2 ^ j.val) (m := n - 1 - j.val) (by simp [hpow_eq])
      have hsub : n - (j.val + 1) = n - 1 - j.val := by omega
      have ihj := congrFun (ih (Fin.tail x)) j
      dsimp only [finToBitstring] at ihj
      rw [hsub, hmod]
      exact ihj

/-- Right inverse property for `bitstringFinEquiv`. -/
lemma bitstringVal_finToBitstring (n : ℕ) (k : Fin (2 ^ n)) :
    bitstringVal n (finToBitstring n k) = k.val := by
  induction n with
  | zero => have hk := k.isLt; simp only [pow_zero] at hk; simp [bitstringVal]
  | succ n ih =>
    have htail : Fin.tail (finToBitstring (n + 1) k) =
        finToBitstring n ⟨k.val % 2 ^ n, Nat.mod_lt _ (by positivity)⟩ := by
      ext j
      dsimp only [Fin.tail, finToBitstring]
      have hj := j.isLt
      have hsub : n + 1 - 1 - j.succ.val = n - 1 - j.val := by simp [Fin.val_succ]; omega
      rw [hsub]
      have hdiv : k.val = 2 ^ ((n - 1 - j.val) + 1) * (k.val / 2 ^ n * 2 ^ j.val) +
          k.val % 2 ^ n := by
        have h1 := Nat.div_add_mod k.val (2 ^ n)
        have hpow_eq : 2 ^ n = 2 ^ ((n - 1 - j.val) + 1) * 2 ^ j.val := by
          rw [← pow_add]; congr 1; omega
        calc k.val = 2 ^ n * (k.val / 2 ^ n) + k.val % 2 ^ n := h1.symm
          _ = 2 ^ ((n - 1 - j.val) + 1) * (k.val / 2 ^ n * 2 ^ j.val) + k.val % 2 ^ n := by
            rw [hpow_eq]; ring
      rw [bit_div_pow_mod_two_eq_of_add hdiv]
    have hcons : finToBitstring (n + 1) k =
        Fin.cons (finToBitstring (n + 1) k 0) (Fin.tail (finToBitstring (n + 1) k)) :=
      (Fin.cons_self_tail _).symm
    rw [hcons, bitstringVal_cons, htail, ih ⟨k.val % 2 ^ n, Nat.mod_lt _ (by positivity)⟩]
    dsimp only [finToBitstring]
    simp only [Fin.val_zero, Nat.add_sub_cancel, tsub_zero]
    have hk_lt : k.val < 2 * 2 ^ n := by simpa [Nat.pow_succ, mul_comm] using k.isLt
    have hdm := Nat.div_add_mod k.val (2 ^ n)
    by_cases hlt : k.val < 2 ^ n
    · have hq : k.val / 2 ^ n = 0 := Nat.div_eq_of_lt hlt
      rw [hq] at hdm ⊢; simp only [Nat.zero_mod, zero_ne_one, decide_false, Bool.false_eq_true,
        ↓reduceIte, Nat.mul_zero, zero_add] at hdm ⊢; exact hdm
    · have hge : 2 ^ n ≤ k.val := Nat.le_of_not_lt hlt
      have hsub_lt : k.val - 2 ^ n < 2 ^ n := by omega
      have hq : k.val / 2 ^ n = 1 := by
        rw [← Nat.add_sub_cancel' hge, Nat.add_div_left _ (by positivity),
          Nat.div_eq_of_lt hsub_lt]
      rw [hq] at hdm ⊢; simp only [Nat.one_mod, decide_true, ↓reduceIte, Nat.mul_one] at hdm ⊢
      linarith

/-- Canonical big-endian binary bijection `bitstringFinEquiv n : (Fin n → Bool) ≃ Fin (2 ^ n)`,
mapping $x \mapsto \sum_{i=0}^{n-1} x_i 2^{n - 1 - i}$. -/
def bitstringFinEquiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) where
  toFun x := ⟨bitstringVal n x, bitstringVal_lt n x⟩
  invFun k := finToBitstring n k
  left_inv := finToBitstring_bitstringVal n
  right_inv k := Fin.ext (bitstringVal_finToBitstring n k)

/-- Integer value of `bitstringFinEquiv n x`. -/
lemma bitstringFinEquiv_apply_val (n : ℕ) (x : Fin n → Bool) :
    (bitstringFinEquiv n x).val = ∑ i : Fin n, if x i then 2 ^ (n - 1 - i.val) else 0 := by
  rfl

/-- Base case `n = 0` of `bitstringFinEquiv`. -/
theorem bitstringFinEquiv_zero (x : Fin 0 → Bool) :
    bitstringFinEquiv 0 x = 0 := Fin.ext (by omega)

/-- The all-`false` bitstring maps to `0` under `bitstringFinEquiv`. -/
@[simp] theorem bitstringFinEquiv_false (n : ℕ) :
    bitstringFinEquiv n (fun _ ↦ false) = 0 := by
  apply Fin.ext; simp [bitstringFinEquiv_apply_val]

/-- Big-endian step formula for `Fin.cons`: prepending MSB `b` adds `b ? 2^n : 0`. -/
theorem bitstringFinEquiv_cons (n : ℕ) (b : Bool) (x : Fin n → Bool) :
    (bitstringFinEquiv (n + 1) (Fin.cons b x)).val =
      (if b then 2 ^ n else 0) + (bitstringFinEquiv n x).val :=
  bitstringVal_cons n b x

/-- Big-endian step formula for `Fin.snoc`: appending LSB `b` doubles and adds `b ? 1 : 0`. -/
theorem bitstringFinEquiv_snoc (n : ℕ) (x : Fin n → Bool) (b : Bool) :
    (bitstringFinEquiv (n + 1) (Fin.snoc x b)).val =
      2 * (bitstringFinEquiv n x).val + (if b then 1 else 0) := by
  rw [bitstringFinEquiv_apply_val, bitstringFinEquiv_apply_val, Fin.sum_univ_castSucc,
    Fin.snoc_last, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.snoc_castSucc, Fin.val_castSucc]
  have hi := i.isLt
  have hpow : 2 ^ (n - i.val) = 2 * 2 ^ (n - 1 - i.val) := by
    rw [show n - i.val = (n - 1 - i.val) + 1 by omega, pow_succ']
  cases x i
  · simp
  · simp [hpow]

/-- Canonical Hilbert-space isomorphism `QubitSpace n ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (2 ^ n))`
induced by `bitstringFinEquiv n`. -/
noncomputable def qubitFinEquiv (n : ℕ) :
    QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (2 ^ n)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bitstringFinEquiv n)

/-- Coordinate evaluation of `qubitFinEquiv`. -/
@[simp, grind =] lemma qubitFinEquiv_apply (n : ℕ) (ψ : QuantumInformation.QubitSpace n)
    (k : Fin (2 ^ n)) :
    (qubitFinEquiv n ψ).ofLp k = ψ.ofLp ((bitstringFinEquiv n).symm k) := by rfl

/-- Coordinate evaluation of `(qubitFinEquiv n).symm`. -/
@[simp, grind =] lemma qubitFinEquiv_symm_apply (n : ℕ) (v : EuclideanSpace ℂ (Fin (2 ^ n)))
    (x : Fin n → Bool) :
    ((qubitFinEquiv n).symm v).ofLp x = v.ofLp (bitstringFinEquiv n x) := by
  rw [qubitFinEquiv, LinearIsometryEquiv.piLpCongrLeft_symm]; rfl

/-- Action of `qubitFinEquiv n` on a computational basis ket $|x\rangle$. -/
@[simp] theorem qubitFinEquiv_ket (n : ℕ) (x : Fin n → Bool) :
    qubitFinEquiv n (QuantumInformation.ket x) =
      EuclideanSpace.single (bitstringFinEquiv n x) 1 := by
  ext k
  simp only [qubitFinEquiv_apply, QuantumInformation.ket_apply, EuclideanSpace.single,
    PiLp.single_apply, Equiv.symm_apply_eq]

/-- Positive-phase $n$-qubit QFT ($\exp(+2\pi i j k / 2^n)$) on `QubitSpace n`, conjugated from
`QuantumQuery.qftUnitary`. -/
noncomputable def qftQubitPositiveOp (n : ℕ) :
    QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n :=
  (qubitFinEquiv n).trans
    ((QuantumQuery.qftUnitary (Nat.one_le_pow n 2 (by norm_num))).trans (qubitFinEquiv n).symm)

/-- Negative-phase $n$-qubit QFT ($\exp(-2\pi i j k / 2^n)$) on `QubitSpace n`, conjugated from
`unitaryDFT1DOp (2 ^ n)`. -/
noncomputable def qftQubitNegativeOp (n : ℕ) :
    QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n :=
  (qubitFinEquiv n).trans ((unitaryDFT1DOp (2 ^ n)).trans (qubitFinEquiv n).symm)

/-- Adjoint of `qftQubitNegativeOp n` is `qftQubitPositiveOp n`. -/
@[simp] theorem qftQubitNegativeOp_symm (n : ℕ) :
    (qftQubitNegativeOp n).symm = qftQubitPositiveOp n := by
  dsimp only [qftQubitNegativeOp, qftQubitPositiveOp]
  rw [LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.symm_symm, unitaryDFT1DOp_symm_eq_qftUnitary,
    LinearIsometryEquiv.trans_assoc]

/-- Adjoint of `qftQubitPositiveOp n` is `qftQubitNegativeOp n`. -/
@[simp] theorem qftQubitPositiveOp_symm (n : ℕ) :
    (qftQubitPositiveOp n).symm = qftQubitNegativeOp n := by
  rw [← qftQubitNegativeOp_symm, LinearIsometryEquiv.symm_symm]

/-- Exact basis-ket entry formula for `qftQubitPositiveOp n`. -/
theorem qftQubitPositiveOp_ket_apply (n : ℕ) (x y : Fin n → Bool) :
    (qftQubitPositiveOp n (QuantumInformation.ket x)).ofLp y =
      (Real.sqrt ((2 ^ n : ℕ) : ℝ) : ℂ)⁻¹ *
        Complex.exp (Complex.I * ((2 * Real.pi *
          ((bitstringFinEquiv n x).val * (bitstringFinEquiv n y).val : ℤ) : ℝ) /
            ((2 ^ n : ℕ) : ℝ))) := by
  dsimp only [qftQubitPositiveOp]
  rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    qubitFinEquiv_symm_apply, QuantumQuery.qftUnitary_apply, qubitFinEquiv_ket]
  simp only [Complex.ofReal_inv, EuclideanSpace.single, PiLp.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, QuantumQuery.qftPhase_def]

/-- Exact basis-ket entry formula for `qftQubitNegativeOp n`. -/
theorem qftQubitNegativeOp_ket_apply (n : ℕ) (x y : Fin n → Bool) :
    (qftQubitNegativeOp n (QuantumInformation.ket x)).ofLp y =
      (Real.sqrt ((2 ^ n : ℕ) : ℝ) : ℂ)⁻¹ *
        Complex.exp (-(2 * ↑Real.pi * Complex.I *
          ((bitstringFinEquiv n y).val : ℂ) * ((bitstringFinEquiv n x).val : ℂ) /
            ((2 ^ n : ℕ) : ℂ))) := by
  dsimp only [qftQubitNegativeOp]
  rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    qubitFinEquiv_symm_apply, unitaryDFT1DOp_apply, qubitFinEquiv_ket]
  simp only [EuclideanSpace.single, PiLp.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end BitstringEquiv

/-! ### Explicit gate-level $n$-qubit QFT circuit and correctness theorem -/

section GateLevelQFT

/-- Sequential left-to-right composition `(Us 0).trans ... .trans (Us (m - 1))`. -/
noncomputable def seqComposeOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    ∀ m : ℕ, (Fin m → (H ≃ₗᵢ[ℂ] H)) → (H ≃ₗᵢ[ℂ] H)
  | 0, _ => LinearIsometryEquiv.refl ℂ H
  | m + 1, Us => (seqComposeOp m (fun i ↦ Us i.castSucc)).trans (Us (Fin.last m))

/-- Empty sequential composition is the identity equivalence. -/
@[simp] lemma seqComposeOp_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Us : Fin 0 → (H ≃ₗᵢ[ℂ] H)) :
    seqComposeOp 0 Us = LinearIsometryEquiv.refl ℂ H := by rfl

/-- Step expansion of sequential composition. -/
lemma seqComposeOp_succ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (m : ℕ) (Us : Fin (m + 1) → (H ≃ₗᵢ[ℂ] H)) :
    seqComposeOp (m + 1) Us =
      (seqComposeOp m (fun i ↦ Us i.castSucc)).trans (Us (Fin.last m)) := by rfl

/-- Single-qubit QFT rotation block at site $j \in \mathrm{Fin}\,n$: applies $H_j$ followed by
controlled-$U_1(\pi / 2^m)$ with control $j + m$ and target $j$ for $m = 1, \dots, n - 1 - j$. -/
noncomputable def qftRotationBlock (n : ℕ) (j : Fin n) :
    QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n :=
  (qubitGateOp n j hadamardEquiv).trans
    (seqComposeOp (n - 1 - j.val) fun r : Fin (n - 1 - j.val) ↦
      qubitControlledOp n ⟨j.val + (r.val + 1), by omega⟩ j
        (by simp [Fin.ext_iff])
        (u1Equiv (Real.pi / (2 : ℝ) ^ (r.val + 1))))

/-- SWAP-free $n$-qubit QFT circuit: sequential composition of `qftRotationBlock n j` for
$j = 0, \dots, n - 1$. -/
noncomputable def qftNoSwapCircuitOp (n : ℕ) :
    QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n :=
  seqComposeOp n (qftRotationBlock n)

/-- Bitstring-reversal bijection `x ↦ x ∘ Fin.rev` on `Fin n → Bool`. -/
def bitReverseEquiv (n : ℕ) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun x := x ∘ Fin.rev
  invFun x := x ∘ Fin.rev
  left_inv x := by ext j; simp
  right_inv x := by ext j; simp

/-- Bit-reversal permutation unitary on `QubitSpace n` sending
$|x\rangle \mapsto |x \circ \mathrm{rev}\rangle$. -/
noncomputable def qubitBitReverseOp (n : ℕ) :
    QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bitReverseEquiv n)

/-- Coordinate evaluation of `qubitBitReverseOp n`. -/
@[simp, grind =] lemma qubitBitReverseOp_apply (n : ℕ)
    (ψ : QuantumInformation.QubitSpace n) (x : Fin n → Bool) :
    (qubitBitReverseOp n ψ).ofLp x = ψ.ofLp (x ∘ Fin.rev) := by rfl

/-- `qubitBitReverseOp n` is self-inverse. -/
@[simp] theorem qubitBitReverseOp_symm (n : ℕ) :
    (qubitBitReverseOp n).symm = qubitBitReverseOp n := by
  ext ψ x
  rw [qubitBitReverseOp, LinearIsometryEquiv.piLpCongrLeft_symm]; rfl

/-- Action of `qubitBitReverseOp n` on $|x\rangle$. -/
@[simp] theorem qubitBitReverseOp_ket (n : ℕ) (x : Fin n → Bool) :
    qubitBitReverseOp n (QuantumInformation.ket x) =
      QuantumInformation.ket (x ∘ Fin.rev) := by
  ext y
  rw [qubitBitReverseOp_apply, QuantumInformation.ket_apply, QuantumInformation.ket_apply]
  have heq : y ∘ Fin.rev = x ↔ y = x ∘ Fin.rev :=
    ⟨fun h ↦ by ext j; simpa using congrFun h (Fin.rev j),
      fun h ↦ by ext j; rw [Function.comp_apply, h]; simp⟩
  simp [heq]

/-- For $n = 2$, `qubitBitReverseOp 2` equals `qubitSwapOp 2 0 1`. -/
theorem qubitBitReverseOp_two_eq_qubitSwapOp :
    qubitBitReverseOp 2 = qubitSwapOp 2 0 1 := by
  ext ψ x
  rw [qubitBitReverseOp_apply, qubitSwapOp_apply]
  exact congrArg ψ.ofLp (by ext i; fin_cases i <;> rfl)

private lemma ite_true_eq {α : Type*} (P : Prop) {d : Decidable P} (h : P) (a b : α) :
    (@ite α P d a b) = a := by
  split_ifs; rfl

private lemma ite_false_eq {α : Type*} (P : Prop) {d : Decidable P} (h : ¬ P) (a b : α) :
    (@ite α P d a b) = b := by
  split_ifs; rfl

/-- General SWAP-gate decomposition of `qubitBitReverseOp n` into $\lfloor n/2 \rfloor$ qubit
swap gates exchanging site $i$ and site $n - 1 - i$. -/
theorem qubitBitReverseOp_eq_seqComposeOp_qubitSwapOp (n : ℕ) :
    qubitBitReverseOp n = seqComposeOp (n / 2) fun i : Fin (n / 2) ↦
      qubitSwapOp n ⟨i.val, by omega⟩ ⟨n - 1 - i.val, by omega⟩ := by
  have hperm : ∀ (k : ℕ) (hk : k ≤ n / 2) (ψ : QuantumInformation.QubitSpace n)
      (x : Fin n → Bool),
      (seqComposeOp k (fun i : Fin k ↦
        qubitSwapOp n ⟨i.val, by have hi := i.isLt; omega⟩
          ⟨n - 1 - i.val, by have hi := i.isLt; omega⟩) ψ).ofLp x =
        ψ.ofLp (fun j ↦ if j.val < k ∨ n - k ≤ j.val then x (Fin.rev j) else x j) := by
    intro k
    induction k with
    | zero =>
      intro _ ψ x
      simp only [seqComposeOp_zero, LinearIsometryEquiv.coe_refl, id_eq, not_lt_zero,
        Nat.sub_zero, false_or]
      exact congrArg ψ.ofLp (by ext j; simp [not_le_of_gt j.isLt])
    | succ k ih =>
      intro hk ψ x
      rw [seqComposeOp_succ, LinearIsometryEquiv.trans_apply, qubitSwapOp_apply]
      have ih_res := ih (Nat.le_of_lt hk) ψ (x ∘ Equiv.swap ⟨k, by omega⟩ ⟨n - 1 - k, by omega⟩)
      have hcast :
          (seqComposeOp k (fun i : Fin k ↦
            qubitSwapOp n
              ⟨i.castSucc.val, by have hi := i.castSucc.isLt; omega⟩
              ⟨n - 1 - i.castSucc.val, by have hi := i.castSucc.isLt; omega⟩)) =
          (seqComposeOp k (fun i : Fin k ↦
            qubitSwapOp n
              ⟨i.val, by have hi := i.isLt; omega⟩
              ⟨n - 1 - i.val, by have hi := i.isLt; omega⟩)) := rfl
      simp only [Fin.val_last]
      rw [hcast, ih_res]
      refine congrArg ψ.ofLp (by
        ext j
        simp only [Function.comp_apply]
        have hk1 : k < n - 1 - k := by omega
        by_cases hjk : j.val < k ∨ n - k ≤ j.val
        · have hne1 : Fin.rev j ≠ (⟨k, by omega⟩ : Fin n) := fun h ↦ by
            have := congrArg Fin.val h; simp [Fin.rev] at this; omega
          have hne2 : Fin.rev j ≠ (⟨n - 1 - k, by omega⟩ : Fin n) := fun h ↦ by
            have := congrArg Fin.val h; simp [Fin.rev] at this; omega
          have hjk' : j.val < k + 1 ∨ n - (k + 1) ≤ j.val := by omega
          split_ifs
          exact congrArg x (Equiv.swap_apply_of_ne_of_ne hne1 hne2)
        · have hne1 : j ≠ (⟨k, by omega⟩ : Fin n) →
              j ≠ (⟨n - 1 - k, by omega⟩ : Fin n) → ¬ (j.val < k + 1 ∨ n - (k + 1) ≤ j.val) :=
            fun h1 h2 ↦ by
              have hv1 : j.val ≠ k := fun h ↦ h1 (Fin.ext h)
              have hv2 : j.val ≠ n - 1 - k := fun h ↦ h2 (Fin.ext h)
              omega
          by_cases hj0 : j = ⟨k, by omega⟩
          · have hrev : Fin.rev (⟨k, by omega⟩ : Fin n) = ⟨n - 1 - k, by omega⟩ := by
              ext; simp [Fin.rev]; omega
            have h1 : ¬ ((⟨k, by omega⟩ : Fin n).val < k ∨
                n - k ≤ (⟨k, by omega⟩ : Fin n).val) := by dsimp; omega
            have h2 : (⟨k, by omega⟩ : Fin n).val < k + 1 ∨
                n - (k + 1) ≤ (⟨k, by omega⟩ : Fin n).val := by dsimp; omega
            rw [hj0, ite_false_eq _ h1, ite_true_eq _ h2, Equiv.swap_apply_left, hrev]
          · by_cases hj1 : j = ⟨n - 1 - k, by omega⟩
            · have hrev : Fin.rev (⟨n - 1 - k, by omega⟩ : Fin n) = ⟨k, by omega⟩ := by
                ext; simp [Fin.rev]; omega
              have h1 : ¬ ((⟨n - 1 - k, by omega⟩ : Fin n).val < k ∨
                  n - k ≤ (⟨n - 1 - k, by omega⟩ : Fin n).val) := by dsimp; omega
              have h2 : (⟨n - 1 - k, by omega⟩ : Fin n).val < k + 1 ∨
                  n - (k + 1) ≤ (⟨n - 1 - k, by omega⟩ : Fin n).val := by dsimp; omega
              rw [hj1, ite_false_eq _ h1, ite_true_eq _ h2, Equiv.swap_apply_right, hrev]
            · have hjk' := hne1 hj0 hj1
              split_ifs
              exact congrArg x (Equiv.swap_apply_of_ne_of_ne hj0 hj1))
  ext ψ x
  rw [qubitBitReverseOp_apply, hperm (n / 2) le_rfl]
  refine congrArg ψ.ofLp (by
    ext j
    split_ifs with hj
    · rfl
    · have hmid : Fin.rev j = j := by ext; simp [Fin.rev]; omega
      dsimp; rw [hmid])

/-- Full gate-level $n$-qubit Quantum Fourier Transform circuit: `qftNoSwapCircuitOp n` followed
by `qubitBitReverseOp n`. -/
noncomputable def qftCircuitOp (n : ℕ) :
    QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n :=
  (qftNoSwapCircuitOp n).trans (qubitBitReverseOp n)

/-- Definitional expansion of `qftCircuitOp`. -/
lemma qftCircuitOp_def (n : ℕ) :
    qftCircuitOp n = (qftNoSwapCircuitOp n).trans (qubitBitReverseOp n) := by rfl

private lemma qubitGateOp_hadamard_apply {n : ℕ} (q : Fin n)
    (ψ : QuantumInformation.QubitSpace n) (z : Fin n → Bool) :
    (qubitGateOp n q hadamardEquiv ψ).ofLp z =
      (1 / (Real.sqrt 2 : ℂ)) * (ψ.ofLp (Function.update z q false) +
        (if z q then (-1 : ℂ) else 1) * ψ.ofLp (Function.update z q true)) := by
  rw [qubitGateOp_apply, hadamardEquiv_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]
  have h0f : finTwoEquiv (0 : Fin 2) = false := by decide
  have h1t : finTwoEquiv (1 : Fin 2) = true := by decide
  cases hzq : z q
  · have hs : finTwoEquiv.symm false = (0 : Fin 2) := by decide
    simp only [hs, Bool.false_eq_true, ↓reduceIte, one_mul, h0f, h1t]
    simp [QuantumInformation.hadamardMat_apply]; ring
  · have hs : finTwoEquiv.symm true = (1 : Fin 2) := by decide
    simp only [hs, ↓reduceIte, h0f, h1t]
    simp [QuantumInformation.hadamardMat_apply]; ring

private lemma qubitControlledOp_u1_apply {n : ℕ} (c q : Fin n) (hcq : c ≠ q) (lam : ℝ)
    (ψ : QuantumInformation.QubitSpace n) (z : Fin n → Bool) :
    (qubitControlledOp n c q hcq (u1Equiv lam) ψ).ofLp z =
      (if z c && z q then Complex.exp (Complex.I * (lam : ℂ)) else 1) * ψ.ofLp z := by
  rw [qubitControlledOp_apply]
  cases hzc : z c
  · simp
  · simp only [Bool.true_and, ↓reduceIte, qubitGateOp_apply, u1Equiv_apply, WithLp.ofLp_toLp,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h0f : finTwoEquiv (0 : Fin 2) = false := by decide
    have h1t : finTwoEquiv (1 : Fin 2) = true := by decide
    cases hzq : z q
    · have hs : finTwoEquiv.symm false = (0 : Fin 2) := by decide
      have hup : Function.update z q false = z := by
        ext j; by_cases hj : j = q <;> simp [hj, hzq]
      simp [hs, h0f, hup]
    · have hs : finTwoEquiv.symm true = (1 : Fin 2) := by decide
      have hup : Function.update z q true = z := by
        ext j; by_cases hj : j = q <;> simp [hj, hzq]
      simp [hs, h1t, hup]

private lemma seqComposeOp_controlled_u1_apply {n m : ℕ} (q : Fin n)
    (c : Fin m → Fin n) (hc : ∀ r, c r ≠ q) (lam : Fin m → ℝ)
    (ψ : QuantumInformation.QubitSpace n) (z : Fin n → Bool) :
    (seqComposeOp m (fun r ↦ qubitControlledOp n (c r) q (hc r) (u1Equiv (lam r))) ψ).ofLp z =
      (∏ r : Fin m, if z (c r) && z q then Complex.exp (Complex.I * (lam r : ℂ)) else 1) *
        ψ.ofLp z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [seqComposeOp_succ, LinearIsometryEquiv.trans_apply, qubitControlledOp_u1_apply,
      ih (fun r ↦ c r.castSucc) (fun r ↦ hc r.castSucc) (fun r ↦ lam r.castSucc),
      Fin.prod_univ_castSucc]
    ring

private noncomputable def qftStagePhase (n : ℕ) (x : Fin n → Bool) (k : ℕ) (b : Bool) : ℂ :=
  if b then Complex.exp (Complex.I * ((2 * Real.pi * ((bitstringFinEquiv n x).val : ℝ) *
    ((2 ^ k : ℕ) : ℝ)) / ((2 ^ n : ℕ) : ℝ))) else 1

private lemma qftStagePhase_eq_prod {n : ℕ} (x : Fin n → Bool) (k : ℕ) (hk : k < n) (b : Bool) :
    (if x ⟨k, hk⟩ && b then (-1 : ℂ) else 1) *
      (∏ r : Fin (n - 1 - k),
        if x ⟨k + (r.val + 1), by omega⟩ && b
        then Complex.exp (Complex.I * ((Real.pi / (2 : ℝ) ^ (r.val + 1) : ℝ) : ℂ)) else 1) =
      qftStagePhase n x k b := by
  cases b
  · simp [qftStagePhase]
  · simp only [Bool.and_true, qftStagePhase, ↓reduceIte]
    have hexp_pi : (-1 : ℂ) = Complex.exp (Complex.I * (Real.pi : ℂ)) := by
      rw [mul_comm, Complex.exp_pi_mul_I]
    have hprod_split :
        (if x ⟨k, hk⟩ then (-1 : ℂ) else 1) *
          (∏ r : Fin (n - 1 - k),
            if x ⟨k + (r.val + 1), by omega⟩
            then Complex.exp (Complex.I * ((Real.pi / (2 : ℝ) ^ (r.val + 1) : ℝ) : ℂ)) else 1) =
          ∏ m : Fin (n - k),
            if x ⟨k + m.val, by omega⟩
            then Complex.exp (Complex.I * ((Real.pi / (2 : ℝ) ^ m.val : ℝ) : ℂ)) else 1 := by
      have hsucc : n - k = (n - 1 - k) + 1 := by omega
      let e : Fin (n - k) ≃ Fin ((n - 1 - k) + 1) := finCongr hsucc
      have hreidx :
          (∏ m : Fin (n - k), if x ⟨k + m.val, by have := m.isLt; omega⟩
            then Complex.exp (Complex.I * ((Real.pi / (2 : ℝ) ^ m.val : ℝ) : ℂ)) else 1) =
          ∏ q : Fin ((n - 1 - k) + 1),
            if x ⟨k + q.val, by omega⟩
            then Complex.exp (Complex.I * ((Real.pi / (2 : ℝ) ^ q.val : ℝ) : ℂ)) else 1 :=
        Fintype.prod_equiv e _ _ fun m ↦ by simp [e]
      rw [hreidx, Fin.prod_univ_succ]
      congr 1
      simp [hexp_pi]
    rw [hprod_split]
    have hexp_sum :
        (∏ m : Fin (n - k),
          if x ⟨k + m.val, by omega⟩
          then Complex.exp (Complex.I * ((Real.pi / (2 : ℝ) ^ m.val : ℝ) : ℂ)) else 1) =
        Complex.exp (∑ m : Fin (n - k),
          if x ⟨k + m.val, by omega⟩
          then Complex.I * ((Real.pi / (2 : ℝ) ^ m.val : ℝ) : ℂ) else 0) := by
      rw [Complex.exp_sum]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      cases x ⟨k + m.val, by omega⟩ <;> simp
    rw [hexp_sum]
    have hval_split : ((bitstringFinEquiv n x).val : ℂ) =
        (∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l.val < k),
          if x l then ((2 ^ (n - 1 - l.val) : ℕ) : ℂ) else 0) +
        (∑ m : Fin (n - k),
          if x ⟨k + m.val, by omega⟩ then ((2 ^ (n - 1 - (k + m.val)) : ℕ) : ℂ) else 0) := by
      have hsum_cast : ((bitstringFinEquiv n x).val : ℂ) =
          ∑ l : Fin n, if x l then ((2 ^ (n - 1 - l.val) : ℕ) : ℂ) else 0 := by
        rw [bitstringFinEquiv_apply_val, Nat.cast_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_; cases x l <;> simp
      rw [hsum_cast,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin n ↦ l.val < k)]
      congr 1
      refine (Finset.sum_bij (s := Finset.univ)
          (t := Finset.univ.filter (fun l : Fin n ↦ ¬ l.val < k))
          (i := fun m _ ↦ ⟨k + m.val, by have := m.isLt; omega⟩)
          (hi := fun m _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
          (i_inj := fun m₁ _ m₂ _ h ↦ Fin.ext (by
            have hv := congrArg Fin.val h; dsimp at hv; omega))
          (i_surj := fun l hl ↦ ⟨⟨l.val - k, by omega⟩, Finset.mem_univ _,
            Fin.ext (by have hle : ¬ l.val < k := (Finset.mem_filter.mp hl).2; dsimp; omega)⟩)
          (h := fun _ _ ↦ rfl)).symm
    have h2n_ne : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    rw [show Complex.I * ((2 * Real.pi * ((bitstringFinEquiv n x).val : ℝ) * ((2 ^ k : ℕ) : ℝ)) /
        ((2 ^ n : ℕ) : ℝ) : ℂ) =
        ((2 * ↑Real.pi * Complex.I * ((2 ^ k : ℕ) : ℂ) / ((2 ^ n : ℕ) : ℂ)) *
          ((bitstringFinEquiv n x).val : ℂ)) by push_cast; ring]
    rw [hval_split, mul_add, Complex.exp_add]
    have hupper : Complex.exp ((2 * ↑Real.pi * Complex.I * ((2 ^ k : ℕ) : ℂ) / ((2 ^ n : ℕ) : ℂ)) *
        ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l.val < k),
          if x l then ((2 ^ (n - 1 - l.val) : ℕ) : ℂ) else 0) = 1 := by
      let S : ℤ := ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l.val < k),
        if x l then (2 ^ (k - 1 - l.val) : ℤ) else 0
      have harg : (2 * ↑Real.pi * Complex.I * ((2 ^ k : ℕ) : ℂ) / ((2 ^ n : ℕ) : ℂ)) *
          (∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l.val < k),
            if x l then ((2 ^ (n - 1 - l.val) : ℕ) : ℂ) else 0) =
          (S : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        rw [Finset.mul_sum]
        have hsum_eq : (∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l.val < k),
            (2 * ↑Real.pi * Complex.I * ((2 ^ k : ℕ) : ℂ) / ((2 ^ n : ℕ) : ℂ)) *
              if x l then ((2 ^ (n - 1 - l.val) : ℕ) : ℂ) else 0) =
            ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l.val < k),
              (if x l then ((2 ^ (k - 1 - l.val) : ℤ) : ℂ) else 0) *
                (2 * ↑Real.pi * Complex.I) := by
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          have hlk : l.val < k := (Finset.mem_filter.mp hl).2
          cases x l
          · simp
          · simp only [↓reduceIte]
            have hpow : ((2 ^ k : ℕ) : ℂ) * ((2 ^ (n - 1 - l.val) : ℕ) : ℂ) =
                ((2 ^ n : ℕ) : ℂ) * ((2 ^ (k - 1 - l.val) : ℤ) : ℂ) := by
              have hnat : 2 ^ k * 2 ^ (n - 1 - l.val) = 2 ^ n * 2 ^ (k - 1 - l.val) := by
                rw [← pow_add, ← pow_add]; congr 1; omega
              exact_mod_cast hnat
            calc (2 * ↑Real.pi * Complex.I * ((2 ^ k : ℕ) : ℂ) / ((2 ^ n : ℕ) : ℂ)) *
                  ((2 ^ (n - 1 - l.val) : ℕ) : ℂ)
                = (2 * ↑Real.pi * Complex.I) *
                    (((2 ^ k : ℕ) : ℂ) * ((2 ^ (n - 1 - l.val) : ℕ) : ℂ)) /
                    ((2 ^ n : ℕ) : ℂ) := by ring
              _ = (2 * ↑Real.pi * Complex.I) *
                    (((2 ^ n : ℕ) : ℂ) * ((2 ^ (k - 1 - l.val) : ℤ) : ℂ)) /
                    ((2 ^ n : ℕ) : ℂ) := by rw [hpow]
              _ = ((2 ^ (k - 1 - l.val) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
                  field_simp [h2n_ne]
        rw [hsum_eq, ← Finset.sum_mul]
        congr 1
        dsimp only [S]
        push_cast
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        cases x l <;> simp
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [hupper, one_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    cases x ⟨k + m.val, by omega⟩
    · simp
    · simp only [↓reduceIte]
      have hpow : 2 * ((2 ^ k : ℕ) : ℂ) * ((2 ^ (n - 1 - (k + m.val)) : ℕ) : ℂ) *
          ((2 : ℝ) ^ m.val : ℂ) = ((2 ^ n : ℕ) : ℂ) := by
        have hnat : 2 * 2 ^ k * 2 ^ (n - 1 - (k + m.val)) * 2 ^ m.val = 2 ^ n := by
          have hm := m.isLt
          rw [show 2 * 2 ^ k = 2 ^ (k + 1) by rw [pow_succ]; ring, ← pow_add, ← pow_add]
          congr 1; omega
        exact_mod_cast hnat
      have h2m_ne : (2 : ℂ) ^ m.val ≠ 0 := pow_ne_zero m.val (by norm_num)
      have h2n_ne' : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      push_cast at hpow ⊢
      calc Complex.I * (↑Real.pi / (2 : ℂ) ^ m.val)
          = (Complex.I * ↑Real.pi * (2 : ℂ) ^ n) / ((2 : ℂ) ^ n * (2 : ℂ) ^ m.val) := by
              field_simp [h2n_ne', h2m_ne]
        _ = (Complex.I * ↑Real.pi *
              (2 * (2 : ℂ) ^ k * (2 : ℂ) ^ (n - 1 - (k + m.val)) * (2 : ℂ) ^ m.val)) /
              ((2 : ℂ) ^ n * (2 : ℂ) ^ m.val) := by rw [← hpow]
        _ = 2 * ↑Real.pi * Complex.I * (2 : ℂ) ^ k / (2 : ℂ) ^ n *
              (2 : ℂ) ^ (n - 1 - (k + m.val)) := by field_simp [h2n_ne', h2m_ne]

private noncomputable def qftPrefixOp (n k : ℕ) (hk : k ≤ n) :
    QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n :=
  seqComposeOp k fun i : Fin k ↦ qftRotationBlock n ⟨i.val, lt_of_lt_of_le i.isLt hk⟩

private lemma qftPrefixOp_ket_apply (n k : ℕ) (hk : k ≤ n) (x z : Fin n → Bool) :
    (qftPrefixOp n k hk (QuantumInformation.ket x)).ofLp z =
      if ∀ j : Fin n, k ≤ j.val → z j = x j
      then (Real.sqrt ((2 ^ k : ℕ) : ℝ) : ℂ)⁻¹ *
        ∏ i : Fin k, qftStagePhase n x i.val (z ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)
      else 0 := by
  induction k generalizing z with
  | zero =>
    simp only [qftPrefixOp, seqComposeOp_zero, LinearIsometryEquiv.coe_refl, id_eq,
      Nat.zero_le, forall_true_left, pow_zero, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one,
      inv_one, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    have hfun : (∀ j : Fin n, z j = x j) ↔ z = x := ⟨funext, fun h j ↦ by rw [h]⟩
    simp [hfun, QuantumInformation.ket_apply]
  | succ k ih =>
    have hstep : qftPrefixOp n (k + 1) hk =
        (qftPrefixOp n k (Nat.le_of_lt hk)).trans (qftRotationBlock n ⟨k, hk⟩) := by
      dsimp only [qftPrefixOp]
      rw [seqComposeOp_succ]
      rfl
    let q : Fin n := ⟨k, hk⟩
    let ψ : QuantumInformation.QubitSpace n := qftPrefixOp n k (Nat.le_of_lt hk)
      (QuantumInformation.ket x)
    have hlhs : ((qftPrefixOp n k (Nat.le_of_lt hk)).trans (qftRotationBlock n ⟨k, hk⟩)
        (QuantumInformation.ket x)).ofLp z = (qftRotationBlock n q ψ).ofLp z := rfl
    rw [hstep, hlhs]
    dsimp only [qftRotationBlock]
    rw [LinearIsometryEquiv.trans_apply, seqComposeOp_controlled_u1_apply,
      qubitGateOp_hadamard_apply]
    by_cases htail : ∀ j : Fin n, k + 1 ≤ j.val → z j = x j
    · rw [ite_true_eq _ htail]
      have hupd : ∀ b : Bool,
          (∀ j : Fin n, k ≤ j.val → Function.update z q b j = x j) ↔ b = x q := fun b ↦ by
        refine ⟨fun h ↦ by simpa [q] using h q (le_refl k), fun hb j hj ↦ ?_⟩
        by_cases hjq : j = q
        · subst hjq; simp [hb]
        · have hj1 : k + 1 ≤ j.val := by
            have hne : j.val ≠ k := fun heq ↦ hjq (Fin.ext heq)
            omega
          simp [hjq, htail j hj1]
      have hψ_false : ψ.ofLp (Function.update z q false) =
          if x q = false then (Real.sqrt ((2 ^ k : ℕ) : ℝ) : ℂ)⁻¹ *
            ∏ i : Fin k, qftStagePhase n x i.val (z ⟨i.val, by omega⟩) else 0 := by
        dsimp only [ψ]
        rw [ih (Nat.le_of_lt hk) (Function.update z q false)]
        by_cases hxq : x q = false
        · rw [ite_true_eq _ ((hupd false).mpr hxq.symm), ite_true_eq _ hxq]
          congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hne : (⟨i.val, by omega⟩ : Fin n) ≠ q := by simp [q, Fin.ext_iff]; omega
          simp [hne]
        · rw [ite_false_eq _ (fun h ↦ hxq ((hupd false).mp h).symm), ite_false_eq _ hxq]
      have hψ_true : ψ.ofLp (Function.update z q true) =
          if x q = true then (Real.sqrt ((2 ^ k : ℕ) : ℝ) : ℂ)⁻¹ *
            ∏ i : Fin k, qftStagePhase n x i.val (z ⟨i.val, by omega⟩) else 0 := by
        dsimp only [ψ]
        rw [ih (Nat.le_of_lt hk) (Function.update z q true)]
        by_cases hxq : x q = true
        · rw [ite_true_eq _ ((hupd true).mpr hxq.symm), ite_true_eq _ hxq]
          congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hne : (⟨i.val, by omega⟩ : Fin n) ≠ q := by simp [q, Fin.ext_iff]; omega
          simp [hne]
        · rw [ite_false_eq _ (fun h ↦ hxq ((hupd true).mp h).symm), ite_false_eq _ hxq]
      have hsqrt_pow : (1 / (Real.sqrt 2 : ℂ)) * (Real.sqrt ((2 ^ k : ℕ) : ℝ) : ℂ)⁻¹ =
          (Real.sqrt ((2 ^ (k + 1) : ℕ) : ℝ) : ℂ)⁻¹ := by
        rw [one_div, ← mul_inv, ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity),
          show (2 : ℝ) * ((2 ^ k : ℕ) : ℝ) = ((2 ^ (k + 1) : ℕ) : ℝ) by
            rw [Nat.pow_succ]; push_cast; ring]
      have hH_val :
          (ψ.ofLp (Function.update z q false) +
            (if z q then (-1 : ℂ) else 1) * ψ.ofLp (Function.update z q true)) =
          (if x q && z q then (-1 : ℂ) else 1) *
            ((Real.sqrt ((2 ^ k : ℕ) : ℝ) : ℂ)⁻¹ *
              ∏ i : Fin k, qftStagePhase n x i.val (z ⟨i.val, by omega⟩)) := by
        rw [hψ_false, hψ_true]
        cases x q <;> cases z q <;> simp
      have hctrl_val :
          (∏ r : Fin (n - 1 - k),
            if z ⟨k + (r.val + 1), by omega⟩ && z q
            then Complex.exp (Complex.I * ((Real.pi / (2 : ℝ) ^ (r.val + 1) : ℝ) : ℂ)) else 1) =
          ∏ r : Fin (n - 1 - k),
            if x ⟨k + (r.val + 1), by omega⟩ && z q
            then Complex.exp (Complex.I * ((Real.pi / (2 : ℝ) ^ (r.val + 1) : ℝ) : ℂ)) else 1 := by
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        rw [htail ⟨k + (r.val + 1), by omega⟩ (by dsimp; omega)]
      rw [hctrl_val, hH_val, Fin.prod_univ_castSucc]
      have hprod_eq :
          (∏ i : Fin k, qftStagePhase n x i.castSucc.val
            (z ⟨i.castSucc.val, lt_of_lt_of_le i.castSucc.isLt hk⟩)) *
            qftStagePhase n x (Fin.last k).val (z ⟨(Fin.last k).val, hk⟩) =
          (∏ i : Fin k, qftStagePhase n x i.val (z ⟨i.val, by omega⟩)) *
            qftStagePhase n x k (z q) := rfl
      rw [hprod_eq, ← qftStagePhase_eq_prod x k hk (z q)]
      rw [← hsqrt_pow]
      ring
    · rw [ite_false_eq _ htail]
      push Not at htail
      rcases htail with ⟨j₀, hj₀k, hj₀ne⟩
      have hneq_q : j₀ ≠ q := fun heq ↦ by rw [heq] at hj₀k; dsimp [q] at hj₀k; omega
      have hψ_zero : ∀ b : Bool, ψ.ofLp (Function.update z q b) = 0 := fun b ↦ by
        dsimp only [ψ]
        rw [ih (Nat.le_of_lt hk) (Function.update z q b)]
        have hnot : ¬ ∀ j : Fin n, k ≤ j.val → Function.update z q b j = x j := fun h ↦ by
          have := h j₀ (by omega)
          rw [Function.update_of_ne hneq_q] at this
          exact hj₀ne this
        exact ite_false_eq _ hnot _ _
      rw [hψ_zero false, hψ_zero true, mul_zero, add_zero, mul_zero, mul_zero]

/-- Exact basis-ket entry formula for `qftCircuitOp n`: every entry of `qftCircuitOp n |x⟩`
equals $2^{-n/2} \exp(+2\pi i \mathrm{val}(x)\mathrm{val}(y) / 2^n)$. -/
theorem qftCircuitOp_ket_apply (n : ℕ) (x y : Fin n → Bool) :
    (qftCircuitOp n (QuantumInformation.ket x)).ofLp y =
      (Real.sqrt ((2 ^ n : ℕ) : ℝ) : ℂ)⁻¹ *
        Complex.exp (Complex.I * ((2 * Real.pi *
          ((bitstringFinEquiv n x).val * (bitstringFinEquiv n y).val : ℤ) : ℝ) /
            ((2 ^ n : ℕ) : ℝ))) := by
  have hprefix : qftNoSwapCircuitOp n = qftPrefixOp n n le_rfl := rfl
  rw [qftCircuitOp_def, LinearIsometryEquiv.trans_apply, qubitBitReverseOp_apply, hprefix,
    qftPrefixOp_ket_apply n n le_rfl x (y ∘ Fin.rev)]
  have hvac : ∀ j : Fin n, n ≤ j.val → (y ∘ Fin.rev) j = x j := fun j hj ↦ by
    exfalso; exact absurd hj (not_le_of_gt j.isLt)
  rw [ite_true_eq _ hvac]
  congr 1
  have hrev_prod :
      (∏ i : Fin n, qftStagePhase n x i.val ((y ∘ Fin.rev) ⟨i.val, i.isLt⟩)) =
        ∏ j : Fin n, qftStagePhase n x (n - 1 - j.val) (y j) := by
    refine Fintype.prod_equiv ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ _ _ fun j ↦ ?_
    dsimp only [Equiv.coe_fn_mk, Function.comp_apply]
    congr 1
    simp [Fin.rev]; omega
  rw [hrev_prod]
  have hphase_exp :
      (∏ j : Fin n, qftStagePhase n x (n - 1 - j.val) (y j)) =
        Complex.exp (∑ j : Fin n,
          if y j then Complex.I * ((2 * Real.pi * ((bitstringFinEquiv n x).val : ℝ) *
            ((2 ^ (n - 1 - j.val) : ℕ) : ℝ)) / ((2 ^ n : ℕ) : ℝ) : ℂ) else 0) := by
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    cases y j <;> simp [qftStagePhase]
  rw [hphase_exp]
  congr 1
  have hsum :
      (∑ j : Fin n, if y j then Complex.I * ((2 * Real.pi * ((bitstringFinEquiv n x).val : ℝ) *
        ((2 ^ (n - 1 - j.val) : ℕ) : ℝ)) / ((2 ^ n : ℕ) : ℝ) : ℂ) else 0) =
      Complex.I * ((2 * Real.pi * ((bitstringFinEquiv n x).val : ℝ) / ((2 ^ n : ℕ) : ℝ) : ℂ) *
        ∑ j : Fin n, if y j then ((2 ^ (n - 1 - j.val) : ℕ) : ℂ) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases y j
    · simp
    · simp only [↓reduceIte]; push_cast; ring
  rw [hsum]
  have hy_val : ((bitstringFinEquiv n y).val : ℂ) =
      ∑ j : Fin n, if y j then ((2 ^ (n - 1 - j.val) : ℕ) : ℂ) else 0 := by
    rw [bitstringFinEquiv_apply_val, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases y j <;> simp
  rw [← hy_val]
  push_cast; ring

/-- Full basis-ket expansion of `qftCircuitOp n |x⟩`. -/
theorem qftCircuitOp_ket (n : ℕ) (x : Fin n → Bool) :
    qftCircuitOp n (QuantumInformation.ket x) =
      (Real.sqrt ((2 ^ n : ℕ) : ℝ) : ℂ)⁻¹ • ∑ y : Fin n → Bool,
        Complex.exp (Complex.I * ((2 * Real.pi *
          ((bitstringFinEquiv n x).val * (bitstringFinEquiv n y).val : ℤ) : ℝ) /
            ((2 ^ n : ℕ) : ℝ))) • QuantumInformation.ket y := by
  ext z
  rw [qftCircuitOp_ket_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, QuantumInformation.ket_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma qubitSpace_eq_sum_ket (n : ℕ) (ψ : QuantumInformation.QubitSpace n) :
    ψ = ∑ x : Fin n → Bool, ψ.ofLp x • QuantumInformation.ket x := by
  ext y
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp [QuantumInformation.ket_apply]

/-- **Headline QFT Gate-Level Correctness Theorem**: for every $n \in \mathbb{N}$, the explicit
gate-level circuit `qftCircuitOp n` coincides with `qftQubitPositiveOp n`. -/
theorem qftCircuitOp_eq_qftQubitPositiveOp (n : ℕ) :
    qftCircuitOp n = qftQubitPositiveOp n := by
  ext ψ y
  rw [qubitSpace_eq_sum_ket n ψ, map_sum, map_sum, WithLp.ofLp_sum, WithLp.ofLp_sum,
    Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_smul, map_smul, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
    qftCircuitOp_ket_apply, qftQubitPositiveOp_ket_apply]

/-- Inverse of the gate-level QFT circuit equals the negative-phase DFT operator
`qftQubitNegativeOp n`. -/
theorem qftCircuitOp_symm_eq_qftQubitNegativeOp (n : ℕ) :
    (qftCircuitOp n).symm = qftQubitNegativeOp n := by
  rw [qftCircuitOp_eq_qftQubitPositiveOp, qftQubitPositiveOp_symm]

/-- **SWAP-free QFT reordering theorem**: composing `qftNoSwapCircuitOp n` with
`qubitBitReverseOp n` yields `qftQubitPositiveOp n`. -/
theorem qftNoSwapCircuitOp_comp_bitReverse (n : ℕ) :
    (qftNoSwapCircuitOp n).trans (qubitBitReverseOp n) = qftQubitPositiveOp n :=
  qftCircuitOp_eq_qftQubitPositiveOp n

/-- Explicit bit-reversal factorization of the SWAP-free QFT circuit:
`qftNoSwapCircuitOp n = (qftQubitPositiveOp n).trans (qubitBitReverseOp n)`. -/
theorem qftNoSwapCircuitOp_eq_qftQubitPositiveOp_trans_bitReverse (n : ℕ) :
    qftNoSwapCircuitOp n = (qftQubitPositiveOp n).trans (qubitBitReverseOp n) := by
  rw [← qftNoSwapCircuitOp_comp_bitReverse n, ← LinearIsometryEquiv.trans_assoc]
  have hinv : (qubitBitReverseOp n).trans (qubitBitReverseOp n) =
      LinearIsometryEquiv.refl ℂ (QuantumInformation.QubitSpace n) := by
    ext ψ x
    rw [LinearIsometryEquiv.trans_apply, qubitBitReverseOp_apply, qubitBitReverseOp_apply]
    exact congrArg ψ.ofLp (by ext j; simp [Function.comp_apply, Fin.rev_rev])
  rw [hinv, LinearIsometryEquiv.trans_refl]

/-- Classical bit-reversal output correspondence for the SWAP-free QFT circuit. -/
theorem qftNoSwapCircuitOp_apply_rev (n : ℕ)
    (ψ : QuantumInformation.QubitSpace n) (y : Fin n → Bool) :
    (qftNoSwapCircuitOp n ψ).ofLp (y ∘ Fin.rev) = (qftQubitPositiveOp n ψ).ofLp y := by
  rw [← qftCircuitOp_eq_qftQubitPositiveOp, qftCircuitOp_def, LinearIsometryEquiv.trans_apply,
    qubitBitReverseOp_apply]

/-- Measurement probability equivalence under classical bit-reversal for the SWAP-free QFT. -/
theorem qftNoSwapCircuitOp_prob_rev (n : ℕ)
    (ψ : QuantumInformation.QubitSpace n) (y : Fin n → Bool) :
    ‖(qftNoSwapCircuitOp n ψ).ofLp (y ∘ Fin.rev)‖ ^ 2 =
      ‖(qftQubitPositiveOp n ψ).ofLp y‖ ^ 2 := by
  rw [qftNoSwapCircuitOp_apply_rev]

/-- Concrete $n = 2$ phase-sign separation witness: `qftCircuitOp 2 ≠ qftQubitNegativeOp 2`,
since the $(|01\rangle, |01\rangle)$ amplitude is $i/2$ vs $-i/2$. -/
theorem qftCircuitOp_two_ne_qftQubitNegativeOp_two :
    qftCircuitOp 2 ≠ qftQubitNegativeOp 2 := by
  intro heq
  let x : Fin 2 → Bool := ![false, true]
  have hval : (bitstringFinEquiv 2 x).val = 1 := by
    rw [bitstringFinEquiv_apply_val, Fin.sum_univ_two]; simp [x]
  have h1 := congrArg
    (fun U : QuantumInformation.QubitSpace 2 ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace 2 ↦
      (U (QuantumInformation.ket x)).ofLp x) heq
  rw [qftCircuitOp_ket_apply, qftQubitNegativeOp_ket_apply, hval] at h1
  simp only [Nat.cast_one, Int.cast_one, mul_one] at h1
  have hpos : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) / ((2 ^ 2 : ℕ) : ℝ))) =
      Complex.I := by
    rw [show Complex.I * ((2 * Real.pi : ℝ) / ((2 ^ 2 : ℕ) : ℝ)) =
        (Real.pi / 2 : ℂ) * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I]
  have hneg : Complex.exp (-(2 * ↑Real.pi * Complex.I / ((2 ^ 2 : ℕ) : ℂ))) = -Complex.I := by
    rw [show -(2 * ↑Real.pi * Complex.I / ((2 ^ 2 : ℕ) : ℂ)) =
        -((Real.pi / 2 : ℂ) * Complex.I) by push_cast; ring, Complex.exp_neg,
      Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  rw [hpos, hneg] at h1
  have hsqrt : (Real.sqrt ((2 ^ 2 : ℕ) : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
    rw [show ((2 ^ 2 : ℕ) : ℝ) = 2 * 2 by norm_num, Real.sqrt_mul_self (by norm_num)]
    norm_num
  rw [hsqrt] at h1
  have him := congrArg Complex.im h1
  norm_num at him

end GateLevelQFT

/-! ### 2D and tensor-field qubit QFT circuits -/

section ProductAndTensorFieldQFT

/-- 2D qubit QFT circuit $\mathrm{QFT}_{n_1} \otimes \mathrm{QFT}_{n_2}$ on
`EuclideanSpace ℂ ((Fin n₁ → Bool) × (Fin n₂ → Bool))`. -/
noncomputable def qft2DCircuitOp (n₁ n₂ : ℕ) :
    EuclideanSpace ℂ ((Fin n₁ → Bool) × (Fin n₂ → Bool)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Fin n₁ → Bool) × (Fin n₂ → Bool)) :=
  (tensorLeftOp (qftCircuitOp n₁)).trans (tensorRightOp (qftCircuitOp n₂))

/-- Definitional expansion of `qft2DCircuitOp`. -/
lemma qft2DCircuitOp_def (n₁ n₂ : ℕ) :
    qft2DCircuitOp n₁ n₂ =
      (tensorLeftOp (qftCircuitOp n₁)).trans (tensorRightOp (qftCircuitOp n₂)) := by rfl

/-- Product-state factorization of `qft2DCircuitOp`:
$\mathrm{QFT}_{n_1, n_2}(u \otimes v) = (\mathrm{QFT}_{n_1} u) \otimes (\mathrm{QFT}_{n_2} v)$. -/
@[simp] theorem qft2DCircuitOp_tensorState (n₁ n₂ : ℕ)
    (u : QuantumInformation.QubitSpace n₁) (v : QuantumInformation.QubitSpace n₂) :
    qft2DCircuitOp n₁ n₂ (tensorState u v) =
      tensorState (qftCircuitOp n₁ u) (qftCircuitOp n₂ v) := by
  rw [qft2DCircuitOp_def, LinearIsometryEquiv.trans_apply, tensorLeftOp_tensorState,
    tensorRightOp_tensorState]

private lemma eq_of_tensor_single_basis {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β]
    (U V : EuclideanSpace ℂ (α × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ γ)
    (hbasis : ∀ (a : α) (b : β),
      U (tensorState (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) =
        V (tensorState (EuclideanSpace.single a 1) (EuclideanSpace.single b 1))) :
    U = V := by
  have heq : ∀ w : EuclideanSpace ℂ (α × β),
      w = ∑ a : α, ∑ b : β,
        w.ofLp (a, b) • tensorState (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    intro w; ext ⟨a₀, b₀⟩
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, tensorState_apply,
      EuclideanSpace.single, PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  ext w q
  rw [heq w, map_sum, map_sum, WithLp.ofLp_sum, WithLp.ofLp_sum, Finset.sum_apply,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_sum, map_sum, WithLp.ofLp_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_smul, map_smul, PiLp.smul_apply, PiLp.smul_apply, hbasis a b]

/-- Commutativity of the 1D QFT factors in `qft2DCircuitOp`:
$(\mathrm{QFT}_{n_1} \otimes I) \circ (I \otimes \mathrm{QFT}_{n_2}) =
 (I \otimes \mathrm{QFT}_{n_2}) \circ (\mathrm{QFT}_{n_1} \otimes I)$. -/
theorem qft2DCircuitOp_comm (n₁ n₂ : ℕ) :
    qft2DCircuitOp n₁ n₂ =
      (tensorRightOp (qftCircuitOp n₂)).trans (tensorLeftOp (qftCircuitOp n₁)) := by
  refine eq_of_tensor_single_basis _ _ fun x y ↦ ?_
  rw [qft2DCircuitOp_tensorState, LinearIsometryEquiv.trans_apply, tensorRightOp_tensorState,
    tensorLeftOp_tensorState]

/-- Bijection splitting `(Fin (n₁ + n₂) → Bool)` into `(Fin n₁ → Bool) × (Fin n₂ → Bool)`. -/
def qubitSplitSumEquiv (n₁ n₂ : ℕ) :
    (Fin (n₁ + n₂) → Bool) ≃ (Fin n₁ → Bool) × (Fin n₂ → Bool) :=
  (Equiv.piCongrLeft' (fun _ ↦ Bool) finSumFinEquiv.symm).trans
    (Equiv.sumArrowEquivProdArrow (Fin n₁) (Fin n₂) Bool)

/-- Isometric register isomorphism `QubitSpace (n₁ + n₂) ≃ₗᵢ[ℂ] _`. -/
noncomputable def qubitSplitSumSpaceEquiv (n₁ n₂ : ℕ) :
    QuantumInformation.QubitSpace (n₁ + n₂) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Fin n₁ → Bool) × (Fin n₂ → Bool)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (qubitSplitSumEquiv n₁ n₂)

/-- Product-register isomorphism from `(Fin n₁ → Bool) × (Fin n₂ → Bool)` to
`Fin (2 ^ n₁) × Fin (2 ^ n₂)`. -/
noncomputable def qubit2DFinEquiv (n₁ n₂ : ℕ) :
    EuclideanSpace ℂ ((Fin n₁ → Bool) × (Fin n₂ → Bool)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (2 ^ n₁) × Fin (2 ^ n₂)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    ((bitstringFinEquiv n₁).prodCongr (bitstringFinEquiv n₂))

private lemma qubit2DFinEquiv_tensorState (n₁ n₂ : ℕ)
    (u : QuantumInformation.QubitSpace n₁) (v : QuantumInformation.QubitSpace n₂) :
    qubit2DFinEquiv n₁ n₂ (tensorState u v) =
      tensorState (qubitFinEquiv n₁ u) (qubitFinEquiv n₂ v) := by
  ext ⟨k₁, k₂⟩
  rw [qubit2DFinEquiv, LinearIsometryEquiv.piLpCongrLeft_apply]
  change (tensorState u v).ofLp
      ((bitstringFinEquiv n₁).symm k₁, (bitstringFinEquiv n₂).symm k₂) = _
  rw [tensorState_apply, tensorState_apply, qubitFinEquiv_apply, qubitFinEquiv_apply]

/-- Inverse of `qft2DCircuitOp n₁ n₂` coincides with `unitaryDFT2DOp (2 ^ n₁) (2 ^ n₂)` under
`qubit2DFinEquiv n₁ n₂`. -/
theorem qft2DCircuitOp_symm_eq_unitaryDFT2DOp (n₁ n₂ : ℕ) :
    (qft2DCircuitOp n₁ n₂).symm =
      (qubit2DFinEquiv n₁ n₂).trans
        ((unitaryDFT2DOp (2 ^ n₁) (2 ^ n₂)).trans (qubit2DFinEquiv n₁ n₂).symm) := by
  refine eq_of_tensor_single_basis _ _ fun x y ↦ ?_
  have hkx : EuclideanSpace.single x (1 : ℂ) = QuantumInformation.ket x := rfl
  have hky : EuclideanSpace.single y (1 : ℂ) = QuantumInformation.ket y := rfl
  rw [hkx, hky, qft2DCircuitOp_comm, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.trans_apply, tensorLeftOp_symm, tensorRightOp_symm_eq,
    tensorLeftOp_tensorState, tensorRightOp_tensorState, qftCircuitOp_symm_eq_qftQubitNegativeOp,
    qftCircuitOp_symm_eq_qftQubitNegativeOp]
  have hlhs : qftQubitNegativeOp n₁ (QuantumInformation.ket x) =
      (qubitFinEquiv n₁).symm
        (unitaryDFT1DOp (2 ^ n₁) (qubitFinEquiv n₁ (QuantumInformation.ket x))) := rfl
  have hrhs : qftQubitNegativeOp n₂ (QuantumInformation.ket y) =
      (qubitFinEquiv n₂).symm
        (unitaryDFT1DOp (2 ^ n₂) (qubitFinEquiv n₂ (QuantumInformation.ket y))) := rfl
  rw [hlhs, hrhs]
  apply (qubit2DFinEquiv n₁ n₂).injective
  rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply, qubit2DFinEquiv_tensorState,
    qubit2DFinEquiv_tensorState, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply, unitaryDFT2DOp_eq_tensorLeftOp_trans_tensorRightOp,
    LinearIsometryEquiv.trans_apply, tensorLeftOp_tensorState, tensorRightOp_tensorState]

/-- Tensor-field 2D qubit QFT circuit $\mathrm{QFT}_{n_1, n_2} \otimes I_{n_d}$ on
`EuclideanSpace ℂ (((Fin n₁ → Bool) × (Fin n₂ → Bool)) × (Fin n_d → Bool))`. -/
noncomputable def tensorFieldQFTCircuitOp (n₁ n₂ n_d : ℕ) :
    EuclideanSpace ℂ (((Fin n₁ → Bool) × (Fin n₂ → Bool)) × (Fin n_d → Bool)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (((Fin n₁ → Bool) × (Fin n₂ → Bool)) × (Fin n_d → Bool)) :=
  tensorLeftOp (ι₂ := Fin n_d → Bool) (qft2DCircuitOp n₁ n₂)

/-- Definitional expansion of `tensorFieldQFTCircuitOp`. -/
lemma tensorFieldQFTCircuitOp_def (n₁ n₂ n_d : ℕ) :
    tensorFieldQFTCircuitOp n₁ n₂ n_d =
      tensorLeftOp (ι₂ := Fin n_d → Bool) (qft2DCircuitOp n₁ n₂) := by rfl

/-- Associativity reindexing equivalence `((α × β) × γ) ≃ₗᵢ (α × β × γ)`. -/
noncomputable def qftProdAssocOp {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] :
    EuclideanSpace ℂ ((α × β) × γ) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × β × γ) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodAssoc α β γ)

/-- Right-associated tensor-field 2D qubit QFT circuit on
`EuclideanSpace ℂ ((Fin n₁ → Bool) × (Fin n₂ → Bool) × (Fin n_d → Bool))`. -/
noncomputable def tensorFieldQFTCircuitRightOp (n₁ n₂ n_d : ℕ) :
    EuclideanSpace ℂ ((Fin n₁ → Bool) × (Fin n₂ → Bool) × (Fin n_d → Bool)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Fin n₁ → Bool) × (Fin n₂ → Bool) × (Fin n_d → Bool)) :=
  (tensorLeftOp (qftCircuitOp n₁)).trans (tensorRightOp (tensorLeftOp (qftCircuitOp n₂)))

/-- Conjugating `tensorFieldQFTCircuitOp` by `qftProdAssocOp` yields
`tensorFieldQFTCircuitRightOp`. -/
theorem tensorFieldQFTCircuitRightOp_eq (n₁ n₂ n_d : ℕ) :
    tensorFieldQFTCircuitRightOp n₁ n₂ n_d =
      (qftProdAssocOp.symm.trans (tensorFieldQFTCircuitOp n₁ n₂ n_d)).trans qftProdAssocOp := by
  refine eq_of_tensor_single_basis _ _ fun x yc ↦ ?_
  rcases yc with ⟨y, c⟩
  have h1 : ∀ (u : QuantumInformation.QubitSpace n₁) (v : QuantumInformation.QubitSpace n₂)
      (w : QuantumInformation.QubitSpace n_d),
      qftProdAssocOp.symm (tensorState u (tensorState v w)) =
        tensorState (tensorState u v) w := by
    intro u v w
    ext ⟨⟨a, b⟩, d⟩
    rw [qftProdAssocOp, LinearIsometryEquiv.piLpCongrLeft_symm,
      LinearIsometryEquiv.piLpCongrLeft_apply]
    change (tensorState u (tensorState v w)).ofLp (a, (b, d)) =
      (tensorState (tensorState u v) w).ofLp ((a, b), d)
    rw [tensorState_apply, tensorState_apply, tensorState_apply, tensorState_apply, mul_assoc]
  have h2 : ∀ (u : QuantumInformation.QubitSpace n₁) (v : QuantumInformation.QubitSpace n₂)
      (w : QuantumInformation.QubitSpace n_d),
      qftProdAssocOp (tensorState (tensorState u v) w) = tensorState u (tensorState v w) := by
    intro u v w
    rw [← h1 u v w, LinearIsometryEquiv.apply_symm_apply]
  rw [← tensorState_single]
  dsimp only [tensorFieldQFTCircuitRightOp]
  rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply, tensorLeftOp_tensorState, tensorRightOp_tensorState,
    tensorLeftOp_tensorState, h1, tensorFieldQFTCircuitOp_def, tensorLeftOp_tensorState,
    qft2DCircuitOp_tensorState, h2]

/-- Zero-padded tensor-field state encoding $d \le 2^{n_d}$ 2D field components $\nu_0, \dots,
\nu_{d-1}$ into `EuclideanSpace ℂ (((Fin n₁ → Bool) × (Fin n₂ → Bool)) × (Fin n_d → Bool))`,
setting channels $\ge d$ to zero. -/
noncomputable def tensorFieldState (n₁ n₂ n_d d : ℕ) (_hd : d ≤ 2 ^ n_d)
    (ν : Fin d → EuclideanSpace ℂ ((Fin n₁ → Bool) × (Fin n₂ → Bool))) :
    EuclideanSpace ℂ (((Fin n₁ → Bool) × (Fin n₂ → Bool)) × (Fin n_d → Bool)) :=
  WithLp.toLp 2 fun q ↦
    if h : (bitstringFinEquiv n_d q.2).val < d
    then (ν ⟨(bitstringFinEquiv n_d q.2).val, h⟩).ofLp q.1
    else 0

/-- Coordinate evaluation of `tensorFieldState`. -/
@[simp, grind =] lemma tensorFieldState_apply (n₁ n₂ n_d d : ℕ) (hd : d ≤ 2 ^ n_d)
    (ν : Fin d → EuclideanSpace ℂ ((Fin n₁ → Bool) × (Fin n₂ → Bool)))
    (p : (Fin n₁ → Bool) × (Fin n₂ → Bool)) (c : Fin n_d → Bool) :
    (tensorFieldState n₁ n₂ n_d d hd ν).ofLp (p, c) =
      if h : (bitstringFinEquiv n_d c).val < d
      then (ν ⟨(bitstringFinEquiv n_d c).val, h⟩).ofLp p
      else 0 := by rfl

/-- Sum-of-channels expansion of `tensorFieldState`:
$\sum_{k=0}^{d-1} |\nu_k\rangle \otimes |k\rangle_{n_d}$. -/
theorem tensorFieldState_eq_sum (n₁ n₂ n_d d : ℕ) (hd : d ≤ 2 ^ n_d)
    (ν : Fin d → EuclideanSpace ℂ ((Fin n₁ → Bool) × (Fin n₂ → Bool))) :
    tensorFieldState n₁ n₂ n_d d hd ν =
      ∑ k : Fin d, tensorState (ν k) (QuantumInformation.ket
        ((bitstringFinEquiv n_d).symm ⟨k.val, lt_of_lt_of_le k.isLt hd⟩)) := by
  ext ⟨p, c⟩
  rw [tensorFieldState_apply, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [tensorState_apply, QuantumInformation.ket_apply]
  split_ifs with hc
  · have huniq : ∀ k : Fin d,
        (c = (bitstringFinEquiv n_d).symm ⟨k.val, lt_of_lt_of_le k.isLt hd⟩) ↔
          k = ⟨(bitstringFinEquiv n_d c).val, hc⟩ := fun k ↦ by
      rw [Equiv.eq_symm_apply, Fin.ext_iff, Fin.ext_iff]; simp [eq_comm]
    simp only [huniq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · have hne : ∀ k : Fin d,
        c ≠ (bitstringFinEquiv n_d).symm ⟨k.val, lt_of_lt_of_le k.isLt hd⟩ := fun k h ↦ hc (by
      have := congrArg (fun z ↦ (bitstringFinEquiv n_d z).val) h
      simp only [Equiv.apply_symm_apply] at this
      rw [this]; exact k.isLt)
    simp [hne]

/-- Channel-wise action of `tensorFieldQFTCircuitOp` on `tensorFieldState`: transforms each of
the first $d \le 2^{n_d}$ channels by `qft2DCircuitOp n₁ n₂` and preserves zero-padding. -/
theorem tensorFieldQFTCircuitOp_tensorFieldState (n₁ n₂ n_d d : ℕ) (hd : d ≤ 2 ^ n_d)
    (ν : Fin d → EuclideanSpace ℂ ((Fin n₁ → Bool) × (Fin n₂ → Bool))) :
    tensorFieldQFTCircuitOp n₁ n₂ n_d (tensorFieldState n₁ n₂ n_d d hd ν) =
      tensorFieldState n₁ n₂ n_d d hd (fun k ↦ qft2DCircuitOp n₁ n₂ (ν k)) := by
  rw [tensorFieldState_eq_sum, tensorFieldState_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [tensorFieldQFTCircuitOp_def, tensorLeftOp_tensorState]

/-- Any zero-padded channel $c$ with $\mathrm{val}(c) \ge d$ remains identically zero under
`tensorFieldQFTCircuitOp`. -/
theorem tensorFieldQFTCircuitOp_tensorFieldState_zero_padded (n₁ n₂ n_d d : ℕ) (hd : d ≤ 2 ^ n_d)
    (ν : Fin d → EuclideanSpace ℂ ((Fin n₁ → Bool) × (Fin n₂ → Bool)))
    (p : (Fin n₁ → Bool) × (Fin n₂ → Bool)) (c : Fin n_d → Bool)
    (hc : d ≤ (bitstringFinEquiv n_d c).val) :
    (tensorFieldQFTCircuitOp n₁ n₂ n_d (tensorFieldState n₁ n₂ n_d d hd ν)).ofLp (p, c) = 0 := by
  rw [tensorFieldQFTCircuitOp_tensorFieldState, tensorFieldState_apply]
  split_ifs with h
  · exact absurd h (not_lt.mpr hc)
  · rfl

/-- General zero-channel preservation: if all spatial entries of $v$ in channel $c$ vanish, then
channel $c$ remains zero after `tensorFieldQFTCircuitOp`. -/
theorem tensorFieldQFTCircuitOp_zero_channel (n₁ n₂ n_d : ℕ)
    (v : EuclideanSpace ℂ (((Fin n₁ → Bool) × (Fin n₂ → Bool)) × (Fin n_d → Bool)))
    (c : Fin n_d → Bool) (hc : ∀ q : (Fin n₁ → Bool) × (Fin n₂ → Bool), v.ofLp (q, c) = 0)
    (p : (Fin n₁ → Bool) × (Fin n₂ → Bool)) :
    (tensorFieldQFTCircuitOp n₁ n₂ n_d v).ofLp (p, c) = 0 := by
  rw [tensorFieldQFTCircuitOp_def, tensorLeftOp_apply]
  have hzero : WithLp.toLp 2 (fun q ↦ v.ofLp (q, c)) = 0 := by
    ext q; simp [hc q]
  rw [hzero, map_zero, PiLp.zero_apply]

/-- Product isomorphism between `((Fin n₁ → Bool) × (Fin n₂ → Bool)) × (Fin n_d → Bool)` and
`(Fin (2 ^ n₁) × Fin (2 ^ n₂)) × Fin (2 ^ n_d)`. -/
noncomputable def tensorFieldFinEquiv (n₁ n₂ n_d : ℕ) :
    EuclideanSpace ℂ (((Fin n₁ → Bool) × (Fin n₂ → Bool)) × (Fin n_d → Bool)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Fin (2 ^ n₁) × Fin (2 ^ n₂)) × Fin (2 ^ n_d)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (((bitstringFinEquiv n₁).prodCongr (bitstringFinEquiv n₂)).prodCongr (bitstringFinEquiv n_d))

/-- Adjoint of `tensorFieldQFTCircuitOp` coincides with `tensorFieldDFTOp` under
`tensorFieldFinEquiv`. -/
theorem tensorFieldQFTCircuitOp_symm_eq_tensorFieldDFTOp (n₁ n₂ n_d : ℕ) :
    (tensorFieldQFTCircuitOp n₁ n₂ n_d).symm =
      (tensorFieldFinEquiv n₁ n₂ n_d).trans
        ((tensorFieldDFTOp (2 ^ n₁) (2 ^ n₂) (2 ^ n_d)).trans
          (tensorFieldFinEquiv n₁ n₂ n_d).symm) := by
  refine eq_of_tensor_single_basis _ _ fun p c ↦ ?_
  have hkc : EuclideanSpace.single c (1 : ℂ) = QuantumInformation.ket c := rfl
  rw [hkc, tensorFieldQFTCircuitOp_def, tensorLeftOp_symm, tensorLeftOp_tensorState,
    qft2DCircuitOp_symm_eq_unitaryDFT2DOp]
  have hunit :
      ((qubit2DFinEquiv n₁ n₂).trans
          ((unitaryDFT2DOp (2 ^ n₁) (2 ^ n₂)).trans (qubit2DFinEquiv n₁ n₂).symm))
        (EuclideanSpace.single p 1) =
      (qubit2DFinEquiv n₁ n₂).symm
        ((unitaryDFT2DOp (2 ^ n₁) (2 ^ n₂)) (qubit2DFinEquiv n₁ n₂ (EuclideanSpace.single p 1))) :=
    rfl
  rw [hunit]
  apply (tensorFieldFinEquiv n₁ n₂ n_d).injective
  have hmap : ∀ (u : EuclideanSpace ℂ ((Fin n₁ → Bool) × (Fin n₂ → Bool))) (c' : Fin n_d → Bool),
      tensorFieldFinEquiv n₁ n₂ n_d (tensorState u (QuantumInformation.ket c')) =
        tensorState (qubit2DFinEquiv n₁ n₂ u)
          (EuclideanSpace.single (bitstringFinEquiv n_d c') 1) := fun u c' ↦ by
    ext ⟨k, l⟩
    simp only [tensorFieldFinEquiv, qubit2DFinEquiv, tensorState_apply]
    rw [LinearIsometryEquiv.piLpCongrLeft_apply, LinearIsometryEquiv.piLpCongrLeft_apply]
    change (tensorState u (QuantumInformation.ket c')).ofLp
        (((bitstringFinEquiv n₁).prodCongr (bitstringFinEquiv n₂)).symm k,
          (bitstringFinEquiv n_d).symm l) =
      u.ofLp (((bitstringFinEquiv n₁).prodCongr (bitstringFinEquiv n₂)).symm k) *
        (EuclideanSpace.single (bitstringFinEquiv n_d c') (1 : ℂ)).ofLp l
    rw [tensorState_apply, QuantumInformation.ket_apply]
    simp only [EuclideanSpace.single, PiLp.single_apply, Equiv.symm_apply_eq]
  rw [hmap, LinearIsometryEquiv.apply_symm_apply]
  have hrhs :
      ((tensorFieldFinEquiv n₁ n₂ n_d).trans
          ((tensorFieldDFTOp (2 ^ n₁) (2 ^ n₂) (2 ^ n_d)).trans
            (tensorFieldFinEquiv n₁ n₂ n_d).symm))
        (tensorState (EuclideanSpace.single p 1) (QuantumInformation.ket c)) =
      (tensorFieldFinEquiv n₁ n₂ n_d).symm
        ((tensorFieldDFTOp (2 ^ n₁) (2 ^ n₂) (2 ^ n_d))
          (tensorFieldFinEquiv n₁ n₂ n_d
            (tensorState (EuclideanSpace.single p 1) (QuantumInformation.ket c)))) := rfl
  rw [hrhs, LinearIsometryEquiv.apply_symm_apply, hmap, tensorFieldDFTOp_def,
    tensorLeftOp_tensorState]

/-- Concrete tensor-field witness with $d = 3 \le 2^2$ channels: channels $0, 1, 2$ are transformed
by `qft2DCircuitOp 1 1` while padded channel $3$ (`![true, true]`) stays identically zero. -/
private theorem exists_tensorFieldQFTCircuitOp_three_channel_witness :
    let hd : 3 ≤ 2 ^ 2 := by norm_num
    let ν : Fin 3 → EuclideanSpace ℂ ((Fin 1 → Bool) × (Fin 1 → Bool)) := fun _ ↦
      EuclideanSpace.single (fun _ ↦ false, fun _ ↦ false) 1
    let ψ := tensorFieldQFTCircuitOp 1 1 2 (tensorFieldState 1 1 2 3 hd ν)
    ψ.ofLp ((fun _ ↦ false, fun _ ↦ false), ![false, false]) = (1 / 2 : ℂ) ∧
    ψ.ofLp ((fun _ ↦ false, fun _ ↦ false), ![true, true]) = 0 := by
  intro hd ν ψ
  refine ⟨?_, ?_⟩
  · dsimp only [ψ]
    rw [tensorFieldQFTCircuitOp_tensorFieldState, tensorFieldState_apply]
    have hc0 : (bitstringFinEquiv 2 (![false, false] : Fin 2 → Bool)).val < 3 := by
      rw [bitstringFinEquiv_apply_val, Fin.sum_univ_two]; norm_num
    split_ifs
    dsimp only [ν]
    rw [← tensorState_single, qft2DCircuitOp_tensorState, qftCircuitOp_eq_qftQubitPositiveOp]
    have hq0 : qftQubitPositiveOp 1 (EuclideanSpace.single (fun _ : Fin 1 ↦ false) 1) =
        (1 / (Real.sqrt 2 : ℂ)) • (QuantumInformation.ket (fun _ : Fin 1 ↦ false) +
          QuantumInformation.ket (fun _ : Fin 1 ↦ true)) := by
      ext y
      have hket : EuclideanSpace.single (fun _ : Fin 1 ↦ false) (1 : ℂ) =
          QuantumInformation.ket (fun _ : Fin 1 ↦ false) := rfl
      rw [hket, qftQubitPositiveOp_ket_apply]
      have h0 : (bitstringFinEquiv 1 (fun _ : Fin 1 ↦ false)).val = 0 := by
        rw [bitstringFinEquiv_false]; rfl
      rw [h0, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, QuantumInformation.ket_apply,
        QuantumInformation.ket_apply]
      have h21 : ((2 ^ 1 : ℕ) : ℝ) = 2 := by norm_num
      rw [h21]
      have hft : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := fun h ↦ by
        have := congrFun h 0; exact Bool.noConfusion this
      by_cases hy : y 0 = false
      · have hyf : y = (fun _ : Fin 1 ↦ false) := by ext i; fin_cases i; exact hy
        simp [hyf, hft, one_div]
      · have hy' : y 0 = true := Bool.eq_true_of_not_eq_false hy
        have hyt : y = (fun _ : Fin 1 ↦ true) := by ext i; fin_cases i; exact hy'
        simp [hyt, hft.symm, one_div]
    rw [hq0, tensorState_apply, PiLp.smul_apply, PiLp.add_apply, QuantumInformation.ket_apply,
      QuantumInformation.ket_apply]
    have hft : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := fun h ↦ by
      have := congrFun h 0; exact Bool.noConfusion this
    simp only [↓reduceIte, hft, add_zero, smul_eq_mul, mul_one]
    rw [one_div_mul_one_div, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  · refine tensorFieldQFTCircuitOp_tensorFieldState_zero_padded 1 1 2 3 hd ν _ _ ?_
    rw [bitstringFinEquiv_apply_val, Fin.sum_univ_two]
    norm_num

end ProductAndTensorFieldQFT

end PaperLib.QuantumCircuit
