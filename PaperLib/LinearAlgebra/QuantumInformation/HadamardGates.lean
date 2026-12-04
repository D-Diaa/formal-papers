module

public import PaperLib.LinearAlgebra.QuantumInformation.QuantumGates
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.NoncommProd

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Single-Qubit and Subset Hadamard Transforms, Phase Shifts, and Predicate-Controlled Flips

This module formalizes single-qubit and multi-qubit Hadamard gates, diagonal phase-shift gates,
and predicate-controlled multi-qubit bit-flip unitaries on general finite-index qubit Hilbert
spaces $\ell^2(\iota \to \mathrm{Bool}, \mathbb{C})$ (with specialization bridges to
`QubitSpace n` when $\iota = \mathrm{Fin}\,n$):

1. **Bitstring subset flips (`flipSet`) and computational-basis ket bridges**:
   generalized bitstring complementation over `T : Finset ι` (`flipSet`), involution laws, and
   specialization to `bitFlip` and `ket` on `Fin n → Bool`.
2. **Single-qubit and subset Walsh–Hadamard unitaries (`hadamardAt`, `hadamardSubset`,
   `hadamardAll`)**:
   unitary, self-adjoint, involutive, pairwise commuting Hadamard gates at individual qubits and
   across finite qubit subsets, including Walsh–Hadamard expansion of basis kets and inner
   products with the uniform superposition.
3. **Diagonal phase-shift unitaries (`phaseShiftAt`, `phaseShiftSubset`)**:
   one-parameter unitary phase rotations $P_i(\theta) = \mathrm{diag}(1, e^{i\theta})$ and
   subset products, additive group laws, and action on Hadamard-prepared states.
4. **Computational-basis projectors and predicate-controlled flips (`basisDiagProj`,
   `flipSetUnitary`, `predControlledFlip`)**:
   orthogonal basis-diagonal projectors, projector-sum decomposition of predicate-controlled
   subset flips, and decomposition into pairwise commuting multi-controlled-$X$ unitaries
   (and concrete `QuantumGateOp` circuits on `QubitSpace n`).

## Main declarations

- `QuantumInformation.single_one_eq_ket`, `QuantumInformation.flipSet`:
  computational basis ket bridge for `Fin n` and general subset bit-flip map on `ι → Bool`.
- `QuantumInformation.hadamardAt`, `QuantumInformation.hadamardSubset`,
  `QuantumInformation.hadamardAll`: single-qubit, subset, and full-register Walsh–Hadamard
  linear isometry equivalences.
- `QuantumInformation.phaseShiftAt`, `QuantumInformation.phaseShiftSubset`:
  single-qubit and subset diagonal phase-shift linear isometry equivalences.
- `QuantumInformation.basisDiagProj`, `QuantumInformation.flipSetUnitary`,
  `QuantumInformation.predControlledFlip`, `QuantumInformation.ctrlExtend`,
  `QuantumInformation.ctrlPatternPred`, `QuantumInformation.ctrlPosFinset`,
  `QuantumInformation.ctrlNegFinset`,
  `QuantumInformation.predControlledFlip_toLinearMap_eq_noncommProd`,
  `QuantumInformation.exists_mcxCircuit_eq_predControlledFlip`:
  computational-basis projectors, predicate-controlled subset flips, and multi-controlled-$X$
  decompositions.
- `QuantumInformation.hadamardAt_hadamardAt_ket_witness`,
  `QuantumInformation.phaseShift_hadamard_witness`,
  `QuantumInformation.predControlledFlip_cnot_witness`:
  concrete evaluation witnesses on one- and two-qubit spaces.
-/

public section

open scoped BigOperators InnerProductSpace

namespace QuantumInformation

section BitStringsAndKets

/-- Bridge identifying `EuclideanSpace.single x 1` on `Fin n → Bool` with `ket x`. -/
@[simp] lemma single_one_eq_ket {n : ℕ} (x : Fin n → Bool) :
    (EuclideanSpace.single x (1 : ℂ) : QubitSpace n) = ket x := by rw [ket_def]

section FlipSet

variable {ι : Type*} [DecidableEq ι]

/-- Bitstring map flipping every Boolean coordinate of `x : ι → Bool` indexed by `T : Finset ι`,
sending `x i ↦ !x i` for `i ∈ T` and preserving `x i` for `i ∉ T`. -/
def flipSet (T : Finset ι) (x : ι → Bool) (i : ι) : Bool := if i ∈ T then !x i else x i

/-- Definitional expansion of `flipSet`. -/
lemma flipSet_def (T : Finset ι) (x : ι → Bool) :
    flipSet T x = fun i ↦ if i ∈ T then !x i else x i := by ext i; rw [flipSet]

/-- Coordinate evaluation of `flipSet T x`. -/
@[simp, grind =] lemma flipSet_apply (T : Finset ι) (x : ι → Bool) (i : ι) :
    flipSet T x i = if i ∈ T then !x i else x i := by rw [flipSet]

/-- Applying `flipSet T` twice recovers the original bitstring. -/
@[simp] lemma flipSet_self (T : Finset ι) (x : ι → Bool) :
    flipSet T (flipSet T x) = x := by ext i; by_cases hi : i ∈ T <;> simp [hi]

/-- `flipSet T` is an involution on `ι → Bool`. -/
lemma flipSet_involutive (T : Finset ι) : Function.Involutive (flipSet T) := flipSet_self T

/-- Flipping the empty subset of coordinates is the identity map. -/
@[simp] lemma flipSet_empty (x : ι → Bool) : flipSet (∅ : Finset ι) x = x := by ext i; simp

/-- Flipping a singleton `{t}` agrees with `Function.update x t (!x t)`. -/
lemma flipSet_singleton_eq_update (t : ι) (x : ι → Bool) :
    flipSet {t} x = Function.update x t (!x t) := by ext i; by_cases hi : i = t <;> simp [hi]

/-- Flipping a singleton `{t}` on `Fin n → Bool` coincides with `bitFlip t x`. -/
@[simp] lemma flipSet_singleton {n : ℕ} (t : Fin n) (x : Fin n → Bool) :
    flipSet {t} x = bitFlip t x := flipSet_singleton_eq_update t x

/-- Equivalence characterizing equality after applying the involution `flipSet T`. -/
lemma flipSet_eq_iff (T : Finset ι) (x y : ι → Bool) : flipSet T x = y ↔ x = flipSet T y :=
  ⟨fun h ↦ by subst h; exact (flipSet_self T x).symm, fun h ↦ by subst h; exact flipSet_self T y⟩

end FlipSet

end BitStringsAndKets

section HadamardGates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inv_sqrt_two_mul_self :
    ((1 : ℂ) / (√2 : ℂ)) * ((1 : ℂ) / (√2 : ℂ)) = (1 : ℂ) / 2 := by
  rw [one_div_mul_one_div, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

omit [Fintype ι] in
private lemma bitFlipUpdate_involutive (i : ι) :
    Function.Involutive (fun y : ι → Bool ↦ Function.update y i (!y i)) := by
  intro y; ext j; by_cases h : j = i <;> simp [h]

omit [Fintype ι] in
private lemma bitFlipUpdate_ne_self (i : ι) (y : ι → Bool) :
    Function.update y i (!y i) ≠ y := by
  intro h; have hi := congrFun h i; simp at hi

omit [Fintype ι] in
private lemma bitFlipUpdate_eq_iff (i : ι) (x y : ι → Bool) :
    Function.update x i (!x i) = y ↔ x = Function.update y i (!y i) :=
  (bitFlipUpdate_involutive i).eq_iff

private noncomputable def hadamardAtMap (i : ι) :
    EuclideanSpace ℂ (ι → Bool) →ₗ[ℂ] EuclideanSpace ℂ (ι → Bool) where
  toFun ψ := WithLp.toLp 2 fun y ↦
    ((1 : ℂ) / (√2 : ℂ)) * ((bitSpin (y i) : ℂ) * ψ.ofLp y + ψ.ofLp (Function.update y i (!y i)))
  map_add' ψ φ := by ext y; simp only [PiLp.add_apply]; ring
  map_smul' c ψ := by ext y; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

omit [Fintype ι] in
private lemma hadamardAtMap_apply (i : ι) (ψ : EuclideanSpace ℂ (ι → Bool)) (y : ι → Bool) :
    (hadamardAtMap i ψ).ofLp y = ((1 : ℂ) / (√2 : ℂ)) *
      ((bitSpin (y i) : ℂ) * ψ.ofLp y + ψ.ofLp (Function.update y i (!y i))) := rfl

omit [Fintype ι] in
private lemma hadamardAtMap_comp_self (i : ι) :
    hadamardAtMap i ∘ₗ hadamardAtMap i = LinearMap.id := by
  ext ψ y
  simp only [LinearMap.comp_apply, LinearMap.id_apply, hadamardAtMap_apply, Function.update_self]
  have hupd : Function.update (Function.update y i (!y i)) i (!(!y i)) = y := by simp
  have hspin : (bitSpin (y i) : ℂ) * (bitSpin (y i) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, bitSpin_mul_self]; norm_num
  have hnot : (bitSpin (!y i) : ℂ) = -(bitSpin (y i) : ℂ) := by
    rw [bitSpin_not, Complex.ofReal_neg]
  rw [hupd]
  calc ((1 : ℂ) / (√2 : ℂ)) * ((bitSpin (y i) : ℂ) * (((1 : ℂ) / (√2 : ℂ)) *
        ((bitSpin (y i) : ℂ) * ψ.ofLp y + ψ.ofLp (Function.update y i (!y i)))) +
        ((1 : ℂ) / (√2 : ℂ)) * ((bitSpin (!y i) : ℂ) * ψ.ofLp (Function.update y i (!y i)) +
          ψ.ofLp y))
      = (((1 : ℂ) / (√2 : ℂ)) * ((1 : ℂ) / (√2 : ℂ))) *
          (((bitSpin (y i) : ℂ) * (bitSpin (y i) : ℂ) + 1) * ψ.ofLp y +
          ((bitSpin (y i) : ℂ) + (bitSpin (!y i) : ℂ)) *
            ψ.ofLp (Function.update y i (!y i))) := by ring
    _ = ψ.ofLp y := by rw [inv_sqrt_two_mul_self, hspin, hnot, add_neg_cancel]; ring

private lemma hadamardAtMap_isSymmetric (i : ι) : (hadamardAtMap i).IsSymmetric := by
  intro φ ψ
  simp only [PiLp.inner_apply, RCLike.inner_apply, hadamardAtMap_apply]
  have hc : starRingEnd ℂ ((1 : ℂ) / (√2 : ℂ)) = (1 : ℂ) / (√2 : ℂ) := by
    rw [map_div₀, map_one, Complex.conj_ofReal]
  have hcross : ∑ y : ι → Bool, ψ.ofLp y * starRingEnd ℂ (φ.ofLp (Function.update y i (!y i))) =
      ∑ y : ι → Bool, ψ.ofLp (Function.update y i (!y i)) * starRingEnd ℂ (φ.ofLp y) :=
    Finset.sum_equiv (bitFlipUpdate_involutive i).toPerm (fun _ ↦ by simp) fun y _ ↦ by simp
  have hlhs : (∑ y : ι → Bool, ψ.ofLp y * starRingEnd ℂ (((1 : ℂ) / (√2 : ℂ)) *
        ((bitSpin (y i) : ℂ) * φ.ofLp y + φ.ofLp (Function.update y i (!y i))))) =
      ((1 : ℂ) / (√2 : ℂ)) *
        ((∑ y : ι → Bool, (bitSpin (y i) : ℂ) * (ψ.ofLp y * starRingEnd ℂ (φ.ofLp y))) +
         ∑ y : ι → Bool, ψ.ofLp y * starRingEnd ℂ (φ.ofLp (Function.update y i (!y i)))) := by
    simp_rw [map_mul, hc, map_add, map_mul, Complex.conj_ofReal]; symm
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  have hrhs : (∑ y : ι → Bool, ((1 : ℂ) / (√2 : ℂ)) *
        ((bitSpin (y i) : ℂ) * ψ.ofLp y + ψ.ofLp (Function.update y i (!y i))) *
        starRingEnd ℂ (φ.ofLp y)) = ((1 : ℂ) / (√2 : ℂ)) *
        ((∑ y : ι → Bool, (bitSpin (y i) : ℂ) * (ψ.ofLp y * starRingEnd ℂ (φ.ofLp y))) +
         ∑ y : ι → Bool, ψ.ofLp (Function.update y i (!y i)) * starRingEnd ℂ (φ.ofLp y)) := by
    symm; rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hlhs, hrhs, hcross]

private lemma inner_hadamardAtMap (i : ι) (φ ψ : EuclideanSpace ℂ (ι → Bool)) :
    ⟪hadamardAtMap i φ, hadamardAtMap i ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
  rw [hadamardAtMap_isSymmetric i φ (hadamardAtMap i ψ), ← LinearMap.comp_apply,
    hadamardAtMap_comp_self i, LinearMap.id_apply]

private lemma norm_of_inner_map_eq {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] {T : H →ₗ[ℂ] H} (hT : ∀ φ ψ, ⟪T φ, T ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ)
    (ψ : H) : ‖T ψ‖ = ‖ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hT ψ ψ, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

/-- Single-qubit Hadamard gate $H_i$ acting on coordinate $i \in \iota$ of
$\ell^2(\iota \to \mathrm{Bool}, \mathbb{C})$ as a $\mathbb{C}$-linear isometry equivalence. -/
noncomputable def hadamardAt (i : ι) :
    EuclideanSpace ℂ (ι → Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι → Bool) where
  toLinearEquiv :=
    LinearEquiv.ofInvolutive (hadamardAtMap i) (DFunLike.congr_fun (hadamardAtMap_comp_self i))
  norm_map' := norm_of_inner_map_eq (inner_hadamardAtMap i)

/-- Definitional action of `hadamardAt i` on a state vector $\psi$. -/
lemma hadamardAt_def (i : ι) (ψ : EuclideanSpace ℂ (ι → Bool)) :
    hadamardAt i ψ = WithLp.toLp 2 fun y ↦ ((1 : ℂ) / (√2 : ℂ)) *
      ((bitSpin (y i) : ℂ) * ψ.ofLp y + ψ.ofLp (Function.update y i (!y i))) := by
  rw [hadamardAt]; rfl

/-- Coordinate evaluation of `hadamardAt i`. -/
@[simp, grind =] lemma hadamardAt_apply (i : ι) (ψ : EuclideanSpace ℂ (ι → Bool)) (y : ι → Bool) :
    (hadamardAt i ψ).ofLp y = ((1 : ℂ) / (√2 : ℂ)) *
      ((bitSpin (y i) : ℂ) * ψ.ofLp y + ψ.ofLp (Function.update y i (!y i))) := by
  rw [hadamardAt_def]

/-- Applying `hadamardAt i` twice returns the input state. -/
@[simp] lemma hadamardAt_apply_self (i : ι) (ψ : EuclideanSpace ℂ (ι → Bool)) :
    hadamardAt i (hadamardAt i ψ) = ψ := by
  have h : hadamardAt i (hadamardAt i ψ) = (hadamardAtMap i ∘ₗ hadamardAtMap i) ψ := by
    ext y; simp only [hadamardAt_apply, LinearMap.comp_apply, hadamardAtMap_apply]
  rw [h, hadamardAtMap_comp_self, LinearMap.id_apply]

/-- `hadamardAt i` is self-inverse as a linear isometry equivalence. -/
@[simp] lemma hadamardAt_symm (i : ι) : (hadamardAt i).symm = hadamardAt i := by
  ext ψ : 1; rw [LinearIsometryEquiv.symm_apply_eq, hadamardAt_apply_self]

/-- `hadamardAt i` squares to the identity under `LinearIsometryEquiv.trans`. -/
@[simp] lemma hadamardAt_comp_self (i : ι) :
    (hadamardAt i).trans (hadamardAt i) =
      LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (ι → Bool)) := by ext ψ; simp

/-- Action of `hadamardAt i` on a computational basis vector `EuclideanSpace.single x 1`. -/
@[simp, grind =] lemma hadamardAt_ket (i : ι) (x : ι → Bool) :
    hadamardAt i (EuclideanSpace.single x (1 : ℂ)) = ((1 : ℂ) / (√2 : ℂ)) •
      ((bitSpin (x i) : ℂ) • EuclideanSpace.single x (1 : ℂ) +
        EuclideanSpace.single (Function.update x i (!x i)) (1 : ℂ)) := by
  ext y
  rw [hadamardAt_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  by_cases hyx : y = x
  · subst hyx; simp [bitFlipUpdate_ne_self i y]
  · by_cases hyu : y = Function.update x i (!x i)
    · simp [hyu]
    · have hupd : Function.update y i (!y i) ≠ x := fun h ↦ hyu ((bitFlipUpdate_eq_iff i y x).mp h)
      simp [hyx, hyu, hupd]

/-- Action of `hadamardAt i` on a computational basis ket $|x\rangle \in \mathrm{QubitSpace}(n)$. -/
@[simp, grind =] lemma hadamardAt_qubitKet {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    hadamardAt i (ket x) =
      ((1 : ℂ) / (√2 : ℂ)) • ((bitSpin (x i) : ℂ) • ket x + ket (bitFlip i x)) := by
  rw [ket_def, hadamardAt_ket, ← bitFlip_apply]; simp only [single_one_eq_ket]

/-- Action of `hadamardAt i` on a basis vector with $x_i = \mathrm{false}$. -/
lemma hadamardAt_ket_false (i : ι) {x : ι → Bool} (hx : x i = false) :
    hadamardAt i (EuclideanSpace.single x (1 : ℂ)) = ((1 : ℂ) / (√2 : ℂ)) •
      (EuclideanSpace.single x (1 : ℂ) +
        EuclideanSpace.single (Function.update x i true) (1 : ℂ)) := by
  rw [hadamardAt_ket, hx, bitSpin_false, Complex.ofReal_one, one_smul, Bool.not_false]

/-- Action of `hadamardAt i` on a basis vector with $x_i = \mathrm{true}$. -/
lemma hadamardAt_ket_true (i : ι) {x : ι → Bool} (hx : x i = true) :
    hadamardAt i (EuclideanSpace.single x (1 : ℂ)) = ((1 : ℂ) / (√2 : ℂ)) •
      (EuclideanSpace.single (Function.update x i false) (1 : ℂ) -
        EuclideanSpace.single x (1 : ℂ)) := by
  rw [hadamardAt_ket, hx, bitSpin_true, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul,
    Bool.not_true, add_comm, sub_eq_add_neg]

omit [Fintype ι] in
private lemma hadamardAtMap_comm (i j : ι) :
    hadamardAtMap i ∘ₗ hadamardAtMap j = hadamardAtMap j ∘ₗ hadamardAtMap i := by
  by_cases hij : i = j
  · subst hij; rfl
  ext ψ y
  simp only [LinearMap.comp_apply, hadamardAtMap_apply, Function.update_of_ne hij,
    Function.update_of_ne (Ne.symm hij)]
  rw [Function.update_comm hij]; ring

/-- Single-qubit Hadamard gates at distinct or equal sites commute: $H_j H_i = H_i H_j$. -/
theorem hadamardAt_comm (i j : ι) :
    (hadamardAt i).trans (hadamardAt j) = (hadamardAt j).trans (hadamardAt i) := by
  ext ψ y
  have h := congrArg (fun T : EuclideanSpace ℂ (ι → Bool) →ₗ[ℂ] EuclideanSpace ℂ (ι → Bool) ↦
    (T ψ).ofLp y) (hadamardAtMap_comm i j)
  simpa only [LinearMap.comp_apply, hadamardAtMap_apply, LinearIsometryEquiv.trans_apply,
    hadamardAt_apply] using h.symm

/-- `hadamardAt i` is self-adjoint (Hermitian) with respect to the complex inner product. -/
lemma inner_hadamardAt_left (i : ι) (φ ψ : EuclideanSpace ℂ (ι → Bool)) :
    ⟪hadamardAt i φ, ψ⟫_ℂ = ⟪φ, hadamardAt i ψ⟫_ℂ := hadamardAtMap_isSymmetric i φ ψ

private noncomputable def hadamardKernel (s : Finset ι) (x y : ι → Bool) : ℂ :=
  if ∀ j, j ∉ s → x j = y j then ∏ i ∈ s, (bitSpin (x i && y i) : ℂ) else 0

private noncomputable def hadamardSubsetMap (s : Finset ι) :
    EuclideanSpace ℂ (ι → Bool) →ₗ[ℂ] EuclideanSpace ℂ (ι → Bool) where
  toFun ψ := WithLp.toLp 2 fun y ↦
    ((1 : ℂ) / (√((2 : ℝ) ^ s.card) : ℂ)) * ∑ x : ι → Bool, hadamardKernel s x y * ψ.ofLp x
  map_add' ψ φ := by ext y; simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext y; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact congrArg _ (funext fun x ↦ by ring)

private lemma hadamardSubsetMap_apply (s : Finset ι) (ψ : EuclideanSpace ℂ (ι → Bool))
    (y : ι → Bool) :
    (hadamardSubsetMap s ψ).ofLp y = ((1 : ℂ) / (√((2 : ℝ) ^ s.card) : ℂ)) *
      ∑ x : ι → Bool, hadamardKernel s x y * ψ.ofLp x := rfl

private lemma hadamardSubsetMap_empty : hadamardSubsetMap (∅ : Finset ι) = LinearMap.id := by
  ext ψ y; rw [hadamardSubsetMap_apply, LinearMap.id_apply]
  have hk : ∀ x, hadamardKernel (∅ : Finset ι) x y = if x = y then 1 else 0 := fun x ↦ by
    simp [hadamardKernel, funext_iff]
  simp [hk]

private lemma hadamardKernel_insert_eq {a : ι} {s : Finset ι} (ha : a ∉ s) (x y : ι → Bool) :
    hadamardKernel (insert a s) x y =
      (bitSpin (y a) : ℂ) * hadamardKernel s x y +
        hadamardKernel s x (Function.update y a (!y a)) := by
  by_cases hrest : ∀ j, j ∉ insert a s → x j = y j
  · have hprod_eq : ∏ i ∈ s, (bitSpin (x i && Function.update y a (!y a) i) : ℂ) =
        ∏ i ∈ s, (bitSpin (x i && y i) : ℂ) :=
      Finset.prod_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (fun h : i = a ↦ ha (h ▸ hi))]
    by_cases hxa : x a = y a
    · have hs1 : ∀ j, j ∉ s → x j = y j := fun j hj ↦
        if hja : j = a then hja ▸ hxa else hrest j (by simp [Finset.mem_insert, hja, hj])
      have hs2 : ¬ ∀ j, j ∉ s → x j = Function.update y a (!y a) j := fun h ↦ by
        have h1 := h a ha; simp [hxa] at h1
      simp only [hadamardKernel]
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hrest),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hs1),
        ite_eq_right_iff.mpr fun h ↦ False.elim (hs2 h),
        add_zero, Finset.prod_insert ha, hxa, Bool.and_self]
    · have hxan : x a = !y a := by cases h1 : x a <;> cases h2 : y a <;> simp_all
      have hs1 : ¬ ∀ j, j ∉ s → x j = y j := fun h ↦ hxa (h a ha)
      have hs2 : ∀ j, j ∉ s → x j = Function.update y a (!y a) j := fun j hj ↦ by
        by_cases hja : j = a
        · subst hja; simp [hxan]
        · rw [Function.update_of_ne hja]; exact hrest j (by simp [Finset.mem_insert, hja, hj])
      simp only [hadamardKernel]
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hrest),
        ite_eq_right_iff.mpr fun h ↦ False.elim (hs1 h),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hs2),
        mul_zero, zero_add, Finset.prod_insert ha, hxan, Bool.not_and_self, bitSpin_false,
        Complex.ofReal_one, one_mul, hprod_eq]
  · have hs1 : ¬ ∀ j, j ∉ s → x j = y j := fun h ↦
      hrest fun j hj ↦ h j (fun hjs ↦ hj (Finset.mem_insert_of_mem hjs))
    have hs2 : ¬ ∀ j, j ∉ s → x j = Function.update y a (!y a) j := fun h ↦ by
      apply hrest; intro j hj
      have hja : j ≠ a := fun hjeq ↦ hj (hjeq ▸ Finset.mem_insert_self a s)
      simpa [Function.update_of_ne hja] using h j (fun hjs ↦ hj (Finset.mem_insert_of_mem hjs))
    simp only [hadamardKernel]
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hrest h),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hs1 h),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hs2 h), mul_zero, add_zero]

private lemma hadamardSubsetMap_insert {a : ι} {s : Finset ι} (ha : a ∉ s) :
    hadamardSubsetMap (insert a s) = hadamardAtMap a ∘ₗ hadamardSubsetMap s := by
  ext ψ y
  rw [hadamardSubsetMap_apply, LinearMap.comp_apply, hadamardAtMap_apply,
    hadamardSubsetMap_apply, hadamardSubsetMap_apply]
  have hsqrt : ((1 : ℂ) / (√2 : ℂ)) * ((1 : ℂ) / (√((2 : ℝ) ^ s.card) : ℂ)) =
      (1 : ℂ) / (√((2 : ℝ) ^ (insert a s).card) : ℂ) := by
    rw [Finset.card_insert_of_notMem ha, pow_succ', Real.sqrt_mul (by norm_num),
      Complex.ofReal_mul, one_div_mul_one_div]
  have hsum : (∑ x : ι → Bool, hadamardKernel (insert a s) x y * ψ.ofLp x) =
      (bitSpin (y a) : ℂ) * (∑ x : ι → Bool, hadamardKernel s x y * ψ.ofLp x) +
        ∑ x : ι → Bool, hadamardKernel s x (Function.update y a (!y a)) * ψ.ofLp x := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hadamardKernel_insert_eq ha x y]; ring
  rw [← hsqrt, hsum]; ring

private lemma hadamardAtMap_comm_hadamardSubsetMap (a : ι) (s : Finset ι) :
    hadamardAtMap a ∘ₗ hadamardSubsetMap s = hadamardSubsetMap s ∘ₗ hadamardAtMap a := by
  induction s using Finset.induction with
  | empty => simp [hadamardSubsetMap_empty]
  | insert b s hb ih =>
    rw [hadamardSubsetMap_insert hb, ← LinearMap.comp_assoc, hadamardAtMap_comm a b,
      LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc]

private lemma hadamardSubsetMap_comp_self (s : Finset ι) :
    hadamardSubsetMap s ∘ₗ hadamardSubsetMap s = LinearMap.id := by
  induction s using Finset.induction with
  | empty => simp [hadamardSubsetMap_empty]
  | insert a s ha ih =>
    rw [hadamardSubsetMap_insert ha]
    calc (hadamardAtMap a ∘ₗ hadamardSubsetMap s) ∘ₗ (hadamardAtMap a ∘ₗ hadamardSubsetMap s)
        = hadamardAtMap a ∘ₗ (hadamardSubsetMap s ∘ₗ hadamardAtMap a) ∘ₗ hadamardSubsetMap s := by
          simp only [LinearMap.comp_assoc]
      _ = (hadamardAtMap a ∘ₗ hadamardAtMap a) ∘ₗ (hadamardSubsetMap s ∘ₗ hadamardSubsetMap s) := by
          rw [← hadamardAtMap_comm_hadamardSubsetMap a s]; simp only [LinearMap.comp_assoc]
      _ = LinearMap.id := by rw [hadamardAtMap_comp_self a, ih, LinearMap.comp_id]

private lemma inner_hadamardSubsetMap (s : Finset ι) (φ ψ : EuclideanSpace ℂ (ι → Bool)) :
    ⟪hadamardSubsetMap s φ, hadamardSubsetMap s ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
  induction s using Finset.induction with
  | empty => simp [hadamardSubsetMap_empty]
  | insert a s ha ih =>
    rw [hadamardSubsetMap_insert ha, LinearMap.comp_apply, LinearMap.comp_apply,
      inner_hadamardAtMap, ih]

/-- Subset Walsh–Hadamard transform $H_S = \prod_{i \in S} H_i$ on
$\ell^2(\iota \to \mathrm{Bool}, \mathbb{C})$ for $S \subseteq \iota$. -/
noncomputable def hadamardSubset (s : Finset ι) :
    EuclideanSpace ℂ (ι → Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι → Bool) where
  toLinearEquiv := LinearEquiv.ofInvolutive (hadamardSubsetMap s)
    (DFunLike.congr_fun (hadamardSubsetMap_comp_self s))
  norm_map' := norm_of_inner_map_eq (inner_hadamardSubsetMap s)

/-- Definitional action of `hadamardSubset s` on a state vector $\psi$. -/
lemma hadamardSubset_def (s : Finset ι) (ψ : EuclideanSpace ℂ (ι → Bool)) :
    hadamardSubset s ψ = WithLp.toLp 2 fun y ↦ ((1 : ℂ) / (√((2 : ℝ) ^ s.card) : ℂ)) *
      ∑ x : ι → Bool, (if ∀ j, j ∉ s → x j = y j
        then ∏ i ∈ s, (bitSpin (x i && y i) : ℂ) else 0) * ψ.ofLp x := by
  rw [hadamardSubset]; rfl

/-- Coordinate evaluation of `hadamardSubset s`. -/
@[simp, grind =] lemma hadamardSubset_apply (s : Finset ι)
    (ψ : EuclideanSpace ℂ (ι → Bool)) (y : ι → Bool) :
    (hadamardSubset s ψ).ofLp y = ((1 : ℂ) / (√((2 : ℝ) ^ s.card) : ℂ)) *
      ∑ x : ι → Bool, (if ∀ j, j ∉ s → x j = y j
        then ∏ i ∈ s, (bitSpin (x i && y i) : ℂ) else 0) * ψ.ofLp x := by
  rw [hadamardSubset_def]

/-- `hadamardSubset ∅` is the identity isometry. -/
@[simp] lemma hadamardSubset_empty :
    hadamardSubset (∅ : Finset ι) =
      LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (ι → Bool)) := by
  ext ψ y
  exact congrArg (fun T : EuclideanSpace ℂ (ι → Bool) →ₗ[ℂ] EuclideanSpace ℂ (ι → Bool) ↦
    (T ψ).ofLp y) hadamardSubsetMap_empty

/-- Insertion law: `hadamardSubset (insert a s) = (hadamardAt a).trans (hadamardSubset s)` for
`a ∉ s`. -/
lemma hadamardSubset_insert {a : ι} {s : Finset ι} (ha : a ∉ s) :
    hadamardSubset (insert a s) = (hadamardAt a).trans (hadamardSubset s) := by
  ext ψ y
  have h1 := congrArg (fun T : EuclideanSpace ℂ (ι → Bool) →ₗ[ℂ] EuclideanSpace ℂ (ι → Bool) ↦
    (T ψ).ofLp y) (hadamardSubsetMap_insert ha)
  have h2 := congrArg (fun T : EuclideanSpace ℂ (ι → Bool) →ₗ[ℂ] EuclideanSpace ℂ (ι → Bool) ↦
    (T ψ).ofLp y) (hadamardAtMap_comm_hadamardSubsetMap a s)
  exact h1.trans h2

/-- Disjoint union factorization: `hadamardSubset (s₁ ∪ s₂) = (hadamardSubset s₁).trans
(hadamardSubset s₂)` whenever `Disjoint s₁ s₂`. -/
theorem hadamardSubset_union {s₁ s₂ : Finset ι} (h : Disjoint s₁ s₂) :
    hadamardSubset (s₁ ∪ s₂) = (hadamardSubset s₁).trans (hadamardSubset s₂) := by
  induction s₁ using Finset.induction with
  | empty => ext ψ; simp
  | insert a s₁ ha ih =>
    have hdisj : Disjoint s₁ s₂ := Finset.disjoint_of_subset_left (Finset.subset_insert a s₁) h
    have ha2 : a ∉ s₂ := Finset.disjoint_left.mp h (Finset.mem_insert_self a s₁)
    have ha12 : a ∉ s₁ ∪ s₂ := by simp [ha, ha2]
    rw [Finset.insert_union, hadamardSubset_insert ha12, hadamardSubset_insert ha, ih hdisj]
    ext ψ; rfl

/-- `hadamardSubset s` on a singleton `{i}` agrees with `hadamardAt i`. -/
@[simp] lemma hadamardSubset_singleton (i : ι) :
    hadamardSubset ({i} : Finset ι) = hadamardAt i := by
  have hs : ({i} : Finset ι) = insert i ∅ := rfl
  rw [hs, hadamardSubset_insert (Finset.notMem_empty i), hadamardSubset_empty]; ext ψ; rfl

/-- Applying `hadamardSubset s` twice returns the input state. -/
@[simp] lemma hadamardSubset_apply_self (s : Finset ι) (ψ : EuclideanSpace ℂ (ι → Bool)) :
    hadamardSubset s (hadamardSubset s ψ) = ψ := by
  have h : hadamardSubset s (hadamardSubset s ψ) =
      (hadamardSubsetMap s ∘ₗ hadamardSubsetMap s) ψ := by
    ext y; simp only [hadamardSubset_apply, LinearMap.comp_apply, hadamardSubsetMap_apply,
      hadamardKernel]
  rw [h, hadamardSubsetMap_comp_self, LinearMap.id_apply]

/-- `hadamardSubset s` is self-inverse as a linear isometry equivalence. -/
@[simp] lemma hadamardSubset_symm (s : Finset ι) :
    (hadamardSubset s).symm = hadamardSubset s := by
  ext ψ : 1; rw [LinearIsometryEquiv.symm_apply_eq, hadamardSubset_apply_self]

/-- `hadamardSubset s` squares to the identity under `LinearIsometryEquiv.trans`. -/
@[simp] lemma hadamardSubset_comp_self (s : Finset ι) :
    (hadamardSubset s).trans (hadamardSubset s) =
      LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (ι → Bool)) := by ext ψ; simp

/-- `hadamardSubset s` is self-adjoint (Hermitian) with respect to the complex inner product. -/
lemma inner_hadamardSubset_left (s : Finset ι) (φ ψ : EuclideanSpace ℂ (ι → Bool)) :
    ⟪hadamardSubset s φ, ψ⟫_ℂ = ⟪φ, hadamardSubset s ψ⟫_ℂ := by
  simpa only [hadamardSubset_apply_self] using
    (hadamardSubset s).inner_map_map φ (hadamardSubset s ψ)

/-- Action of `hadamardSubset s` on a computational basis vector `EuclideanSpace.single x 1`. -/
@[simp, grind =] lemma hadamardSubset_ket (s : Finset ι) (x : ι → Bool) :
    hadamardSubset s (EuclideanSpace.single x (1 : ℂ)) =
      ((1 : ℂ) / (√((2 : ℝ) ^ s.card) : ℂ)) • ∑ y : ι → Bool,
        (if ∀ j, j ∉ s → y j = x j then ∏ i ∈ s, (bitSpin (x i && y i) : ℂ) else 0) •
          EuclideanSpace.single y (1 : ℂ) := by
  ext z; rw [hadamardSubset_apply, PiLp.smul_apply, smul_eq_mul]; congr 1
  have hlhs : (∑ x_1 : ι → Bool, (if ∀ j, j ∉ s → x_1 j = z j
        then ∏ i ∈ s, (bitSpin (x_1 i && z i) : ℂ) else 0) *
        (EuclideanSpace.single x (1 : ℂ)).ofLp x_1) =
      if ∀ j, j ∉ s → x j = z j then ∏ i ∈ s, (bitSpin (x i && z i) : ℂ) else 0 := by simp
  have hsum : ∀ (f : (ι → Bool) → EuclideanSpace ℂ (ι → Bool)) (T : Finset (ι → Bool)),
      (∑ y ∈ T, f y).ofLp z = ∑ y ∈ T, (f y).ofLp z := fun f T ↦ by
    induction T using Finset.induction with
    | empty => simp
    | insert a T ha ih => simp [Finset.sum_insert ha, ih]
  have hterm : ∀ y : ι → Bool, ((if ∀ j, j ∉ s → y j = x j
        then ∏ i ∈ s, (bitSpin (x i && y i) : ℂ) else 0) •
        EuclideanSpace.single y (1 : ℂ)).ofLp z =
      if y = z then (if ∀ j, j ∉ s → z j = x j
        then ∏ i ∈ s, (bitSpin (x i && z i) : ℂ) else 0) else 0 := fun y ↦ by
    rw [PiLp.smul_apply, smul_eq_mul]
    by_cases hyz : y = z
    · subst hyz; simp
    · simp [hyz, Ne.symm hyz]
  have hrhs : (∑ y : ι → Bool, (if ∀ j, j ∉ s → y j = x j
        then ∏ i ∈ s, (bitSpin (x i && y i) : ℂ) else 0) •
        EuclideanSpace.single y (1 : ℂ)).ofLp z =
      if ∀ j, j ∉ s → z j = x j then ∏ i ∈ s, (bitSpin (x i && z i) : ℂ) else 0 := by
    rw [hsum]; simp_rw [hterm]; simp
  rw [hlhs, hrhs]
  have hiff : (∀ j, j ∉ s → x j = z j) ↔ (∀ j, j ∉ s → z j = x j) :=
    forall_congr' fun _ ↦ imp_congr_right fun _ ↦ eq_comm
  simp [hiff]

/-- Action of `hadamardSubset s` on a computational basis ket
$|x\rangle \in \mathrm{QubitSpace}(n)$. -/
@[simp, grind =] lemma hadamardSubset_qubitKet {n : ℕ} (s : Finset (Fin n)) (x : Fin n → Bool) :
    hadamardSubset s (ket x) = ((1 : ℂ) / (√((2 : ℝ) ^ s.card) : ℂ)) •
      ∑ y : Fin n → Bool, (if ∀ j, j ∉ s → y j = x j
        then ∏ i ∈ s, (bitSpin (x i && y i) : ℂ) else 0) • ket y := by
  rw [ket_def, hadamardSubset_ket]; simp only [single_one_eq_ket]
  congr 1; refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hdec : (Fintype.decidableForallFintype : Decidable (∀ j, j ∉ s → y j = x j)) =
      Nat.decidableForallFin fun j ↦ j ∉ s → y j = x j := Subsingleton.elim _ _
  exact congrArg (fun h ↦ (@ite ℂ (∀ j, j ∉ s → y j = x j) h
    (∏ i ∈ s, (bitSpin (x i && y i) : ℂ)) 0) • ket y) hdec

/-- Full-register Walsh–Hadamard transform $H^{\otimes \iota}$ on
$\ell^2(\iota \to \mathrm{Bool}, \mathbb{C})$. -/
noncomputable def hadamardAll :
    EuclideanSpace ℂ (ι → Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι → Bool) :=
  hadamardSubset Finset.univ

/-- Definitional expansion of `hadamardAll`. -/
lemma hadamardAll_def :
    (hadamardAll : EuclideanSpace ℂ (ι → Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι → Bool)) =
      hadamardSubset Finset.univ := by rw [hadamardAll]

/-- Coordinate evaluation of `hadamardAll`. -/
@[simp, grind =] lemma hadamardAll_apply (ψ : EuclideanSpace ℂ (ι → Bool)) (y : ι → Bool) :
    (hadamardAll ψ).ofLp y = ((1 : ℂ) / (√((2 : ℝ) ^ Fintype.card ι) : ℂ)) *
      ∑ x : ι → Bool, (∏ i : ι, (bitSpin (x i && y i) : ℂ)) * ψ.ofLp x := by
  simp [hadamardAll_def, hadamardSubset_apply]

/-- `hadamardAll` is self-inverse as a linear isometry equivalence. -/
@[simp] lemma hadamardAll_symm :
    (hadamardAll : EuclideanSpace ℂ (ι → Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι → Bool)).symm =
      hadamardAll := by rw [hadamardAll_def, hadamardSubset_symm]

/-- Applying `hadamardAll` twice returns the input state. -/
@[simp] lemma hadamardAll_apply_self (ψ : EuclideanSpace ℂ (ι → Bool)) :
    hadamardAll (hadamardAll ψ) = ψ := hadamardSubset_apply_self Finset.univ ψ

/-- `hadamardAll` squares to the identity under `LinearIsometryEquiv.trans`. -/
@[simp] lemma hadamardAll_comp_self :
    (hadamardAll : EuclideanSpace ℂ (ι → Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι → Bool)).trans
      hadamardAll = LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (ι → Bool)) :=
  hadamardSubset_comp_self Finset.univ

/-- Full Walsh–Hadamard transform of a computational basis vector:
$H^{\otimes \iota} |x\rangle = 2^{-|\iota|/2} \sum_y (-1)^{x \cdot y} |y\rangle$. -/
@[simp, grind =] theorem hadamardAll_ket (x : ι → Bool) :
    hadamardAll (EuclideanSpace.single x (1 : ℂ)) =
      ((1 : ℂ) / (√((2 : ℝ) ^ Fintype.card ι) : ℂ)) •
        ∑ y : ι → Bool, (∏ i : ι, (bitSpin (x i && y i) : ℂ)) •
          EuclideanSpace.single y (1 : ℂ) := by simp [hadamardAll_def, hadamardSubset_ket]

/-- Full Walsh–Hadamard transform of a basis ket $|x\rangle \in \mathrm{QubitSpace}(n)$. -/
@[simp, grind =] lemma hadamardAll_qubitKet {n : ℕ} (x : Fin n → Bool) :
    hadamardAll (ket x) = ((1 : ℂ) / (√((2 : ℝ) ^ n) : ℂ)) •
      ∑ y : Fin n → Bool, (∏ i : Fin n, (bitSpin (x i && y i) : ℂ)) • ket y := by
  rw [ket_def, hadamardAll_ket]; simp only [Fintype.card_fin, single_one_eq_ket]

/-- Uniform superposition identity: $H^{\otimes \iota} |0^\iota\rangle =
2^{-|\iota|/2} \sum_{y : \iota \to \mathrm{Bool}} |y\rangle$. -/
theorem hadamardAll_ket_false :
    hadamardAll (EuclideanSpace.single (fun _ : ι ↦ false) (1 : ℂ)) =
      ((1 : ℂ) / (√((2 : ℝ) ^ Fintype.card ι) : ℂ)) •
        ∑ y : ι → Bool, EuclideanSpace.single y (1 : ℂ) := by simp [hadamardAll_ket]

/-- Inner product of $|0^\iota\rangle$ with $H^{\otimes \iota}|x\rangle$ equals $2^{-|\iota|/2}$
for every bitstring $x : \iota \to \mathrm{Bool}$. -/
theorem inner_ket_false_hadamardAll_ket (x : ι → Bool) :
    ⟪EuclideanSpace.single (fun _ : ι ↦ false) (1 : ℂ),
        hadamardAll (EuclideanSpace.single x (1 : ℂ))⟫_ℂ =
      (1 : ℂ) / (√((2 : ℝ) ^ Fintype.card ι) : ℂ) := by
  rw [EuclideanSpace.inner_single_left, map_one, one_mul, hadamardAll_apply]; simp

end HadamardGates

section PhaseShiftGates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma norm_ite_exp_ofReal_mul_I (b : Bool) (θ : ℝ) :
    ‖if b then Complex.exp ((θ : ℂ) * Complex.I) else 1‖ = 1 := by
  cases b
  · simp
  · have hre : ((θ : ℂ) * Complex.I).re = 0 := by simp
    simp [Complex.norm_exp, hre]

private noncomputable def diagUnitary (w : (ι → Bool) → ℂ) (hw : ∀ x, ‖w x‖ = 1) :
    EuclideanSpace ℂ (ι → Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι → Bool) where
  toLinearEquiv :=
    LinearEquiv.ofLinearMap
      { toFun := fun ψ ↦ WithLp.toLp 2 fun x ↦ w x * ψ.ofLp x
        map_add' := fun ψ φ ↦ by ext x; simp only [PiLp.add_apply]; ring
        map_smul' := fun c ψ ↦ by
          ext x; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
      { toFun := fun ψ ↦ WithLp.toLp 2 fun x ↦ starRingEnd ℂ (w x) * ψ.ofLp x
        map_add' := fun ψ φ ↦ by ext x; simp only [PiLp.add_apply]; ring
        map_smul' := fun c ψ ↦ by
          ext x; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
      (by
        ext ψ x
        have h1 : w x * starRingEnd ℂ (w x) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw x]; norm_num
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
        rw [← mul_assoc, h1, one_mul])
      (by
        ext ψ x
        have h1 : starRingEnd ℂ (w x) * w x = 1 := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw x]; norm_num
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
        rw [← mul_assoc, h1, one_mul])
  norm_map' ψ := by
    have hsq : ‖WithLp.toLp 2 (fun x ↦ w x * ψ.ofLp x)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [norm_mul, hw x, one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Single-qubit diagonal phase-shift gate $P_i(\theta) = \mathrm{diag}(1, e^{i\theta})$ on
qubit $i \in \iota$ of $\ell^2(\iota \to \mathrm{Bool}, \mathbb{C})$. -/
noncomputable def phaseShiftAt (i : ι) (θ : ℝ) :
    EuclideanSpace ℂ (ι → Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι → Bool) :=
  diagUnitary (fun x ↦ if x i then Complex.exp ((θ : ℂ) * Complex.I) else 1)
    fun x ↦ norm_ite_exp_ofReal_mul_I (x i) θ

/-- Definitional action of `phaseShiftAt i θ` on a state vector $\psi$. -/
lemma phaseShiftAt_def (i : ι) (θ : ℝ) (ψ : EuclideanSpace ℂ (ι → Bool)) :
    phaseShiftAt i θ ψ = WithLp.toLp 2 fun x ↦
      (if x i then Complex.exp ((θ : ℂ) * Complex.I) else 1) * ψ.ofLp x := by
  rw [phaseShiftAt]; rfl

/-- Coordinate evaluation of `phaseShiftAt i θ`. -/
@[simp, grind =] lemma phaseShiftAt_apply (i : ι) (θ : ℝ) (ψ : EuclideanSpace ℂ (ι → Bool))
    (x : ι → Bool) :
    (phaseShiftAt i θ ψ).ofLp x =
      (if x i then Complex.exp ((θ : ℂ) * Complex.I) else 1) * ψ.ofLp x := by
  rw [phaseShiftAt_def]

/-- Action of `phaseShiftAt i θ` on a computational basis vector `EuclideanSpace.single x 1`. -/
@[simp, grind =] lemma phaseShiftAt_ket (i : ι) (θ : ℝ) (x : ι → Bool) :
    phaseShiftAt i θ (EuclideanSpace.single x (1 : ℂ)) =
      (if x i then Complex.exp ((θ : ℂ) * Complex.I) else 1) •
        EuclideanSpace.single x (1 : ℂ) := by
  ext y; rw [phaseShiftAt_apply, PiLp.smul_apply, smul_eq_mul]
  cases hx : x i <;> by_cases hy : y = x <;> simp [hx, hy]

/-- Action of `phaseShiftAt i θ` on a computational basis ket
$|x\rangle \in \mathrm{QubitSpace}(n)$. -/
@[simp, grind =] lemma phaseShiftAt_qubitKet {n : ℕ} (i : Fin n) (θ : ℝ) (x : Fin n → Bool) :
    phaseShiftAt i θ (ket x) =
      (if x i then Complex.exp ((θ : ℂ) * Complex.I) else 1) • ket x := by
  rw [ket_def, phaseShiftAt_ket]

/-- The inverse of `phaseShiftAt i θ` is `phaseShiftAt i (-θ)`. -/
@[simp] lemma phaseShiftAt_symm (i : ι) (θ : ℝ) :
    (phaseShiftAt i θ).symm = phaseShiftAt i (-θ) := by
  ext ψ : 1; rw [LinearIsometryEquiv.symm_apply_eq]; ext x
  cases hx : x i <;> simp [hx, ← mul_assoc, ← Complex.exp_add]

/-- At $\theta = 0$, `phaseShiftAt i 0` is the identity isometry. -/
@[simp] lemma phaseShiftAt_zero (i : ι) :
    phaseShiftAt i 0 = LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (ι → Bool)) := by
  ext ψ x; simp

/-- One-parameter group law $P_i(\theta_1 + \theta_2) = P_i(\theta_1) \circ P_i(\theta_2)$. -/
lemma phaseShiftAt_add (i : ι) (θ₁ θ₂ : ℝ) :
    phaseShiftAt i (θ₁ + θ₂) = (phaseShiftAt i θ₁).trans (phaseShiftAt i θ₂) := by
  ext ψ x; cases hx : x i <;> simp [hx, ← mul_assoc, ← Complex.exp_add, add_mul, add_comm]

/-- Single-qubit phase shifts pairwise commute across all sites and angles. -/
lemma phaseShiftAt_comm (i j : ι) (θ₁ θ₂ : ℝ) :
    (phaseShiftAt i θ₁).trans (phaseShiftAt j θ₂) =
      (phaseShiftAt j θ₂).trans (phaseShiftAt i θ₁) := by
  ext ψ x; simp only [LinearIsometryEquiv.trans_apply, phaseShiftAt_apply]; ring

/-- Preparing a single-qubit phase-shifted state $|+_\theta\rangle$ from $x_i = \mathrm{false}$:
$P_i(\theta) H_i |x\rangle = \frac{1}{\sqrt{2}} (|x\rangle + e^{i\theta} |\tau_i(x)\rangle)$. -/
theorem phaseShiftAt_hadamardAt_ket_false (i : ι) (θ : ℝ) {x : ι → Bool} (hx : x i = false) :
    phaseShiftAt i θ (hadamardAt i (EuclideanSpace.single x (1 : ℂ))) = ((1 : ℂ) / (√2 : ℂ)) •
      (EuclideanSpace.single x (1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I) •
        EuclideanSpace.single (Function.update x i true) (1 : ℂ)) := by
  rw [hadamardAt_ket_false i hx, map_smul, map_add, phaseShiftAt_ket, phaseShiftAt_ket, hx]; simp

omit [Fintype ι] [DecidableEq ι] in
private lemma norm_prod_ite_exp (s : Finset ι) (θ : ι → ℝ) (x : ι → Bool) :
    ‖∏ i ∈ s, if x i then Complex.exp ((θ i : ℂ) * Complex.I) else 1‖ = 1 := by
  rw [norm_prod]; exact Finset.prod_eq_one fun i _ ↦ norm_ite_exp_ofReal_mul_I (x i) (θ i)

/-- Subset diagonal phase-shift unitary $\prod_{i \in S} P_i(\theta_i)$ on
$\ell^2(\iota \to \mathrm{Bool}, \mathbb{C})$. -/
noncomputable def phaseShiftSubset (s : Finset ι) (θ : ι → ℝ) :
    EuclideanSpace ℂ (ι → Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι → Bool) :=
  diagUnitary (fun x ↦ ∏ i ∈ s, if x i then Complex.exp ((θ i : ℂ) * Complex.I) else 1)
    (norm_prod_ite_exp s θ)

/-- Definitional action of `phaseShiftSubset s θ` on a state vector $\psi$. -/
lemma phaseShiftSubset_def (s : Finset ι) (θ : ι → ℝ) (ψ : EuclideanSpace ℂ (ι → Bool)) :
    phaseShiftSubset s θ ψ = WithLp.toLp 2 fun x ↦
      (∏ i ∈ s, if x i then Complex.exp ((θ i : ℂ) * Complex.I) else 1) * ψ.ofLp x := by
  rw [phaseShiftSubset]; rfl

/-- Coordinate evaluation of `phaseShiftSubset s θ`. -/
@[simp, grind =] lemma phaseShiftSubset_apply (s : Finset ι) (θ : ι → ℝ)
    (ψ : EuclideanSpace ℂ (ι → Bool)) (x : ι → Bool) :
    (phaseShiftSubset s θ ψ).ofLp x =
      (∏ i ∈ s, if x i then Complex.exp ((θ i : ℂ) * Complex.I) else 1) * ψ.ofLp x := by
  rw [phaseShiftSubset_def]

/-- Action of `phaseShiftSubset s θ` on a computational basis vector `EuclideanSpace.single x 1`.
-/
@[simp, grind =] lemma phaseShiftSubset_ket (s : Finset ι) (θ : ι → ℝ) (x : ι → Bool) :
    phaseShiftSubset s θ (EuclideanSpace.single x (1 : ℂ)) =
      (∏ i ∈ s, if x i then Complex.exp ((θ i : ℂ) * Complex.I) else 1) •
        EuclideanSpace.single x (1 : ℂ) := by
  ext y; rw [phaseShiftSubset_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hy : y = x <;> simp [hy]

/-- Action of `phaseShiftSubset s θ` on a basis ket $|x\rangle \in \mathrm{QubitSpace}(n)$. -/
@[simp, grind =] lemma phaseShiftSubset_qubitKet {n : ℕ} (s : Finset (Fin n)) (θ : Fin n → ℝ)
    (x : Fin n → Bool) :
    phaseShiftSubset s θ (ket x) =
      (∏ i ∈ s, if x i then Complex.exp ((θ i : ℂ) * Complex.I) else 1) • ket x := by
  rw [ket_def, phaseShiftSubset_ket]

/-- The inverse of `phaseShiftSubset s θ` is `phaseShiftSubset s (-θ)`. -/
@[simp] lemma phaseShiftSubset_symm (s : Finset ι) (θ : ι → ℝ) :
    (phaseShiftSubset s θ).symm = phaseShiftSubset s (-θ) := by
  ext ψ : 1; rw [LinearIsometryEquiv.symm_apply_eq]; ext x
  simp only [phaseShiftSubset_apply, ← mul_assoc, ← Finset.prod_mul_distrib, Pi.neg_apply]
  have hprod : (∏ i ∈ s, (if x i then Complex.exp ((θ i : ℂ) * Complex.I) else 1) *
      if x i then Complex.exp (((-θ i : ℝ) : ℂ) * Complex.I) else 1) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by cases x i <;> simp [← Complex.exp_add]
  rw [hprod, one_mul]

/-- `phaseShiftSubset ∅ θ` is the identity isometry. -/
@[simp] lemma phaseShiftSubset_empty (θ : ι → ℝ) :
    phaseShiftSubset (∅ : Finset ι) θ =
      LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (ι → Bool)) := by ext ψ x; simp

/-- Insertion law: `phaseShiftSubset (insert a s) θ = (phaseShiftAt a (θ a)).trans
(phaseShiftSubset s θ)` for `a ∉ s`. -/
lemma phaseShiftSubset_insert {a : ι} {s : Finset ι} (ha : a ∉ s) (θ : ι → ℝ) :
    phaseShiftSubset (insert a s) θ = (phaseShiftAt a (θ a)).trans (phaseShiftSubset s θ) := by
  ext ψ x
  simp only [LinearIsometryEquiv.trans_apply, phaseShiftSubset_apply, phaseShiftAt_apply,
    Finset.prod_insert ha]
  ring

/-- Disjoint union factorization of `phaseShiftSubset`. -/
theorem phaseShiftSubset_union {s₁ s₂ : Finset ι} (h : Disjoint s₁ s₂) (θ : ι → ℝ) :
    phaseShiftSubset (s₁ ∪ s₂) θ = (phaseShiftSubset s₁ θ).trans (phaseShiftSubset s₂ θ) := by
  ext ψ x
  simp only [LinearIsometryEquiv.trans_apply, phaseShiftSubset_apply, Finset.prod_union h]; ring

/-- Preparing a phase-weighted subset superposition from $|x\rangle$ when $\forall i \in S,
x_i = \mathrm{false}$. -/
theorem phaseShiftSubset_hadamardSubset_ket_false (s : Finset ι) (θ : ι → ℝ) {x : ι → Bool}
    (hx : ∀ i ∈ s, x i = false) :
    phaseShiftSubset s θ (hadamardSubset s (EuclideanSpace.single x (1 : ℂ))) =
      ((1 : ℂ) / (√((2 : ℝ) ^ s.card) : ℂ)) • ∑ y : ι → Bool, (if ∀ j, j ∉ s → y j = x j
        then ∏ i ∈ s, if y i then Complex.exp ((θ i : ℂ) * Complex.I) else 1 else 0) •
        EuclideanSpace.single y (1 : ℂ) := by
  rw [hadamardSubset_ket]
  have hprod_one : ∀ y : ι → Bool, (∏ i ∈ s, (bitSpin (x i && y i) : ℂ)) = 1 := fun y ↦
    Finset.prod_eq_one fun i hi ↦ by simp [hx i hi]
  simp_rw [hprod_one]
  rw [map_smul, map_sum]; congr 1; refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : ∀ j, j ∉ s → y j = x j
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hy),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h hy), one_smul, phaseShiftSubset_ket]
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hy h),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hy h), zero_smul, map_zero]

end PhaseShiftGates

section BasisProjectorsAndControlledFlips

section BasisDiagProj

variable {ι : Type*}

/-- Computational-basis diagonal projector $P_c$ onto $\{x : c(x) = \mathrm{true}\}$ on
$\ell^2(\iota \to \mathrm{Bool}, \mathbb{C})$. -/
def basisDiagProj (c : (ι → Bool) → Bool) :
    EuclideanSpace ℂ (ι → Bool) →ₗ[ℂ] EuclideanSpace ℂ (ι → Bool) where
  toFun ψ := WithLp.toLp 2 fun x ↦ if c x then ψ.ofLp x else 0
  map_add' ψ φ := by ext x; by_cases hx : c x <;> simp [hx]
  map_smul' a ψ := by ext x; by_cases hx : c x <;> simp [hx]

/-- Definitional action of `basisDiagProj c` on a state vector $\psi$. -/
lemma basisDiagProj_def (c : (ι → Bool) → Bool) (ψ : EuclideanSpace ℂ (ι → Bool)) :
    basisDiagProj c ψ = WithLp.toLp 2 fun x ↦ if c x then ψ.ofLp x else 0 := by
  rw [basisDiagProj]; rfl

/-- Coordinate evaluation of `basisDiagProj c`. -/
@[simp, grind =] lemma basisDiagProj_apply (c : (ι → Bool) → Bool)
    (ψ : EuclideanSpace ℂ (ι → Bool)) (x : ι → Bool) :
    (basisDiagProj c ψ).ofLp x = if c x then ψ.ofLp x else 0 := by rw [basisDiagProj_def]

/-- Action of `basisDiagProj c` on a computational basis vector `EuclideanSpace.single x 1`. -/
@[simp, grind =] lemma basisDiagProj_ket [Fintype ι] (c : (ι → Bool) → Bool) (x : ι → Bool) :
    basisDiagProj c (EuclideanSpace.single x (1 : ℂ)) =
      if c x then EuclideanSpace.single x (1 : ℂ) else 0 := by
  classical
  ext y; rw [basisDiagProj_apply]
  by_cases hcx : c x <;> by_cases hyx : y = x <;> simp [hcx, hyx]

/-- Action of `basisDiagProj c` on a basis ket $|x\rangle \in \mathrm{QubitSpace}(n)$. -/
@[simp, grind =] lemma basisDiagProj_qubitKet {n : ℕ} (c : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) :
    basisDiagProj c (ket x) = if c x then ket x else 0 := by rw [ket_def, basisDiagProj_ket]

/-- Composition of two basis diagonal projectors is the projector for the conjunction. -/
lemma basisDiagProj_comp (c₁ c₂ : (ι → Bool) → Bool) :
    basisDiagProj c₁ ∘ₗ basisDiagProj c₂ = basisDiagProj fun x ↦ c₁ x && c₂ x := by
  ext ψ x; by_cases h1 : c₁ x <;> by_cases h2 : c₂ x <;> simp [h1, h2]

/-- Every basis diagonal projector is idempotent: $P_c^2 = P_c$. -/
@[simp] lemma basisDiagProj_mul_self (c : (ι → Bool) → Bool) :
    basisDiagProj c * basisDiagProj c = basisDiagProj c := by
  change basisDiagProj c ∘ₗ basisDiagProj c = basisDiagProj c
  rw [basisDiagProj_comp]; ext ψ x; simp

/-- Disjoint predicates yield orthogonal basis diagonal projectors: $P_{c_1} \circ P_{c_2} = 0$.
-/
lemma basisDiagProj_orthogonal {c₁ c₂ : (ι → Bool) → Bool} (h : ∀ x, (c₁ x && c₂ x) = false) :
    basisDiagProj c₁ ∘ₗ basisDiagProj c₂ = 0 := by
  ext ψ x; have hx := h x; cases hc1 : c₁ x <;> cases hc2 : c₂ x <;> simp_all

/-- Complementary basis projectors $P_c$ and $P_{\neg c}$ are orthogonal. -/
lemma basisDiagProj_orthogonal_not (c : (ι → Bool) → Bool) :
    basisDiagProj c ∘ₗ basisDiagProj (fun x ↦ !c x) = 0 :=
  basisDiagProj_orthogonal fun x ↦ by cases c x <;> rfl

/-- Range vectors of orthogonal basis projectors are orthogonal in inner product. -/
lemma inner_basisDiagProj_orthogonal [Fintype ι] [DecidableEq ι] {c₁ c₂ : (ι → Bool) → Bool}
    (h : ∀ x, (c₁ x && c₂ x) = false) (φ ψ : EuclideanSpace ℂ (ι → Bool)) :
    ⟪basisDiagProj c₁ φ, basisDiagProj c₂ ψ⟫_ℂ = 0 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, basisDiagProj_apply]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  have hx := h x; cases hc1 : c₁ x <;> cases hc2 : c₂ x <;> simp_all

/-- Every basis diagonal projector is symmetric (Hermitian). -/
lemma isSymmetric_basisDiagProj [Fintype ι] [DecidableEq ι] (c : (ι → Bool) → Bool) :
    (basisDiagProj c).IsSymmetric := by
  intro φ ψ; simp only [PiLp.inner_apply, RCLike.inner_apply, basisDiagProj_apply]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : c x <;> simp [hx]

/-- Partition of unity: $P_c + P_{\neg c} = \mathrm{id}$. -/
lemma basisDiagProj_add_not (c : (ι → Bool) → Bool) :
    basisDiagProj c + basisDiagProj (fun x ↦ !c x) = LinearMap.id := by
  ext ψ x; cases hx : c x <;> simp [hx]

/-- On `QubitSpace n`, `basisDiagProj c` coincides with `diagBasisOp` of the $\{0, 1\}$-indicator.
-/
lemma basisDiagProj_eq_diagBasisOp {n : ℕ} (c : (Fin n → Bool) → Bool) :
    basisDiagProj c = diagBasisOp fun x ↦ if c x then (1 : ℝ) else 0 := by
  ext ψ x; cases hx : c x <;> simp [hx]

end BasisDiagProj

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Unconditional multi-qubit bit-flip unitary $X_T = \prod_{i \in T} X_i$ on
$\ell^2(\iota \to \mathrm{Bool}, \mathbb{C})$ induced by `flipSet T`. -/
noncomputable def flipSetUnitary (T : Finset ι) :
    EuclideanSpace ℂ (ι → Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι → Bool) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (flipSet_involutive T).toPerm

/-- Definitional expansion of `flipSetUnitary`. -/
lemma flipSetUnitary_def (T : Finset ι) :
    flipSetUnitary T = LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (flipSet_involutive T).toPerm := by
  rw [flipSetUnitary]

/-- Coordinate evaluation of `flipSetUnitary T`. -/
@[simp, grind =] lemma flipSetUnitary_apply (T : Finset ι)
    (ψ : EuclideanSpace ℂ (ι → Bool)) (x : ι → Bool) :
    (flipSetUnitary T ψ).ofLp x = ψ.ofLp (flipSet T x) := by rw [flipSetUnitary_def]; rfl

/-- Action of `flipSetUnitary T` on a computational basis vector `EuclideanSpace.single x 1`. -/
@[simp, grind =] lemma flipSetUnitary_ket (T : Finset ι) (x : ι → Bool) :
    flipSetUnitary T (EuclideanSpace.single x (1 : ℂ)) =
      EuclideanSpace.single (flipSet T x) (1 : ℂ) := by
  rw [flipSetUnitary_def, EuclideanSpace.piLpCongrLeft_single]; rfl

/-- Action of `flipSetUnitary T` on a basis ket $|x\rangle \in \mathrm{QubitSpace}(n)$. -/
@[simp, grind =] lemma flipSetUnitary_qubitKet {n : ℕ} (T : Finset (Fin n)) (x : Fin n → Bool) :
    flipSetUnitary T (ket x) = ket (flipSet T x) := by
  rw [ket_def, flipSetUnitary_ket]; simp only [single_one_eq_ket]

/-- `flipSetUnitary T` is self-inverse. -/
@[simp] lemma flipSetUnitary_symm (T : Finset ι) :
    (flipSetUnitary T).symm = flipSetUnitary T := by
  rw [flipSetUnitary_def, LinearIsometryEquiv.piLpCongrLeft_symm,
    Function.Involutive.toPerm_symm]

/-- `flipSetUnitary T` squares to the identity under `LinearIsometryEquiv.trans`. -/
@[simp] lemma flipSetUnitary_comp_self (T : Finset ι) :
    (flipSetUnitary T).trans (flipSetUnitary T) =
      LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (ι → Bool)) := by ext ψ x; simp

private def predFlipEquiv (c : (ι → Bool) → Bool) (T : Finset ι)
    (hc : ∀ x, c (flipSet T x) = c x) : Equiv.Perm (ι → Bool) where
  toFun x := if c x then flipSet T x else x
  invFun x := if c x then flipSet T x else x
  left_inv x := by by_cases hx : c x <;> simp [hx, hc x]
  right_inv x := by by_cases hx : c x <;> simp [hx, hc x]

omit [Fintype ι] in
private lemma predFlipEquiv_symm (c : (ι → Bool) → Bool) (T : Finset ι)
    (hc : ∀ x, c (flipSet T x) = c x) :
    (predFlipEquiv c T hc).symm = predFlipEquiv c T hc := rfl

/-- Predicate-controlled multi-qubit bit-flip unitary $U_{c, T}$ flipping all target qubits
$T \subseteq \iota$ on computational basis states $|x\rangle$ satisfying $c(x) = \mathrm{true}$,
assuming $c$ is invariant under `flipSet T`. -/
noncomputable def predControlledFlip (c : (ι → Bool) → Bool) (T : Finset ι)
    (hc : ∀ x, c (flipSet T x) = c x) :
    EuclideanSpace ℂ (ι → Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι → Bool) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (predFlipEquiv c T hc).symm

/-- Definitional action of `predControlledFlip` on a state vector $\psi$. -/
lemma predControlledFlip_def (c : (ι → Bool) → Bool) (T : Finset ι)
    (hc : ∀ x, c (flipSet T x) = c x) (ψ : EuclideanSpace ℂ (ι → Bool)) :
    predControlledFlip c T hc ψ =
      WithLp.toLp 2 fun x ↦ ψ.ofLp (if c x then flipSet T x else x) := by
  rw [predControlledFlip]; rfl

/-- Coordinate evaluation of `predControlledFlip c T hc`. -/
@[simp, grind =] lemma predControlledFlip_apply (c : (ι → Bool) → Bool) (T : Finset ι)
    (hc : ∀ x, c (flipSet T x) = c x) (ψ : EuclideanSpace ℂ (ι → Bool)) (x : ι → Bool) :
    (predControlledFlip c T hc ψ).ofLp x = ψ.ofLp (if c x then flipSet T x else x) := by
  rw [predControlledFlip_def]

/-- Action of `predControlledFlip c T hc` on a computational basis vector
`EuclideanSpace.single x 1`. -/
@[simp, grind =] lemma predControlledFlip_ket (c : (ι → Bool) → Bool) (T : Finset ι)
    (hc : ∀ x, c (flipSet T x) = c x) (x : ι → Bool) :
    predControlledFlip c T hc (EuclideanSpace.single x (1 : ℂ)) =
      EuclideanSpace.single (if c x then flipSet T x else x) (1 : ℂ) := by
  rw [predControlledFlip, EuclideanSpace.piLpCongrLeft_single, predFlipEquiv_symm]; rfl

/-- Action of `predControlledFlip c T hc` on a basis ket $|x\rangle \in \mathrm{QubitSpace}(n)$.
-/
@[simp, grind =] lemma predControlledFlip_qubitKet {n : ℕ} (c : (Fin n → Bool) → Bool)
    (T : Finset (Fin n)) (hc : ∀ x, c (flipSet T x) = c x) (x : Fin n → Bool) :
    predControlledFlip c T hc (ket x) = ket (if c x then flipSet T x else x) := by
  rw [ket_def, predControlledFlip_ket]; simp only [single_one_eq_ket]

/-- `predControlledFlip c T hc` is self-inverse as a linear isometry equivalence. -/
@[simp] lemma predControlledFlip_symm (c : (ι → Bool) → Bool) (T : Finset ι)
    (hc : ∀ x, c (flipSet T x) = c x) :
    (predControlledFlip c T hc).symm = predControlledFlip c T hc := by
  rw [predControlledFlip, LinearIsometryEquiv.piLpCongrLeft_symm]; simp only [predFlipEquiv_symm]

/-- Applying `predControlledFlip c T hc` twice returns the input state. -/
@[simp] lemma predControlledFlip_apply_self (c : (ι → Bool) → Bool) (T : Finset ι)
    (hc : ∀ x, c (flipSet T x) = c x) (ψ : EuclideanSpace ℂ (ι → Bool)) :
    predControlledFlip c T hc (predControlledFlip c T hc ψ) = ψ := by
  have h := (predControlledFlip c T hc).apply_symm_apply ψ; rwa [predControlledFlip_symm] at h

/-- `predControlledFlip c T hc` squares to the identity under `LinearIsometryEquiv.trans`. -/
@[simp] lemma predControlledFlip_comp_self (c : (ι → Bool) → Bool) (T : Finset ι)
    (hc : ∀ x, c (flipSet T x) = c x) :
    (predControlledFlip c T hc).trans (predControlledFlip c T hc) =
      LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (ι → Bool)) := by ext ψ; simp

/-- Projector-sum decomposition of a predicate-controlled flip: $U_{c, T} = P_{\neg c} + P_c X_T$.
-/
theorem predControlledFlip_toLinearMap_eq_proj_sum (c : (ι → Bool) → Bool) (T : Finset ι)
    (hc : ∀ x, c (flipSet T x) = c x) :
    (predControlledFlip c T hc).toLinearMap =
      basisDiagProj (fun x ↦ !c x) + basisDiagProj c ∘ₗ (flipSetUnitary T).toLinearMap := by
  ext ψ x; by_cases hx : c x <;> simp [hx]

/-- Canonical extension of a control-register assignment `b : ctrl → Bool` to `ι → Bool`
by padding outside `ctrl` with `false`. -/
def ctrlExtend (ctrl : Finset ι) (b : ctrl → Bool) (i : ι) : Bool :=
  if hi : i ∈ ctrl then b ⟨i, hi⟩ else false

omit [Fintype ι] in
/-- Definitional expansion of `ctrlExtend`. -/
lemma ctrlExtend_def (ctrl : Finset ι) (b : ctrl → Bool) :
    ctrlExtend ctrl b = fun i ↦ if hi : i ∈ ctrl then b ⟨i, hi⟩ else false := by
  ext i; rw [ctrlExtend]

omit [Fintype ι] in
/-- Evaluation of `ctrlExtend` on a site in `ctrl`. -/
@[simp, grind =] lemma ctrlExtend_apply_mem (ctrl : Finset ι) (b : ctrl → Bool) (i : ctrl) :
    ctrlExtend ctrl b i.1 = b i := by simp [ctrlExtend_def, i.2]

/-- Indicator predicate on `ι → Bool` checking whether `x` matches `b : ctrl → Bool`
on every coordinate in `ctrl`. -/
def ctrlPatternPred (ctrl : Finset ι) (b : ctrl → Bool) (x : ι → Bool) : Bool :=
  decide (∀ i : ctrl, x i.1 = b i)

omit [Fintype ι] [DecidableEq ι] in
/-- Definitional expansion of `ctrlPatternPred`. -/
lemma ctrlPatternPred_def (ctrl : Finset ι) (b : ctrl → Bool) (x : ι → Bool) :
    ctrlPatternPred ctrl b x = decide (∀ i : ctrl, x i.1 = b i) := by rw [ctrlPatternPred]

omit [Fintype ι] [DecidableEq ι] in
/-- Boolean truth characterization of `ctrlPatternPred`. -/
@[simp, grind =] lemma ctrlPatternPred_eq_true (ctrl : Finset ι) (b : ctrl → Bool) (x : ι → Bool) :
    ctrlPatternPred ctrl b x = true ↔ ∀ i : ctrl, x i.1 = b i := by simp [ctrlPatternPred_def]

omit [Fintype ι] in
/-- Flipping a target qubit `t ∉ ctrl` leaves `ctrlPatternPred ctrl b` invariant. -/
lemma ctrlPatternPred_flipSet_singleton {ctrl : Finset ι} {t : ι} (ht : t ∉ ctrl)
    (b : ctrl → Bool) (x : ι → Bool) :
    ctrlPatternPred ctrl b (flipSet {t} x) = ctrlPatternPred ctrl b x := by
  rw [ctrlPatternPred_def, ctrlPatternPred_def]; congr 1; apply propext
  refine forall_congr' fun i ↦ ?_; have hit : i.1 ≠ t := fun h ↦ ht (h ▸ i.2); simp [hit]

omit [Fintype ι] [DecidableEq ι] in
private lemma ctrlPatternPred_disjoint {ctrl : Finset ι} {b₁ b₂ : ctrl → Bool}
    (hne : b₁ ≠ b₂) (x : ι → Bool) :
    (ctrlPatternPred ctrl b₁ x && ctrlPatternPred ctrl b₂ x) = false := by
  cases h1 : ctrlPatternPred ctrl b₁ x
  · simp
  · cases h2 : ctrlPatternPred ctrl b₂ x
    · simp
    · exfalso; apply hne; ext i
      exact ((ctrlPatternPred_eq_true ctrl b₁ x).mp h1 i).symm.trans
        ((ctrlPatternPred_eq_true ctrl b₂ x).mp h2 i)

/-- Controlled-NOT gates with distinct or equal control patterns on `ctrl` and target `t ∉ ctrl`
pairwise commute as linear operators. -/
lemma predControlledFlip_ctrlPatternPred_commute {ctrl : Finset ι} {t : ι} (ht : t ∉ ctrl)
    (b₁ b₂ : ctrl → Bool) :
    Commute
      (predControlledFlip (ctrlPatternPred ctrl b₁) {t}
        (ctrlPatternPred_flipSet_singleton ht b₁)).toLinearMap
      (predControlledFlip (ctrlPatternPred ctrl b₂) {t}
        (ctrlPatternPred_flipSet_singleton ht b₂)).toLinearMap := by
  by_cases hbe : b₁ = b₂
  · subst hbe; exact Commute.refl _
  rw [commute_iff_eq]; ext ψ x
  change ((predControlledFlip (ctrlPatternPred ctrl b₁) {t}
      (ctrlPatternPred_flipSet_singleton ht b₁))
    ((predControlledFlip (ctrlPatternPred ctrl b₂) {t}
      (ctrlPatternPred_flipSet_singleton ht b₂)) ψ)).ofLp x =
    ((predControlledFlip (ctrlPatternPred ctrl b₂) {t}
      (ctrlPatternPred_flipSet_singleton ht b₂))
    ((predControlledFlip (ctrlPatternPred ctrl b₁) {t}
      (ctrlPatternPred_flipSet_singleton ht b₁)) ψ)).ofLp x
  rw [predControlledFlip_apply, predControlledFlip_apply, predControlledFlip_apply,
    predControlledFlip_apply]
  by_cases h1 : ctrlPatternPred ctrl b₁ x = true
  · have h2 : ctrlPatternPred ctrl b₂ x = false := by
      have hd := ctrlPatternPred_disjoint hbe x; rwa [h1, Bool.true_and] at hd
    have h2f : ctrlPatternPred ctrl b₂ (flipSet {t} x) = false :=
      (ctrlPatternPred_flipSet_singleton ht b₂ x).trans h2
    simp only [h1, h2, h2f, ↓reduceIte, Bool.false_eq_true]
  · have h1f_x : ctrlPatternPred ctrl b₁ x = false := Bool.eq_false_iff.mpr h1
    by_cases h2 : ctrlPatternPred ctrl b₂ x = true
    · have h1f : ctrlPatternPred ctrl b₁ (flipSet {t} x) = false :=
        (ctrlPatternPred_flipSet_singleton ht b₁ x).trans h1f_x
      simp only [h1f_x, h2, h1f, ↓reduceIte, Bool.false_eq_true]
    · have h2f_x : ctrlPatternPred ctrl b₂ x = false := Bool.eq_false_iff.mpr h2
      simp only [h1f_x, h2f_x, ↓reduceIte, Bool.false_eq_true]

private lemma predControlledFlip_congr {c₁ c₂ : (ι → Bool) → Bool} {T : Finset ι}
    (h : c₁ = c₂) (hc₁ : ∀ x, c₁ (flipSet T x) = c₁ x)
    (hc₂ : ∀ x, c₂ (flipSet T x) = c₂ x) :
    predControlledFlip c₁ T hc₁ = predControlledFlip c₂ T hc₂ := by subst h; rfl

private lemma predControlledFlip_disjoint_trans {c₁ c₂ : (ι → Bool) → Bool} {T : Finset ι}
    (hc₁ : ∀ x, c₁ (flipSet T x) = c₁ x) (hc₂ : ∀ x, c₂ (flipSet T x) = c₂ x)
    (hdisj : ∀ x, ¬ (c₁ x = true ∧ c₂ x = true)) :
    (predControlledFlip c₁ T hc₁).trans (predControlledFlip c₂ T hc₂) =
      predControlledFlip (fun x ↦ c₁ x || c₂ x) T (fun x ↦ by rw [hc₁ x, hc₂ x]) := by
  ext ψ x
  rw [LinearIsometryEquiv.trans_apply, predControlledFlip_apply, predControlledFlip_apply,
    predControlledFlip_apply]
  by_cases h1 : c₁ x = true
  · have h2 : c₂ x = false := Bool.eq_false_iff.mpr fun h ↦ hdisj x ⟨h1, h⟩
    simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, Bool.true_or]
  · have h1_false : c₁ x = false := Bool.eq_false_iff.mpr h1
    by_cases h2 : c₂ x = true
    · have h1f : c₁ (flipSet T x) = false := (hc₁ x).trans h1_false
      simp only [h1_false, h2, h1f, ↓reduceIte, Bool.false_eq_true, Bool.or_true]
    · have h2_false : c₂ x = false := Bool.eq_false_iff.mpr h2
      simp only [h1_false, h2_false, ↓reduceIte, Bool.false_eq_true, Bool.false_or]

private lemma linearIsometryEquiv_trans_toLinearMap {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] (e₁ e₂ : H ≃ₗᵢ[ℂ] H) :
    (e₁.trans e₂).toLinearMap = e₂.toLinearMap * e₁.toLinearMap := by ext ψ; rfl

omit [Fintype ι] [DecidableEq ι] in
private lemma decide_exists_insert_ctrlPatternPred {ctrl : Finset ι} {p : (ctrl → Bool) → Prop}
    (b₀ : {b : ctrl → Bool // p b}) (T : Finset {b : ctrl → Bool // p b}) (y : ι → Bool) :
    (decide (∃ b ∈ T, ctrlPatternPred ctrl b.1 y = true) || ctrlPatternPred ctrl b₀.1 y) =
      decide (∃ b ∈ insert b₀ T, ctrlPatternPred ctrl b.1 y = true) := by
  by_cases hT : ∃ b ∈ T, ctrlPatternPred ctrl b.1 y = true
  · have hins : ∃ b ∈ insert b₀ T, ctrlPatternPred ctrl b.1 y = true :=
      let ⟨b, hb, hby⟩ := hT; ⟨b, Finset.mem_insert_of_mem hb, hby⟩
    rw [decide_eq_true hT, Bool.true_or, decide_eq_true hins]
  · rw [decide_eq_false hT, Bool.false_or]
    by_cases h0 : ctrlPatternPred ctrl b₀.1 y = true
    · rw [h0, decide_eq_true ⟨b₀, Finset.mem_insert_self b₀ T, h0⟩]
    · have h0' : ctrlPatternPred ctrl b₀.1 y = false := Bool.eq_false_iff.mpr h0
      have hnot : ¬ ∃ b ∈ insert b₀ T, ctrlPatternPred ctrl b.1 y = true := by
        rintro ⟨b, hb, hby⟩
        rcases Finset.mem_insert.mp hb with rfl | hbT
        · exact h0 hby
        · exact hT ⟨b, hbT, hby⟩
      rw [h0', decide_eq_false hnot]

private lemma predControlledFlip_subtype_noncommProd {ctrl : Finset ι} {t : ι} (ht : t ∉ ctrl)
    (p : (ctrl → Bool) → Prop) (T : Finset {b : ctrl → Bool // p b}) :
    T.noncommProd
        (fun b ↦ (predControlledFlip (ctrlPatternPred ctrl b.1) {t}
          (ctrlPatternPred_flipSet_singleton ht b.1)).toLinearMap)
        (fun b₁ _ b₂ _ _ ↦ predControlledFlip_ctrlPatternPred_commute ht b₁.1 b₂.1) =
      (predControlledFlip (fun x ↦ decide (∃ b ∈ T, ctrlPatternPred ctrl b.1 x = true)) {t}
        (fun x ↦ by simp only [ctrlPatternPred_flipSet_singleton ht])).toLinearMap := by
  classical
  induction T using Finset.induction with
  | empty =>
    have hempty := Finset.noncommProd_empty
      (fun b : {b : ctrl → Bool // p b} ↦ (predControlledFlip (ctrlPatternPred ctrl b.1) {t}
        (ctrlPatternPred_flipSet_singleton ht b.1)).toLinearMap)
      (fun b₁ _ b₂ _ _ ↦ predControlledFlip_ctrlPatternPred_commute ht b₁.1 b₂.1)
    rw [hempty]; ext ψ x; simp
  | insert b₀ T hb₀ ih =>
    have hstep := Finset.noncommProd_insert_of_notMem T b₀
      (fun b : {b : ctrl → Bool // p b} ↦ (predControlledFlip (ctrlPatternPred ctrl b.1) {t}
        (ctrlPatternPred_flipSet_singleton ht b.1)).toLinearMap)
      (fun b₁ _ b₂ _ _ ↦ predControlledFlip_ctrlPatternPred_commute ht b₁.1 b₂.1) hb₀
    rw [hstep, ih]
    have hdisj : ∀ y, ¬ (decide (∃ b ∈ T, ctrlPatternPred ctrl b.1 y = true) = true ∧
        ctrlPatternPred ctrl b₀.1 y = true) := by
      rintro y ⟨hT, h0⟩
      obtain ⟨b, hbT, hb⟩ := of_decide_eq_true hT
      have hne : b₀.1 ≠ b.1 := fun heq ↦ hb₀ (Subtype.ext heq ▸ hbT)
      have hd := ctrlPatternPred_disjoint hne y; simp [h0, hb] at hd
    have htrans := predControlledFlip_disjoint_trans
      (fun x ↦ by simp only [ctrlPatternPred_flipSet_singleton ht])
      (ctrlPatternPred_flipSet_singleton ht b₀.1) hdisj
    have hbool : (fun y ↦ decide (∃ b ∈ T, ctrlPatternPred ctrl b.1 y = true) ||
        ctrlPatternPred ctrl b₀.1 y) =
        (fun y ↦ decide (∃ b ∈ insert b₀ T, ctrlPatternPred ctrl b.1 y = true)) :=
      funext (decide_exists_insert_ctrlPatternPred b₀ T)
    rw [← linearIsometryEquiv_trans_toLinearMap]
    exact congrArg
      (fun e : EuclideanSpace ℂ (ι → Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι → Bool) ↦ e.toLinearMap)
      (htrans.trans (predControlledFlip_congr hbool _ _))

omit [Fintype ι] in
private lemma ctrlPred_eq_exists_subtype {ctrl : Finset ι}
    (c : (ι → Bool) → Bool) (hc_dep : ∀ x y, (∀ i ∈ ctrl, x i = y i) → c x = c y) :
    (fun x ↦ decide (∃ b ∈ (Finset.univ : Finset {b : ctrl → Bool // c (ctrlExtend ctrl b) = true}),
        ctrlPatternPred ctrl b.1 x = true)) = c := by
  ext x
  by_cases hcx : c x = true
  · rw [hcx, decide_eq_true_eq]
    have hmem : c (ctrlExtend ctrl fun i ↦ x i.1) = true := by
      rw [← hcx]
      exact hc_dep (ctrlExtend ctrl fun i ↦ x i.1) x fun i hi ↦ ctrlExtend_apply_mem ctrl _ ⟨i, hi⟩
    exact ⟨⟨fun i ↦ x i.1, hmem⟩, Finset.mem_univ _,
      (ctrlPatternPred_eq_true ctrl _ x).mpr fun _ ↦ rfl⟩
  · have hcx_false : c x = false := Bool.eq_false_iff.mpr hcx
    rw [hcx_false, decide_eq_false_iff_not]
    rintro ⟨⟨b, hb⟩, _, hcxb⟩
    have hcb : b = fun i ↦ x i.1 := by
      ext i; exact ((ctrlPatternPred_eq_true ctrl b x).mp hcxb i).symm
    subst hcb
    have hdep := hc_dep (ctrlExtend ctrl fun i ↦ x i.1) x
      fun i hi ↦ ctrlExtend_apply_mem ctrl _ ⟨i, hi⟩
    rw [hb, hcx_false] at hdep; exact Bool.false_ne_true hdep.symm

/-- Decomposition of a single-target predicate-controlled flip depending only on `ctrl`
($t \notin \mathrm{ctrl}$) as a commuting product of pattern-controlled single-target flips
over all satisfying control assignments `{b : ctrl → Bool // c (ctrlExtend ctrl b) = true}`. -/
theorem predControlledFlip_toLinearMap_eq_noncommProd {ctrl : Finset ι} {t : ι} (ht : t ∉ ctrl)
    (c : (ι → Bool) → Bool) (hc_dep : ∀ x y, (∀ i ∈ ctrl, x i = y i) → c x = c y)
    (hc_flip : ∀ x, c (flipSet {t} x) = c x) :
    (predControlledFlip c {t} hc_flip).toLinearMap =
      (Finset.univ : Finset {b : ctrl → Bool // c (ctrlExtend ctrl b) = true}).noncommProd
        (fun b ↦ (predControlledFlip (ctrlPatternPred ctrl b.1) {t}
          (ctrlPatternPred_flipSet_singleton ht b.1)).toLinearMap)
        (fun b₁ _ b₂ _ _ ↦ predControlledFlip_ctrlPatternPred_commute ht b₁.1 b₂.1) := by
  rw [predControlledFlip_subtype_noncommProd ht]
  exact congrArg
    (fun e : EuclideanSpace ℂ (ι → Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι → Bool) ↦ e.toLinearMap)
    (predControlledFlip_congr (ctrlPred_eq_exists_subtype c hc_dep).symm hc_flip _)

/-- Positive control subset of `ctrl : Finset (Fin n)` induced by `b : ctrl → Bool`. -/
def ctrlPosFinset {n : ℕ} (ctrl : Finset (Fin n)) (b : ctrl → Bool) : Finset (Fin n) :=
  (Finset.univ.filter fun i : ctrl ↦ b i = true).image Subtype.val

/-- Negative control subset of `ctrl : Finset (Fin n)` induced by `b : ctrl → Bool`. -/
def ctrlNegFinset {n : ℕ} (ctrl : Finset (Fin n)) (b : ctrl → Bool) : Finset (Fin n) :=
  (Finset.univ.filter fun i : ctrl ↦ b i = false).image Subtype.val

/-- Definitional expansion of `ctrlPosFinset`. -/
lemma ctrlPosFinset_def {n : ℕ} (ctrl : Finset (Fin n)) (b : ctrl → Bool) :
    ctrlPosFinset ctrl b = (Finset.univ.filter fun i : ctrl ↦ b i = true).image Subtype.val := by
  rw [ctrlPosFinset]

/-- Definitional expansion of `ctrlNegFinset`. -/
lemma ctrlNegFinset_def {n : ℕ} (ctrl : Finset (Fin n)) (b : ctrl → Bool) :
    ctrlNegFinset ctrl b = (Finset.univ.filter fun i : ctrl ↦ b i = false).image Subtype.val := by
  rw [ctrlNegFinset]

/-- Membership characterization for `ctrlPosFinset`. -/
@[simp, grind =] lemma mem_ctrlPosFinset_iff {n : ℕ} (ctrl : Finset (Fin n)) (b : ctrl → Bool)
    (j : Fin n) :
    j ∈ ctrlPosFinset ctrl b ↔ ∃ hi : j ∈ ctrl, b ⟨j, hi⟩ = true := by simp [ctrlPosFinset_def]

/-- Membership characterization for `ctrlNegFinset`. -/
@[simp, grind =] lemma mem_ctrlNegFinset_iff {n : ℕ} (ctrl : Finset (Fin n)) (b : ctrl → Bool)
    (j : Fin n) :
    j ∈ ctrlNegFinset ctrl b ↔ ∃ hi : j ∈ ctrl, b ⟨j, hi⟩ = false := by simp [ctrlNegFinset_def]

/-- Target `t ∉ ctrl` does not lie in `ctrlPosFinset ctrl b`. -/
lemma notMem_ctrlPosFinset {n : ℕ} {ctrl : Finset (Fin n)} {t : Fin n} (ht : t ∉ ctrl)
    (b : ctrl → Bool) : t ∉ ctrlPosFinset ctrl b := by simp [ht]

/-- Target `t ∉ ctrl` does not lie in `ctrlNegFinset ctrl b`. -/
lemma notMem_ctrlNegFinset {n : ℕ} {ctrl : Finset (Fin n)} {t : Fin n} (ht : t ∉ ctrl)
    (b : ctrl → Bool) : t ∉ ctrlNegFinset ctrl b := by simp [ht]

/-- On `QubitSpace n`, each pattern-controlled flip `predControlledFlip (ctrlPatternPred ctrl b)`
equals `multiControlledX` on `ctrlPosFinset ctrl b` and `ctrlNegFinset ctrl b`. -/
lemma predControlledFlip_ctrlPatternPred_eq_multiControlledX {n : ℕ}
    {ctrl : Finset (Fin n)} {t : Fin n} (ht : t ∉ ctrl) (b : ctrl → Bool) :
    predControlledFlip (ctrlPatternPred ctrl b) {t} (ctrlPatternPred_flipSet_singleton ht b) =
      multiControlledX (notMem_ctrlPosFinset ht b) (notMem_ctrlNegFinset ht b) := by
  ext ψ x
  have hcond : ctrlCond (ctrlPosFinset ctrl b) (ctrlNegFinset ctrl b) x =
      ctrlPatternPred ctrl b x := by
    rw [ctrlCond_def, ctrlPatternPred_def]; congr 1; apply propext
    refine ⟨fun ⟨hp, hn⟩ i ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
    · cases hbi : b i
      · exact hn i.1 ((mem_ctrlNegFinset_iff ctrl b i.1).mpr ⟨i.2, hbi⟩)
      · exact hp i.1 ((mem_ctrlPosFinset_iff ctrl b i.1).mpr ⟨i.2, hbi⟩)
    · intro j hj; obtain ⟨hj_mem, hbj⟩ := (mem_ctrlPosFinset_iff ctrl b j).mp hj
      exact (h ⟨j, hj_mem⟩).trans hbj
    · intro j hj; obtain ⟨hj_mem, hbj⟩ := (mem_ctrlNegFinset_iff ctrl b j).mp hj
      exact (h ⟨j, hj_mem⟩).trans hbj
  simp [hcond]

private lemma exists_mcxCircuit_subset {n : ℕ} {ctrl : Finset (Fin n)} {t : Fin n}
    (ht : t ∉ ctrl) (p : (ctrl → Bool) → Prop) (T : Finset {b : ctrl → Bool // p b}) :
    ∃ gs : List (QuantumGateOp n),
      circuitUnitary gs =
        predControlledFlip (fun x ↦ decide (∃ b ∈ T, ctrlPatternPred ctrl b.1 x = true)) {t}
          (fun x ↦ by simp only [ctrlPatternPred_flipSet_singleton ht]) ∧
      gs.length = T.card ∧ countMCX gs = gs.length := by
  classical
  induction T using Finset.induction with
  | empty => refine ⟨[], ?_, rfl, rfl⟩; ext ψ x; simp
  | insert b₀ T hb₀ ih =>
    obtain ⟨gs, hcirc, hlen, hmcx⟩ := ih
    refine ⟨QuantumGateOp.mcx (ctrlPosFinset ctrl b₀.1) (ctrlNegFinset ctrl b₀.1) t
        (notMem_ctrlPosFinset ht b₀.1) (notMem_ctrlNegFinset ht b₀.1) :: gs,
      ?_, by simp [hlen, hb₀], by rw [countMCX_cons_mcx, hmcx, List.length_cons]⟩
    rw [circuitUnitary_cons, gateOpUnitary_mcx,
      ← predControlledFlip_ctrlPatternPred_eq_multiControlledX ht b₀.1, hcirc]
    have hdisj : ∀ y, ¬ (ctrlPatternPred ctrl b₀.1 y = true ∧
        decide (∃ b ∈ T, ctrlPatternPred ctrl b.1 y = true) = true) := by
      rintro y ⟨h0, hT⟩
      obtain ⟨b, hbT, hb⟩ := of_decide_eq_true hT
      have hne : b₀.1 ≠ b.1 := fun heq ↦ hb₀ (Subtype.ext heq ▸ hbT)
      have hd := ctrlPatternPred_disjoint hne y; simp [h0, hb] at hd
    have htrans := predControlledFlip_disjoint_trans (ctrlPatternPred_flipSet_singleton ht b₀.1)
      (fun x ↦ by simp only [ctrlPatternPred_flipSet_singleton ht]) hdisj
    have hbool : (fun y ↦ ctrlPatternPred ctrl b₀.1 y ||
        decide (∃ b ∈ T, ctrlPatternPred ctrl b.1 y = true)) =
        (fun y ↦ decide (∃ b ∈ insert b₀ T, ctrlPatternPred ctrl b.1 y = true)) := by
      ext y; rw [Bool.or_comm]; exact decide_exists_insert_ctrlPatternPred b₀ T y
    exact htrans.trans (predControlledFlip_congr hbool _ _)

/-- Decomposition of a single-target predicate-controlled flip on `QubitSpace n` into a
`QuantumGateOp` circuit consisting solely of `QuantumGateOp.mcx` gates, of exact length
`Fintype.card {b : ctrl → Bool // c (ctrlExtend ctrl b) = true}`. -/
theorem exists_mcxCircuit_eq_predControlledFlip {n : ℕ} {ctrl : Finset (Fin n)} {t : Fin n}
    (ht : t ∉ ctrl) (c : (Fin n → Bool) → Bool)
    (hc_dep : ∀ x y, (∀ i ∈ ctrl, x i = y i) → c x = c y)
    (hc_flip : ∀ x, c (flipSet {t} x) = c x) :
    ∃ gs : List (QuantumGateOp n),
      circuitUnitary gs = predControlledFlip c {t} hc_flip ∧
      gs.length = Fintype.card {b : ctrl → Bool // c (ctrlExtend ctrl b) = true} ∧
      countMCX gs = gs.length := by
  obtain ⟨gs, hcirc, hlen, hmcx⟩ :=
    exists_mcxCircuit_subset ht (fun b ↦ c (ctrlExtend ctrl b) = true) Finset.univ
  refine ⟨gs, hcirc.trans
    (predControlledFlip_congr (ctrlPred_eq_exists_subtype c hc_dep) _ hc_flip),
    hlen.trans Finset.card_univ, hmcx⟩

end BasisProjectorsAndControlledFlips

section Witnesses

/-- Concrete single-qubit Hadamard witness: evaluating $H_0 |0\rangle$, $H_0 |1\rangle$, and
the involutivity relation $H_0 (H_0 |0\rangle) = |0\rangle$ on `QubitSpace 1`. -/
theorem hadamardAt_hadamardAt_ket_witness :
    hadamardAt (0 : Fin 1) (ket ![false]) =
      ((1 : ℂ) / (√2 : ℂ)) • (ket ![false] + ket ![true]) ∧
    hadamardAt (0 : Fin 1) (ket ![true]) =
      ((1 : ℂ) / (√2 : ℂ)) • (ket ![false] - ket ![true]) ∧
    hadamardAt (0 : Fin 1) (hadamardAt (0 : Fin 1) (ket ![false])) = ket ![false] := by
  refine ⟨?_, ?_, hadamardAt_apply_self 0 (ket ![false])⟩
  · rw [hadamardAt_qubitKet]
    have hflip : bitFlip (0 : Fin 1) ![false] = ![true] := by decide
    simp [hflip]
  · rw [hadamardAt_qubitKet]
    have hflip : bitFlip (0 : Fin 1) ![true] = ![false] := by decide
    simp [hflip, add_comm, sub_eq_add_neg]

/-- Concrete phase-kickback / conjugation witness on `QubitSpace 1`:
$H_0 P_0(\pi) H_0 |0\rangle = |1\rangle$. -/
theorem phaseShift_hadamard_witness :
    hadamardAt (0 : Fin 1)
      (phaseShiftAt (0 : Fin 1) Real.pi (hadamardAt (0 : Fin 1) (ket ![false]))) =
      ket ![true] := by
  have h1 : hadamardAt (0 : Fin 1) (ket ![false]) =
      ((1 : ℂ) / (√2 : ℂ)) • (ket ![false] + ket ![true]) := hadamardAt_hadamardAt_ket_witness.1
  have h2 : phaseShiftAt (0 : Fin 1) Real.pi
      (((1 : ℂ) / (√2 : ℂ)) • (ket ![false] + ket ![true])) =
      ((1 : ℂ) / (√2 : ℂ)) • (ket ![false] - ket ![true]) := by
    rw [map_smul, map_add, phaseShiftAt_qubitKet, phaseShiftAt_qubitKet]
    simp [Complex.exp_pi_mul_I, sub_eq_add_neg]
  rw [h1, h2, ← hadamardAt_hadamardAt_ket_witness.2.1, hadamardAt_apply_self]

/-- Concrete two-qubit controlled-NOT witness on `QubitSpace 2`: `predControlledFlip` with
predicate $x \mapsto x_0$ and target $\{1\}$ coincides with `cnotOp`, mapping
$|10\rangle \mapsto |11\rangle$ and fixing $|00\rangle$. -/
theorem predControlledFlip_cnot_witness :
    let hc : ∀ x : Fin 2 → Bool, (flipSet ({1} : Finset (Fin 2)) x) 0 = x 0 :=
      fun x ↦ by simp
    predControlledFlip (fun x : Fin 2 → Bool ↦ x 0) ({1} : Finset (Fin 2)) hc =
      cnotOp (by decide : (0 : Fin 2) ≠ 1) ∧
    predControlledFlip (fun x : Fin 2 → Bool ↦ x 0) ({1} : Finset (Fin 2)) hc
        (ket ![true, false]) = ket ![true, true] ∧
    predControlledFlip (fun x : Fin 2 → Bool ↦ x 0) ({1} : Finset (Fin 2)) hc
        (ket ![false, false]) = ket ![false, false] := by
  intro hc
  have hfl : ∀ x : Fin 2 → Bool, flipSet ({1} : Finset (Fin 2)) x = bitFlip 1 x :=
    fun x ↦ flipSet_singleton 1 x
  have heq : predControlledFlip (fun x : Fin 2 → Bool ↦ x 0) ({1} : Finset (Fin 2)) hc =
      cnotOp (by decide : (0 : Fin 2) ≠ 1) := by
    ext ψ x
    simp [cnotOp_def, multiControlledX_apply, ctrlFlipEquiv_apply, ctrlCond_def, hfl]
  refine ⟨heq, ?_, ?_⟩
  · rw [heq, cnotOp_ket]; congr 1; decide
  · rw [heq, cnotOp_ket]; congr 1

end Witnesses

end QuantumInformation
