module

public import PaperLib.LinearAlgebra.QuantumInformation.QuantumChannel.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.QuantumChannel.HilbertSchmidtNorm
public import PaperLib.LinearAlgebra.QuantumInformation.MajoranaSuperoperators
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Local Parity-Covariant Fermionic Lindbladians

This module develops parity-covariant Gorini–Kossakowski–Sudarshan–Lindblad (GKSL) generators on
the $m$-mode fermionic operator space $\mathrm{End}(\mathcal{F}_m)$ in the canonical Majorana
monomial gauge, including $k$-local decompositions, canonical coefficient recovery from Majorana
superoperator $\chi$-coefficients, the canonical local coefficient norm bound, weighted
interaction strength, and a two-mode non-vacuity witness, all under standard Lean axioms.

## Main declarations

- `QuantumInformation.hamiltonianGenerator`, `QuantumInformation.majoranaDissipatorAtom`,
  `QuantumInformation.kossakowskiIndexSet`, `QuantumInformation.puncturedChiIndexSet`:
  elementary Hamiltonian and dissipative GKSL building blocks and parity-graded index sets.
- `QuantumInformation.hamiltonianMajoranaCoeff`, `QuantumInformation.fermionicGKSLGenerator`,
  `QuantumInformation.majoranaChiCoeff_fermionicGKSLGenerator_of_ne_empty`,
  `QuantumInformation.hamiltonianMajoranaCoeff_eq_chi_sub`,
  `QuantumInformation.fermionicGKSLGenerator_injective`:
  global Majorana GKSL generators and exact recovery and uniqueness of $(H, G)$ from
  $\chi$-coefficients.
- `QuantumInformation.LocalFermionicGKSLTerm`,
  `QuantumInformation.LocalFermionicGKSLTerm.kossakowskiExt`,
  `QuantumInformation.LocalFermionicGKSLTerm.toLinearMap`,
  `QuantumInformation.LocalFermionicGKSLTerm.sum_ham_add_kossakowski_le_sum_chi`,
  `QuantumInformation.LocalFermionicGKSLTerm.sum_coeff_norm_le_hsOpNorm`,
  `QuantumInformation.LocalFermionicGKSLTerm.sum_coeff_norm_le_of_card_le`:
  local parity-covariant GKSL terms and the canonical local coefficient norm bound
  $2 \cdot 4^{|e|} \|\mathcal{L}_e^\dagger\|_{2 \to 2}$.
- `QuantumInformation.localModeRegions`, `QuantumInformation.LocalFermionicGKSLDecomp`,
  `QuantumInformation.IsLocalFermionicLindbladian`,
  `QuantumInformation.exists_nontrivial_localFermionicLindbladian`:
  $k$-local decompositions, weighted interaction strength, the local Lindbladian cone, and a
  concrete two-mode witness.
-/

public section

open scoped ComplexOrder Matrix

namespace QuantumInformation

/-! ### Section 1: GKSL Building Blocks and Index Sets -/

section BuildingBlocks

/-- The Hamiltonian commutator superoperator $\rho \mapsto -i(H\rho - \rho H)$. -/
def hamiltonianGenerator (m : ℕ) (H : FockOp m) : FockOp m →ₗ[ℂ] FockOp m :=
  (-Complex.I) •
    (PaperLib.QuantumChannel.leftRightMul H 1 - PaperLib.QuantumChannel.leftRightMul 1 H)

/-- Unfolding identity for `hamiltonianGenerator`. -/
theorem hamiltonianGenerator_def (m : ℕ) (H : FockOp m) :
    hamiltonianGenerator m H =
      (-Complex.I) •
        (PaperLib.QuantumChannel.leftRightMul H 1 - PaperLib.QuantumChannel.leftRightMul 1 H) := by
  rfl

/-- Action of `hamiltonianGenerator` on a Fock-space operator. -/
@[simp]
theorem hamiltonianGenerator_apply (m : ℕ) (H ρ : FockOp m) :
    hamiltonianGenerator m H ρ = (-Complex.I) • (H * ρ - ρ * H) := by
  simp [hamiltonianGenerator_def, PaperLib.QuantumChannel.leftRightMul_apply]

/-- The Hamiltonian commutator generator is traceless on every input operator. -/
theorem trace_hamiltonianGenerator (m : ℕ) (H ρ : FockOp m) :
    (hamiltonianGenerator m H ρ).trace = 0 := by
  rw [hamiltonianGenerator_apply, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm H ρ,
    sub_self, smul_zero]

/-- A Hermitian Hamiltonian generates a Hermiticity-preserving commutator superoperator. -/
theorem isHermitianPreserving_hamiltonianGenerator (m : ℕ) {H : FockOp m}
    (hH : H.IsHermitian) :
    PaperLib.QuantumChannel.IsHermitianPreserving (hamiltonianGenerator m H) := by
  rw [PaperLib.QuantumChannel.isHermitianPreserving_iff_map_conjTranspose]
  intro ρ
  rw [hamiltonianGenerator_apply, hamiltonianGenerator_apply, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hH.eq]
  simp [sub_eq_add_neg, add_comm]

private lemma isParityCovariant_leftRightMul_one_right (m : ℕ) {M : FockOp m}
    (hM : IsEvenFockOp m M) : IsParityCovariant m (PaperLib.QuantumChannel.leftRightMul M 1) := by
  rw [isParityCovariant_iff]
  intro X
  have hM' : fermionParityOp m * M * fermionParityOp m = M := (isEvenFockOp_iff m M).mp hM
  simp only [PaperLib.QuantumChannel.leftRightMul_apply, mul_one]
  calc
    M * (fermionParityOp m * X * fermionParityOp m)
        = (fermionParityOp m * M * fermionParityOp m) *
            (fermionParityOp m * X * fermionParityOp m) := by rw [hM']
    _ = fermionParityOp m * M * (fermionParityOp m * fermionParityOp m) *
          X * fermionParityOp m := by simp [Matrix.mul_assoc]
    _ = fermionParityOp m * (M * X) * fermionParityOp m := by
          rw [fermionParityOp_sq]; simp [Matrix.mul_assoc]

private lemma isParityCovariant_leftRightMul_one_left (m : ℕ) {M : FockOp m}
    (hM : IsEvenFockOp m M) : IsParityCovariant m (PaperLib.QuantumChannel.leftRightMul 1 M) := by
  rw [isParityCovariant_iff]
  intro X
  have hM' : fermionParityOp m * M * fermionParityOp m = M := (isEvenFockOp_iff m M).mp hM
  simp only [PaperLib.QuantumChannel.leftRightMul_apply, one_mul]
  calc
    fermionParityOp m * X * fermionParityOp m * M
        = fermionParityOp m * X * fermionParityOp m *
            (fermionParityOp m * M * fermionParityOp m) := by rw [hM']
    _ = fermionParityOp m * X * (fermionParityOp m * fermionParityOp m) *
          M * fermionParityOp m := by simp [Matrix.mul_assoc]
    _ = fermionParityOp m * (X * M) * fermionParityOp m := by
          rw [fermionParityOp_sq]; simp [Matrix.mul_assoc]

/-- An even Hamiltonian generates a parity-covariant commutator superoperator. -/
theorem isParityCovariant_hamiltonianGenerator (m : ℕ) {H : FockOp m}
    (hH : IsEvenFockOp m H) : IsParityCovariant m (hamiltonianGenerator m H) := by
  have hneg : -(PaperLib.QuantumChannel.leftRightMul (1 : FockOp m) H) =
      (-1 : ℂ) • PaperLib.QuantumChannel.leftRightMul 1 H := (neg_one_smul ℂ _).symm
  rw [hamiltonianGenerator_def, sub_eq_add_neg, hneg]
  exact ((isParityCovariant_leftRightMul_one_right m hH).add
    ((isParityCovariant_leftRightMul_one_left m hH).smul (-1 : ℂ))).smul (-Complex.I)

/-- Elementary Majorana GKSL dissipator atom
$\rho \mapsto \Gamma_A \rho \Gamma_B - \tfrac{1}{2}\{\Gamma_B \Gamma_A, \rho\}$. -/
noncomputable def majoranaDissipatorAtom (m : ℕ) (A B : Finset (Fin (2 * m))) :
    FockOp m →ₗ[ℂ] FockOp m :=
  majoranaSuperop m A B -
    (1 / 2 : ℂ) •
      (PaperLib.QuantumChannel.leftRightMul (majoranaMonomial m B * majoranaMonomial m A) 1 +
        PaperLib.QuantumChannel.leftRightMul 1 (majoranaMonomial m B * majoranaMonomial m A))

/-- Unfolding identity for `majoranaDissipatorAtom`. -/
theorem majoranaDissipatorAtom_def (m : ℕ) (A B : Finset (Fin (2 * m))) :
    majoranaDissipatorAtom m A B =
      majoranaSuperop m A B -
        (1 / 2 : ℂ) •
          (PaperLib.QuantumChannel.leftRightMul (majoranaMonomial m B * majoranaMonomial m A) 1 +
            PaperLib.QuantumChannel.leftRightMul 1
              (majoranaMonomial m B * majoranaMonomial m A)) := by
  rfl

/-- Action of `majoranaDissipatorAtom` on a Fock-space operator. -/
@[simp]
theorem majoranaDissipatorAtom_apply (m : ℕ) (A B : Finset (Fin (2 * m))) (ρ : FockOp m) :
    majoranaDissipatorAtom m A B ρ =
      majoranaMonomial m A * ρ * majoranaMonomial m B -
        (1 / 2 : ℂ) •
          (majoranaMonomial m B * majoranaMonomial m A * ρ +
            ρ * (majoranaMonomial m B * majoranaMonomial m A)) := by
  simp [majoranaDissipatorAtom_def, majoranaSuperop_apply,
    PaperLib.QuantumChannel.leftRightMul_apply]

/-- Every Majorana dissipator atom is traceless on every input operator. -/
theorem trace_majoranaDissipatorAtom (m : ℕ) (A B : Finset (Fin (2 * m))) (ρ : FockOp m) :
    (majoranaDissipatorAtom m A B ρ).trace = 0 := by
  rw [majoranaDissipatorAtom_apply, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add]
  have h1 : (majoranaMonomial m A * ρ * majoranaMonomial m B).trace =
      (majoranaMonomial m B * majoranaMonomial m A * ρ).trace := by
    rw [Matrix.trace_mul_comm (majoranaMonomial m A * ρ), Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm ρ]
  simp only [smul_eq_mul]
  ring

/-- Conjugate-transpose symmetry:
$(\mathcal{D}_{A, B}(\rho))^\dagger = \mathcal{D}_{B, A}(\rho^\dagger)$. -/
theorem conjTranspose_majoranaDissipatorAtom (m : ℕ) (A B : Finset (Fin (2 * m)))
    (ρ : FockOp m) :
    (majoranaDissipatorAtom m A B ρ)ᴴ = majoranaDissipatorAtom m B A ρᴴ := by
  rw [majoranaDissipatorAtom_apply, majoranaDissipatorAtom_apply, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_add]
  have hstar : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
  rw [hstar]
  simp only [Matrix.conjTranspose_mul, (majoranaMonomial_isHermitian m A).eq,
    (majoranaMonomial_isHermitian m B).eq, Matrix.mul_assoc]
  rw [add_comm (ρᴴ * (majoranaMonomial m A * majoranaMonomial m B))]

private lemma isEvenFockOp_majoranaMonomial_mul_of_parity_eq (m : ℕ)
    {A B : Finset (Fin (2 * m))} (h : majoranaParity A = majoranaParity B) :
    IsEvenFockOp m (majoranaMonomial m B * majoranaMonomial m A) := by
  rw [isEvenFockOp_iff]
  calc
    fermionParityOp m * (majoranaMonomial m B * majoranaMonomial m A) * fermionParityOp m
        = (fermionParityOp m * majoranaMonomial m B * fermionParityOp m) *
            (fermionParityOp m * majoranaMonomial m A * fermionParityOp m) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (fermionParityOp m) (fermionParityOp m),
            fermionParityOp_sq, one_mul]
    _ = (paritySign (majoranaParity A) * paritySign (majoranaParity A)) •
          (majoranaMonomial m B * majoranaMonomial m A) := by
          rw [fermionParityOp_conj_majoranaMonomial, fermionParityOp_conj_majoranaMonomial, h,
            Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    _ = majoranaMonomial m B * majoranaMonomial m A := by rw [paritySign_mul_self, one_smul]

/-- A Majorana dissipator atom $\mathcal{D}_{A, B}$ is parity-covariant whenever
$\pi(A) = \pi(B)$. -/
theorem isParityCovariant_majoranaDissipatorAtom (m : ℕ) {A B : Finset (Fin (2 * m))}
    (h : majoranaParity A = majoranaParity B) :
    IsParityCovariant m (majoranaDissipatorAtom m A B) := by
  have hBA := isEvenFockOp_majoranaMonomial_mul_of_parity_eq m h
  have h2 : IsParityCovariant m
      ((1 / 2 : ℂ) •
        (PaperLib.QuantumChannel.leftRightMul (majoranaMonomial m B * majoranaMonomial m A) 1 +
          PaperLib.QuantumChannel.leftRightMul 1 (majoranaMonomial m B * majoranaMonomial m A))) :=
    ((isParityCovariant_leftRightMul_one_right m hBA).add
      (isParityCovariant_leftRightMul_one_left m hBA)).smul (1 / 2 : ℂ)
  rw [majoranaDissipatorAtom_def, sub_eq_add_neg, ← neg_one_smul ℂ]
  exact ((isParityCovariant_majoranaSuperop_iff m A B).mpr h).add (h2.smul (-1 : ℂ))

/-- The local parity-graded Kossakowski index set
$\mathcal{I}_{e, p} = \{A \subseteq \mathcal{M}(e) : A \neq \varnothing,\; \pi(A) = p\}$. -/
def kossakowskiIndexSet (m : ℕ) (e : Finset (Fin m)) (p : ZMod 2) :
    Finset (Finset (Fin (2 * m))) :=
  (majoranaLabelSet e).powerset.filter fun A ↦ A ≠ ∅ ∧ majoranaParity A = p

/-- Unfolding identity for `kossakowskiIndexSet`. -/
theorem kossakowskiIndexSet_def (m : ℕ) (e : Finset (Fin m)) (p : ZMod 2) :
    kossakowskiIndexSet m e p =
      (majoranaLabelSet e).powerset.filter fun A ↦ A ≠ ∅ ∧ majoranaParity A = p := by
  rfl

/-- Membership characterization for `kossakowskiIndexSet`. -/
@[simp]
theorem mem_kossakowskiIndexSet_iff (m : ℕ) (e : Finset (Fin m)) (p : ZMod 2)
    (A : Finset (Fin (2 * m))) :
    A ∈ kossakowskiIndexSet m e p ↔
      A ⊆ majoranaLabelSet e ∧ A ≠ ∅ ∧ majoranaParity A = p := by
  simp [kossakowskiIndexSet_def]

/-- The $k$-local punctured $\chi$-coefficient index set
$\mathcal{I}_k^\chi = \{(A, B) : \pi(A) = \pi(B),\;
1 \le |\mathrm{supp}_{\mathrm{f}}(A, B)| \le k\}$. -/
def puncturedChiIndexSet (m k : ℕ) :
    Finset (Finset (Fin (2 * m)) × Finset (Fin (2 * m))) :=
  Finset.univ.filter fun p ↦
    majoranaParity p.1 = majoranaParity p.2 ∧
      1 ≤ (fermionicSupportPair p.1 p.2).card ∧ (fermionicSupportPair p.1 p.2).card ≤ k

/-- Unfolding identity for `puncturedChiIndexSet`. -/
theorem puncturedChiIndexSet_def (m k : ℕ) :
    puncturedChiIndexSet m k =
      Finset.univ.filter fun p ↦
        majoranaParity p.1 = majoranaParity p.2 ∧
          1 ≤ (fermionicSupportPair p.1 p.2).card ∧ (fermionicSupportPair p.1 p.2).card ≤ k := by
  rfl

/-- Membership characterization for `puncturedChiIndexSet`. -/
@[simp]
theorem mem_puncturedChiIndexSet_iff (m k : ℕ)
    (p : Finset (Fin (2 * m)) × Finset (Fin (2 * m))) :
    p ∈ puncturedChiIndexSet m k ↔
      majoranaParity p.1 = majoranaParity p.2 ∧
        1 ≤ (fermionicSupportPair p.1 p.2).card ∧ (fermionicSupportPair p.1 p.2).card ≤ k := by
  simp [puncturedChiIndexSet_def]

end BuildingBlocks

/-! ### Section 2: Global Generator and Canonical Coefficient Recovery -/

section GlobalGenerator

/-- The $A$-th Majorana monomial coordinate $h_A = 2^{-m} \mathrm{tr}(\Gamma_A H)$. -/
noncomputable def hamiltonianMajoranaCoeff (m : ℕ) (H : FockOp m)
    (A : Finset (Fin (2 * m))) : ℂ :=
  (2 ^ m : ℂ)⁻¹ * (majoranaMonomial m A * H).trace

/-- Unfolding identity for `hamiltonianMajoranaCoeff`. -/
theorem hamiltonianMajoranaCoeff_def (m : ℕ) (H : FockOp m) (A : Finset (Fin (2 * m))) :
    hamiltonianMajoranaCoeff m H A = (2 ^ m : ℂ)⁻¹ * (majoranaMonomial m A * H).trace := by
  rfl

/-- Additivity of `hamiltonianMajoranaCoeff` in the operator argument. -/
theorem hamiltonianMajoranaCoeff_add (m : ℕ) (H₁ H₂ : FockOp m)
    (A : Finset (Fin (2 * m))) :
    hamiltonianMajoranaCoeff m (H₁ + H₂) A =
      hamiltonianMajoranaCoeff m H₁ A + hamiltonianMajoranaCoeff m H₂ A := by
  simp only [hamiltonianMajoranaCoeff_def, mul_add, Matrix.trace_add]

/-- Finite-sum linearity of `hamiltonianMajoranaCoeff` in the operator argument. -/
theorem hamiltonianMajoranaCoeff_sum {ι : Type*} (m : ℕ) (s : Finset ι) (H : ι → FockOp m)
    (A : Finset (Fin (2 * m))) :
    hamiltonianMajoranaCoeff m (∑ i ∈ s, H i) A =
      ∑ i ∈ s, hamiltonianMajoranaCoeff m (H i) A := by
  simp only [hamiltonianMajoranaCoeff_def, Finset.mul_sum, Matrix.trace_sum]

/-- A traceless operator has vanishing empty-set Majorana coefficient. -/
theorem hamiltonianMajoranaCoeff_empty_of_trace_zero (m : ℕ) {H : FockOp m}
    (hH : H.trace = 0) : hamiltonianMajoranaCoeff m H ∅ = 0 := by
  simp [hamiltonianMajoranaCoeff_def, majoranaMonomial_empty, hH]

/-- A Hermitian operator has self-conjugate (real) Majorana coefficients. -/
theorem star_hamiltonianMajoranaCoeff_of_isHermitian (m : ℕ) {H : FockOp m}
    (hH : H.IsHermitian) (A : Finset (Fin (2 * m))) :
    star (hamiltonianMajoranaCoeff m H A) = hamiltonianMajoranaCoeff m H A := by
  rw [hamiltonianMajoranaCoeff_def, star_mul', star_inv₀, star_pow, star_ofNat,
    ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hH.eq,
    (majoranaMonomial_isHermitian m A).eq, Matrix.trace_mul_comm H, mul_comm]

/-- A Hermitian operator's Majorana coefficient equals the complex coercion of its real part. -/
theorem hamiltonianMajoranaCoeff_eq_re_of_isHermitian (m : ℕ) {H : FockOp m}
    (hH : H.IsHermitian) (A : Finset (Fin (2 * m))) :
    hamiltonianMajoranaCoeff m H A = ((hamiltonianMajoranaCoeff m H A).re : ℂ) :=
  (Complex.conj_eq_iff_re.mp (star_hamiltonianMajoranaCoeff_of_isHermitian m hH A)).symm

/-- Global fermionic GKSL generator $\mathcal{L}_{H, G}$ determined by a Hamiltonian $H$ and a
Kossakowski matrix $G$ on nonempty Majorana subsets. -/
noncomputable def fermionicGKSLGenerator (m : ℕ) (H : FockOp m)
    (G : Finset (Fin (2 * m)) → Finset (Fin (2 * m)) → ℂ) : FockOp m →ₗ[ℂ] FockOp m :=
  hamiltonianGenerator m H +
    ∑ A ∈ Finset.univ.erase ∅, ∑ B ∈ Finset.univ.erase ∅,
      G A B • majoranaDissipatorAtom m A B

/-- Unfolding identity for `fermionicGKSLGenerator`. -/
theorem fermionicGKSLGenerator_def (m : ℕ) (H : FockOp m)
    (G : Finset (Fin (2 * m)) → Finset (Fin (2 * m)) → ℂ) :
    fermionicGKSLGenerator m H G =
      hamiltonianGenerator m H +
        ∑ A ∈ Finset.univ.erase ∅, ∑ B ∈ Finset.univ.erase ∅,
          G A B • majoranaDissipatorAtom m A B := by
  rfl

/-- Action of `fermionicGKSLGenerator` on a Fock-space operator. -/
theorem fermionicGKSLGenerator_apply (m : ℕ) (H : FockOp m)
    (G : Finset (Fin (2 * m)) → Finset (Fin (2 * m)) → ℂ) (ρ : FockOp m) :
    fermionicGKSLGenerator m H G ρ =
      hamiltonianGenerator m H ρ +
        ∑ A ∈ Finset.univ.erase ∅, ∑ B ∈ Finset.univ.erase ∅,
          G A B • majoranaDissipatorAtom m A B ρ := by
  simp [fermionicGKSLGenerator_def]

/-- Every global fermionic GKSL generator is traceless on every input operator. -/
theorem trace_fermionicGKSLGenerator (m : ℕ) (H : FockOp m)
    (G : Finset (Fin (2 * m)) → Finset (Fin (2 * m)) → ℂ) (ρ : FockOp m) :
    (fermionicGKSLGenerator m H G ρ).trace = 0 := by
  rw [fermionicGKSLGenerator_apply, Matrix.trace_add, trace_hamiltonianGenerator, zero_add,
    Matrix.trace_sum]
  refine Finset.sum_eq_zero fun A _ ↦ ?_
  rw [Matrix.trace_sum]
  refine Finset.sum_eq_zero fun B _ ↦ ?_
  rw [Matrix.trace_smul, trace_majoranaDissipatorAtom, smul_zero]

private lemma leftRightMul_one_right_eq_sum (m : ℕ) (M : FockOp m) :
    PaperLib.QuantumChannel.leftRightMul M 1 =
      ∑ C : Finset (Fin (2 * m)), hamiltonianMajoranaCoeff m M C • majoranaSuperop m C ∅ := by
  ext X μ ν
  have hX : PaperLib.QuantumChannel.leftRightMul M 1 X =
      (∑ C : Finset (Fin (2 * m)),
        hamiltonianMajoranaCoeff m M C • majoranaSuperop m C ∅) X := by
    rw [PaperLib.QuantumChannel.leftRightMul_apply, mul_one, LinearMap.sum_apply]
    conv_lhs => rw [eq_sum_majoranaMonomial m M]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    simp [hamiltonianMajoranaCoeff_def, majoranaSuperop_apply, majoranaMonomial_empty,
      Algebra.smul_mul_assoc]
  exact congrArg (fun Y : FockOp m ↦ Y μ ν) hX

private lemma leftRightMul_one_left_eq_sum (m : ℕ) (M : FockOp m) :
    PaperLib.QuantumChannel.leftRightMul 1 M =
      ∑ C : Finset (Fin (2 * m)), hamiltonianMajoranaCoeff m M C • majoranaSuperop m ∅ C := by
  ext X μ ν
  have hX : PaperLib.QuantumChannel.leftRightMul 1 M X =
      (∑ C : Finset (Fin (2 * m)),
        hamiltonianMajoranaCoeff m M C • majoranaSuperop m ∅ C) X := by
    rw [PaperLib.QuantumChannel.leftRightMul_apply, one_mul, LinearMap.sum_apply]
    conv_lhs => rw [eq_sum_majoranaMonomial m M]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    simp [hamiltonianMajoranaCoeff_def, majoranaSuperop_apply, majoranaMonomial_empty,
      Algebra.mul_smul_comm]
  exact congrArg (fun Y : FockOp m ↦ Y μ ν) hX

private lemma majoranaChiCoeff_leftRightMul_one_right (m : ℕ) (M : FockOp m)
    (A B : Finset (Fin (2 * m))) :
    majoranaChiCoeff m (PaperLib.QuantumChannel.leftRightMul M 1) A B =
      if B = ∅ then hamiltonianMajoranaCoeff m M A else 0 := by
  rw [leftRightMul_one_right_eq_sum, majoranaChiCoeff_sum]
  simp only [majoranaChiCoeff_smul, majoranaChiCoeff_majoranaSuperop]
  split_ifs with hB
  · subst hB; simp [Finset.sum_ite_eq]
  · simp [hB]

private lemma majoranaChiCoeff_leftRightMul_one_left (m : ℕ) (M : FockOp m)
    (A B : Finset (Fin (2 * m))) :
    majoranaChiCoeff m (PaperLib.QuantumChannel.leftRightMul 1 M) A B =
      if A = ∅ then hamiltonianMajoranaCoeff m M B else 0 := by
  rw [leftRightMul_one_left_eq_sum, majoranaChiCoeff_sum]
  simp only [majoranaChiCoeff_smul, majoranaChiCoeff_majoranaSuperop]
  split_ifs with hA
  · subst hA; simp [Finset.sum_ite_eq]
  · simp [hA]

private lemma majoranaChiCoeff_hamiltonianGenerator (m : ℕ) (H : FockOp m)
    (A B : Finset (Fin (2 * m))) :
    majoranaChiCoeff m (hamiltonianGenerator m H) A B =
      (-Complex.I) *
        ((if B = ∅ then hamiltonianMajoranaCoeff m H A else 0) -
          (if A = ∅ then hamiltonianMajoranaCoeff m H B else 0)) := by
  rw [hamiltonianGenerator_def, majoranaChiCoeff_smul, majoranaChiCoeff_sub,
    majoranaChiCoeff_leftRightMul_one_right, majoranaChiCoeff_leftRightMul_one_left]

private lemma majoranaChiCoeff_majoranaDissipatorAtom (m : ℕ)
    (A' B' A B : Finset (Fin (2 * m))) :
    majoranaChiCoeff m (majoranaDissipatorAtom m A' B') A B =
      (if A = A' ∧ B = B' then 1 else 0) -
        (1 / 2 : ℂ) *
          ((if B = ∅ then
              hamiltonianMajoranaCoeff m (majoranaMonomial m B' * majoranaMonomial m A') A
            else 0) +
           (if A = ∅ then
              hamiltonianMajoranaCoeff m (majoranaMonomial m B' * majoranaMonomial m A') B
            else 0)) := by
  rw [majoranaDissipatorAtom_def, majoranaChiCoeff_sub, majoranaChiCoeff_smul,
    majoranaChiCoeff_add, majoranaChiCoeff_majoranaSuperop,
    majoranaChiCoeff_leftRightMul_one_right, majoranaChiCoeff_leftRightMul_one_left]

/-- Exact recovery of the Kossakowski entries from $\chi$-coefficients on nonempty indices:
$\chi_{A, B}(\mathcal{L}_{H, G}) = G_{A, B}$ whenever $A \neq \varnothing$ and $B \neq \varnothing$.
-/
theorem majoranaChiCoeff_fermionicGKSLGenerator_of_ne_empty (m : ℕ) (H : FockOp m)
    (G : Finset (Fin (2 * m)) → Finset (Fin (2 * m)) → ℂ)
    {A B : Finset (Fin (2 * m))} (hA : A ≠ ∅) (hB : B ≠ ∅) :
    majoranaChiCoeff m (fermionicGKSLGenerator m H G) A B = G A B := by
  rw [fermionicGKSLGenerator_def, majoranaChiCoeff_add, majoranaChiCoeff_hamiltonianGenerator,
    majoranaChiCoeff_sum]
  simp only [hA, hB, ↓reduceIte, sub_self, mul_zero, zero_add, majoranaChiCoeff_sum,
    majoranaChiCoeff_smul, majoranaChiCoeff_majoranaDissipatorAtom, add_zero, sub_zero]
  rw [Finset.sum_eq_single A]
  · rw [Finset.sum_eq_single B]
    · simp
    · intro B' _ hBB'; simp [hBB'.symm]
    · intro hBnot; exact absurd (Finset.mem_erase.mpr ⟨hB, Finset.mem_univ B⟩) hBnot
  · intro A' _ hAA'; exact Finset.sum_eq_zero fun B' _ ↦ by simp [hAA'.symm]
  · intro hAnot; exact absurd (Finset.mem_erase.mpr ⟨hA, Finset.mem_univ A⟩) hAnot

/-- Exact recovery of the Hamiltonian Majorana coefficients from the skew difference of
identity-indexed $\chi$-coefficients:
$h_A = \tfrac{i}{2}(\chi_{A, \varnothing}(\mathcal{L}_{H, G}) -
\chi_{\varnothing, A}(\mathcal{L}_{H, G}))$ for $A \neq \varnothing$. -/
theorem hamiltonianMajoranaCoeff_eq_chi_sub (m : ℕ) (H : FockOp m)
    (G : Finset (Fin (2 * m)) → Finset (Fin (2 * m)) → ℂ)
    {A : Finset (Fin (2 * m))} (hA : A ≠ ∅) :
    hamiltonianMajoranaCoeff m H A =
      (Complex.I / 2) *
        (majoranaChiCoeff m (fermionicGKSLGenerator m H G) A ∅ -
          majoranaChiCoeff m (fermionicGKSLGenerator m H G) ∅ A) := by
  have hdiff :
      majoranaChiCoeff m (fermionicGKSLGenerator m H G) A ∅ -
        majoranaChiCoeff m (fermionicGKSLGenerator m H G) ∅ A =
      (-2 * Complex.I) * hamiltonianMajoranaCoeff m H A := by
    rw [fermionicGKSLGenerator_def, majoranaChiCoeff_add, majoranaChiCoeff_add,
      majoranaChiCoeff_hamiltonianGenerator, majoranaChiCoeff_hamiltonianGenerator,
      majoranaChiCoeff_sum, majoranaChiCoeff_sum]
    simp only [hA, ↓reduceIte, sub_zero, zero_sub, majoranaChiCoeff_sum, majoranaChiCoeff_smul,
      majoranaChiCoeff_majoranaDissipatorAtom, add_zero, zero_add]
    have hcancel :
        (∑ A' ∈ Finset.univ.erase ∅, ∑ B' ∈ Finset.univ.erase ∅,
          G A' B' * ((if A = A' ∧ ∅ = B' then (1 : ℂ) else 0) -
            (1 / 2 : ℂ) *
              hamiltonianMajoranaCoeff m (majoranaMonomial m B' * majoranaMonomial m A') A)) =
        (∑ A' ∈ Finset.univ.erase ∅, ∑ B' ∈ Finset.univ.erase ∅,
          G A' B' * ((if ∅ = A' ∧ A = B' then (1 : ℂ) else 0) -
            (1 / 2 : ℂ) *
              hamiltonianMajoranaCoeff m (majoranaMonomial m B' * majoranaMonomial m A') A)) := by
      refine Finset.sum_congr rfl fun A' hA' ↦ Finset.sum_congr rfl fun B' hB' ↦ ?_
      have hne1 : ¬(A = A' ∧ ∅ = B') := fun h ↦ (Finset.mem_erase.mp hB').1 h.2.symm
      have hne2 : ¬(∅ = A' ∧ A = B') := fun h ↦ (Finset.mem_erase.mp hA').1 h.1.symm
      simp [hne1, hne2]
    rw [hcancel]
    ring
  rw [hdiff]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc
    hamiltonianMajoranaCoeff m H A
        = (-(Complex.I * Complex.I)) * hamiltonianMajoranaCoeff m H A := by rw [hI]; ring
    _ = (Complex.I / 2) * ((-2 * Complex.I) * hamiltonianMajoranaCoeff m H A) := by ring

/-- Uniqueness of the canonical traceless Hamiltonian and identity-free Kossakowski matrix
representing a fermionic GKSL generator. -/
theorem fermionicGKSLGenerator_injective (m : ℕ) {H₁ H₂ : FockOp m}
    {G₁ G₂ : Finset (Fin (2 * m)) → Finset (Fin (2 * m)) → ℂ}
    (hH₁ : H₁.trace = 0) (hH₂ : H₂.trace = 0)
    (hG₁ : ∀ A B, A = ∅ ∨ B = ∅ → G₁ A B = 0)
    (hG₂ : ∀ A B, A = ∅ ∨ B = ∅ → G₂ A B = 0)
    (heq : fermionicGKSLGenerator m H₁ G₁ = fermionicGKSLGenerator m H₂ G₂) :
    H₁ = H₂ ∧ G₁ = G₂ := by
  constructor
  · rw [eq_sum_majoranaMonomial m H₁, eq_sum_majoranaMonomial m H₂]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    change hamiltonianMajoranaCoeff m H₁ A • majoranaMonomial m A =
      hamiltonianMajoranaCoeff m H₂ A • majoranaMonomial m A
    congr 1
    by_cases hA : A = ∅
    · subst hA
      rw [hamiltonianMajoranaCoeff_empty_of_trace_zero m hH₁,
        hamiltonianMajoranaCoeff_empty_of_trace_zero m hH₂]
    · rw [hamiltonianMajoranaCoeff_eq_chi_sub m H₁ G₁ hA,
        hamiltonianMajoranaCoeff_eq_chi_sub m H₂ G₂ hA, heq]
  · funext A B
    by_cases hA : A = ∅
    · rw [hG₁ A B (Or.inl hA), hG₂ A B (Or.inl hA)]
    · by_cases hB : B = ∅
      · rw [hG₁ A B (Or.inr hB), hG₂ A B (Or.inr hB)]
      · rw [← majoranaChiCoeff_fermionicGKSLGenerator_of_ne_empty m H₁ G₁ hA hB,
          ← majoranaChiCoeff_fermionicGKSLGenerator_of_ne_empty m H₂ G₂ hA hB, heq]

end GlobalGenerator

/-! ### Section 3: Local Parity-Covariant GKSL Terms and Local Coefficient Bound -/

section LocalTerms

/-- A local parity-covariant fermionic GKSL generator term supported on a mode region $e$,
consisting of an even, Hermitian, traceless local Hamiltonian and positive semidefinite even and
odd Kossakowski blocks. -/
structure LocalFermionicGKSLTerm (m : ℕ) (e : Finset (Fin m)) where
  /-- Local Hamiltonian supported on $e$. -/
  hamiltonian : FockOp m
  /-- Parity-evenness of the local Hamiltonian. -/
  hamiltonian_even : IsEvenFockOp m hamiltonian
  /-- Hermiticity of the local Hamiltonian. -/
  hamiltonian_hermitian : hamiltonian.IsHermitian
  /-- Tracelessness of the local Hamiltonian. -/
  hamiltonian_trace : hamiltonian.trace = 0
  /-- Support of the local Hamiltonian in the local CAR subalgebra on $e$. -/
  hamiltonian_support : hamiltonian ∈ localCARAlgebra m e
  /-- Even ($p = 0$) and odd ($p = 1$) local Kossakowski matrices on $\mathcal{I}_{e, p}$. -/
  kossakowski :
    (p : ZMod 2) →
      Matrix {A // A ∈ kossakowskiIndexSet m e p} {A // A ∈ kossakowskiIndexSet m e p} ℂ
  /-- Positive semidefiniteness of both parity blocks of the local Kossakowski matrix. -/
  kossakowski_posSemidef : ∀ p : ZMod 2, (kossakowski p).PosSemidef

namespace LocalFermionicGKSLTerm

/-- Zero-extension of the local even/odd Kossakowski blocks to all pairs of Majorana subsets. -/
def kossakowskiExt {m : ℕ} {e : Finset (Fin m)} (t : LocalFermionicGKSLTerm m e)
    (A B : Finset (Fin (2 * m))) : ℂ :=
  if h : A ∈ kossakowskiIndexSet m e (majoranaParity A) ∧
      B ∈ kossakowskiIndexSet m e (majoranaParity A) then
    t.kossakowski (majoranaParity A) ⟨A, h.1⟩ ⟨B, h.2⟩
  else 0

/-- Unfolding identity for `LocalFermionicGKSLTerm.kossakowskiExt`. -/
theorem kossakowskiExt_def {m : ℕ} {e : Finset (Fin m)} (t : LocalFermionicGKSLTerm m e)
    (A B : Finset (Fin (2 * m))) :
    t.kossakowskiExt A B =
      if h : A ∈ kossakowskiIndexSet m e (majoranaParity A) ∧
          B ∈ kossakowskiIndexSet m e (majoranaParity A) then
        t.kossakowski (majoranaParity A) ⟨A, h.1⟩ ⟨B, h.2⟩
      else 0 := by
  rfl

/-- Evaluation of `kossakowskiExt` on indices belonging to the same parity block
$\mathcal{I}_{e, p}$. -/
theorem kossakowskiExt_of_mem {m : ℕ} {e : Finset (Fin m)} (t : LocalFermionicGKSLTerm m e)
    {p : ZMod 2} {A B : Finset (Fin (2 * m))}
    (hA : A ∈ kossakowskiIndexSet m e p) (hB : B ∈ kossakowskiIndexSet m e p) :
    t.kossakowskiExt A B = t.kossakowski p ⟨A, hA⟩ ⟨B, hB⟩ := by
  have hp : majoranaParity A = p := ((mem_kossakowskiIndexSet_iff m e p A).mp hA).2.2
  subst hp
  simp [kossakowskiExt_def, hA, hB]

/-- `kossakowskiExt` vanishes on pairs of distinct fermionic parity. -/
theorem kossakowskiExt_eq_zero_of_parity_ne {m : ℕ} {e : Finset (Fin m)}
    (t : LocalFermionicGKSLTerm m e) {A B : Finset (Fin (2 * m))}
    (h : majoranaParity A ≠ majoranaParity B) : t.kossakowskiExt A B = 0 := by
  rw [kossakowskiExt_def]
  split_ifs with hmem
  · exact absurd ((mem_kossakowskiIndexSet_iff m e _ B).mp hmem.2).2.2.symm h
  · rfl

/-- `kossakowskiExt` vanishes when the first Majorana subset is empty. -/
theorem kossakowskiExt_eq_zero_of_empty_left {m : ℕ} {e : Finset (Fin m)}
    (t : LocalFermionicGKSLTerm m e) (B : Finset (Fin (2 * m))) :
    t.kossakowskiExt ∅ B = 0 := by
  simp [kossakowskiExt_def]

/-- `kossakowskiExt` vanishes when the second Majorana subset is empty. -/
theorem kossakowskiExt_eq_zero_of_empty_right {m : ℕ} {e : Finset (Fin m)}
    (t : LocalFermionicGKSLTerm m e) (A : Finset (Fin (2 * m))) :
    t.kossakowskiExt A ∅ = 0 := by
  simp [kossakowskiExt_def]

/-- `kossakowskiExt` vanishes whenever either subset leaves $\mathcal{M}(e)$. -/
theorem kossakowskiExt_eq_zero_of_not_subset {m : ℕ} {e : Finset (Fin m)}
    (t : LocalFermionicGKSLTerm m e) {A B : Finset (Fin (2 * m))}
    (h : ¬(A ⊆ majoranaLabelSet e ∧ B ⊆ majoranaLabelSet e)) :
    t.kossakowskiExt A B = 0 := by
  rw [kossakowskiExt_def]
  split_ifs with hmem
  · exact absurd ⟨((mem_kossakowskiIndexSet_iff m e _ A).mp hmem.1).1,
      ((mem_kossakowskiIndexSet_iff m e _ B).mp hmem.2).1⟩ h
  · rfl

/-- The linear superoperator $\mathcal{L}_e \colon \mathrm{End}(\mathcal{F}_m) \to
\mathrm{End}(\mathcal{F}_m)$ associated with a local fermionic GKSL term. -/
noncomputable def toLinearMap {m : ℕ} {e : Finset (Fin m)} (t : LocalFermionicGKSLTerm m e) :
    FockOp m →ₗ[ℂ] FockOp m :=
  hamiltonianGenerator m t.hamiltonian +
    ∑ p : ZMod 2,
      ∑ A : {A // A ∈ kossakowskiIndexSet m e p},
        ∑ B : {B // B ∈ kossakowskiIndexSet m e p},
          t.kossakowski p A B • majoranaDissipatorAtom m A.1 B.1

/-- Unfolding identity for `LocalFermionicGKSLTerm.toLinearMap`. -/
theorem toLinearMap_def {m : ℕ} {e : Finset (Fin m)} (t : LocalFermionicGKSLTerm m e) :
    t.toLinearMap =
      hamiltonianGenerator m t.hamiltonian +
        ∑ p : ZMod 2,
          ∑ A : {A // A ∈ kossakowskiIndexSet m e p},
            ∑ B : {B // B ∈ kossakowskiIndexSet m e p},
              t.kossakowski p A B • majoranaDissipatorAtom m A.1 B.1 := by
  rfl

private lemma sum_kossakowski_eq_sum_ext {α : Type*} [AddCommMonoid α] {m : ℕ}
    {e : Finset (Fin m)} (t : LocalFermionicGKSLTerm m e)
    (f : Finset (Fin (2 * m)) → Finset (Fin (2 * m)) → ℂ → α)
    (hf0 : ∀ A B, f A B 0 = 0) :
    (∑ p : ZMod 2,
      ∑ A : {A // A ∈ kossakowskiIndexSet m e p},
        ∑ B : {B // B ∈ kossakowskiIndexSet m e p},
          f A.1 B.1 (t.kossakowski p A B)) =
      ∑ A ∈ Finset.univ.erase ∅, ∑ B ∈ Finset.univ.erase ∅,
        f A B (t.kossakowskiExt A B) := by
  have hinner : ∀ p : ZMod 2,
      (∑ A : {A // A ∈ kossakowskiIndexSet m e p},
        ∑ B : {B // B ∈ kossakowskiIndexSet m e p},
          f A.1 B.1 (t.kossakowski p A B)) =
      ∑ A ∈ kossakowskiIndexSet m e p, ∑ B ∈ Finset.univ.erase ∅,
        f A B (t.kossakowskiExt A B) := by
    intro p
    rw [← Finset.sum_coe_sort (kossakowskiIndexSet m e p)]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    have hsub : kossakowskiIndexSet m e p ⊆ Finset.univ.erase ∅ := fun B hB ↦
      Finset.mem_erase.mpr ⟨((mem_kossakowskiIndexSet_iff m e p B).mp hB).2.1, Finset.mem_univ B⟩
    have hBsum :
        (∑ B : {B // B ∈ kossakowskiIndexSet m e p}, f A.1 B.1 (t.kossakowski p A B)) =
          ∑ B ∈ kossakowskiIndexSet m e p, f A.1 B (t.kossakowskiExt A.1 B) := by
      rw [← Finset.sum_coe_sort (kossakowskiIndexSet m e p)]
      exact Finset.sum_congr rfl fun B _ ↦ by rw [t.kossakowskiExt_of_mem A.2 B.2]
    rw [hBsum]
    refine Finset.sum_subset hsub fun B _ hBnot ↦ ?_
    have hzero : t.kossakowskiExt A.1 B = 0 := by
      rw [kossakowskiExt_def]
      split_ifs with hmem
      · exfalso
        have hpA := ((mem_kossakowskiIndexSet_iff m e p A.1).mp A.2).2.2
        rw [hpA] at hmem
        exact hBnot hmem.2
      · rfl
    rw [hzero, hf0]
  simp_rw [hinner]
  have hdisj : Disjoint (kossakowskiIndexSet m e 0) (kossakowskiIndexSet m e 1) := by
    rw [Finset.disjoint_left]
    intro A hA0 hA1
    have h0 := ((mem_kossakowskiIndexSet_iff m e 0 A).mp hA0).2.2
    have h1 := ((mem_kossakowskiIndexSet_iff m e 1 A).mp hA1).2.2
    exact zero_ne_one (h0.symm.trans h1)
  have hsubU : kossakowskiIndexSet m e 0 ∪ kossakowskiIndexSet m e 1 ⊆ Finset.univ.erase ∅ := by
    intro A hA
    rcases Finset.mem_union.mp hA with hA0 | hA1
    · exact Finset.mem_erase.mpr ⟨((mem_kossakowskiIndexSet_iff m e 0 A).mp hA0).2.1,
        Finset.mem_univ A⟩
    · exact Finset.mem_erase.mpr ⟨((mem_kossakowskiIndexSet_iff m e 1 A).mp hA1).2.1,
        Finset.mem_univ A⟩
  have hzmod :
      (∑ p : ZMod 2, ∑ A ∈ kossakowskiIndexSet m e p,
        ∑ B ∈ Finset.univ.erase ∅, f A B (t.kossakowskiExt A B)) =
      (∑ A ∈ kossakowskiIndexSet m e 0,
        ∑ B ∈ Finset.univ.erase ∅, f A B (t.kossakowskiExt A B)) +
      (∑ A ∈ kossakowskiIndexSet m e 1,
        ∑ B ∈ Finset.univ.erase ∅, f A B (t.kossakowskiExt A B)) :=
    Fintype.sum_eq_add (0 : ZMod 2) 1 (by decide) fun p hp ↦ by
      fin_cases p
      · exact (hp.1 rfl).elim
      · exact (hp.2 rfl).elim
  rw [hzmod, ← Finset.sum_union hdisj]
  refine Finset.sum_subset hsubU fun A _ hAnot ↦ Finset.sum_eq_zero fun B _ ↦ ?_
  have hzero : t.kossakowskiExt A B = 0 := by
    rw [kossakowskiExt_def]
    split_ifs with hmem
    · exfalso
      have hp : majoranaParity A = 0 ∨ majoranaParity A = 1 := by
        generalize majoranaParity A = x
        fin_cases x
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hp with h0 | h1
      · rw [h0] at hmem; exact hAnot (Finset.mem_union_left _ hmem.1)
      · rw [h1] at hmem; exact hAnot (Finset.mem_union_right _ hmem.1)
    · rfl
  rw [hzero, hf0]

/-- A local fermionic GKSL term equals the global generator built from its local Hamiltonian and
zero-extended Kossakowski matrix. -/
theorem toLinearMap_eq_fermionicGKSLGenerator {m : ℕ} {e : Finset (Fin m)}
    (t : LocalFermionicGKSLTerm m e) :
    t.toLinearMap = fermionicGKSLGenerator m t.hamiltonian t.kossakowskiExt := by
  rw [toLinearMap_def, fermionicGKSLGenerator_def]
  congr 1
  exact sum_kossakowski_eq_sum_ext t (fun A B c ↦ c • majoranaDissipatorAtom m A B)
    (fun _ _ ↦ zero_smul ℂ _)

/-- Every local fermionic GKSL term is parity-covariant. -/
theorem isParityCovariant {m : ℕ} {e : Finset (Fin m)} (t : LocalFermionicGKSLTerm m e) :
    IsParityCovariant m t.toLinearMap := by
  rw [toLinearMap_def]
  refine (isParityCovariant_hamiltonianGenerator m t.hamiltonian_even).add ?_
  refine isParityCovariant_sum Finset.univ _ fun p _ ↦
    isParityCovariant_sum Finset.univ _ fun A _ ↦
      isParityCovariant_sum Finset.univ _ fun B _ ↦ ?_
  have hpA := ((mem_kossakowskiIndexSet_iff m e p A.1).mp A.2).2.2
  have hpB := ((mem_kossakowskiIndexSet_iff m e p B.1).mp B.2).2.2
  exact (isParityCovariant_majoranaDissipatorAtom m (hpA.trans hpB.symm)).smul _

/-- Every local fermionic GKSL term is Hermiticity-preserving. -/
theorem isHermitianPreserving {m : ℕ} {e : Finset (Fin m)} (t : LocalFermionicGKSLTerm m e) :
    PaperLib.QuantumChannel.IsHermitianPreserving t.toLinearMap := by
  rw [toLinearMap_def]
  refine (isHermitianPreserving_hamiltonianGenerator m t.hamiltonian_hermitian).add ?_
  refine PaperLib.QuantumChannel.isHermitianPreserving_sum Finset.univ _ fun p _ ↦ ?_
  rw [PaperLib.QuantumChannel.isHermitianPreserving_iff_map_conjTranspose]
  intro X
  have hH : (t.kossakowski p).IsHermitian := (t.kossakowski_posSemidef p).isHermitian
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul, conjTranspose_majoranaDissipatorAtom]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
  have hentry : star (t.kossakowski p A B) = t.kossakowski p B A := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq B) A
  rw [hentry]

/-- Every local fermionic GKSL term is traceless on every input operator. -/
theorem trace_toLinearMap {m : ℕ} {e : Finset (Fin m)} (t : LocalFermionicGKSLTerm m e)
    (ρ : FockOp m) : (t.toLinearMap ρ).trace = 0 := by
  rw [t.toLinearMap_eq_fermionicGKSLGenerator]
  exact trace_fermionicGKSLGenerator m t.hamiltonian t.kossakowskiExt ρ

private lemma hamiltonianMajoranaCoeff_eq_zero_of_mem_localCARAlgebra {m : ℕ}
    {e : Finset (Fin m)} {M : FockOp m} (hM : M ∈ localCARAlgebra m e)
    {A : Finset (Fin (2 * m))} (hA : ¬A ⊆ majoranaLabelSet e) :
    hamiltonianMajoranaCoeff m M A = 0 := by
  rw [hamiltonianMajoranaCoeff_def, (mem_localCARAlgebra_iff m e M).mp hM A hA, mul_zero]

/-- All Majorana $\chi$-coefficients of a local term supported on $e$ vanish outside
$\mathcal{M}(e) \times \mathcal{M}(e)$. -/
theorem majoranaChiCoeff_eq_zero_of_not_subset {m : ℕ} {e : Finset (Fin m)}
    (t : LocalFermionicGKSLTerm m e) {A B : Finset (Fin (2 * m))}
    (h : ¬(A ⊆ majoranaLabelSet e ∧ B ⊆ majoranaLabelSet e)) :
    majoranaChiCoeff m t.toLinearMap A B = 0 := by
  have hite_zero : ∀ M : FockOp m, M ∈ localCARAlgebra m e →
      (if B = ∅ then hamiltonianMajoranaCoeff m M A else 0) = 0 ∧
      (if A = ∅ then hamiltonianMajoranaCoeff m M B else 0) = 0 := by
    intro M hM
    constructor
    · split_ifs with hB
      · exact hamiltonianMajoranaCoeff_eq_zero_of_mem_localCARAlgebra hM
          fun hAsub ↦ h ⟨hAsub, hB ▸ Finset.empty_subset _⟩
      · rfl
    · split_ifs with hA
      · exact hamiltonianMajoranaCoeff_eq_zero_of_mem_localCARAlgebra hM
          fun hBsub ↦ h ⟨hA ▸ Finset.empty_subset _, hBsub⟩
      · rfl
  rw [toLinearMap_def, majoranaChiCoeff_add, majoranaChiCoeff_hamiltonianGenerator,
    (hite_zero t.hamiltonian t.hamiltonian_support).1,
    (hite_zero t.hamiltonian t.hamiltonian_support).2, sub_self, mul_zero, zero_add,
    majoranaChiCoeff_sum]
  refine Finset.sum_eq_zero fun p _ ↦ by
    rw [majoranaChiCoeff_sum]
    refine Finset.sum_eq_zero fun A' _ ↦ by
      rw [majoranaChiCoeff_sum]
      refine Finset.sum_eq_zero fun B' _ ↦ ?_
      rw [majoranaChiCoeff_smul, majoranaChiCoeff_majoranaDissipatorAtom]
      have hA'sub := ((mem_kossakowskiIndexSet_iff m e p A'.1).mp A'.2).1
      have hB'sub := ((mem_kossakowskiIndexSet_iff m e p B'.1).mp B'.2).1
      have hneq : ¬(A = A'.1 ∧ B = B'.1) := fun hAB ↦ h ⟨hAB.1 ▸ hA'sub, hAB.2 ▸ hB'sub⟩
      have hprod : majoranaMonomial m B'.1 * majoranaMonomial m A'.1 ∈ localCARAlgebra m e :=
        Subalgebra.mul_mem _ (majoranaMonomial_mem_localCARAlgebra m hB'sub)
          (majoranaMonomial_mem_localCARAlgebra m hA'sub)
      rw [(hite_zero _ hprod).1, (hite_zero _ hprod).2]
      simp [hneq]

/-- The $\ell^1$ norm of the local Hamiltonian and Kossakowski coefficients is bounded by the
$\ell^1$ norm of the Majorana $\chi$-coefficients. -/
theorem sum_ham_add_kossakowski_le_sum_chi {m : ℕ} {e : Finset (Fin m)}
    (t : LocalFermionicGKSLTerm m e) :
    ∑ A ∈ kossakowskiIndexSet m e 0, ‖hamiltonianMajoranaCoeff m t.hamiltonian A‖ +
      ∑ p : ZMod 2,
        ∑ A : {A // A ∈ kossakowskiIndexSet m e p},
          ∑ B : {B // B ∈ kossakowskiIndexSet m e p},
            ‖t.kossakowski p A B‖ ≤
      ∑ A : Finset (Fin (2 * m)), ∑ B : Finset (Fin (2 * m)),
        ‖majoranaChiCoeff m t.toLinearMap A B‖ := by
  let Spos : Finset (Finset (Fin (2 * m)) × Finset (Fin (2 * m))) :=
    (Finset.univ.erase ∅) ×ˢ (Finset.univ.erase ∅)
  let Sleft := (kossakowskiIndexSet m e 0).image fun A ↦ (A, (∅ : Finset (Fin (2 * m))))
  let Sright := (kossakowskiIndexSet m e 0).image fun A ↦ ((∅ : Finset (Fin (2 * m))), A)
  have hpos :
      (∑ p : ZMod 2, ∑ A : {A // A ∈ kossakowskiIndexSet m e p},
        ∑ B : {B // B ∈ kossakowskiIndexSet m e p}, ‖t.kossakowski p A B‖) =
      ∑ q ∈ Spos, ‖majoranaChiCoeff m t.toLinearMap q.1 q.2‖ := by
    rw [sum_kossakowski_eq_sum_ext t (fun _ _ c ↦ ‖c‖) (fun _ _ ↦ norm_zero), Finset.sum_product]
    refine Finset.sum_congr rfl fun A hA ↦ Finset.sum_congr rfl fun B hB ↦ ?_
    rw [t.toLinearMap_eq_fermionicGKSLGenerator,
      majoranaChiCoeff_fermionicGKSLGenerator_of_ne_empty m t.hamiltonian t.kossakowskiExt
        (Finset.mem_erase.mp hA).1 (Finset.mem_erase.mp hB).1]
  have hham :
      ∑ A ∈ kossakowskiIndexSet m e 0, ‖hamiltonianMajoranaCoeff m t.hamiltonian A‖ ≤
        ∑ q ∈ Sleft, ‖majoranaChiCoeff m t.toLinearMap q.1 q.2‖ +
          ∑ q ∈ Sright, ‖majoranaChiCoeff m t.toLinearMap q.1 q.2‖ := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ congrArg Prod.fst h),
      Finset.sum_image (fun _ _ _ _ h ↦ congrArg Prod.snd h), ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun A hA ↦ ?_
    have hAne := ((mem_kossakowskiIndexSet_iff m e 0 A).mp hA).2.1
    rw [hamiltonianMajoranaCoeff_eq_chi_sub m t.hamiltonian t.kossakowskiExt hAne,
      ← t.toLinearMap_eq_fermionicGKSLGenerator, norm_mul, norm_div, Complex.norm_I]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    have htri := norm_sub_le (majoranaChiCoeff m t.toLinearMap A ∅)
      (majoranaChiCoeff m t.toLinearMap ∅ A)
    linarith [norm_nonneg (majoranaChiCoeff m t.toLinearMap A ∅),
      norm_nonneg (majoranaChiCoeff m t.toLinearMap ∅ A)]
  have hd_lr : Disjoint Sleft Sright := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    rcases Finset.mem_image.mp hq1 with ⟨A₁, hA₁, rfl⟩
    rcases Finset.mem_image.mp hq2 with ⟨A₂, _, hEq⟩
    exact ((mem_kossakowskiIndexSet_iff m e 0 A₁).mp hA₁).2.1 (congrArg Prod.fst hEq).symm
  have hd_p_lr : Disjoint Spos (Sleft ∪ Sright) := by
    rw [Finset.disjoint_left]
    intro q hqp hqlr
    rcases Finset.mem_union.mp hqlr with hql | hqr
    · rcases Finset.mem_image.mp hql with ⟨_, _, rfl⟩
      exact (Finset.mem_erase.mp (Finset.mem_product.mp hqp).2).1 rfl
    · rcases Finset.mem_image.mp hqr with ⟨_, _, rfl⟩
      exact (Finset.mem_erase.mp (Finset.mem_product.mp hqp).1).1 rfl
  calc
    ∑ A ∈ kossakowskiIndexSet m e 0, ‖hamiltonianMajoranaCoeff m t.hamiltonian A‖ +
        ∑ p : ZMod 2, ∑ A : {A // A ∈ kossakowskiIndexSet m e p},
          ∑ B : {B // B ∈ kossakowskiIndexSet m e p}, ‖t.kossakowski p A B‖
        ≤ ∑ q ∈ Spos ∪ (Sleft ∪ Sright), ‖majoranaChiCoeff m t.toLinearMap q.1 q.2‖ := by
          rw [Finset.sum_union hd_p_lr, Finset.sum_union hd_lr]; linarith [hham, hpos]
    _ ≤ ∑ q : Finset (Fin (2 * m)) × Finset (Fin (2 * m)),
          ‖majoranaChiCoeff m t.toLinearMap q.1 q.2‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ norm_nonneg _
    _ = ∑ A : Finset (Fin (2 * m)), ∑ B : Finset (Fin (2 * m)),
          ‖majoranaChiCoeff m t.toLinearMap A B‖ := Fintype.sum_prod_type _

/-- Canonical local coefficient bound on a region $e$: the combined $\ell^1$ norm of Hamiltonian,
Kossakowski, and Majorana $\chi$-coefficients is at most
$2 \cdot 4^{|e|} \|\mathcal{L}_e^\dagger\|_{2 \to 2}$. -/
theorem sum_coeff_norm_le_hsOpNorm {m : ℕ} {e : Finset (Fin m)}
    (t : LocalFermionicGKSLTerm m e) :
    ∑ A ∈ kossakowskiIndexSet m e 0, ‖hamiltonianMajoranaCoeff m t.hamiltonian A‖ +
      ∑ p : ZMod 2,
        ∑ A : {A // A ∈ kossakowskiIndexSet m e p},
          ∑ B : {B // B ∈ kossakowskiIndexSet m e p},
            ‖t.kossakowski p A B‖ +
      ∑ A : Finset (Fin (2 * m)), ∑ B : Finset (Fin (2 * m)),
        ‖majoranaChiCoeff m t.toLinearMap A B‖ ≤
      (2 * 4 ^ e.card : ℝ) *
        PaperLib.QuantumChannel.hsOpNorm (PaperLib.QuantumChannel.hsAdjoint t.toLinearMap) := by
  have h1 := t.sum_ham_add_kossakowski_le_sum_chi
  have h2 := sum_norm_majoranaChiCoeff_le_of_modeSupport m e t.toLinearMap
    fun A B hnot ↦ t.majoranaChiCoeff_eq_zero_of_not_subset hnot
  linarith

/-- Monotone $k$-local form of the canonical local coefficient bound for $|e| \le k$: the combined
$\ell^1$ coefficient norm is at most $2 \cdot 4^k \|\mathcal{L}_e^\dagger\|_{2 \to 2}$,
independent of the ambient mode count $m$. -/
theorem sum_coeff_norm_le_of_card_le {m k : ℕ} {e : Finset (Fin m)} (he : e.card ≤ k)
    (t : LocalFermionicGKSLTerm m e) :
    ∑ A ∈ kossakowskiIndexSet m e 0, ‖hamiltonianMajoranaCoeff m t.hamiltonian A‖ +
      ∑ p : ZMod 2,
        ∑ A : {A // A ∈ kossakowskiIndexSet m e p},
          ∑ B : {B // B ∈ kossakowskiIndexSet m e p},
            ‖t.kossakowski p A B‖ +
      ∑ A : Finset (Fin (2 * m)), ∑ B : Finset (Fin (2 * m)),
        ‖majoranaChiCoeff m t.toLinearMap A B‖ ≤
      (2 * 4 ^ k : ℝ) *
        PaperLib.QuantumChannel.hsOpNorm (PaperLib.QuantumChannel.hsAdjoint t.toLinearMap) := by
  refine (t.sum_coeff_norm_le_hsOpNorm).trans ?_
  have hpow : (4 : ℝ) ^ e.card ≤ (4 : ℝ) ^ k :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) he
  nlinarith [PaperLib.QuantumChannel.hsOpNorm_nonneg
    (PaperLib.QuantumChannel.hsAdjoint t.toLinearMap)]

end LocalFermionicGKSLTerm

end LocalTerms

/-! ### Section 4: Local Decomposition, GKSL Cone, and Weighted Interaction Strength -/

section LocalDecomposition

/-- The finset of all mode regions $e \subseteq \{0, \dots, m - 1\}$ with $|e| \le k$. -/
def localModeRegions (m k : ℕ) : Finset (Finset (Fin m)) :=
  Finset.univ.filter fun e ↦ e.card ≤ k

/-- Unfolding identity for `localModeRegions`. -/
theorem localModeRegions_def (m k : ℕ) :
    localModeRegions m k = Finset.univ.filter fun e ↦ e.card ≤ k := by
  rfl

/-- Membership characterization for `localModeRegions`. -/
@[simp]
theorem mem_localModeRegions_iff (m k : ℕ) (e : Finset (Fin m)) :
    e ∈ localModeRegions m k ↔ e.card ≤ k := by
  simp [localModeRegions_def]

/-- A $k$-local fermionic GKSL decomposition assigning a `LocalFermionicGKSLTerm` to every mode
region $e$ of size at most $k$. -/
structure LocalFermionicGKSLDecomp (m k : ℕ) where
  /-- Local parity-covariant GKSL term on each mode region $e$ with $|e| \le k$. -/
  term : (e : Finset (Fin m)) → e.card ≤ k → LocalFermionicGKSLTerm m e

namespace LocalFermionicGKSLDecomp

/-- The total superoperator $\mathcal{L} = \sum_{|e| \le k} \mathcal{L}_e$. -/
noncomputable def totalGenerator {m k : ℕ} (w : LocalFermionicGKSLDecomp m k) :
    FockOp m →ₗ[ℂ] FockOp m :=
  ∑ e ∈ localModeRegions m k, if h : e.card ≤ k then (w.term e h).toLinearMap else 0

/-- Unfolding identity for `LocalFermionicGKSLDecomp.totalGenerator`. -/
theorem totalGenerator_def {m k : ℕ} (w : LocalFermionicGKSLDecomp m k) :
    w.totalGenerator =
      ∑ e ∈ localModeRegions m k, if h : e.card ≤ k then (w.term e h).toLinearMap else 0 := by
  rfl

/-- The aggregated global Hamiltonian $H = \sum_{|e| \le k} H_e$. -/
def globalHamiltonian {m k : ℕ} (w : LocalFermionicGKSLDecomp m k) : FockOp m :=
  ∑ e ∈ localModeRegions m k, if h : e.card ≤ k then (w.term e h).hamiltonian else 0

/-- Unfolding identity for `LocalFermionicGKSLDecomp.globalHamiltonian`. -/
theorem globalHamiltonian_def {m k : ℕ} (w : LocalFermionicGKSLDecomp m k) :
    w.globalHamiltonian =
      ∑ e ∈ localModeRegions m k, if h : e.card ≤ k then (w.term e h).hamiltonian else 0 := by
  rfl

/-- The aggregated global Hamiltonian is parity-even. -/
theorem globalHamiltonian_even {m k : ℕ} (w : LocalFermionicGKSLDecomp m k) :
    IsEvenFockOp m w.globalHamiltonian := by
  rw [isEvenFockOp_iff, globalHamiltonian_def, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hcard := (mem_localModeRegions_iff m k e).mp he
  simp only [hcard, ↓reduceDIte]
  exact (isEvenFockOp_iff m _).mp (w.term e hcard).hamiltonian_even

/-- The aggregated global Hamiltonian is Hermitian. -/
theorem globalHamiltonian_hermitian {m k : ℕ} (w : LocalFermionicGKSLDecomp m k) :
    w.globalHamiltonian.IsHermitian := by
  rw [globalHamiltonian_def]
  change (∑ e ∈ localModeRegions m k,
    if h : e.card ≤ k then (w.term e h).hamiltonian else 0)ᴴ = _
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hcard := (mem_localModeRegions_iff m k e).mp he
  simp only [hcard, ↓reduceDIte]
  exact (w.term e hcard).hamiltonian_hermitian.eq

/-- The aggregated global Hamiltonian is traceless. -/
theorem globalHamiltonian_trace {m k : ℕ} (w : LocalFermionicGKSLDecomp m k) :
    w.globalHamiltonian.trace = 0 := by
  rw [globalHamiltonian_def, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  have hcard := (mem_localModeRegions_iff m k e).mp he
  simp only [hcard, ↓reduceDIte]
  exact (w.term e hcard).hamiltonian_trace

/-- The aggregated global Kossakowski entry $G_{A, B} = \sum_{|e| \le k} K^{(e)}_{A, B}$. -/
def globalKossakowski {m k : ℕ} (w : LocalFermionicGKSLDecomp m k)
    (A B : Finset (Fin (2 * m))) : ℂ :=
  ∑ e ∈ localModeRegions m k, if h : e.card ≤ k then (w.term e h).kossakowskiExt A B else 0

/-- Unfolding identity for `LocalFermionicGKSLDecomp.globalKossakowski`. -/
theorem globalKossakowski_def {m k : ℕ} (w : LocalFermionicGKSLDecomp m k)
    (A B : Finset (Fin (2 * m))) :
    w.globalKossakowski A B =
      ∑ e ∈ localModeRegions m k,
        if h : e.card ≤ k then (w.term e h).kossakowskiExt A B else 0 := by
  rfl

/-- Node interaction strength at mode $u$:
$\sum_{e \ni u,\; |e| \le k} \|\mathcal{L}_e^\dagger\|_{2 \to 2}$. -/
noncomputable def nodeInteractionStrength {m k : ℕ} (w : LocalFermionicGKSLDecomp m k)
    (u : Fin m) : ℝ :=
  ∑ e ∈ (localModeRegions m k).filter (fun e ↦ u ∈ e),
    if h : e.card ≤ k then
      PaperLib.QuantumChannel.hsOpNorm (PaperLib.QuantumChannel.hsAdjoint (w.term e h).toLinearMap)
    else 0

/-- Unfolding identity for `LocalFermionicGKSLDecomp.nodeInteractionStrength`. -/
theorem nodeInteractionStrength_def {m k : ℕ} (w : LocalFermionicGKSLDecomp m k)
    (u : Fin m) :
    w.nodeInteractionStrength u =
      ∑ e ∈ (localModeRegions m k).filter (fun e ↦ u ∈ e),
        if h : e.card ≤ k then
          PaperLib.QuantumChannel.hsOpNorm
            (PaperLib.QuantumChannel.hsAdjoint (w.term e h).toLinearMap)
        else 0 := by
  rfl

/-- Weighted interaction strength $\alpha(\{\mathcal{L}_e\}) = \max_{u \in [m]}
\sum_{e \ni u} \|\mathcal{L}_e^\dagger\|_{2 \to 2}$ (equal to $0$ when $m = 0$). -/
noncomputable def weightedInteractionStrength {m k : ℕ}
    (w : LocalFermionicGKSLDecomp m k) : ℝ :=
  if h : (Finset.univ : Finset (Fin m)).Nonempty then
    Finset.univ.sup' h fun u ↦ w.nodeInteractionStrength u
  else 0

/-- Unfolding identity for `LocalFermionicGKSLDecomp.weightedInteractionStrength`. -/
theorem weightedInteractionStrength_def {m k : ℕ} (w : LocalFermionicGKSLDecomp m k) :
    w.weightedInteractionStrength =
      if h : (Finset.univ : Finset (Fin m)).Nonempty then
        Finset.univ.sup' h fun u ↦ w.nodeInteractionStrength u
      else 0 := by
  rfl

private lemma hamiltonianGenerator_sum {ι : Type*} (m : ℕ) (s : Finset ι)
    (H : ι → FockOp m) :
    hamiltonianGenerator m (∑ i ∈ s, H i) = ∑ i ∈ s, hamiltonianGenerator m (H i) := by
  ext X μ ν
  have hX : hamiltonianGenerator m (∑ i ∈ s, H i) X =
      (∑ i ∈ s, hamiltonianGenerator m (H i)) X := by
    simp only [hamiltonianGenerator_apply, LinearMap.sum_apply, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.smul_sum]
  exact congrArg (fun Y : FockOp m ↦ Y μ ν) hX

/-- The total generator equals the global fermionic GKSL generator built from
`w.globalHamiltonian` and `w.globalKossakowski`. -/
theorem totalGenerator_eq_fermionicGKSLGenerator {m k : ℕ}
    (w : LocalFermionicGKSLDecomp m k) :
    w.totalGenerator = fermionicGKSLGenerator m w.globalHamiltonian w.globalKossakowski := by
  rw [totalGenerator_def, fermionicGKSLGenerator_def, globalHamiltonian_def,
    hamiltonianGenerator_sum]
  have hsplit :
      (∑ e ∈ localModeRegions m k, if h : e.card ≤ k then (w.term e h).toLinearMap else 0) =
      (∑ e ∈ localModeRegions m k,
          hamiltonianGenerator m (if h : e.card ≤ k then (w.term e h).hamiltonian else 0)) +
      (∑ e ∈ localModeRegions m k,
          ∑ A ∈ Finset.univ.erase ∅, ∑ B ∈ Finset.univ.erase ∅,
            (if h : e.card ≤ k then (w.term e h).kossakowskiExt A B else 0) •
              majoranaDissipatorAtom m A B) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hcard := (mem_localModeRegions_iff m k e).mp he
    simp only [hcard, ↓reduceDIte]
    rw [(w.term e hcard).toLinearMap_eq_fermionicGKSLGenerator, fermionicGKSLGenerator_def]
  rw [hsplit]
  congr 1
  simp_rw [globalKossakowski_def, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- The aggregated Kossakowski entry $G_{A, B}$ sums only over regions
$e \supseteq \mathrm{supp}_{\mathrm{f}}(A, B)$ with $|e| \le k$. -/
theorem globalKossakowski_eq_sum_superset {m k : ℕ} (w : LocalFermionicGKSLDecomp m k)
    (A B : Finset (Fin (2 * m))) :
    w.globalKossakowski A B =
      ∑ e ∈ (localModeRegions m k).filter (fun e ↦ fermionicSupportPair A B ⊆ e),
        if h : e.card ≤ k then (w.term e h).kossakowskiExt A B else 0 := by
  rw [globalKossakowski_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hcard := (mem_localModeRegions_iff m k e).mp he
  simp only [hcard, ↓reduceDIte]
  split_ifs with hsub
  · rfl
  · refine (w.term e hcard).kossakowskiExt_eq_zero_of_not_subset ?_
    rwa [← fermionicSupportPair_subset_iff]

/-- Locality vanishing: $G_{A, B} = 0$ whenever $|\mathrm{supp}_{\mathrm{f}}(A, B)| > k$. -/
theorem globalKossakowski_eq_zero_of_card_gt {m k : ℕ} (w : LocalFermionicGKSLDecomp m k)
    {A B : Finset (Fin (2 * m))} (hgt : k < (fermionicSupportPair A B).card) :
    w.globalKossakowski A B = 0 := by
  rw [w.globalKossakowski_eq_sum_superset]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  have hmem := Finset.mem_filter.mp he
  have hcard := (mem_localModeRegions_iff m k e).mp hmem.1
  have hle := Finset.card_le_card hmem.2
  omega

/-- Parity vanishing: $G_{A, B} = 0$ whenever $\pi(A) \neq \pi(B)$. -/
theorem globalKossakowski_eq_zero_of_parity_ne {m k : ℕ} (w : LocalFermionicGKSLDecomp m k)
    {A B : Finset (Fin (2 * m))} (h : majoranaParity A ≠ majoranaParity B) :
    w.globalKossakowski A B = 0 := by
  rw [globalKossakowski_def]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  have hcard := (mem_localModeRegions_iff m k e).mp he
  simp only [hcard, ↓reduceDIte]
  exact (w.term e hcard).kossakowskiExt_eq_zero_of_parity_ne h

/-- The aggregated Kossakowski matrix vanishes when the first subset is empty. -/
theorem globalKossakowski_eq_zero_of_empty_left {m k : ℕ} (w : LocalFermionicGKSLDecomp m k)
    (B : Finset (Fin (2 * m))) : w.globalKossakowski ∅ B = 0 := by
  rw [globalKossakowski_def]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  have hcard := (mem_localModeRegions_iff m k e).mp he
  simp only [hcard, ↓reduceDIte]
  exact (w.term e hcard).kossakowskiExt_eq_zero_of_empty_left B

/-- The aggregated Kossakowski matrix vanishes when the second subset is empty. -/
theorem globalKossakowski_eq_zero_of_empty_right {m k : ℕ} (w : LocalFermionicGKSLDecomp m k)
    (A : Finset (Fin (2 * m))) : w.globalKossakowski A ∅ = 0 := by
  rw [globalKossakowski_def]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  have hcard := (mem_localModeRegions_iff m k e).mp he
  simp only [hcard, ↓reduceDIte]
  exact (w.term e hcard).kossakowskiExt_eq_zero_of_empty_right A

/-- Every total generator of a local fermionic GKSL decomposition is parity-covariant. -/
theorem isParityCovariant {m k : ℕ} (w : LocalFermionicGKSLDecomp m k) :
    IsParityCovariant m w.totalGenerator := by
  rw [totalGenerator_def]
  refine isParityCovariant_sum (localModeRegions m k) _ fun e he ↦ ?_
  have hcard := (mem_localModeRegions_iff m k e).mp he
  simp only [hcard, ↓reduceDIte]
  exact (w.term e hcard).isParityCovariant

/-- Every total generator of a local fermionic GKSL decomposition is Hermiticity-preserving. -/
theorem isHermitianPreserving {m k : ℕ} (w : LocalFermionicGKSLDecomp m k) :
    PaperLib.QuantumChannel.IsHermitianPreserving w.totalGenerator := by
  rw [totalGenerator_def]
  refine PaperLib.QuantumChannel.isHermitianPreserving_sum (localModeRegions m k) _ fun e he ↦ ?_
  have hcard := (mem_localModeRegions_iff m k e).mp he
  simp only [hcard, ↓reduceDIte]
  exact (w.term e hcard).isHermitianPreserving

/-- Every total generator of a local fermionic GKSL decomposition is traceless on every input. -/
theorem trace_totalGenerator {m k : ℕ} (w : LocalFermionicGKSLDecomp m k) (ρ : FockOp m) :
    (w.totalGenerator ρ).trace = 0 := by
  rw [w.totalGenerator_eq_fermionicGKSLGenerator]
  exact trace_fermionicGKSLGenerator m w.globalHamiltonian w.globalKossakowski ρ

/-- Every non-identity $\chi$-coefficient of a $k$-local fermionic GKSL generator outside the
punctured index set $\mathcal{I}_k^\chi$ vanishes. -/
theorem majoranaChiCoeff_eq_zero_of_not_mem_punctured {m k : ℕ}
    (w : LocalFermionicGKSLDecomp m k) {A B : Finset (Fin (2 * m))}
    (hne : (A, B) ≠ (∅, ∅)) (hnot : (A, B) ∉ puncturedChiIndexSet m k) :
    majoranaChiCoeff m w.totalGenerator A B = 0 := by
  by_cases hpar : majoranaParity A = majoranaParity B
  · have hpos : 1 ≤ (fermionicSupportPair A B).card := by
      refine Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ ?_)
      have hAB := fermionicSupportPair_eq_empty_iff.mp hemp
      exact hne (Prod.ext hAB.1 hAB.2)
    have hgt : k < (fermionicSupportPair A B).card := by
      by_contra hle
      push Not at hle
      exact hnot ((mem_puncturedChiIndexSet_iff m k (A, B)).mpr ⟨hpar, hpos, hle⟩)
    rw [totalGenerator_def, majoranaChiCoeff_sum]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    have hcard := (mem_localModeRegions_iff m k e).mp he
    simp only [hcard, ↓reduceDIte]
    refine (w.term e hcard).majoranaChiCoeff_eq_zero_of_not_subset ?_
    rw [← fermionicSupportPair_subset_iff]
    intro hsub
    have hle := Finset.card_le_card hsub
    omega
  · exact (isParityCovariant_iff_majoranaChiCoeff m w.totalGenerator).mp
      w.isParityCovariant A B hpar

/-- Every node interaction strength is nonnegative. -/
theorem nodeInteractionStrength_nonneg {m k : ℕ} (w : LocalFermionicGKSLDecomp m k)
    (u : Fin m) : 0 ≤ w.nodeInteractionStrength u := by
  rw [nodeInteractionStrength_def]
  refine Finset.sum_nonneg fun e _ ↦ ?_
  split_ifs
  · exact PaperLib.QuantumChannel.hsOpNorm_nonneg _
  · exact le_rfl

/-- The weighted interaction strength is nonnegative. -/
theorem weightedInteractionStrength_nonneg {m k : ℕ} (w : LocalFermionicGKSLDecomp m k) :
    0 ≤ w.weightedInteractionStrength := by
  rw [weightedInteractionStrength_def]
  split_ifs with h
  · rcases h with ⟨u, hu⟩
    exact (w.nodeInteractionStrength_nonneg u).trans
      (Finset.le_sup' (fun v ↦ w.nodeInteractionStrength v) hu)
  · exact le_rfl

/-- Each node's interaction strength is bounded above by the weighted interaction strength. -/
theorem nodeInteractionStrength_le_weightedInteractionStrength {m k : ℕ}
    (w : LocalFermionicGKSLDecomp m k) (u : Fin m) :
    w.nodeInteractionStrength u ≤ w.weightedInteractionStrength := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨u, Finset.mem_univ u⟩
  rw [weightedInteractionStrength_def]
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (fun v ↦ w.nodeInteractionStrength v) (Finset.mem_univ u)

/-- Characterization of upper bounds on the weighted interaction strength for $C \ge 0$. -/
theorem weightedInteractionStrength_le_iff {m k : ℕ} (w : LocalFermionicGKSLDecomp m k)
    {C : ℝ} (hC : 0 ≤ C) :
    w.weightedInteractionStrength ≤ C ↔ ∀ u : Fin m, w.nodeInteractionStrength u ≤ C := by
  rw [weightedInteractionStrength_def]
  split_ifs with h
  · rw [Finset.sup'_le_iff]; simp
  · exact ⟨fun _ u ↦ (h ⟨u, Finset.mem_univ u⟩).elim, fun _ ↦ hC⟩

end LocalFermionicGKSLDecomp

/-- The $k$-local parity-covariant fermionic Lindbladian cone $\mathfrak{L}_k$. -/
def IsLocalFermionicLindbladian (m k : ℕ) (L : FockOp m →ₗ[ℂ] FockOp m) : Prop :=
  ∃ w : LocalFermionicGKSLDecomp m k, w.totalGenerator = L

/-- Unfolding identity for `IsLocalFermionicLindbladian`. -/
theorem isLocalFermionicLindbladian_def (m k : ℕ) (L : FockOp m →ₗ[ℂ] FockOp m) :
    IsLocalFermionicLindbladian m k L =
      (∃ w : LocalFermionicGKSLDecomp m k, w.totalGenerator = L) := by
  rfl

/-- Equivalence characterization for `IsLocalFermionicLindbladian`. -/
theorem isLocalFermionicLindbladian_iff (m k : ℕ) (L : FockOp m →ₗ[ℂ] FockOp m) :
    IsLocalFermionicLindbladian m k L ↔
      ∃ w : LocalFermionicGKSLDecomp m k, w.totalGenerator = L :=
  Iff.rfl

end LocalDecomposition

/-! ### Section 5: Non-Vacuity Witness -/

section NonVacuityWitness

private def zeroLocalTerm (m : ℕ) (e : Finset (Fin m)) : LocalFermionicGKSLTerm m e where
  hamiltonian := 0
  hamiltonian_even := by rw [isEvenFockOp_iff]; simp
  hamiltonian_hermitian := Matrix.isHermitian_zero
  hamiltonian_trace := Matrix.trace_zero _ _
  hamiltonian_support := Subalgebra.zero_mem _
  kossakowski := fun _ ↦ 0
  kossakowski_posSemidef := fun _ ↦ Matrix.PosSemidef.zero

private lemma zeroLocalTerm_toLinearMap (m : ℕ) (e : Finset (Fin m)) :
    (zeroLocalTerm m e).toLinearMap = 0 := by
  ext X μ ν
  have hX : (zeroLocalTerm m e).toLinearMap X = 0 := by
    simp [LocalFermionicGKSLTerm.toLinearMap_def, zeroLocalTerm]
  exact congrArg (fun Y : FockOp m ↦ Y μ ν) hX

private def twoModeWitnessTerm : LocalFermionicGKSLTerm 2 (Finset.univ : Finset (Fin 2)) where
  hamiltonian := majoranaMonomial 2 ({0, 1} : Finset (Fin 4))
  hamiltonian_even := by
    rw [isEvenFockOp_majoranaMonomial_iff, majoranaParity_def]; decide
  hamiltonian_hermitian := majoranaMonomial_isHermitian 2 {0, 1}
  hamiltonian_trace := by rw [trace_majoranaMonomial]; simp
  hamiltonian_support := by rw [localCARAlgebra_univ]; trivial
  kossakowski := fun p ↦
    Matrix.diagonal fun A ↦
      if A.1 = (if p = 0 then ({0, 1} : Finset (Fin 4)) else {0}) then (1 : ℂ) else 0
  kossakowski_posSemidef := fun p ↦ Matrix.PosSemidef.diagonal fun A ↦ by
    split_ifs <;> norm_num

/-- Non-vacuity witness: there exists a nontrivial $2$-mode, $2$-local parity-covariant fermionic
Lindbladian decomposition with nonzero total generator and strictly positive weighted interaction
strength. -/
theorem exists_nontrivial_localFermionicLindbladian :
    ∃ (w : LocalFermionicGKSLDecomp 2 2),
      w.totalGenerator ≠ 0 ∧
      0 < w.weightedInteractionStrength ∧
      IsLocalFermionicLindbladian 2 2 w.totalGenerator := by
  classical
  let w : LocalFermionicGKSLDecomp 2 2 :=
    { term := fun e _ ↦
        if h : e = Finset.univ then h ▸ twoModeWitnessTerm else zeroLocalTerm 2 e }
  have hterm_univ : w.term Finset.univ (by decide) = twoModeWitnessTerm := by simp [w]
  have htot : w.totalGenerator = twoModeWitnessTerm.toLinearMap := by
    rw [LocalFermionicGKSLDecomp.totalGenerator_def,
      Finset.sum_eq_single (Finset.univ : Finset (Fin 2))]
    · have hcard : (Finset.univ : Finset (Fin 2)).card ≤ 2 := by decide
      simp only [hcard, ↓reduceDIte, hterm_univ]
    · intro e _ hene
      split_ifs with hcard
      · have hw : w.term e hcard = zeroLocalTerm 2 e := by simp [w, hene]
        rw [hw, zeroLocalTerm_toLinearMap]
      · rfl
    · intro hnot
      exact absurd ((mem_localModeRegions_iff 2 2 Finset.univ).mpr (by decide)) hnot
  have hchi : majoranaChiCoeff 2 w.totalGenerator ({0} : Finset (Fin 4)) {0} = 1 := by
    rw [htot, twoModeWitnessTerm.toLinearMap_eq_fermionicGKSLGenerator,
      majoranaChiCoeff_fermionicGKSLGenerator_of_ne_empty 2 _ _ (by simp) (by simp)]
    have hmem : ({0} : Finset (Fin 4)) ∈ kossakowskiIndexSet 2 Finset.univ 1 := by
      rw [mem_kossakowskiIndexSet_iff, majoranaLabelSet_univ]
      exact ⟨Finset.subset_univ _, by simp, majoranaParity_singleton 0⟩
    rw [twoModeWitnessTerm.kossakowskiExt_of_mem hmem hmem]
    simp [twoModeWitnessTerm]
  have hne : w.totalGenerator ≠ 0 := fun h0 ↦ by
    rw [h0, majoranaChiCoeff_zero] at hchi; exact zero_ne_one hchi
  have hnorm_pos :
      0 < PaperLib.QuantumChannel.hsOpNorm
        (PaperLib.QuantumChannel.hsAdjoint twoModeWitnessTerm.toLinearMap) := by
    rw [PaperLib.QuantumChannel.hsOpNorm_hsAdjoint]
    refine lt_of_le_of_ne (PaperLib.QuantumChannel.hsOpNorm_nonneg _) fun h0 ↦ ?_
    exact hne (htot.trans ((PaperLib.QuantumChannel.hsOpNorm_eq_zero_iff _).mp h0.symm))
  have hstrength : 0 < w.weightedInteractionStrength := by
    have hnode :
        PaperLib.QuantumChannel.hsOpNorm
          (PaperLib.QuantumChannel.hsAdjoint twoModeWitnessTerm.toLinearMap) ≤
          w.nodeInteractionStrength 0 := by
      rw [LocalFermionicGKSLDecomp.nodeInteractionStrength_def]
      have hmem : (Finset.univ : Finset (Fin 2)) ∈
          (localModeRegions 2 2).filter (fun e ↦ (0 : Fin 2) ∈ e) := by
        rw [Finset.mem_filter, mem_localModeRegions_iff]; exact ⟨by decide, Finset.mem_univ 0⟩
      have hle := Finset.single_le_sum
        (f := fun e ↦ if h : e.card ≤ 2 then
          PaperLib.QuantumChannel.hsOpNorm
            (PaperLib.QuantumChannel.hsAdjoint (w.term e h).toLinearMap)
          else 0)
        (fun e _ ↦ by
          split_ifs
          · exact PaperLib.QuantumChannel.hsOpNorm_nonneg _
          · exact le_rfl) hmem
      have hcard : (Finset.univ : Finset (Fin 2)).card ≤ 2 := by decide
      simpa only [hcard, ↓reduceDIte, hterm_univ] using hle
    exact hnorm_pos.trans_le
      (hnode.trans (w.nodeInteractionStrength_le_weightedInteractionStrength 0))
  exact ⟨w, hne, hstrength, ⟨w, rfl⟩⟩

end NonVacuityWitness

end QuantumInformation
