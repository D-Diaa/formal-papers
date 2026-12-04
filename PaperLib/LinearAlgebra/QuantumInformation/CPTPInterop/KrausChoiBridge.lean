module

public import PaperLib.LinearAlgebra.QuantumInformation.KrausChannel
public import PaperLib.LinearAlgebra.QuantumInformation.BlockEncoding
public import PaperLib.Analysis.OperatorIdeal.BipartitePartialTrace
public import PaperLib.LinearAlgebra.QuantumInformation.QuantumChannel.Defs
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels

import TauCeti.Analysis.InnerProductSpace.Polar.Finite
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Kraus–Choi–Stinespring CPTP Equivalence, Kraus Rank, Unitary Freedom, and Partial-Trace Bridges

This module establishes the finite-dimensional cross-stack interoperability bridges for quantum
channels under standard Lean axioms, unifying:
1. **Superoperator complete positivity, trace preservation, and Choi–Jamiołkowski matrices** across
   `QuantumChannel` and `Matrix`: `choiMatrix_posSemidef_iff_completelyPositive`,
   `krausChannel_iff_choiPosSemidef_partialTraceOne`, `choiMatrix_krausChannel`, and
   `isCPTP_iff_isQuantumChannel`.
2. **Minimal Kraus rank and unitary freedom**: `rank_choiMatrix_le_card_kraus`,
   `exists_minimal_kraus_card_eq_rank_choiMatrix`, and `krausChannel_eq_iff_exists_unitary`.
3. **Stinespring isometric dilations and the four-way CPTP equivalence**: `stinespringChannel`,
   `stinespringKrausEquiv`, `stinespringDilation_equiv_krausChannel`, and `cptp_four_way_tfae`.
4. **Heisenberg-dual complete positivity and unitality**: `adjointMap_involutive`,
   `adjointMap_krausChannel`, `heisenbergDual_unital_iff_tracePreserving`, and
   `isCPTP_iff_heisenbergDual_cp_unital`.
5. **Hilbert-space `QuantumInformation`, `IsUnitaryBlockEncoding`, and `HilbertTensor` bridges**:
   `toMatrix_krausApply`, `isTracePreservingKraus_iff_sum_toMatrix_eq_one`,
   `isDensityOperator_iff_toMatrix_isDensityMatrix`, `blockEncoding_stinespringIsometry`,
   `topLeftBlock_blockEncoding_conj`, and `toMatrix_partialTraceRightCLM_rankOne_tmul`.

## Main declarations

- `PaperLib.LinearAlgebra.QuantumInformation.CPTPInterop`:
  - `choiMatrix_posSemidef_iff_completelyPositive`
  - `krausChannel_iff_choiPosSemidef_partialTraceOne`
  - `rank_choiMatrix_le_card_kraus`
  - `exists_minimal_kraus_card_eq_rank_choiMatrix`
- `PaperLib.LinearAlgebra.QuantumInformation.CPTPInterop.krausChannel_eq_iff_exists_unitary`
- `PaperLib.LinearAlgebra.QuantumInformation.CPTPInterop.stinespringChannel`
- `PaperLib.LinearAlgebra.QuantumInformation.CPTPInterop.stinespringKrausEquiv`
- `PaperLib.LinearAlgebra.QuantumInformation.CPTPInterop.stinespringDilation_equiv_krausChannel`
- `PaperLib.LinearAlgebra.QuantumInformation.CPTPInterop.cptp_four_way_tfae`
- `PaperLib.LinearAlgebra.QuantumInformation.CPTPInterop.heisenbergDual_unital_iff_tracePreserving`
- `PaperLib.LinearAlgebra.QuantumInformation.CPTPInterop.isCPTP_iff_heisenbergDual_cp_unital`
- `PaperLib.LinearAlgebra.QuantumInformation.CPTPInterop.toMatrix_krausApply`
- `PaperLib.LinearAlgebra.QuantumInformation.CPTPInterop.topLeftBlock_blockEncoding_conj`
- `PaperLib.LinearAlgebra.QuantumInformation.CPTPInterop.toMatrix_partialTraceRightCLM_rankOne_tmul`

## References

- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press (2018),
  isbn:978-1-107-18056-7.
- M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, Cambridge
  University Press (2010), isbn:978-1-107-00217-3.
- M.-D. Choi, *Completely positive linear maps on complex matrices*, Linear Algebra Appl. **10**
  (1975), 285–290, doi:10.1016/0024-3795(75)90075-0.
- W. F. Stinespring, *Positive functions on $C^*$-algebras*, Proc. Amer. Math. Soc. **6** (1955),
  211–216, doi:10.1090/s0002-9939-1955-0069403-4.
- K. Kraus, *General state changes in quantum theory*, Ann. Physics **64** (1971), 311–335,
  doi:10.1016/0003-4916(71)90108-4.
-/

public section

noncomputable section

open QuantumInformation
open scoped ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder

namespace PaperLib.LinearAlgebra.QuantumInformation.CPTPInterop

/-! ### Section 1: Cross-Stack Complete Positivity, Choi Matrices, and Kraus Factorizations -/

section ChoiAndKraus

/-- Ancilla amplification `PaperLib.QuantumChannel.tensorId C Φ` agrees identically with
`Matrix.idTensorMap C Φ`. -/
theorem tensorId_eq_idTensorMap (C : Type*) {A B : Type*}
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    PaperLib.QuantumChannel.tensorId C Φ = Matrix.idTensorMap C Φ := by
  ext M ⟨c₁, b₁⟩ ⟨c₂, b₂⟩
  rfl

/-- `PaperLib.QuantumChannel.IsCompletelyPositive` is equivalent to
`Matrix.IsCompletelyPositiveMap`. -/
theorem isCompletelyPositive_iff_isCompletelyPositiveMap {A B : Type*}
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    PaperLib.QuantumChannel.IsCompletelyPositive Φ ↔ Matrix.IsCompletelyPositiveMap Φ := by
  rw [PaperLib.QuantumChannel.isCompletelyPositive_iff, Matrix.isCompletelyPositiveMap_iff]
  refine forall_congr' fun k ↦ ?_
  rw [Matrix.isPositiveMap_iff, tensorId_eq_idTensorMap]

/-- `PaperLib.QuantumChannel.IsTracePreserving` is equivalent to `Matrix.IsTracePreservingMap`. -/
theorem isTracePreserving_iff_isTracePreservingMap {A B : Type*} [Fintype A] [Fintype B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    PaperLib.QuantumChannel.IsTracePreserving Φ ↔ Matrix.IsTracePreservingMap Φ :=
  Iff.rfl

/-- `PaperLib.QuantumChannel.IsCPTP` is equivalent to `Matrix.IsQuantumChannel`. -/
theorem isCPTP_iff_isQuantumChannel {A B : Type*} [Fintype A] [Fintype B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    PaperLib.QuantumChannel.IsCPTP Φ ↔ Matrix.IsQuantumChannel Φ := by
  rw [PaperLib.QuantumChannel.isCPTP_iff, Matrix.isQuantumChannel_iff,
    isCompletelyPositive_iff_isCompletelyPositiveMap, isTracePreserving_iff_isTracePreservingMap]

/-- **Choi's theorem**: the Choi–Jamiołkowski matrix $J(\Phi)$ is positive semidefinite if and only
if $\Phi : M_A(\mathbb{C}) \to M_B(\mathbb{C})$ is completely positive. -/
theorem choiMatrix_posSemidef_iff_completelyPositive {A B : Type*}
    [Finite A] [Finite B] [DecidableEq A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    (PaperLib.QuantumChannel.choiMatrix Φ).PosSemidef ↔
      PaperLib.QuantumChannel.IsCompletelyPositive Φ :=
  (PaperLib.QuantumChannel.isCompletelyPositive_iff_choiMatrix_posSemidef Φ).symm

/-- Vectorized Kraus factor matrix $W_K \in M_{(A \times B) \times \iota}(\mathbb{C})$ with entries
$W_K((a, b), i) = K_i(b, a)$, satisfying $J(\Phi_K) = W_K W_K^\dagger$. -/
def krausFactorMatrix {ι A B : Type*} (K : ι → Matrix B A ℂ) : Matrix (A × B) ι ℂ :=
  Matrix.of fun p i ↦ K i p.2 p.1

/-- Definitional expansion of `krausFactorMatrix`. -/
theorem krausFactorMatrix_def {ι A B : Type*} (K : ι → Matrix B A ℂ) :
    krausFactorMatrix K = Matrix.of fun p i ↦ K i p.2 p.1 := by rfl

/-- Entrywise evaluation of `krausFactorMatrix`. -/
@[grind =]
theorem krausFactorMatrix_apply {ι A B : Type*} (K : ι → Matrix B A ℂ) (p : A × B) (i : ι) :
    krausFactorMatrix K p i = K i p.2 p.1 := by rfl

/-- **Choi matrix of a Kraus operator-sum map**: for any finite Kraus family
$K : \iota \to M_{B \times A}(\mathbb{C})$, $J(\Phi_K) = W_K W_K^\dagger$. -/
theorem choiMatrix_krausChannel {ι A B : Type*} [Fintype ι] [Fintype A] [DecidableEq A]
    (K : ι → Matrix B A ℂ) :
    PaperLib.QuantumChannel.choiMatrix (Matrix.krausChannel K) =
      krausFactorMatrix K * (krausFactorMatrix K)ᴴ := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  rw [PaperLib.QuantumChannel.choiMatrix_apply, Matrix.krausChannel_apply, Matrix.sum_apply,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [krausFactorMatrix_apply, Matrix.conjTranspose_apply, krausFactorMatrix_apply]
  have hL : (K i * Matrix.single a₁ a₂ (1 : ℂ)) b₁ a₂ = K i b₁ a₁ := by
    rw [Matrix.mul_apply, Finset.sum_eq_single a₁]
    · simp
    · intro a _ ha; simp [ha.symm]
    · intro h; exact absurd (Finset.mem_univ a₁) h
  rw [Matrix.mul_apply, Finset.sum_eq_single a₂]
  · rw [hL, Matrix.conjTranspose_apply]
  · intro a _ ha
    have h0 : (K i * Matrix.single a₁ a₂ (1 : ℂ)) b₁ a = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      rw [Matrix.single_apply_of_col_ne _ _ ha.symm, mul_zero]
    rw [h0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ a₂) h

/-- Every Kraus operator-sum map `Matrix.krausChannel K` is completely positive. -/
theorem isCompletelyPositive_krausChannel {ι A B : Type*} [Fintype ι] [Fintype A]
    (K : ι → Matrix B A ℂ) :
    PaperLib.QuantumChannel.IsCompletelyPositive (Matrix.krausChannel K) :=
  PaperLib.QuantumChannel.isCompletelyPositive_of_kraus_mul_conjTranspose K fun _ ↦ rfl

/-- Right partial trace of the Choi matrix of `Matrix.krausChannel K`:
$\mathrm{Tr}_B(J(\Phi_K)) = (\sum_i K_i^\dagger K_i)^{\mathsf{T}}$. -/
theorem partialTraceRight_choiMatrix_krausChannel {ι A B : Type*}
    [Fintype ι] [Fintype A] [DecidableEq A] [Fintype B]
    (K : ι → Matrix B A ℂ) :
    Matrix.partialTraceRight (PaperLib.QuantumChannel.choiMatrix (Matrix.krausChannel K)) =
      (∑ i : ι, (K i)ᴴ * K i)ᵀ := by
  ext a₁ a₂
  rw [choiMatrix_krausChannel, Matrix.partialTraceRight_apply, Matrix.transpose_apply,
    Matrix.sum_apply]
  simp only [Matrix.mul_apply, krausFactorMatrix_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- A Kraus operator-sum map `Matrix.krausChannel K` is trace-preserving if and only if
$\sum_i K_i^\dagger K_i = I_A$. -/
theorem isTracePreserving_krausChannel_iff {ι A B : Type*}
    [Fintype ι] [Fintype A] [DecidableEq A] [Fintype B]
    (K : ι → Matrix B A ℂ) :
    PaperLib.QuantumChannel.IsTracePreserving (Matrix.krausChannel K) ↔
      ∑ i : ι, (K i)ᴴ * K i = 1 := by
  rw [PaperLib.QuantumChannel.isTracePreserving_iff_partialTraceRight_choiMatrix,
    partialTraceRight_choiMatrix_krausChannel]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Matrix.transpose_one]⟩
  have ht := congrArg Matrix.transpose h
  simpa using ht

/-- A Kraus operator-sum map `Matrix.krausChannel K` is a quantum channel (`IsCPTP`) if and only if
$\sum_i K_i^\dagger K_i = I_A$. -/
theorem isCPTP_krausChannel_iff {ι A B : Type*}
    [Fintype ι] [Fintype A] [DecidableEq A] [Fintype B]
    (K : ι → Matrix B A ℂ) :
    PaperLib.QuantumChannel.IsCPTP (Matrix.krausChannel K) ↔ ∑ i : ι, (K i)ᴴ * K i = 1 := by
  rw [PaperLib.QuantumChannel.isCPTP_iff, isTracePreserving_krausChannel_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨isCompletelyPositive_krausChannel K, h⟩⟩

/-- **Kraus–Choi CPTP equivalence**: a superoperator $\Phi : M_A(\mathbb{C}) \to M_B(\mathbb{C})$
admits a trace-preserving Kraus representation indexed by $A \times B$ if and only if its Choi
matrix $J(\Phi)$ is positive semidefinite and satisfies $\mathrm{Tr}_B(J(\Phi)) = I_A$. -/
theorem krausChannel_iff_choiPosSemidef_partialTraceOne {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    (∃ K : (A × B) → Matrix B A ℂ, (∑ s : A × B, (K s)ᴴ * K s = 1) ∧
        Φ = Matrix.krausChannel K) ↔
      (PaperLib.QuantumChannel.choiMatrix Φ).PosSemidef ∧
        Matrix.partialTraceRight (PaperLib.QuantumChannel.choiMatrix Φ) = 1 := by
  rw [← PaperLib.QuantumChannel.isCPTP_iff_choiMatrix]
  constructor
  · rintro ⟨K, hK, rfl⟩
    exact (isCPTP_krausChannel_iff K).mpr hK
  · rintro ⟨hcp, htp⟩
    obtain ⟨K, hK_apply⟩ :=
      (PaperLib.QuantumChannel.isCompletelyPositive_iff_exists_kraus_mul_conjTranspose Φ).mp hcp
    have hΦ : Φ = Matrix.krausChannel K := by
      ext X b₁ b₂
      rw [hK_apply X, Matrix.krausChannel_apply]
    refine ⟨K, ?_, hΦ⟩
    rwa [hΦ, isTracePreserving_krausChannel_iff] at htp

end ChoiAndKraus

/-! ### Section 2: Minimal Kraus Rank `= rank J(Φ)` and Unitary Freedom -/

section KrausRankAndUnitaryFreedom

/-- **Choi rank lower bound on Kraus cardinality**: every Kraus representation
$K : \iota \to M_{B \times A}(\mathbb{C})$ of $\Phi$ satisfies
$\mathrm{rank}(J(\Phi)) \le |\iota|$. -/
theorem rank_choiMatrix_le_card_kraus {ι A B : Type*}
    [Fintype ι] [Fintype A] [DecidableEq A] [Fintype B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (K : ι → Matrix B A ℂ)
    (hΦ : Φ = Matrix.krausChannel K) :
    (PaperLib.QuantumChannel.choiMatrix Φ).rank ≤ Fintype.card ι := by
  subst hΦ
  rw [choiMatrix_krausChannel]
  have hmul : (krausFactorMatrix K * (krausFactorMatrix K)ᴴ).rank ≤
      (krausFactorMatrix K).rank :=
    Matrix.rank_mul_le_left (krausFactorMatrix K) (krausFactorMatrix K)ᴴ
  have hcol : (krausFactorMatrix K).rank ≤ Fintype.card ι := by
    rw [Matrix.rank]
    exact (LinearMap.finrank_range_le (krausFactorMatrix K).mulVecLin).trans_eq
      (Module.finrank_fintype_fun_eq_card ℂ)
  exact hmul.trans hcol

/-- **Minimal Kraus representation of cardinality `rank J(Φ)`**: every completely positive map
$\Phi : M_A(\mathbb{C}) \to M_B(\mathbb{C})$ admits a Kraus representation indexed by
`Fin (PaperLib.QuantumChannel.choiMatrix Φ).rank`; when $\Phi$ is trace-preserving, the minimal
Kraus family also satisfies $\sum_i K_i^\dagger K_i = I_A$. -/
theorem exists_minimal_kraus_card_eq_rank_choiMatrix {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : PaperLib.QuantumChannel.IsCompletelyPositive Φ) :
    ∃ K : Fin (PaperLib.QuantumChannel.choiMatrix Φ).rank → Matrix B A ℂ,
      Φ = Matrix.krausChannel K ∧
        (PaperLib.QuantumChannel.IsTracePreserving Φ → ∑ j, (K j)ᴴ * K j = 1) := by
  classical
  set C := PaperLib.QuantumChannel.choiMatrix Φ
  have hC : C.PosSemidef := (choiMatrix_posSemidef_iff_completelyPositive Φ).mpr hΦ
  have hH : C.IsHermitian := hC.isHermitian
  let S := {s : A × B // hH.eigenvalues s ≠ 0}
  let e : Fin C.rank ≃ S := (Fintype.equivFinOfCardEq hH.rank_eq_card_non_zero_eigs.symm).symm
  let u : (A × B) → (A × B) → ℂ := fun s p ↦ (hH.eigenvectorBasis s).ofLp p
  let K : Fin C.rank → Matrix B A ℂ := fun j ↦
    Matrix.of fun b a ↦ (Real.sqrt (hH.eigenvalues (e j).1) : ℂ) * u (e j).1 (a, b)
  have hchoi : PaperLib.QuantumChannel.choiMatrix (Matrix.krausChannel K) = C := by
    rw [choiMatrix_krausChannel]
    ext p q
    have hspec := congr_fun₂ hH.spectral_theorem p q
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have hspec' : C p q =
        ∑ s : A × B, (hH.eigenvalues s : ℂ) * (u s p * star (u s q)) := by
      rw [hspec, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_eq_single s]
      · simp [Matrix.IsHermitian.eigenvectorUnitary_apply, u, mul_comm, mul_assoc]
      · intro r _ hrs
        rw [Matrix.diagonal_apply_ne _ hrs, mul_zero]
      · intro h0; exact absurd (Finset.mem_univ s) h0
    rw [hspec', Matrix.mul_apply]
    have hsub : (∑ j : Fin C.rank, krausFactorMatrix K p j * (krausFactorMatrix K)ᴴ j q) =
        ∑ s : S, krausFactorMatrix K p (e.symm s) * (krausFactorMatrix K)ᴴ (e.symm s) q :=
      (Equiv.sum_comp e.symm fun j ↦ krausFactorMatrix K p j * (krausFactorMatrix K)ᴴ j q).symm
    rw [hsub]
    have hterm_s (s : S) :
        krausFactorMatrix K p (e.symm s) * (krausFactorMatrix K)ᴴ (e.symm s) q =
          (hH.eigenvalues s.1 : ℂ) * (u s.1 p * star (u s.1 q)) := by
      simp only [krausFactorMatrix_apply, Matrix.conjTranspose_apply, K, Matrix.of_apply,
        e.apply_symm_apply, star_mul, Complex.star_def, Complex.conj_ofReal]
      have hsq : (Real.sqrt (hH.eigenvalues s.1) : ℂ) *
          (Real.sqrt (hH.eigenvalues s.1) : ℂ) = (hH.eigenvalues s.1 : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hC.eigenvalues_nonneg s.1)]
      rw [← hsq]
      ring
    simp_rw [hterm_s]
    have hsub_sum : (∑ s : S, (hH.eigenvalues s.1 : ℂ) * (u s.1 p * star (u s.1 q))) =
        ∑ s ∈ Finset.univ.filter (fun s : A × B ↦ hH.eigenvalues s ≠ 0),
          (hH.eigenvalues s : ℂ) * (u s p * star (u s q)) := by
      symm
      exact Finset.sum_subtype _ (fun s ↦ by simp) _
    rw [hsub_sum]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs ↦ ?_
    have hs0 : hH.eigenvalues s = 0 := by simpa using hs
    simp [hs0]
  have hΦ_eq : Φ = Matrix.krausChannel K := by
    apply PaperLib.QuantumChannel.choiEquiv.injective
    rw [PaperLib.QuantumChannel.choiEquiv_apply, PaperLib.QuantumChannel.choiEquiv_apply, hchoi]
  refine ⟨K, hΦ_eq, fun htp ↦ ?_⟩
  rwa [hΦ_eq, isTracePreserving_krausChannel_iff] at htp

/-- **Isometric mixing of Kraus operators**: if $W \in M_{\kappa \times \iota}(\mathbb{C})$
satisfies $W^\dagger W = I_\iota$, then the mixed Kraus family $L_j = \sum_i W_{ji} K_i$ generates
the exact same superoperator and completeness sum as $K$. -/
theorem krausChannel_isometric_mix {ι κ A B : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype A] [Fintype B]
    {W : Matrix κ ι ℂ} (hW : Wᴴ * W = 1) (K : ι → Matrix B A ℂ) :
    Matrix.krausChannel (fun j : κ ↦ ∑ i : ι, W j i • K i) = Matrix.krausChannel K ∧
      (∑ j : κ, (∑ i : ι, W j i • K i)ᴴ * (∑ i : ι, W j i • K i)) =
        ∑ i : ι, (K i)ᴴ * K i := by
  have hW_entry (i₁ i₂ : ι) :
      ∑ j : κ, W j i₁ * star (W j i₂) = if i₁ = i₂ then 1 else 0 := by
    have h1 := congr_fun₂ hW i₂ i₁
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    have hsymm : (if i₂ = i₁ then (1 : ℂ) else 0) = if i₁ = i₂ then 1 else 0 := by
      by_cases h : i₁ = i₂ <;> simp [h, eq_comm]
    rw [← hsymm, ← h1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.conjTranspose_apply, mul_comm]
  have hW_entry' (i₁ i₂ : ι) :
      ∑ j : κ, star (W j i₁) * W j i₂ = if i₁ = i₂ then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun₂ hW i₁ i₂
  refine ⟨?_, ?_⟩
  · ext X b₁ b₂
    rw [Matrix.krausChannel_apply, Matrix.krausChannel_apply, Matrix.sum_apply, Matrix.sum_apply]
    have hexp (j : κ) :
        ((∑ i : ι, W j i • K i) * X * (∑ i' : ι, W j i' • K i')ᴴ) b₁ b₂ =
          ∑ i₁ : ι, ∑ i₂ : ι, W j i₁ * star (W j i₂) * (K i₁ * X * (K i₂)ᴴ) b₁ b₂ := by
      rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.sum_mul, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [Matrix.mul_sum, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, Matrix.smul_apply, smul_eq_mul]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    trans ∑ i₂ : ι, (∑ j : κ, W j i₁ * star (W j i₂)) * (K i₁ * X * (K i₂)ᴴ) b₁ b₂
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
      rw [Finset.sum_mul]
    · simp_rw [hW_entry]
      simp
  · ext a₁ a₂
    rw [Matrix.sum_apply, Matrix.sum_apply]
    have hexp (j : κ) :
        ((∑ i : ι, W j i • K i)ᴴ * (∑ i' : ι, W j i' • K i')) a₁ a₂ =
          ∑ i₁ : ι, ∑ i₂ : ι, star (W j i₁) * W j i₂ * ((K i₁)ᴴ * K i₂) a₁ a₂ := by
      rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [Matrix.mul_sum, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.smul_apply, smul_eq_mul]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    trans ∑ i₂ : ι, (∑ j : κ, star (W j i₁) * W j i₂) * ((K i₁)ᴴ * K i₂) a₁ a₂
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
      rw [Finset.sum_mul]
    · simp_rw [hW_entry']
      simp

private lemma exists_unitary_mul_eq_of_conjTranspose_mul_self_eq {m n : Type*}
    [Fintype m] [DecidableEq m] [Finite n]
    (M₁ M₂ : Matrix m n ℂ)
    (hgram : (let _ := Fintype.ofFinite n; M₁ᴴ * M₁ = M₂ᴴ * M₂)) :
    ∃ U ∈ Matrix.unitaryGroup m ℂ, (let _ := Fintype.ofFinite n; M₁ = U * M₂) := by
  classical
  let _ : Fintype n := Fintype.ofFinite n
  let E := EuclideanSpace ℂ n
  let F := EuclideanSpace ℂ m
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let _ : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  let T₁ : E →L[ℂ] F := (Matrix.toEuclideanLin M₁).toContinuousLinearMap
  let T₂ : E →L[ℂ] F := (Matrix.toEuclideanLin M₂).toContinuousLinearMap
  have hnorm (x : E) : ‖T₁ x‖ = ‖T₂ x‖ := by
    have hsq (M : Matrix m n ℂ) :
        ‖(Matrix.toEuclideanLin M).toContinuousLinearMap x‖ ^ 2 =
          RCLike.re (star x.ofLp ⬝ᵥ ((Mᴴ * M) *ᵥ x.ofLp)) := by
      simp only [LinearMap.coe_toContinuousLinearMap', EuclideanSpace.norm_sq_eq,
        Matrix.toLpLin_apply, dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply,
        Matrix.mul_apply]
      calc ∑ i : m, ‖∑ j : n, M i j * x.ofLp j‖ ^ 2
          = ∑ i : m, RCLike.re (star (∑ j : n, M i j * x.ofLp j) *
              (∑ k : n, M i k * x.ofLp k)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
        _ = RCLike.re (∑ j : n, star (x.ofLp j) *
              ∑ k : n, (∑ i : m, star (M i j) * M i k) * x.ofLp k) := by
            rw [← map_sum]
            congr 1
            trans ∑ i : m, ∑ j : n, ∑ k : n,
              star (x.ofLp j) * star (M i j) * M i k * x.ofLp k
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [star_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum, star_mul']
              refine Finset.sum_congr rfl fun k _ ↦ by ring
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hsq_eq : ‖T₁ x‖ ^ 2 = ‖T₂ x‖ ^ 2 := by
      dsimp only [T₁, T₂]
      rw [hsq M₁, hsq M₂, hgram]
    nlinarith [norm_nonneg (T₁ x), norm_nonneg (T₂ x)]
  let V := T₁.factorThru T₂
  let W : (LinearMap.range T₂.toLinearMap) →ₗᵢ[ℂ] F :=
    { toLinearMap := V.toLinearMap ∘ₗ (LinearMap.range T₂.toLinearMap).subtype
      norm_map' := fun y ↦ by
        rcases y.2 with ⟨x, hx⟩
        change ‖V y.1‖ = ‖y.1‖
        rw [← hx]
        change ‖T₁.factorThru T₂ (T₂ x)‖ = ‖T₂ x‖
        rw [ContinuousLinearMap.factorThru_apply_apply ⟨1, fun z ↦ by rw [one_mul, hnorm z]⟩,
          hnorm x] }
  let U_lie : F ≃ₗᵢ[ℂ] F := W.extend.toLinearIsometryEquiv rfl
  let b := EuclideanSpace.basisFun m ℂ
  let U_mat : Matrix m m ℂ := U_lie.toLinearEquiv.toLinearMap.toMatrix b.toBasis b.toBasis
  have hU_mem : U_mat ∈ Matrix.unitaryGroup m ℂ := U_lie.toMatrix_mem_unitaryGroup b b
  refine ⟨U_mat, hU_mem, ?_⟩
  have hcomp : U_lie.toLinearEquiv.toLinearMap ∘ₗ Matrix.toEuclideanLin M₂ =
      Matrix.toEuclideanLin M₁ := by
    refine LinearMap.ext fun x ↦ ?_
    change U_lie (T₂ x) = T₁ x
    have hmem : T₂ x ∈ LinearMap.range T₂.toLinearMap := ⟨x, rfl⟩
    have hext : W.extend (T₂ x) = W ⟨T₂ x, hmem⟩ := W.extend_apply ⟨T₂ x, hmem⟩
    change W.extend (T₂ x) = T₁ x
    rw [hext]
    exact ContinuousLinearMap.factorThru_apply_apply ⟨1, fun z ↦ by rw [one_mul, hnorm z]⟩ x
  let b_n := EuclideanSpace.basisFun n ℂ
  simpa only [U_mat, b, b_n, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.toMatrix_comp b_n.toBasis b.toBasis b.toBasis, LinearMap.toMatrix_toLin] using
    (congrArg (LinearMap.toMatrix b_n.toBasis b.toBasis) hcomp).symm

/-- **Unitary freedom of Kraus representations**: two Kraus operator families
$K, L : \iota \to M_{B \times A}(\mathbb{C})$ indexed by the same finite type $\iota$ induce the
same superoperator $\Phi_K = \Phi_L$ if and only if there exists a unitary matrix
$U \in \mathrm{U}(\iota)$ such that $K_i = \sum_{j \in \iota} U_{ij} L_j$ for every $i \in \iota$.
-/
theorem krausChannel_eq_iff_exists_unitary {ι A B : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype A] [Finite B]
    (K L : ι → Matrix B A ℂ) :
    Matrix.krausChannel K = Matrix.krausChannel L ↔
      ∃ U ∈ Matrix.unitaryGroup ι ℂ, ∀ i : ι, K i = ∑ j : ι, U i j • L j := by
  classical
  let _ : Fintype B := Fintype.ofFinite B
  constructor
  · intro heq
    have hchoi : krausFactorMatrix K * (krausFactorMatrix K)ᴴ =
        krausFactorMatrix L * (krausFactorMatrix L)ᴴ := by
      rw [← choiMatrix_krausChannel, ← choiMatrix_krausChannel, heq]
    let M₁ : Matrix ι (A × B) ℂ := (krausFactorMatrix K)ᴴ
    let M₂ : Matrix ι (A × B) ℂ := (krausFactorMatrix L)ᴴ
    have hgram : M₁ᴴ * M₁ = M₂ᴴ * M₂ := by
      simpa [M₁, M₂] using hchoi
    obtain ⟨U, hU, hM⟩ := exists_unitary_mul_eq_of_conjTranspose_mul_self_eq M₁ M₂
      (by convert hgram)
    let U' : Matrix ι ι ℂ := U.map (starRingEnd ℂ)
    have hU' : U' ∈ Matrix.unitaryGroup ι ℂ := by
      rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
      ext i₁ i₂
      have h1 := congrArg (starRingEnd ℂ) (congr_fun₂ hU i₁ i₂)
      simpa [U', Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.one_apply] using h1
    refine ⟨U', hU', fun i ↦ ?_⟩
    ext b a
    have hM' : M₁ = U * M₂ := by convert hM
    have hentry := congrArg (starRingEnd ℂ) (congr_fun₂ hM' i (a, b))
    simpa [M₁, M₂, U', Matrix.mul_apply, krausFactorMatrix_apply, Matrix.sum_apply] using hentry
  · rintro ⟨U, hU, hKL⟩
    have hU_iso : Uᴴ * U = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    have hfun : K = fun i : ι ↦ ∑ j : ι, U i j • L j := funext hKL
    rw [hfun]
    exact (krausChannel_isometric_mix hU_iso L).1

end KrausRankAndUnitaryFreedom

/-! ### Section 3: Stinespring Isometric Dilations and Four-Way CPTP Equivalence -/

section StinespringAndFourWay

/-- **Stinespring dilation superoperator** $\Phi_V(X) = \mathrm{Tr}_E(V X V^\dagger)$ associated
with a bipartite linear operator $V \in M_{(B \times E) \times A}(\mathbb{C})$. -/
def stinespringChannel {E A B : Type*} [Fintype E] [Fintype A]
    (V : Matrix (B × E) A ℂ) : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ where
  toFun X := Matrix.partialTraceRight (V * X * Vᴴ)
  map_add' X Y := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.partialTraceRight_add]
  map_smul' c X := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.partialTraceRight_smul, RingHom.id_apply]

/-- Definitional expansion of `stinespringChannel`. -/
theorem stinespringChannel_def {E A B : Type*} [Fintype E] [Fintype A]
    (V : Matrix (B × E) A ℂ) :
    stinespringChannel V =
      { toFun := fun X ↦ Matrix.partialTraceRight (V * X * Vᴴ)
        map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul, Matrix.partialTraceRight_add]
        map_smul' := fun c X ↦ by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.partialTraceRight_smul,
            RingHom.id_apply] } := by rfl

/-- Evaluation of `stinespringChannel` at $X \in M_A(\mathbb{C})$. -/
@[simp, grind =]
theorem stinespringChannel_apply {E A B : Type*} [Fintype E] [Fintype A]
    (V : Matrix (B × E) A ℂ) (X : Matrix A A ℂ) :
    stinespringChannel V X = Matrix.partialTraceRight (V * X * Vᴴ) := by rfl

/-- Canonical $\mathbb{C}$-linear equivalence between bipartite dilation matrices
$V \in M_{(B \times E) \times A}(\mathbb{C})$ and $E$-indexed Kraus families
$K : E \to M_{B \times A}(\mathbb{C})$ given by $K_e(b, a) = V((b, e), a)$. -/
def stinespringKrausEquiv (A B E : Type*) :
    Matrix (B × E) A ℂ ≃ₗ[ℂ] (E → Matrix B A ℂ) where
  toFun V e := Matrix.of fun b a ↦ V (b, e) a
  invFun K := Matrix.of fun p a ↦ K p.2 p.1 a
  left_inv V := by ext ⟨b, e⟩ a; rfl
  right_inv K := by ext e b a; rfl
  map_add' _ _ := by ext e b a; rfl
  map_smul' _ _ := by ext e b a; rfl

/-- Forward evaluation of `stinespringKrausEquiv`. -/
@[simp, grind =]
theorem stinespringKrausEquiv_apply (A B E : Type*) (V : Matrix (B × E) A ℂ)
    (e : E) (b : B) (a : A) :
    stinespringKrausEquiv A B E V e b a = V (b, e) a := by rfl

/-- Inverse evaluation of `stinespringKrausEquiv`. -/
@[simp, grind =]
theorem stinespringKrausEquiv_symm_apply (A B E : Type*) (K : E → Matrix B A ℂ)
    (p : B × E) (a : A) :
    (stinespringKrausEquiv A B E).symm K p a = K p.2 p.1 a := by rfl

/-- Every Stinespring dilation channel $\mathrm{Tr}_E(V X V^\dagger)$ coincides identically with the
Kraus operator-sum channel of its environment slices `stinespringKrausEquiv A B E V`. -/
theorem stinespringChannel_eq_krausChannel {E A B : Type*} [Fintype E] [Fintype A]
    (V : Matrix (B × E) A ℂ) :
    stinespringChannel V = Matrix.krausChannel (stinespringKrausEquiv A B E V) := by
  ext X b₁ b₂
  simp only [stinespringChannel_apply, Matrix.partialTraceRight_apply, Matrix.krausChannel_apply,
    Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, stinespringKrausEquiv_apply]

/-- Gram identity $V^\dagger V = \sum_{e \in E} K_e^\dagger K_e$ relating Stinespring isometry and
Kraus completeness. -/
theorem conjTranspose_mul_self_eq_sum_stinespringKraus {E A B : Type*}
    [Fintype E] [Fintype B] (V : Matrix (B × E) A ℂ) :
    Vᴴ * V = ∑ e : E, (stinespringKrausEquiv A B E V e)ᴴ * stinespringKrausEquiv A B E V e := by
  ext a₁ a₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Matrix.sum_apply, stinespringKrausEquiv_apply]
  exact Finset.sum_comm

/-- **Stinespring–Kraus CPTP bridge**: under the canonical linear equivalence
`stinespringKrausEquiv A B E`, Stinespring dilations
$\Phi_V(\rho) = \mathrm{Tr}_E(V \rho V^\dagger)$ match Kraus channels
$\Phi_K(\rho) = \sum_{e \in E} K_e \rho K_e^\dagger$, isometricity $V^\dagger V = I_A$ matches
Kraus completeness $\sum_{e \in E} K_e^\dagger K_e = I_A$, and $\Phi_V$ is CPTP if and only if
$V^\dagger V = I_A$. -/
theorem stinespringDilation_equiv_krausChannel {E A B : Type*}
    [Fintype E] [Fintype A] [DecidableEq A] [Fintype B]
    (V : Matrix (B × E) A ℂ) :
    stinespringChannel V = Matrix.krausChannel (stinespringKrausEquiv A B E V) ∧
      (Vᴴ * V = 1 ↔
        ∑ e : E, (stinespringKrausEquiv A B E V e)ᴴ * stinespringKrausEquiv A B E V e = 1) ∧
      (PaperLib.QuantumChannel.IsCPTP (stinespringChannel V) ↔ Vᴴ * V = 1) := by
  have hch := stinespringChannel_eq_krausChannel V
  have hgram := conjTranspose_mul_self_eq_sum_stinespringKraus V
  refine ⟨hch, ?_, ?_⟩
  · rw [hgram]
  · rw [hch, isCPTP_krausChannel_iff, ← hgram]

/-- **Four-way CPTP equivalence theorem**: for any linear superoperator
$\Phi : M_A(\mathbb{C}) \to M_B(\mathbb{C})$, the following are equivalent:
1. $\Phi$ is completely positive and trace-preserving (`PaperLib.QuantumChannel.IsCPTP Φ`);
2. the Choi–Jamiołkowski matrix $J(\Phi)$ is positive semidefinite and
   $\mathrm{Tr}_B(J(\Phi)) = I_A$;
3. $\Phi$ admits a Kraus representation $\Phi(X) = \sum_{s \in A \times B} K_s X K_s^\dagger$ with
   $\sum_{s \in A \times B} K_s^\dagger K_s = I_A$;
4. $\Phi$ admits an isometric Stinespring dilation
   $\Phi(X) = \mathrm{Tr}_{A \times B}(V X V^\dagger)$ with $V^\dagger V = I_A$. -/
theorem cptp_four_way_tfae {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    List.TFAE
      [PaperLib.QuantumChannel.IsCPTP Φ,
       (PaperLib.QuantumChannel.choiMatrix Φ).PosSemidef ∧
         Matrix.partialTraceRight (PaperLib.QuantumChannel.choiMatrix Φ) = 1,
       ∃ K : (A × B) → Matrix B A ℂ, (∑ s : A × B, (K s)ᴴ * K s = 1) ∧
         Φ = Matrix.krausChannel K,
       ∃ V : Matrix (B × (A × B)) A ℂ, Vᴴ * V = 1 ∧ Φ = stinespringChannel V] := by
  tfae_have 1 ↔ 2 := PaperLib.QuantumChannel.isCPTP_iff_choiMatrix Φ
  tfae_have 3 ↔ 2 := krausChannel_iff_choiPosSemidef_partialTraceOne Φ
  tfae_have 3 ↔ 4 := by
    refine ⟨?_, ?_⟩
    · rintro ⟨K, hK, hΦ⟩
      let V := (stinespringKrausEquiv A B (A × B)).symm K
      have hVK : stinespringKrausEquiv A B (A × B) V = K :=
        (stinespringKrausEquiv A B (A × B)).apply_symm_apply K
      refine ⟨V, ?_, ?_⟩
      · rw [conjTranspose_mul_self_eq_sum_stinespringKraus, hVK, hK]
      · rw [hΦ, stinespringChannel_eq_krausChannel, hVK]
    · rintro ⟨V, hV, hΦ⟩
      refine ⟨stinespringKrausEquiv A B (A × B) V, ?_, ?_⟩
      · rwa [← conjTranspose_mul_self_eq_sum_stinespringKraus]
      · rw [hΦ, stinespringChannel_eq_krausChannel]
  tfae_finish

end StinespringAndFourWay

/-! ### Section 4: Heisenberg-Dual Superoperator Unitality and Complete Positivity -/

section HeisenbergDual

/-- The Hilbert–Schmidt / Heisenberg dual `Matrix.adjointMap` is involutive:
$(\Phi^\dagger)^\dagger = \Phi$. -/
@[simp]
theorem adjointMap_involutive {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    Matrix.adjointMap (Matrix.adjointMap Φ) = Φ := by
  ext X b₁ b₂
  have htr : (Matrix.single b₂ b₁ (1 : ℂ) * Φ X).trace = Φ X b₁ b₂ := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single b₂]
    · rw [Finset.sum_eq_single b₁]
      · simp
      · intro b _ hb; simp [Matrix.single_apply_of_col_ne _ _ hb.symm]
      · intro h; exact absurd (Finset.mem_univ b₁) h
    · intro b _ hb
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      simp [Matrix.single_apply_of_row_ne hb.symm]
    · intro h; exact absurd (Finset.mem_univ b₂) h
  have h1 : Matrix.adjointMap (Matrix.adjointMap Φ) X b₁ b₂ =
      (X * Matrix.adjointMap Φ (Matrix.single b₂ b₁ (1 : ℂ))).trace := rfl
  rw [h1, Matrix.trace_mul_comm, Matrix.trace_mul_adjointMap_eq, htr]

/-- The Heisenberg dual of a Kraus map $\Phi_K(X) = \sum_i K_i X K_i^\dagger$ is the conjugate Kraus
map $\Phi_K^\dagger(P) = \sum_i K_i^\dagger P K_i$. -/
theorem adjointMap_krausChannel {ι A B : Type*}
    [Fintype ι] [Fintype A] [DecidableEq A] [Fintype B]
    (K : ι → Matrix B A ℂ) :
    Matrix.adjointMap (Matrix.krausChannel K) = Matrix.krausChannel (fun i ↦ (K i)ᴴ) := by
  classical
  ext P a₁ a₂
  have hdual : (Matrix.adjointMap (Matrix.krausChannel K) P *
      Matrix.single a₂ a₁ (1 : ℂ)).trace =
      (Matrix.krausChannel (fun i ↦ (K i)ᴴ) P * Matrix.single a₂ a₁ (1 : ℂ)).trace := by
    rw [Matrix.trace_mul_adjointMap_eq, Matrix.krausChannel_apply, Matrix.krausChannel_apply,
      Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.conjTranspose_conjTranspose]
    calc (P * (K i * Matrix.single a₂ a₁ (1 : ℂ) * (K i)ᴴ)).trace
        = ((P * (K i * Matrix.single a₂ a₁ (1 : ℂ))) * (K i)ᴴ).trace := by
          rw [← Matrix.mul_assoc P (K i * Matrix.single a₂ a₁ (1 : ℂ)) (K i)ᴴ]
      _ = ((K i)ᴴ * (P * (K i * Matrix.single a₂ a₁ (1 : ℂ)))).trace := by
          rw [Matrix.trace_mul_comm]
      _ = (((K i)ᴴ * P * K i) * Matrix.single a₂ a₁ (1 : ℂ)).trace := by
          simp only [Matrix.mul_assoc]
  have hsel (M : Matrix A A ℂ) : (M * Matrix.single a₂ a₁ (1 : ℂ)).trace = M a₁ a₂ := by
    rw [Matrix.trace_mul_comm, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single a₂]
    · rw [Finset.sum_eq_single a₁]
      · simp
      · intro a _ ha; simp [Matrix.single_apply_of_col_ne _ _ ha.symm]
      · intro h; exact absurd (Finset.mem_univ a₁) h
    · intro a _ ha
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      simp [Matrix.single_apply_of_row_ne ha.symm]
    · intro h; exact absurd (Finset.mem_univ a₂) h
  rwa [hsel, hsel] at hdual

/-- **Heisenberg-dual unitality characterization**: the Heisenberg dual `Matrix.adjointMap Φ` is
unital ($\Phi^\dagger(I_B) = I_A$) if and only if $\Phi$ is trace-preserving. -/
theorem heisenbergDual_unital_iff_tracePreserving {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    Matrix.adjointMap Φ 1 = 1 ↔ PaperLib.QuantumChannel.IsTracePreserving Φ := by
  constructor
  · intro hunital X
    calc (Φ X).trace
        = ((1 : Matrix B B ℂ) * Φ X).trace := by rw [Matrix.one_mul]
      _ = (Matrix.adjointMap Φ 1 * X).trace := (Matrix.trace_mul_adjointMap_eq Φ 1 X).symm
      _ = X.trace := by rw [hunital, Matrix.one_mul]
  · intro htp
    exact Matrix.IsTracePreservingMap.adjointMap_one htp

private lemma isCompletelyPositive_adjointMap_of_cp {C D : Type*}
    [Finite C] [DecidableEq C] [Fintype D]
    (Ψ : Matrix C C ℂ →ₗ[ℂ] Matrix D D ℂ)
    (hΨ : PaperLib.QuantumChannel.IsCompletelyPositive Ψ) :
    PaperLib.QuantumChannel.IsCompletelyPositive (Matrix.adjointMap Ψ) := by
  have := Fintype.ofFinite C
  obtain ⟨K, hK⟩ :=
    (PaperLib.QuantumChannel.isCompletelyPositive_iff_exists_kraus_mul_conjTranspose Ψ).mp hΨ
  have hΨ_eq : Ψ = Matrix.krausChannel K := by
    ext X d₁ d₂; rw [hK X, Matrix.krausChannel_apply]
  rw [hΨ_eq, adjointMap_krausChannel]
  exact isCompletelyPositive_krausChannel (fun s ↦ (K s)ᴴ)

/-- The Heisenberg dual `Matrix.adjointMap Φ` is completely positive if and only if $\Phi$ is
completely positive. -/
theorem isCompletelyPositive_adjointMap_iff {A B : Type*}
    [Finite A] [DecidableEq A] [Fintype B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    PaperLib.QuantumChannel.IsCompletelyPositive (Matrix.adjointMap Φ) ↔
      PaperLib.QuantumChannel.IsCompletelyPositive Φ := by
  classical
  have := Fintype.ofFinite A
  refine ⟨fun h ↦ ?_, isCompletelyPositive_adjointMap_of_cp Φ⟩
  simpa only [adjointMap_involutive] using
    isCompletelyPositive_adjointMap_of_cp (Matrix.adjointMap Φ) h

/-- **Schrödinger–Heisenberg CPTP duality**: $\Phi$ is completely positive and trace-preserving if
and only if its Heisenberg dual $\Phi^\dagger$ is completely positive and unital. -/
theorem isCPTP_iff_heisenbergDual_cp_unital {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    PaperLib.QuantumChannel.IsCPTP Φ ↔
      PaperLib.QuantumChannel.IsCompletelyPositive (Matrix.adjointMap Φ) ∧
        Matrix.adjointMap Φ 1 = 1 := by
  rw [PaperLib.QuantumChannel.isCPTP_iff, isCompletelyPositive_adjointMap_iff,
    heisenbergDual_unital_iff_tracePreserving]

end HeisenbergDual

/-! ### Section 5: Bridges to `QuantumInformation`, `BlockEncoding`, and `BipartitePartialTrace` -/

section CrossStackBridges

section HilbertSpaceBridge

variable {H n : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [Fintype n] [DecidableEq n]

private lemma toMatrix_adjoint_orthonormal (b : OrthonormalBasis n ℂ H) (T : H →ₗ[ℂ] H) :
    LinearMap.toMatrix b.toBasis b.toBasis (LinearMap.adjoint T) =
      (LinearMap.toMatrix b.toBasis b.toBasis T)ᴴ := by
  ext i j
  have hi : LinearMap.toMatrix b.toBasis b.toBasis (LinearMap.adjoint T) i j =
      ⟪b i, LinearMap.adjoint T (b j)⟫_ℂ := by
    rw [LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.coe_toBasis, b.repr_apply_apply]
  have hj : (LinearMap.toMatrix b.toBasis b.toBasis T)ᴴ i j =
      starRingEnd ℂ ⟪b j, T (b i)⟫_ℂ := by
    rw [Matrix.conjTranspose_apply, LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply,
      b.coe_toBasis, b.repr_apply_apply, RCLike.star_def]
  rw [hi, hj, LinearMap.adjoint_inner_right, inner_conj_symm]

/-- Representing Hilbert-space operators in any orthonormal basis `b : OrthonormalBasis n ℂ H`
intertwines `QuantumInformation.krausApply K` with `Matrix.krausChannel`. -/
theorem toMatrix_krausApply {ι : Type*} [Fintype ι] (b : OrthonormalBasis n ℂ H)
    (K : ι → (H →ₗ[ℂ] H)) (ρ : H →ₗ[ℂ] H) :
    LinearMap.toMatrix b.toBasis b.toBasis (krausApply K ρ) =
      Matrix.krausChannel (fun i ↦ LinearMap.toMatrix b.toBasis b.toBasis (K i))
        (LinearMap.toMatrix b.toBasis b.toBasis ρ) := by
  rw [krausApply_def, map_sum, Matrix.krausChannel_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, toMatrix_adjoint_orthonormal]

/-- `QuantumInformation.IsTracePreservingKraus K` holds if and only if the matrix representations
$M_i = [K_i]_b$ in an orthonormal basis $b$ satisfy $\sum_i M_i^\dagger M_i = I_n$. -/
theorem isTracePreservingKraus_iff_sum_toMatrix_eq_one {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis n ℂ H) (K : ι → (H →ₗ[ℂ] H)) :
    IsTracePreservingKraus K ↔
      ∑ i : ι, (LinearMap.toMatrix b.toBasis b.toBasis (K i))ᴴ *
        LinearMap.toMatrix b.toBasis b.toBasis (K i) = 1 := by
  rw [isTracePreservingKraus_iff]
  have hinj := (LinearMap.toMatrix b.toBasis b.toBasis).injective
  rw [← hinj.eq_iff, map_sum, LinearMap.toMatrix_one]
  have hsum : (∑ x : ι, LinearMap.toMatrix b.toBasis b.toBasis (LinearMap.adjoint (K x) * K x)) =
      ∑ i : ι, (LinearMap.toMatrix b.toBasis b.toBasis (K i))ᴴ *
        LinearMap.toMatrix b.toBasis b.toBasis (K i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.toMatrix_mul, toMatrix_adjoint_orthonormal]
  rw [hsum]

/-- An operator $\rho : H \to_{\mathbb{C}} H$ satisfies `QuantumInformation.IsDensityOperator ρ` if
and only if its matrix $[ \rho ]_b$ in an orthonormal basis $b$ satisfies
`Matrix.IsDensityMatrix`. -/
theorem isDensityOperator_iff_toMatrix_isDensityMatrix (b : OrthonormalBasis n ℂ H)
    (ρ : H →ₗ[ℂ] H) :
    IsDensityOperator ρ ↔
      (LinearMap.toMatrix b.toBasis b.toBasis ρ).IsDensityMatrix := by
  rw [isDensityOperator_iff, Matrix.isDensityMatrix_iff,
    LinearMap.trace_eq_matrix_trace ℂ b.toBasis ρ]
  refine and_congr ?_ Iff.rfl
  let M := LinearMap.toMatrix b.toBasis b.toBasis ρ
  constructor
  · intro hpos
    have hH : M.IsHermitian := by
      rw [Matrix.IsHermitian, ← toMatrix_adjoint_orthonormal, hpos.isSymmetric.adjoint_eq]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦ ?_
    let x : H := b.repr.symm (WithLp.toLp 2 v)
    have hMx : b.repr (ρ x) = WithLp.toLp 2 (M *ᵥ v) := by
      ext i
      simp only [M, LinearMap.toMatrix_apply, Matrix.mulVec, dotProduct, b.coe_toBasis_repr_apply,
        b.coe_toBasis]
      have hx_sum : x = ∑ j : n, v j • b j := by
        simpa [x] using (b.sum_repr_symm (WithLp.toLp 2 v)).symm
      conv_lhs => rw [hx_sum]
      simp [map_sum, map_smul, smul_eq_mul, mul_comm]
    have hinner : ⟪x, ρ x⟫_ℂ = star v ⬝ᵥ (M *ᵥ v) := by
      rw [← b.repr.inner_map_map x (ρ x),
        show b.repr x = WithLp.toLp 2 v from b.repr.apply_symm_apply _, hMx]
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [← hinner]
    have hs : ⟪ρ x, x⟫_ℂ = ⟪x, ρ x⟫_ℂ := hpos.1 x x
    have hre : 0 ≤ (⟪x, ρ x⟫_ℂ).re := by
      have hnn : 0 ≤ RCLike.re ⟪ρ x, x⟫_ℂ := hpos.2 x
      rwa [hs] at hnn
    exact Complex.nonneg_iff.mpr ⟨hre, by
      have hconj : starRingEnd ℂ ⟪x, ρ x⟫_ℂ = ⟪ρ x, x⟫_ℂ := inner_conj_symm (𝕜 := ℂ) (ρ x) x
      have hc : starRingEnd ℂ ⟪x, ρ x⟫_ℂ = ⟪x, ρ x⟫_ℂ := hconj.trans hs
      exact (Complex.conj_eq_iff_im.mp hc).symm⟩
  · intro hM
    have hadj : LinearMap.adjoint ρ = ρ := by
      apply (LinearMap.toMatrix b.toBasis b.toBasis).injective
      rw [toMatrix_adjoint_orthonormal, hM.isHermitian.eq]
    have hsymm : ρ.IsSymmetric := fun x y ↦ by
      rw [← LinearMap.adjoint_inner_left, hadj]
    refine ⟨hsymm, fun x ↦ ?_⟩
    let v : n → ℂ := (b.repr x).ofLp
    have hMx : (b.repr (ρ x)).ofLp = M *ᵥ v := by
      ext i
      simp only [M, v, LinearMap.toMatrix_apply, Matrix.mulVec, dotProduct,
        b.coe_toBasis_repr_apply, b.coe_toBasis]
      conv_lhs => rw [← b.sum_repr x]
      simp [map_sum, map_smul, smul_eq_mul, mul_comm]
    have hinner : ⟪x, ρ x⟫_ℂ = star v ⬝ᵥ (M *ᵥ v) := by
      rw [← b.repr.inner_map_map x (ρ x), EuclideanSpace.inner_eq_star_dotProduct, hMx]
      simp [v, dotProduct, mul_comm]
    have hsx : ⟪ρ x, x⟫_ℂ = ⟪x, ρ x⟫_ℂ := hsymm x x
    change 0 ≤ (⟪ρ x, x⟫_ℂ).re
    rw [hsx, hinner]
    exact (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg v)).1

end HilbertSpaceBridge

section BlockEncodingBridge

/-- Given any unitary matrix $U \in \mathrm{U}(\iota \times n)$, slicing at input ancilla state
`anc0 : ι` yields a Stinespring isometry $V \in M_{(n \times \iota) \times n}(\mathbb{C})$ with
$V^\dagger V = I_n$ whose `anc0` Kraus operator is `QuantumInformation.topLeftBlock anc0 U`. -/
def blockEncodingStinespringOp {ι n : Type*} (anc0 : ι)
    (U : Matrix (ι × n) (ι × n) ℂ) : Matrix (n × ι) n ℂ :=
  Matrix.of fun p j ↦ U (p.2, p.1) (anc0, j)

/-- Entrywise evaluation of `blockEncodingStinespringOp`. -/
@[grind =]
theorem blockEncodingStinespringOp_apply {ι n : Type*} (anc0 : ι)
    (U : Matrix (ι × n) (ι × n) ℂ) (p : n × ι) (j : n) :
    blockEncodingStinespringOp anc0 U p j = U (p.2, p.1) (anc0, j) := by rfl

/-- **Block-encoding Stinespring dilation bridge**: for any
`h : QuantumInformation.IsUnitaryBlockEncoding U anc0 A α`, `blockEncodingStinespringOp anc0 U` is a
Stinespring isometry generating a CPTP channel whose `anc0` Kraus branch equals
$(\alpha^{-1}) A$. -/
theorem blockEncoding_stinespringIsometry {ι n : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    {U : Matrix (ι × n) (ι × n) ℂ} {anc0 : ι} {A : Matrix n n ℂ} {α : ℝ}
    (h : IsUnitaryBlockEncoding U anc0 A α) :
    (blockEncodingStinespringOp anc0 U)ᴴ * blockEncodingStinespringOp anc0 U = 1 ∧
      PaperLib.QuantumChannel.IsCPTP (stinespringChannel (blockEncodingStinespringOp anc0 U)) ∧
      stinespringKrausEquiv n n ι (blockEncodingStinespringOp anc0 U) anc0 =
        ((α⁻¹ : ℝ) : ℂ) • A := by
  have hU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp h.mem_unitaryGroup
  have hiso : (blockEncodingStinespringOp anc0 U)ᴴ * blockEncodingStinespringOp anc0 U = 1 := by
    ext j₁ j₂
    have h1 := congr_fun₂ hU (anc0, j₁) (anc0, j₂)
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] at h1
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simpa [blockEncodingStinespringOp_apply, Matrix.one_apply] using h1
  refine ⟨hiso, (stinespringDilation_equiv_krausChannel _).2.2.mpr hiso, ?_⟩
  ext i j
  simpa [stinespringKrausEquiv_apply, blockEncodingStinespringOp_apply,
    topLeftBlock_apply] using congr_fun₂ h.topLeftBlock_eq i j

/-- **Block-encoding post-selected compression**: conjugating $|anc_0\rangle\langle anc_0|$
tensored with $X$ by $U$ and extracting `topLeftBlock anc0` implements the rescaled CP
trace-non-increasing operation $(\alpha^{-2})\,A X A^\dagger$. -/
theorem topLeftBlock_blockEncoding_conj {ι n : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    {U : Matrix (ι × n) (ι × n) ℂ} {anc0 : ι} {A : Matrix n n ℂ} {α : ℝ}
    (h : IsUnitaryBlockEncoding U anc0 A α) (X : Matrix n n ℂ) :
    topLeftBlock anc0
        (U * (Matrix.single anc0 anc0 (1 : ℂ) ⊗ₖ X) * Uᴴ) =
      ((α⁻¹ ^ 2 : ℝ) : ℂ) • (A * X * Aᴴ) := by
  have htop := h.topLeftBlock_eq
  ext i j
  rw [topLeftBlock_apply]
  have hL (p : ι × n) (q : ι × n) :
      (U * (Matrix.single anc0 anc0 (1 : ℂ) ⊗ₖ X)) p q =
        if q.1 = anc0 then ∑ k : n, U p (anc0, k) * X k q.2 else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    split_ifs with hq
    · rw [Finset.sum_eq_single anc0]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [hq]
      · intro c _ hc
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp [Matrix.kroneckerMap_apply, Ne.symm hc]
      · intro h0; exact absurd (Finset.mem_univ anc0) h0
    · refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      simp [Matrix.kroneckerMap_apply, Ne.symm hq]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [hL]
  rw [Finset.sum_eq_single anc0]
  · simp only [↓reduceIte, Matrix.conjTranspose_apply]
    have hU_entry (r s : n) : U (anc0, r) (anc0, s) = ((α⁻¹ : ℝ) : ℂ) * A r s := by
      simpa [topLeftBlock_apply] using congr_fun₂ htop r s
    simp_rw [hU_entry]
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum, star_mul', Complex.star_def, Complex.conj_ofReal,
      Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  · intro c _ hc
    simp [hc]
  · intro h0; exact absurd (Finset.mem_univ anc0) h0

end BlockEncodingBridge

section BipartitePartialTraceBridge

/-- **HilbertTensor vs Matrix right partial trace bridge**: on
`HilbertTensor ℂ (EuclideanSpace ℂ m) (EuclideanSpace ℂ n)`,
`PaperLib.HilbertTensor.partialTraceRightCLM` on a product rank-one operator
`PaperLib.OperatorIdeal.traceClassRankOne (tmul ℂ x₁ y₁) (tmul ℂ x₂ y₂)` has the exact same
matrix in the standard basis as `Matrix.partialTraceRight` of the Kronecker product of outer
products. -/
theorem toMatrix_partialTraceRightCLM_rankOne_tmul {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n]
    (x₁ x₂ : EuclideanSpace ℂ m) (y₁ y₂ : EuclideanSpace ℂ n) :
    let bm := EuclideanSpace.basisFun m ℂ
    LinearMap.toMatrix bm.toBasis bm.toBasis
      (PaperLib.HilbertTensor.partialTraceRightCLM
        (PaperLib.OperatorIdeal.traceClassRankOne (HilbertTensor.tmul ℂ x₁ y₁)
          (HilbertTensor.tmul ℂ x₂ y₂))).toContinuousLinearMap.toLinearMap =
      Matrix.partialTraceRight
        (Matrix.vecMulVec x₁.ofLp (star x₂.ofLp) ⊗ₖ Matrix.vecMulVec y₁.ofLp (star y₂.ofLp)) := by
  intro bm
  rw [PaperLib.HilbertTensor.partialTraceRightCLM_traceClassRankOne_tmul,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
    PaperLib.OperatorIdeal.toContinuousLinearMap_traceClassRankOne,
    Matrix.partialTraceRight_kronecker]
  ext i j
  have htr : (Matrix.vecMulVec y₁.ofLp (star y₂.ofLp)).trace = ⟪y₂, y₁⟫_ℂ := by
    simp [Matrix.trace, Matrix.vecMulVec_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct]
  rw [htr]
  simp [bm, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr, InnerProductSpace.rankOne_apply,
    EuclideanSpace.inner_single_right, Matrix.vecMulVec_apply, mul_comm]

/-- **HilbertTensor vs Matrix left partial trace bridge**:
`PaperLib.HilbertTensor.partialTraceLeftCLM` on product rank-one operators matches
`Matrix.partialTraceLeft` in the standard basis. -/
theorem toMatrix_partialTraceLeftCLM_rankOne_tmul {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    (x₁ x₂ : EuclideanSpace ℂ m) (y₁ y₂ : EuclideanSpace ℂ n) :
    let bn := EuclideanSpace.basisFun n ℂ
    LinearMap.toMatrix bn.toBasis bn.toBasis
      (PaperLib.HilbertTensor.partialTraceLeftCLM
        (PaperLib.OperatorIdeal.traceClassRankOne (HilbertTensor.tmul ℂ x₁ y₁)
          (HilbertTensor.tmul ℂ x₂ y₂))).toContinuousLinearMap.toLinearMap =
      Matrix.partialTraceLeft
        (Matrix.vecMulVec x₁.ofLp (star x₂.ofLp) ⊗ₖ Matrix.vecMulVec y₁.ofLp (star y₂.ofLp)) := by
  intro bn
  rw [PaperLib.HilbertTensor.partialTraceLeftCLM_traceClassRankOne_tmul,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
    PaperLib.OperatorIdeal.toContinuousLinearMap_traceClassRankOne,
    Matrix.partialTraceLeft_kronecker]
  ext i j
  have htr : (Matrix.vecMulVec x₁.ofLp (star x₂.ofLp)).trace = ⟪x₂, x₁⟫_ℂ := by
    simp [Matrix.trace, Matrix.vecMulVec_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct]
  rw [htr]
  simp [bn, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr, InnerProductSpace.rankOne_apply,
    EuclideanSpace.inner_single_right, Matrix.vecMulVec_apply, mul_comm]

end BipartitePartialTraceBridge

end CrossStackBridges

/-! ### Section 6: Concrete Qubit Non-Vacuity Witness -/

section QubitWitness

/-- Concrete qubit witness on `Fin 2`: the completely dephasing channel
$\Phi(X) = E_{00} X E_{00} + E_{11} X E_{11}$ is CPTP with positive semidefinite Choi matrix of
rank $2$, $\mathrm{Tr}_B(J(\Phi)) = I_2$, isometric Stinespring dilation, and unital Heisenberg
dual. -/
private theorem exists_dephasing_cptp_kraus_stinespring_witness_fin_two :
    ∃ (K : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      (V : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ),
      (∑ i : Fin 2, (K i)ᴴ * K i = 1) ∧
      Vᴴ * V = 1 ∧
      Matrix.krausChannel K = stinespringChannel V ∧
      PaperLib.QuantumChannel.IsCPTP (Matrix.krausChannel K) ∧
      (PaperLib.QuantumChannel.choiMatrix (Matrix.krausChannel K)).PosSemidef ∧
      Matrix.partialTraceRight (PaperLib.QuantumChannel.choiMatrix (Matrix.krausChannel K)) = 1 ∧
      Matrix.adjointMap (Matrix.krausChannel K) 1 = 1 ∧
      Matrix.krausChannel K ≠ LinearMap.id := by
  let K : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun i ↦ Matrix.single i i (1 : ℂ)
  let V : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ := (stinespringKrausEquiv (Fin 2) (Fin 2) (Fin 2)).symm K
  have hK : ∑ i : Fin 2, (K i)ᴴ * K i = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [K, Fin.sum_univ_two]
  have hVK : stinespringKrausEquiv (Fin 2) (Fin 2) (Fin 2) V = K :=
    (stinespringKrausEquiv (Fin 2) (Fin 2) (Fin 2)).apply_symm_apply K
  have hV : Vᴴ * V = 1 := by
    rw [conjTranspose_mul_self_eq_sum_stinespringKraus, hVK, hK]
  have hch : stinespringChannel V = Matrix.krausChannel K := by
    rw [stinespringChannel_eq_krausChannel, hVK]
  have hcptp : PaperLib.QuantumChannel.IsCPTP (Matrix.krausChannel K) :=
    (isCPTP_krausChannel_iff K).mpr hK
  have hchoi := (PaperLib.QuantumChannel.isCPTP_iff_choiMatrix (Matrix.krausChannel K)).mp hcptp
  have hunital := (heisenbergDual_unital_iff_tracePreserving (Matrix.krausChannel K)).mpr hcptp.2
  have hne : Matrix.krausChannel K ≠ LinearMap.id := by
    intro hid
    have h01 := congr_fun₂ (congrArg (fun Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ]
      Matrix (Fin 2) (Fin 2) ℂ ↦ Φ (Matrix.single 0 1 1)) hid) 0 1
    simp [K, Matrix.krausChannel_apply, Fin.sum_univ_two, Matrix.single_apply] at h01
  exact ⟨K, V, hK, hV, hch.symm, hcptp, hchoi.1, hchoi.2, hunital, hne⟩

end QubitWitness

end PaperLib.LinearAlgebra.QuantumInformation.CPTPInterop

end

end
