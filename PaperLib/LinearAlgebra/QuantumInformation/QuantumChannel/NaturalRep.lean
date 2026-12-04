module

public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import PaperLib.LinearAlgebra.QuantumInformation.QuantumChannel.Defs

/-!
# Normalized Choi States, Kraus/Stinespring Forms, and Natural Representations of Channels

Foundational matrix representations of finite-dimensional linear superoperators and quantum
channels:

1. **Maximally entangled and normalized Choi states** (`PaperLib.QuantumChannel.maxEntangledVec`,
   `PaperLib.QuantumChannel.maxEntangledState`, `PaperLib.QuantumChannel.choiState`): the
   normalized maximally entangled state $|\Phi\rangle\langle\Phi|$ on $A \times A$, the identity
   $\rho_{C_\Phi} = (\mathrm{id}_A \otimes \Phi)(|\Phi\rangle\langle\Phi|)$, positivity
   equivalence, and unit-trace density-matrix property for CPTP maps.
2. **Kraus ($M_a X M_a^*$) and Stinespring dilation representations**
   (`PaperLib.QuantumChannel.IsKrausRep`, `PaperLib.QuantumChannel.IsStinespringForm`): equivalence
   between Kraus representations and Stinespring dilations via `Matrix.partialTraceRight`,
   trace-preservation characterizations $\sum_a M_a^* M_a = I$ and $V^* V = I$, and existence for
   completely positive maps.
3. **Row-major vectorization and natural (Liouville) superoperator matrix**
   (`PaperLib.QuantumChannel.vectorizeMatrix`, `PaperLib.QuantumChannel.unvectorizeMatrix`,
   `PaperLib.QuantumChannel.vectorizeEquiv`, `PaperLib.QuantumChannel.naturalRep`,
   `PaperLib.QuantumChannel.dualNaturalRep`): isomorphism
   $M_{A \times B}(R) \simeq (A \times B \to R)$,
   `vectorizeMatrix_mul_mul` ($|L X M\rangle = (L \otimes M^{\mathsf{T}})|X\rangle$), functoriality
   (`naturalRep_id`, `naturalRep_comp`, `naturalRep_injective`), Kraus sum
   $\widehat{\Phi} = \sum_a M_a \otimes M_a^*$, and identification
   $\widehat{\Phi}^* = \widehat{\Phi^\dagger}$ for Hermitian-preserving maps.
4. **Concrete `Fin 2` witnesses**: dephasing CPTP witness instantiating Kraus, Stinespring,
   normalized Choi, and natural representations simultaneously, and a non-Hermitian-preserving
   witness $i\,\mathrm{id}$ showing that Hermitian preservation is necessary for
   $\widehat{\Phi}^* = \widehat{\Phi^\dagger}$.

## Main declarations

- `PaperLib.QuantumChannel.maxEntangledVec`, `PaperLib.QuantumChannel.maxEntangledState`,
  `PaperLib.QuantumChannel.choiState`,
  `PaperLib.QuantumChannel.choiState_eq_tensorId_maxEntangledState`,
  `PaperLib.QuantumChannel.choiState_posSemidef_iff`,
  `PaperLib.QuantumChannel.choiState_isDensityMatrix_of_isCPTP`.
- `PaperLib.QuantumChannel.IsKrausRep`,
  `PaperLib.QuantumChannel.isCompletelyPositive_iff_exists_isKrausRep`,
  `PaperLib.QuantumChannel.IsKrausRep.isTracePreserving_iff`,
  `PaperLib.QuantumChannel.IsStinespringForm`, `PaperLib.QuantumChannel.krausOfStinespring`,
  `PaperLib.QuantumChannel.stinespringOfKraus`,
  `PaperLib.QuantumChannel.isStinespringForm_iff_isKrausRep`,
  `PaperLib.QuantumChannel.isCompletelyPositive_iff_exists_isStinespringForm`,
  `PaperLib.QuantumChannel.IsStinespringForm.isTracePreserving_iff`.
- `PaperLib.QuantumChannel.vectorizeMatrix`, `PaperLib.QuantumChannel.unvectorizeMatrix`,
  `PaperLib.QuantumChannel.unvectorizeMatrix_eq_unflattenBipartite`,
  `PaperLib.QuantumChannel.vectorizeEquiv`, `PaperLib.QuantumChannel.vectorizeMatrix_mul_mul`,
  `PaperLib.QuantumChannel.naturalRep`, `PaperLib.QuantumChannel.naturalRep_mulVec_vectorize`,
  `PaperLib.QuantumChannel.naturalRep_id`, `PaperLib.QuantumChannel.naturalRep_comp`,
  `PaperLib.QuantumChannel.naturalRep_injective`,
  `PaperLib.QuantumChannel.IsKrausRep.naturalRep_eq_sum_kronecker`,
  `PaperLib.QuantumChannel.dualNaturalRep`,
  `PaperLib.QuantumChannel.IsHermitianPreserving.dualNaturalRep_eq_naturalRep_adjointMap`,
  `PaperLib.QuantumChannel.IsHermitianPreserving.dualNaturalRep_mulVec_vectorize`.
- `PaperLib.QuantumChannel.exists_kraus_stinespring_naturalRep_witness_fin_two`,
  `PaperLib.QuantumChannel.not_isHermitianPreserving_dualNaturalRep_ne_fin_two`.

## Scope notes

- None.
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace PaperLib.QuantumChannel

/-! ### Section 1: Maximally Entangled State and Normalized Choi State -/

section MaximallyEntangledAndChoiState

/-- Normalized maximally entangled vector $|\Phi_A\rangle = |A|^{-1/2} \sum_{a \in A} |a, a\rangle$
in $A \times A \to \mathbb{C}$. -/
def maxEntangledVec (A : Type*) [Fintype A] [DecidableEq A] : A × A → ℂ :=
  fun p ↦ if p.1 = p.2 then ((Real.sqrt (Fintype.card A) : ℝ)⁻¹ : ℂ) else 0

/-- Definitional expansion of `PaperLib.QuantumChannel.maxEntangledVec`. -/
theorem maxEntangledVec_def (A : Type*) [Fintype A] [DecidableEq A] :
    maxEntangledVec A =
      fun p : A × A ↦ if p.1 = p.2 then ((Real.sqrt (Fintype.card A) : ℝ)⁻¹ : ℂ) else 0 := by
  rfl

/-- Entrywise evaluation of `PaperLib.QuantumChannel.maxEntangledVec`. -/
@[simp, grind =]
theorem maxEntangledVec_apply (A : Type*) [Fintype A] [DecidableEq A] (p : A × A) :
    maxEntangledVec A p =
      if p.1 = p.2 then ((Real.sqrt (Fintype.card A) : ℝ)⁻¹ : ℂ) else 0 := by
  rfl

/-- The maximally entangled vector has unit Euclidean norm squared whenever `A` is nonempty. -/
theorem sum_norm_sq_maxEntangledVec (A : Type*) [Nonempty A] [Fintype A] [DecidableEq A] :
    ∑ p : A × A, ‖maxEntangledVec A p‖ ^ 2 = 1 := by
  have hd : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [Fintype.sum_prod_type]
  have hrow (a : A) : ∑ b : A, ‖maxEntangledVec A (a, b)‖ ^ 2 = (Fintype.card A : ℝ)⁻¹ := by
    rw [Finset.sum_eq_single a]
    · simp only [maxEntangledVec_apply, ↓reduceIte]
      rw [← Complex.ofReal_inv, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt hd.le]
    · intro b _ hb
      simp [maxEntangledVec_apply, hb.symm]
    · intro h; exact False.elim (h (Finset.mem_univ a))
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hd.ne']

/-- Maximally entangled density matrix $|\Phi_A\rangle\langle\Phi_A|$ on $A \times A$. -/
def maxEntangledState (A : Type*) [Fintype A] [DecidableEq A] :
    Matrix (A × A) (A × A) ℂ :=
  Matrix.pureVecDensity (maxEntangledVec A)

/-- Definitional expansion of `PaperLib.QuantumChannel.maxEntangledState`. -/
theorem maxEntangledState_def (A : Type*) [Fintype A] [DecidableEq A] :
    maxEntangledState A = Matrix.pureVecDensity (maxEntangledVec A) := by
  rfl

/-- Entrywise evaluation of `PaperLib.QuantumChannel.maxEntangledState`. -/
@[simp, grind =]
theorem maxEntangledState_apply (A : Type*) [Fintype A] [DecidableEq A] (p q : A × A) :
    maxEntangledState A p q = maxEntangledVec A p * star (maxEntangledVec A q) := by
  rw [maxEntangledState_def, Matrix.pureVecDensity_apply]

/-- Whenever `A` is nonempty, `maxEntangledState A` is a density matrix. -/
theorem maxEntangledState_isDensityMatrix (A : Type*) [Nonempty A] [Fintype A] [DecidableEq A] :
    (maxEntangledState A).IsDensityMatrix := by
  rw [maxEntangledState_def]
  exact Matrix.isDensityMatrix_pureVecDensity (sum_norm_sq_maxEntangledVec A)

/-- Tracing out the second factor of `maxEntangledState A` yields the maximally mixed state
$|A|^{-1} I_A$. -/
theorem partialTraceRight_maxEntangledState (A : Type*) [Nonempty A] [Fintype A]
    [DecidableEq A] :
    (maxEntangledState A).partialTraceRight = (Fintype.card A : ℝ)⁻¹ • (1 : Matrix A A ℂ) := by
  have hd : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  ext a₁ a₂
  rw [maxEntangledState_def, Matrix.partialTraceRight_pureVecDensity, Matrix.mul_apply,
    Matrix.smul_apply, Complex.real_smul]
  rw [Finset.sum_eq_single a₁]
  · simp only [Matrix.unflattenBipartite_apply, Matrix.conjTranspose_apply, maxEntangledVec_apply,
      ↓reduceIte]
    by_cases h : a₁ = a₂
    · subst h
      simp only [↓reduceIte, Matrix.one_apply_eq, mul_one]
      rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
      norm_cast
      rw [← sq, inv_pow, Real.sq_sqrt hd.le]
    · simp [Ne.symm h, h]
  · intro k _ hk
    simp [Matrix.unflattenBipartite_apply, maxEntangledVec_apply, hk.symm]
  · intro h; exact False.elim (h (Finset.mem_univ a₁))

/-- Normalized Choi–Jamiołkowski state $J(\Phi) = |A|^{-1} C_\Phi \in M_{A \times B}(\mathbb{C})$.
-/
def choiState {A B : Type*} [Fintype A] [DecidableEq A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Matrix (A × B) (A × B) ℂ :=
  (Fintype.card A : ℂ)⁻¹ • choiMatrix Φ

/-- Definitional expansion of `PaperLib.QuantumChannel.choiState`. -/
theorem choiState_def {A B : Type*} [Fintype A] [DecidableEq A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    choiState Φ = (Fintype.card A : ℂ)⁻¹ • choiMatrix Φ := by
  rfl

/-- Entrywise evaluation of `PaperLib.QuantumChannel.choiState`. -/
@[simp, grind =]
theorem choiState_apply {A B : Type*} [Fintype A] [DecidableEq A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (p q : A × B) :
    choiState Φ p q = (Fintype.card A : ℂ)⁻¹ * choiMatrix Φ p q := by
  rfl

/-- Jamiołkowski identity: `choiState Φ` equals $(\mathrm{id}_A \otimes \Phi)(|\Phi_A\rangle
\langle\Phi_A|)$. -/
theorem choiState_eq_tensorId_maxEntangledState {A B : Type*} [Fintype A] [DecidableEq A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    choiState Φ = tensorId A Φ (maxEntangledState A) := by
  by_cases hA : IsEmpty A
  · exact Subsingleton.elim _ _
  · have : Nonempty A := not_isEmpty_iff.mp hA
    have hd : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    rw [choiState_apply, choiMatrix_apply, tensorId_apply]
    have hblock :
        (Matrix.of fun i j ↦ maxEntangledState A (a₁, i) (a₂, j)) =
          (Fintype.card A : ℂ)⁻¹ • Matrix.single a₁ a₂ (1 : ℂ) := by
      ext i j
      simp only [Matrix.of_apply, maxEntangledState_apply, maxEntangledVec_apply,
        Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      by_cases hi : a₁ = i <;> by_cases hj : a₂ = j
      · subst hi hj
        simp only [↓reduceIte, and_self, mul_one]
        rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          ← sq, inv_pow, Real.sq_sqrt hd.le, Complex.ofReal_inv, Complex.ofReal_natCast]
      · simp [hi, hj]
      · simp [hi, hj]
      · simp [hi, hj]
    rw [hblock, map_smul, Matrix.smul_apply, smul_eq_mul]

/-- On a nonempty input space, `choiState Φ` is positive semidefinite iff `Φ` is completely
positive. -/
theorem choiState_posSemidef_iff {A B : Type*} [Nonempty A] [Fintype A] [DecidableEq A]
    [Finite B] (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    (choiState Φ).PosSemidef ↔ IsCompletelyPositive Φ := by
  have := Fintype.ofFinite B
  rw [isCompletelyPositive_iff_choiMatrix_posSemidef]
  have hd : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdef : choiState Φ = (Fintype.card A : ℝ)⁻¹ • choiMatrix Φ := by
    rw [choiState_def, ← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsmul := h.smul hd.le
    rw [hdef, smul_smul, mul_inv_cancel₀ hd.ne', one_smul] at hsmul
    exact hsmul
  · rw [hdef]
    exact h.smul (inv_nonneg.mpr hd.le)

/-- For a trace-preserving map, `(choiMatrix Φ).trace = Fintype.card A`. -/
theorem trace_choiMatrix_of_isTracePreserving {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsTracePreserving Φ) :
    (choiMatrix Φ).trace = (Fintype.card A : ℂ) := by
  rw [← Matrix.trace_partialTraceRight,
    (isTracePreserving_iff_partialTraceRight_choiMatrix Φ).mp hΦ, Matrix.trace_one]

/-- On a nonempty input space, a trace-preserving map has unit-trace normalized Choi state. -/
theorem trace_choiState_of_isTracePreserving {A B : Type*}
    [Nonempty A] [Fintype A] [Fintype B] [DecidableEq A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsTracePreserving Φ) :
    (choiState Φ).trace = 1 := by
  have hd : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [choiState_def, Matrix.trace_smul, smul_eq_mul,
    trace_choiMatrix_of_isTracePreserving hΦ, inv_mul_cancel₀ hd]

/-- On a nonempty input space, the normalized Choi state of a CPTP map is a density matrix. -/
theorem choiState_isDensityMatrix_of_isCPTP {A B : Type*}
    [Nonempty A] [Fintype A] [Fintype B] [DecidableEq A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsCPTP Φ) :
    (choiState Φ).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr
    ⟨(choiState_posSemidef_iff Φ).mpr hΦ.isCompletelyPositive,
      trace_choiState_of_isTracePreserving hΦ.isTracePreserving⟩

end MaximallyEntangledAndChoiState

/-! ### Section 2: Kraus and Stinespring Dilation Forms -/

section KrausAndStinespring

/-- Kraus operator-sum representation $\Phi(X) = \sum_{a \in \iota} M_a X M_a^\dagger$. -/
def IsKrausRep {ι A B : Type*} [Fintype ι] [Fintype A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (M : ι → Matrix B A ℂ) : Prop :=
  ∀ X : Matrix A A ℂ, Φ X = ∑ a : ι, M a * X * (M a)ᴴ

/-- Definitional expansion of `PaperLib.QuantumChannel.IsKrausRep`. -/
theorem isKrausRep_def {ι A B : Type*} [Fintype ι] [Fintype A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (M : ι → Matrix B A ℂ) :
    IsKrausRep Φ M = (∀ X : Matrix A A ℂ, Φ X = ∑ a : ι, M a * X * (M a)ᴴ) := by
  rfl

/-- Characterization of `PaperLib.QuantumChannel.IsKrausRep`. -/
@[grind =]
theorem isKrausRep_iff {ι A B : Type*} [Fintype ι] [Fintype A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} {M : ι → Matrix B A ℂ} :
    IsKrausRep Φ M ↔ ∀ X : Matrix A A ℂ, Φ X = ∑ a : ι, M a * X * (M a)ᴴ := by
  rfl

/-- Evaluating a linear map from a Kraus representation. -/
theorem IsKrausRep.apply {ι A B : Type*} [Fintype ι] [Fintype A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} {M : ι → Matrix B A ℂ}
    (hM : IsKrausRep Φ M) (X : Matrix A A ℂ) :
    Φ X = ∑ a : ι, M a * X * (M a)ᴴ :=
  hM X

/-- Every map admitting a finite Kraus representation is completely positive. -/
theorem IsKrausRep.isCompletelyPositive {ι A B : Type*} [Fintype ι] [Fintype A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} {M : ι → Matrix B A ℂ}
    (hM : IsKrausRep Φ M) : IsCompletelyPositive Φ :=
  isCompletelyPositive_of_kraus_mul_conjTranspose M hM

/-- Existence of a Kraus representation characterizes complete positivity. -/
theorem isCompletelyPositive_iff_exists_isKrausRep {A B : Type*} [Fintype A] [Fintype B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsCompletelyPositive Φ ↔ ∃ M : (A × B) → Matrix B A ℂ, IsKrausRep Φ M :=
  isCompletelyPositive_iff_exists_kraus_mul_conjTranspose Φ

/-- A map given by Kraus operators `M` is trace-preserving iff `∑ a, (M a)ᴴ * M a = 1`. -/
theorem IsKrausRep.isTracePreserving_iff {ι A B : Type*}
    [Fintype ι] [Fintype A] [Fintype B] [DecidableEq A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} {M : ι → Matrix B A ℂ}
    (hM : IsKrausRep Φ M) :
    IsTracePreserving Φ ↔ ∑ a : ι, (M a)ᴴ * M a = 1 := by
  refine ⟨fun hTP ↦ ?_, fun hsum X ↦ ?_⟩
  · ext a₁ a₂
    have htr : ((∑ a : ι, (M a)ᴴ * M a) * Matrix.single a₂ a₁ (1 : ℂ)).trace =
        (∑ a : ι, (M a)ᴴ * M a) a₁ a₂ := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single a₁]
      · rw [Finset.sum_eq_single a₂]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact False.elim (h (Finset.mem_univ a₂))
      · intro i _ hi
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp [Ne.symm hi]
      · intro h; exact False.elim (h (Finset.mem_univ a₁))
    have hΦsingle :
        ((∑ a : ι, (M a)ᴴ * M a) * Matrix.single a₂ a₁ (1 : ℂ)).trace =
          (Φ (Matrix.single a₂ a₁ (1 : ℂ))).trace := by
      rw [Finset.sum_mul, Matrix.trace_sum, hM (Matrix.single a₂ a₁ (1 : ℂ)), Matrix.trace_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Matrix.mul_assoc ((M a)ᴴ), Matrix.trace_mul_comm (M a)ᴴ]
    have h1 : (Matrix.single a₂ a₁ (1 : ℂ)).trace = (1 : Matrix A A ℂ) a₁ a₂ := by
      by_cases h : a₁ = a₂
      · subst h; simp
      · simp only [Matrix.trace, Matrix.diag_apply, Matrix.single_apply, Matrix.one_apply_ne h]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hk : a₂ = k
        · subst hk; simp [h]
        · simp [hk]
    rw [← htr, hΦsingle, hTP (Matrix.single a₂ a₁ (1 : ℂ)), h1]
  · rw [hM X, Matrix.trace_sum]
    have hcyc : ∑ a : ι, (M a * X * (M a)ᴴ).trace = ∑ a : ι, ((M a)ᴴ * M a * X).trace := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Matrix.trace_mul_comm (M a * X) (M a)ᴴ, ← Matrix.mul_assoc]
    rw [hcyc, ← Matrix.trace_sum, ← Finset.sum_mul, hsum, Matrix.one_mul]

/-- A map given by Kraus operators `M` is CPTP iff `∑ a, (M a)ᴴ * M a = 1`. -/
theorem IsKrausRep.isCPTP_iff {ι A B : Type*}
    [Fintype ι] [Fintype A] [Fintype B] [DecidableEq A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} {M : ι → Matrix B A ℂ}
    (hM : IsKrausRep Φ M) :
    IsCPTP Φ ↔ ∑ a : ι, (M a)ᴴ * M a = 1 :=
  ⟨fun h ↦ hM.isTracePreserving_iff.mp h.isTracePreserving,
   fun h ↦ ⟨hM.isCompletelyPositive, hM.isTracePreserving_iff.mpr h⟩⟩

/-- Stinespring dilation form $\Phi(X) = \mathrm{Tr}_E[V X V^\dagger]$ for
$V \in M_{(B \times E) \times A}(\mathbb{C})$. -/
def IsStinespringForm {A B E : Type*} [Fintype A] [Fintype E]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (V : Matrix (B × E) A ℂ) : Prop :=
  ∀ X : Matrix A A ℂ, Φ X = Matrix.partialTraceRight (V * X * Vᴴ)

/-- Definitional expansion of `PaperLib.QuantumChannel.IsStinespringForm`. -/
theorem isStinespringForm_def {A B E : Type*} [Fintype A] [Fintype E]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (V : Matrix (B × E) A ℂ) :
    IsStinespringForm Φ V =
      (∀ X : Matrix A A ℂ, Φ X = Matrix.partialTraceRight (V * X * Vᴴ)) := by
  rfl

/-- Characterization of `PaperLib.QuantumChannel.IsStinespringForm`. -/
@[grind =]
theorem isStinespringForm_iff {A B E : Type*} [Fintype A] [Fintype E]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} {V : Matrix (B × E) A ℂ} :
    IsStinespringForm Φ V ↔ ∀ X : Matrix A A ℂ, Φ X = Matrix.partialTraceRight (V * X * Vᴴ) := by
  rfl

/-- Extract Kraus operators $M_e \in M_{B \times A}(\mathbb{C})$ from a Stinespring isometry/map
$V \in M_{(B \times E) \times A}(\mathbb{C})$. -/
def krausOfStinespring {A B E : Type*} (V : Matrix (B × E) A ℂ) : E → Matrix B A ℂ :=
  fun e ↦ Matrix.of fun b a ↦ V (b, e) a

/-- Definitional expansion of `PaperLib.QuantumChannel.krausOfStinespring`. -/
theorem krausOfStinespring_def {A B E : Type*} (V : Matrix (B × E) A ℂ) :
    krausOfStinespring V = fun e ↦ Matrix.of fun b a ↦ V (b, e) a := by
  rfl

/-- Entrywise evaluation of `PaperLib.QuantumChannel.krausOfStinespring`. -/
@[simp, grind =]
theorem krausOfStinespring_apply {A B E : Type*} (V : Matrix (B × E) A ℂ) (e : E) (b : B)
    (a : A) : krausOfStinespring V e b a = V (b, e) a := by
  rfl

/-- Assemble a Stinespring operator $V \in M_{(B \times E) \times A}(\mathbb{C})$ from a family
of Kraus operators $M : E \to M_{B \times A}(\mathbb{C})$. -/
def stinespringOfKraus {A B E : Type*} (M : E → Matrix B A ℂ) : Matrix (B × E) A ℂ :=
  Matrix.of fun p a ↦ M p.2 p.1 a

/-- Definitional expansion of `PaperLib.QuantumChannel.stinespringOfKraus`. -/
theorem stinespringOfKraus_def {A B E : Type*} (M : E → Matrix B A ℂ) :
    stinespringOfKraus M = Matrix.of fun p a ↦ M p.2 p.1 a := by
  rfl

/-- Entrywise evaluation of `PaperLib.QuantumChannel.stinespringOfKraus`. -/
@[simp, grind =]
theorem stinespringOfKraus_apply {A B E : Type*} (M : E → Matrix B A ℂ) (p : B × E) (a : A) :
    stinespringOfKraus M p a = M p.2 p.1 a := by
  rfl

/-- `krausOfStinespring` cancels `stinespringOfKraus`. -/
@[simp]
theorem krausOfStinespring_stinespringOfKraus {A B E : Type*} (M : E → Matrix B A ℂ) :
    krausOfStinespring (stinespringOfKraus M) = M := by
  ext e b a; simp

/-- `stinespringOfKraus` cancels `krausOfStinespring`. -/
@[simp]
theorem stinespringOfKraus_krausOfStinespring {A B E : Type*} (V : Matrix (B × E) A ℂ) :
    stinespringOfKraus (krausOfStinespring V) = V := by
  ext ⟨b, e⟩ a; simp

private lemma partialTraceRight_stinespring_mul_eq {A B E : Type*} [Fintype A] [Fintype E]
    (V : Matrix (B × E) A ℂ) (X : Matrix A A ℂ) :
    Matrix.partialTraceRight (V * X * Vᴴ) =
      ∑ e : E, krausOfStinespring V e * X * (krausOfStinespring V e)ᴴ := by
  ext b₁ b₂
  simp only [Matrix.partialTraceRight_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, krausOfStinespring_apply]

/-- A Stinespring representation `IsStinespringForm Φ V` is equivalent to the Kraus
representation `IsKrausRep Φ (krausOfStinespring V)`. -/
theorem isStinespringForm_iff_isKrausRep {A B E : Type*} [Fintype A] [Fintype E]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (V : Matrix (B × E) A ℂ) :
    IsStinespringForm Φ V ↔ IsKrausRep Φ (krausOfStinespring V) := by
  simp only [isStinespringForm_iff, isKrausRep_iff]
  refine forall_congr' fun X ↦ ?_
  rw [partialTraceRight_stinespring_mul_eq V X]

/-- `stinespringOfKraus M` satisfies `IsStinespringForm Φ` iff `M` satisfies `IsKrausRep Φ`. -/
theorem isStinespringForm_stinespringOfKraus_iff {A B E : Type*} [Fintype A] [Fintype E]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (M : E → Matrix B A ℂ) :
    IsStinespringForm Φ (stinespringOfKraus M) ↔ IsKrausRep Φ M := by
  rw [isStinespringForm_iff_isKrausRep, krausOfStinespring_stinespringOfKraus]

/-- Every map with a Stinespring dilation form is completely positive. -/
theorem IsStinespringForm.isCompletelyPositive {A B E : Type*} [Fintype A]
    [Fintype E] {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} {V : Matrix (B × E) A ℂ}
    (hV : IsStinespringForm Φ V) : IsCompletelyPositive Φ :=
  ((isStinespringForm_iff_isKrausRep Φ V).mp hV).isCompletelyPositive

/-- Existence of a Stinespring form characterizes complete positivity. -/
theorem isCompletelyPositive_iff_exists_isStinespringForm {A B : Type*} [Fintype A] [Fintype B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsCompletelyPositive Φ ↔
      ∃ V : Matrix (B × (A × B)) A ℂ, IsStinespringForm Φ V := by
  rw [isCompletelyPositive_iff_exists_isKrausRep]
  refine ⟨fun ⟨M, hM⟩ ↦ ⟨stinespringOfKraus M,
      (isStinespringForm_stinespringOfKraus_iff Φ M).mpr hM⟩,
    fun ⟨V, hV⟩ ↦ ⟨krausOfStinespring V, (isStinespringForm_iff_isKrausRep Φ V).mp hV⟩⟩

/-- A map with Stinespring form `V` is trace-preserving iff `V` is an isometry (`Vᴴ * V = 1`). -/
theorem IsStinespringForm.isTracePreserving_iff {A B E : Type*}
    [Fintype A] [Fintype B] [Fintype E] [DecidableEq A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} {V : Matrix (B × E) A ℂ}
    (hV : IsStinespringForm Φ V) :
    IsTracePreserving Φ ↔ Vᴴ * V = 1 := by
  have hK := (isStinespringForm_iff_isKrausRep Φ V).mp hV
  rw [hK.isTracePreserving_iff]
  have hsum_eq : ∑ e : E, (krausOfStinespring V e)ᴴ * krausOfStinespring V e = Vᴴ * V := by
    ext a₁ a₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      krausOfStinespring_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  rw [hsum_eq]

/-- A map with Stinespring form `V` is CPTP iff `Vᴴ * V = 1`. -/
theorem IsStinespringForm.isCPTP_iff {A B E : Type*}
    [Fintype A] [Fintype B] [Fintype E] [DecidableEq A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} {V : Matrix (B × E) A ℂ}
    (hV : IsStinespringForm Φ V) :
    IsCPTP Φ ↔ Vᴴ * V = 1 :=
  ⟨fun h ↦ hV.isTracePreserving_iff.mp h.isTracePreserving,
   fun h ↦ ⟨hV.isCompletelyPositive, hV.isTracePreserving_iff.mpr h⟩⟩

end KrausAndStinespring

/-! ### Section 3: Row-Major Vectorization and Natural Superoperator Representation -/

section VectorizationAndNaturalRep

/-- Row-major matrix vectorization $X \mapsto |X\rangle$ in $A \times B \to R$. -/
def vectorizeMatrix {A B R : Type*} (X : Matrix A B R) : A × B → R :=
  fun p ↦ X p.1 p.2

/-- Definitional expansion of `PaperLib.QuantumChannel.vectorizeMatrix`. -/
theorem vectorizeMatrix_def {A B R : Type*} (X : Matrix A B R) :
    vectorizeMatrix X = fun p : A × B ↦ X p.1 p.2 := by
  rfl

/-- Entrywise evaluation of `PaperLib.QuantumChannel.vectorizeMatrix`. -/
@[simp, grind =]
theorem vectorizeMatrix_apply {A B R : Type*} (X : Matrix A B R) (p : A × B) :
    vectorizeMatrix X p = X p.1 p.2 := by
  rfl

/-- Inverse row-major unvectorization mapping $A \times B \to R$ back to `Matrix A B R`,
reusing `Matrix.unflattenBipartite`. -/
def unvectorizeMatrix {A B R : Type*} (v : A × B → R) : Matrix A B R :=
  Matrix.unflattenBipartite v

/-- Identification of `PaperLib.QuantumChannel.unvectorizeMatrix` with
`Matrix.unflattenBipartite`. -/
theorem unvectorizeMatrix_eq_unflattenBipartite {A B R : Type*} (v : A × B → R) :
    unvectorizeMatrix v = Matrix.unflattenBipartite v := by
  rfl

/-- Definitional expansion of `PaperLib.QuantumChannel.unvectorizeMatrix`. -/
theorem unvectorizeMatrix_def {A B R : Type*} (v : A × B → R) :
    unvectorizeMatrix v = Matrix.of fun i j ↦ v (i, j) := by
  rfl

/-- Entrywise evaluation of `PaperLib.QuantumChannel.unvectorizeMatrix`. -/
@[simp, grind =]
theorem unvectorizeMatrix_apply {A B R : Type*} (v : A × B → R) (i : A) (j : B) :
    unvectorizeMatrix v i j = v (i, j) :=
  Matrix.unflattenBipartite_apply v i j

/-- `vectorizeMatrix` cancels `unvectorizeMatrix`. -/
@[simp]
theorem vectorizeMatrix_unvectorizeMatrix {A B R : Type*} (v : A × B → R) :
    vectorizeMatrix (unvectorizeMatrix v) = v := by
  ext ⟨_, _⟩; rfl

/-- `unvectorizeMatrix` cancels `vectorizeMatrix`. -/
@[simp]
theorem unvectorizeMatrix_vectorizeMatrix {A B R : Type*} (X : Matrix A B R) :
    unvectorizeMatrix (vectorizeMatrix X) = X := by
  ext _ _; rfl

/-- `R`-linear equivalence $M_{A \times B}(R) \simeq_R (A \times B \to R)$ given by row-major
vectorization. -/
def vectorizeEquiv (A B R : Type*) [Semiring R] : Matrix A B R ≃ₗ[R] (A × B → R) where
  toFun := vectorizeMatrix
  invFun := unvectorizeMatrix
  left_inv := unvectorizeMatrix_vectorizeMatrix
  right_inv := vectorizeMatrix_unvectorizeMatrix
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `PaperLib.QuantumChannel.vectorizeEquiv`. -/
@[simp, grind =]
theorem vectorizeEquiv_apply {A B R : Type*} [Semiring R] (X : Matrix A B R) :
    vectorizeEquiv A B R X = vectorizeMatrix X := by
  rfl

/-- Evaluation of the inverse of `PaperLib.QuantumChannel.vectorizeEquiv`. -/
@[simp, grind =]
theorem vectorizeEquiv_symm_apply {A B R : Type*} [Semiring R] (v : A × B → R) :
    (vectorizeEquiv A B R).symm v = unvectorizeMatrix v := by
  rfl

/-- Row-major Roth vectorization identity $|L X M\rangle = (L \otimes M^{\mathsf{T}}) |X\rangle$.
-/
theorem vectorizeMatrix_mul_mul {A B C D R : Type*} [Fintype B] [Fintype C] [CommSemiring R]
    (L : Matrix A B R) (X : Matrix B C R) (M : Matrix C D R) :
    vectorizeMatrix (L * X * M) = (L ⊗ₖ Mᵀ) *ᵥ vectorizeMatrix X := by
  ext ⟨a, d⟩
  simp only [vectorizeMatrix_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.kronecker_apply, Matrix.transpose_apply, Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  rw [mul_comm (X b c)]

/-- Natural (Liouville / superoperator) matrix representation of a linear map
$\Phi : M_A(R) \to_R M_B(R)$ in the row-major matrix-unit basis. -/
def naturalRep {A B R : Type*} [CommSemiring R] [DecidableEq A]
    (Φ : Matrix A A R →ₗ[R] Matrix B B R) : Matrix (B × B) (A × A) R :=
  Matrix.of fun q p ↦ Φ (Matrix.single p.1 p.2 (1 : R)) q.1 q.2

/-- Definitional expansion of `PaperLib.QuantumChannel.naturalRep`. -/
theorem naturalRep_def {A B R : Type*} [CommSemiring R] [DecidableEq A]
    (Φ : Matrix A A R →ₗ[R] Matrix B B R) :
    naturalRep Φ = Matrix.of fun q p ↦ Φ (Matrix.single p.1 p.2 (1 : R)) q.1 q.2 := by
  rfl

/-- Entrywise evaluation of `PaperLib.QuantumChannel.naturalRep`. -/
@[simp, grind =]
theorem naturalRep_apply {A B R : Type*} [CommSemiring R] [DecidableEq A]
    (Φ : Matrix A A R →ₗ[R] Matrix B B R) (q : B × B) (p : A × A) :
    naturalRep Φ q p = Φ (Matrix.single p.1 p.2 (1 : R)) q.1 q.2 := by
  rfl

private lemma matrix_eq_sum_single_ring {A R : Type*} [Fintype A] [DecidableEq A] [Semiring R]
    (X : Matrix A A R) :
    X = ∑ a₁ : A, ∑ a₂ : A, X a₁ a₂ • Matrix.single a₁ a₂ (1 : R) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro a₂ _ ha₂; rw [Matrix.single_apply_of_col_ne _ _ ha₂, mul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ j))
  · intro a₁ _ ha₁
    exact Finset.sum_eq_zero fun a₂ _ ↦ by rw [Matrix.single_apply_of_row_ne ha₁, mul_zero]
  · intro h; exact False.elim (h (Finset.mem_univ i))

/-- Fundamental action of `naturalRep Φ`: $\widehat{\Phi} |X\rangle = |\Phi(X)\rangle$. -/
theorem naturalRep_mulVec_vectorize {A B R : Type*} [CommSemiring R] [Fintype A] [DecidableEq A]
    (Φ : Matrix A A R →ₗ[R] Matrix B B R) (X : Matrix A A R) :
    naturalRep Φ *ᵥ vectorizeMatrix X = vectorizeMatrix (Φ X) := by
  ext ⟨b₁, b₂⟩
  conv_rhs => rw [matrix_eq_sum_single_ring X]
  simp only [Matrix.mulVec, dotProduct, naturalRep_apply, vectorizeMatrix_apply,
    Fintype.sum_prod_type, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ ?_
  rw [mul_comm]

/-- The natural representation of the identity superoperator is the identity matrix. -/
@[simp]
theorem naturalRep_id {A R : Type*} [CommSemiring R] [DecidableEq A] :
    naturalRep (LinearMap.id : Matrix A A R →ₗ[R] Matrix A A R) = 1 := by
  ext ⟨a₁, a₂⟩ ⟨i₁, i₂⟩
  simp only [naturalRep_apply, LinearMap.id_apply, Matrix.single_apply, Matrix.one_apply,
    Prod.ext_iff]
  by_cases h1 : i₁ = a₁
  · subst h1
    by_cases h2 : i₂ = a₂
    · subst h2; simp
    · simp [h2, Ne.symm h2]
  · simp [h1, Ne.symm h1]

/-- Composition functoriality for `naturalRep`: $\widehat{\Psi \circ \Phi} = \widehat{\Psi}
\widehat{\Phi}$. -/
theorem naturalRep_comp {A B C R : Type*} [CommSemiring R] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (Ψ : Matrix B B R →ₗ[R] Matrix C C R) (Φ : Matrix A A R →ₗ[R] Matrix B B R) :
    naturalRep (Ψ.comp Φ) = naturalRep Ψ * naturalRep Φ := by
  ext ⟨c₁, c₂⟩ ⟨a₁, a₂⟩
  have hcol : (fun b : B × B ↦ naturalRep Φ b (a₁, a₂)) =
      vectorizeMatrix (Φ (Matrix.single a₁ a₂ (1 : R))) := by
    ext ⟨b₁, b₂⟩; rfl
  have hact := congrFun (naturalRep_mulVec_vectorize Ψ (Φ (Matrix.single a₁ a₂ (1 : R)))) (c₁, c₂)
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hcol] using hact.symm

/-- The natural representation of the zero superoperator is zero. -/
@[simp, grind =]
theorem naturalRep_zero {A B R : Type*} [CommSemiring R] [DecidableEq A] :
    naturalRep (0 : Matrix A A R →ₗ[R] Matrix B B R) = 0 := by
  ext _ _; simp

/-- The natural representation is additive. -/
@[simp, grind =]
theorem naturalRep_add {A B R : Type*} [CommSemiring R] [DecidableEq A]
    (Φ Ψ : Matrix A A R →ₗ[R] Matrix B B R) :
    naturalRep (Φ + Ψ) = naturalRep Φ + naturalRep Ψ := by
  ext _ _; simp

/-- The natural representation commutes with scalar multiplication. -/
@[simp, grind =]
theorem naturalRep_smul {A B R : Type*} [CommSemiring R] [DecidableEq A] (c : R)
    (Φ : Matrix A A R →ₗ[R] Matrix B B R) :
    naturalRep (c • Φ) = c • naturalRep Φ := by
  ext _ _; simp

/-- The map `Φ ↦ naturalRep Φ` is injective on linear superoperators. -/
theorem naturalRep_injective {A B R : Type*} [CommSemiring R] [Finite A] [DecidableEq A] :
    Function.Injective (naturalRep (A := A) (B := B) (R := R)) := by
  have := Fintype.ofFinite A
  intro Φ Ψ h
  ext X b₁ b₂
  have hvec := congrArg (fun M ↦ (M *ᵥ vectorizeMatrix X) (b₁, b₂)) h
  simpa [naturalRep_mulVec_vectorize] using hvec

/-- From a Kraus representation $\Phi(X) = \sum_a M_a X M_a^\dagger$, the natural representation
equals $\sum_a M_a \otimes M_a^*$. -/
theorem IsKrausRep.naturalRep_eq_sum_kronecker {ι A B : Type*}
    [Fintype ι] [Fintype A] [DecidableEq A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} {M : ι → Matrix B A ℂ}
    (hM : IsKrausRep Φ M) :
    naturalRep Φ = ∑ a : ι, M a ⊗ₖ (M a).map star := by
  ext ⟨b₁, b₂⟩ ⟨a₁, a₂⟩
  simp only [naturalRep_apply, hM (Matrix.single a₁ a₂ (1 : ℂ)), Matrix.sum_apply,
    Matrix.kronecker_apply, Matrix.map_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single a₂]
  · rw [Finset.sum_eq_single a₁]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact False.elim (h (Finset.mem_univ a₁))
  · intro l _ hl
    have h0 : (∑ k : A, M a b₁ k * if a₁ = k ∧ a₂ = l then (1 : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm hl]
    rw [h0, zero_mul]
  · intro h; exact False.elim (h (Finset.mem_univ a₂))

/-- Dual natural representation `(naturalRep Φ)ᴴ` of a linear superoperator. -/
def dualNaturalRep {A B R : Type*} [CommSemiring R] [Star R] [DecidableEq A]
    (Φ : Matrix A A R →ₗ[R] Matrix B B R) : Matrix (A × A) (B × B) R :=
  (naturalRep Φ)ᴴ

/-- Definitional expansion of `PaperLib.QuantumChannel.dualNaturalRep`. -/
theorem dualNaturalRep_def {A B R : Type*} [CommSemiring R] [Star R] [DecidableEq A]
    (Φ : Matrix A A R →ₗ[R] Matrix B B R) :
    dualNaturalRep Φ = (naturalRep Φ)ᴴ := by
  rfl

/-- Entrywise evaluation of `PaperLib.QuantumChannel.dualNaturalRep`. -/
@[simp, grind =]
theorem dualNaturalRep_apply {A B R : Type*} [CommSemiring R] [Star R] [DecidableEq A]
    (Φ : Matrix A A R →ₗ[R] Matrix B B R) (p : A × A) (q : B × B) :
    dualNaturalRep Φ p q = star (naturalRep Φ q p) := by
  rfl

/-- For any Hermitian-preserving linear superoperator $\Phi$, the conjugate transpose of its
natural representation equals the natural representation of its Hilbert–Schmidt dual:
$(\widehat{\Phi})^\dagger = \widehat{\Phi^\dagger}$. -/
theorem IsHermitianPreserving.dualNaturalRep_eq_naturalRep_adjointMap {A B : Type*}
    [Fintype B] [DecidableEq A] [DecidableEq B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHermitianPreserving Φ) :
    dualNaturalRep Φ = naturalRep (Matrix.adjointMap Φ) := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [dualNaturalRep_apply, naturalRep_apply, Matrix.adjointMap_apply]
  have hsingle : (Matrix.single a₁ a₂ (1 : ℂ))ᴴ = Matrix.single a₂ a₁ (1 : ℂ) := by
    ext i j; simp [Matrix.single_apply, and_comm]
  have hmap : star (Φ (Matrix.single a₁ a₂ (1 : ℂ)) b₁ b₂) =
      Φ (Matrix.single a₂ a₁ (1 : ℂ)) b₂ b₁ := by
    have h := congrFun (congrFun (hΦ.map_conjTranspose (Matrix.single a₁ a₂ (1 : ℂ))).symm b₂) b₁
    simpa [hsingle, Matrix.conjTranspose_apply] using h
  have htr : (Matrix.single b₁ b₂ (1 : ℂ) * Φ (Matrix.single a₂ a₁ (1 : ℂ))).trace =
      Φ (Matrix.single a₂ a₁ (1 : ℂ)) b₂ b₁ := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single b₁]
    · rw [Finset.sum_eq_single b₂]
      · simp
      · intro l _ hl; simp [Ne.symm hl]
      · intro h; exact False.elim (h (Finset.mem_univ b₂))
    · intro k _ hk
      exact Finset.sum_eq_zero fun l _ ↦ by simp [Ne.symm hk]
    · intro h; exact False.elim (h (Finset.mem_univ b₁))
  exact hmap.trans htr.symm

/-- For a Hermitian-preserving linear superoperator, `dualNaturalRep Φ` acts on vectorized matrices
as the Hilbert–Schmidt dual `Matrix.adjointMap Φ`. -/
theorem IsHermitianPreserving.dualNaturalRep_mulVec_vectorize {A B : Type*}
    [Fintype B] [DecidableEq A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHermitianPreserving Φ)
    (P : Matrix B B ℂ) :
    dualNaturalRep Φ *ᵥ vectorizeMatrix P = vectorizeMatrix (Matrix.adjointMap Φ P) := by
  classical
  rw [hΦ.dualNaturalRep_eq_naturalRep_adjointMap, naturalRep_mulVec_vectorize]

end VectorizationAndNaturalRep

/-! ### Section 4: Concrete `Fin 2` Witnesses and Hypothesis Sharpness -/

section Witnesses

/-- Positive qubit witness: the full dephasing channel `Φ(X) = (X + Z X Z) / 2` on `Fin 2`
satisfies `IsKrausRep`, `IsStinespringForm`, `IsCPTP`, `(choiState Φ).IsDensityMatrix`,
`naturalRep Φ = ∑ a, M a ⊗ₖ (M a).map star`, `dualNaturalRep Φ = naturalRep (adjointMap Φ)`, and
`Φ ≠ LinearMap.id`. -/
theorem exists_kraus_stinespring_naturalRep_witness_fin_two :
    ∃ (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
      (M : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
      IsKrausRep Φ M ∧ IsStinespringForm Φ (stinespringOfKraus M) ∧ IsCPTP Φ ∧
        (choiState Φ).IsDensityMatrix ∧ naturalRep Φ = ∑ a : Fin 2, M a ⊗ₖ (M a).map star ∧
        dualNaturalRep Φ = naturalRep (Matrix.adjointMap Φ) ∧ Φ ≠ LinearMap.id := by
  let Z : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]
  let M : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun a ↦
    if a = 0 then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • 1 else ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • Z
  let Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun X ↦ ∑ a : Fin 2, M a * X * (M a)ᴴ
      map_add' := fun X Y ↦ by
        simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
      map_smul' := fun c X ↦ by
        simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum] }
  have hM : IsKrausRep Φ M := fun _ ↦ rfl
  have hS : IsStinespringForm Φ (stinespringOfKraus M) :=
    (isStinespringForm_stinespringOfKraus_iff Φ M).mpr hM
  have hs2 : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (1 / 2 : ℂ) := by
    norm_cast
    rw [← sq, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hM0 : (M 0)ᴴ * M 0 = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, hs2]
  have hM1 : (M 1)ᴴ * M 1 = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Z, Matrix.mul_apply, Fin.sum_univ_two, hs2]
  have hsum : ∑ a : Fin 2, (M a)ᴴ * M a = 1 := by
    rw [Fin.sum_univ_two, hM0, hM1, ← add_smul]
    norm_num
  have hCPTP : IsCPTP Φ := hM.isCPTP_iff.mpr hsum
  have hne : Φ ≠ LinearMap.id := by
    intro hid
    have h01 := congrArg (fun T : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ ↦
      T (Matrix.single 0 1 1) 0 1) hid
    simp [Φ, M, Z, Fin.sum_univ_two] at h01
  exact ⟨Φ, M, hM, hS, hCPTP, choiState_isDensityMatrix_of_isCPTP hCPTP,
    hM.naturalRep_eq_sum_kronecker,
    hCPTP.isHermitianPreserving.dualNaturalRep_eq_naturalRep_adjointMap, hne⟩

/-- Sharpness witness for `IsHermitianPreserving.dualNaturalRep_eq_naturalRep_adjointMap`: on
`Fin 2`, `Φ := Complex.I • LinearMap.id` is not Hermitian-preserving and satisfies
`dualNaturalRep Φ ≠ naturalRep (Matrix.adjointMap Φ)`. -/
theorem not_isHermitianPreserving_dualNaturalRep_ne_fin_two :
    let Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ := Complex.I • LinearMap.id
    ¬ IsHermitianPreserving Φ ∧ dualNaturalRep Φ ≠ naturalRep (Matrix.adjointMap Φ) := by
  intro Φ
  refine ⟨fun hHP ↦ ?_, fun heq ↦ ?_⟩
  · have h1 : (Φ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ 0 0 = -Complex.I := by simp [Φ]
    have h2 : Φ (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = Complex.I := by simp [Φ]
    have heq := congrFun (congrFun (hHP 1 Matrix.isHermitian_one).eq 0) 0
    change (Φ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ 0 0 = Φ 1 0 0 at heq
    rw [h1, h2] at heq
    have him := congrArg Complex.im heq
    norm_num at him
  · have hL : dualNaturalRep Φ (0, 0) (0, 0) = -Complex.I := by simp [Φ]
    have hR : naturalRep (Matrix.adjointMap Φ) (0, 0) (0, 0) = Complex.I := by simp [Φ]
    have h00 := congrArg (fun M ↦ M (0, 0) (0, 0)) heq
    rw [hL, hR] at h00
    have him := congrArg Complex.im h00
    norm_num at him

end Witnesses

end PaperLib.QuantumChannel
