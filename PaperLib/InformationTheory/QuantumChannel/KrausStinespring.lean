module

public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import PaperLib.LinearAlgebra.QuantumInformation.QuantumChannel.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.QuantumChannel.ReducedChannel
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Kraus Representations, Stinespring Dilations, and Canonical Quantum Channels

Kraus operator-sum characterizations and representations for quantum channels (`IsCPTP`) over `ℂ`,
unitary Stinespring dilations, and canonical unitary conjugation and partial-trace quantum channels
built directly on `PaperLib.InformationTheory.QuantumEntropy.QuantumChannels`,
`PaperLib.LinearAlgebra.QuantumInformation.QuantumChannel.Defs`, and
`PaperLib.LinearAlgebra.QuantumInformation.QuantumChannel.ReducedChannel` under standard Lean
axioms.

## Main declarations

- **Kraus operator-sum superoperators**: `QuantumChannel.isCompletelyPositive_krausChannel`,
  `QuantumChannel.isTracePreserving_krausChannel_iff`, `QuantumChannel.isCPTP_krausChannel_iff`,
  `QuantumChannel.exists_kraus_of_isCPTP`.
- **Stinespring dilations**: `QuantumChannel.stinespringSuperoperator`,
  `QuantumChannel.stinespringSuperoperator_def`, `QuantumChannel.stinespringSuperoperator_apply`,
  `QuantumChannel.isCompletelyPositive_stinespringSuperoperator`,
  `QuantumChannel.isTracePreserving_stinespringSuperoperator`,
  `QuantumChannel.isCPTP_stinespringSuperoperator`, `QuantumChannel.exists_stinespring_of_isCPTP`.
- **Canonical unitary and partial-trace channels**:
  `QuantumChannel.isCompletelyPositive_unitaryMap`, `QuantumChannel.isTracePreserving_unitaryMap`,
  `QuantumChannel.partialTraceRightLinearMap`, `QuantumChannel.partialTraceRightLinearMap_def`,
  `QuantumChannel.partialTraceRightLinearMap_apply`,
  `QuantumChannel.isCompletelyPositive_partialTraceRightLinearMap`,
  `QuantumChannel.isTracePreserving_partialTraceRightLinearMap`,
  `QuantumChannel.isCPTP_partialTraceRightLinearMap`,
  `QuantumChannel.partialTraceLeftLinearMap`, `QuantumChannel.partialTraceLeftLinearMap_def`,
  `QuantumChannel.partialTraceLeftLinearMap_apply`,
  `QuantumChannel.isCompletelyPositive_partialTraceLeftLinearMap`,
  `QuantumChannel.isTracePreserving_partialTraceLeftLinearMap`,
  `QuantumChannel.isCPTP_partialTraceLeftLinearMap`.

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix
open scoped ComplexOrder InnerProductSpace Kronecker Matrix

namespace QuantumChannel

open PaperLib.QuantumChannel

/-! ### 1. Kraus Operator-Sum Representations and Stinespring Dilations -/

section KrausAndStinespring

variable {m n : Type*}

/-- Every Kraus superoperator `Matrix.krausChannel K` is completely positive. -/
theorem isCompletelyPositive_krausChannel {α : Type*} [Fintype α] [Fintype m]
    (K : α → Matrix n m ℂ) : IsCompletelyPositive (Matrix.krausChannel K) :=
  isCompletelyPositive_of_kraus_mul_conjTranspose K (Matrix.krausChannel_apply K)

/-- A Kraus superoperator `Matrix.krausChannel K` is trace-preserving if and only if
`∑ r, (K r)ᴴ * K r = 1`. -/
theorem isTracePreserving_krausChannel_iff {α : Type*} [Fintype α]
    [Fintype m] [Fintype n] [DecidableEq m] (K : α → Matrix n m ℂ) :
    IsTracePreserving (Matrix.krausChannel K) ↔ ∑ r : α, (K r)ᴴ * K r = 1 := by
  rw [isTracePreserving_iff]
  have htr : ∀ X : Matrix m m ℂ,
      (Matrix.krausChannel K X).trace = ((∑ r : α, (K r)ᴴ * K r) * X).trace := fun X ↦ by
    rw [Matrix.krausChannel_apply, trace_sum, Matrix.sum_mul, trace_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.mul_assoc, trace_mul_comm (K r), Matrix.mul_assoc, trace_mul_comm X]
  refine ⟨fun h ↦ ?_, fun h X ↦ ?_⟩
  · ext i j
    have hij := (htr (Matrix.single j i 1)).symm.trans (h (Matrix.single j i 1))
    have htr_single : (Matrix.single j i (1 : ℂ)).trace = if i = j then 1 else 0 := by
      by_cases hji : i = j <;> simp [hji, trace, diag_apply, Matrix.single_apply]
    rw [htr_single] at hij
    simp only [trace, diag_apply, Matrix.mul_apply, Matrix.single_apply] at hij
    rw [Finset.sum_eq_single i (fun x _ hx ↦ by simp [hx.symm])
        (fun h' ↦ absurd (Finset.mem_univ i) h'),
      Finset.sum_eq_single j (fun y _ hy ↦ by simp [hy.symm])
        (fun h' ↦ absurd (Finset.mem_univ j) h')] at hij
    simpa [Matrix.one_apply] using hij
  · rw [htr X, h, Matrix.one_mul]

/-- A Kraus superoperator `Matrix.krausChannel K` is a quantum channel (`IsCPTP`) if and only if
`∑ r, (K r)ᴴ * K r = 1`. -/
theorem isCPTP_krausChannel_iff {α : Type*} [Fintype α]
    [Fintype m] [Fintype n] [DecidableEq m] (K : α → Matrix n m ℂ) :
    IsCPTP (Matrix.krausChannel K) ↔ ∑ r : α, (K r)ᴴ * K r = 1 := by
  rw [isCPTP_iff, isTracePreserving_krausChannel_iff,
    and_iff_right (isCompletelyPositive_krausChannel K)]

/-- Every quantum channel `Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ` admits a Kraus representation
`Φ = Matrix.krausChannel K` satisfying the completeness relation `∑ r, (K r)ᴴ * K r = 1`. -/
theorem exists_kraus_of_isCPTP [Fintype m] [Fintype n] [DecidableEq m]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsCPTP Φ) :
    ∃ K : (m × n) → Matrix n m ℂ,
      Φ = Matrix.krausChannel K ∧ ∑ r : m × n, (K r)ᴴ * K r = 1 := by
  obtain ⟨K, hK⟩ := (isCompletelyPositive_iff_exists_kraus_mul_conjTranspose Φ).mp
    hΦ.isCompletelyPositive
  have hΦeq : Φ = Matrix.krausChannel K :=
    LinearMap.ext fun X ↦ (hK X).trans (Matrix.krausChannel_apply K X).symm
  exact ⟨K, hΦeq, (isTracePreserving_krausChannel_iff K).mp (hΦeq ▸ hΦ.isTracePreserving)⟩

/-- The Stinespring superoperator `X ↦ partialTraceRight (V * (X ⊗ₖ η) * Vᴴ)` associated with an
operator `V : Matrix (n × e₂) (m × e₁) ℂ` and an ancilla matrix `η : Matrix e₁ e₁ ℂ`. -/
def stinespringSuperoperator {e₁ e₂ : Type*} [Fintype e₁] [Fintype e₂] [Fintype m]
    (V : Matrix (n × e₂) (m × e₁) ℂ) (η : Matrix e₁ e₁ ℂ) :
    Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun X := partialTraceRight (V * (X ⊗ₖ η) * Vᴴ)
  map_add' X Y := by
    simp only [add_kronecker, Matrix.mul_add, Matrix.add_mul, partialTraceRight_add]
  map_smul' c X := by
    simp only [smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, partialTraceRight_smul,
      RingHom.id_apply]

/-- Definitional expansion of `QuantumChannel.stinespringSuperoperator`. -/
theorem stinespringSuperoperator_def {e₁ e₂ : Type*} [Fintype e₁] [Fintype e₂] [Fintype m]
    (V : Matrix (n × e₂) (m × e₁) ℂ) (η : Matrix e₁ e₁ ℂ) (X : Matrix m m ℂ) :
    stinespringSuperoperator V η X = partialTraceRight (V * (X ⊗ₖ η) * Vᴴ) := by
  rfl

/-- Evaluation of `QuantumChannel.stinespringSuperoperator`. -/
@[simp, grind =]
theorem stinespringSuperoperator_apply {e₁ e₂ : Type*} [Fintype e₁] [Fintype e₂] [Fintype m]
    (V : Matrix (n × e₂) (m × e₁) ℂ) (η : Matrix e₁ e₁ ℂ) (X : Matrix m m ℂ) :
    stinespringSuperoperator V η X = partialTraceRight (V * (X ⊗ₖ η) * Vᴴ) := by
  rfl

/-- A Stinespring superoperator `stinespringSuperoperator V η` is completely positive whenever the
initial ancilla state `η` is positive semidefinite. -/
theorem isCompletelyPositive_stinespringSuperoperator {e₁ e₂ : Type*} [Fintype e₁] [Fintype e₂]
    [Fintype m] (V : Matrix (n × e₂) (m × e₁) ℂ) {η : Matrix e₁ e₁ ℂ}
    (hη : η.PosSemidef) :
    IsCompletelyPositive (stinespringSuperoperator V η) := by
  classical
  rw [isCompletelyPositive_iff]
  intro k X hX
  let eL : (Fin k × (n × e₂)) ≃ ((Fin k × n) × e₂) := (Equiv.prodAssoc (Fin k) n e₂).symm
  let eR : (Fin k × (m × e₁)) ≃ ((Fin k × m) × e₁) := (Equiv.prodAssoc (Fin k) m e₁).symm
  let V' : Matrix ((Fin k × n) × e₂) ((Fin k × m) × e₁) ℂ :=
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ V).submatrix eL.symm eR.symm
  have heq : tensorId (Fin k) (stinespringSuperoperator V η) X =
      partialTraceRight (V' * (X ⊗ₖ η) * V'ᴴ) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [tensorId_apply, stinespringSuperoperator_apply, partialTraceRight_apply,
      Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, conjTranspose_apply, V',
      submatrix_apply, eL, eR, Equiv.symm_symm, Equiv.prodAssoc_apply, Matrix.one_apply,
      of_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [apply_ite star, Finset.sum_ite_eq, Finset.mem_univ]
  rw [heq]
  exact ((hX.kronecker hη).mul_mul_conjTranspose_same V').partialTraceRight

/-- A Stinespring superoperator `stinespringSuperoperator V η` is trace-preserving whenever `V` is
an isometry (`Vᴴ * V = 1`) and `η` has unit trace (`η.trace = 1`). -/
theorem isTracePreserving_stinespringSuperoperator {e₁ e₂ : Type*} [Fintype e₁] [Fintype e₂]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq e₁]
    {V : Matrix (n × e₂) (m × e₁) ℂ} (hV : Vᴴ * V = 1)
    {η : Matrix e₁ e₁ ℂ} (hη : η.trace = 1) :
    IsTracePreserving (stinespringSuperoperator V η) := by
  rw [isTracePreserving_iff]
  intro X
  rw [stinespringSuperoperator_apply, trace_partialTraceRight,
    trace_mul_comm (V * (X ⊗ₖ η)) Vᴴ, ← Matrix.mul_assoc, hV, Matrix.one_mul,
    trace_kronecker, hη, mul_one]

/-- A Stinespring superoperator `stinespringSuperoperator V η` is a quantum channel (`IsCPTP`)
whenever `V` is an isometry (`Vᴴ * V = 1`) and `η` is a density matrix (`η.PosSemidef` and
`η.trace = 1`). -/
theorem isCPTP_stinespringSuperoperator {e₁ e₂ : Type*} [Fintype e₁] [Fintype e₂]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq e₁]
    {V : Matrix (n × e₂) (m × e₁) ℂ} (hV : Vᴴ * V = 1)
    {η : Matrix e₁ e₁ ℂ} (hηPos : η.PosSemidef) (hηTr : η.trace = 1) :
    IsCPTP (stinespringSuperoperator V η) :=
  (isCPTP_iff _).mpr
    ⟨isCompletelyPositive_stinespringSuperoperator V hηPos,
      isTracePreserving_stinespringSuperoperator hV hηTr⟩

/-- **Unitary Stinespring dilation**: for nonempty output index type `n`, every quantum channel
`Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ` admits a unitary dilation `V : unitaryGroup (n × (m × n)) ℂ`
and a rank-one pure ancilla state `η : Matrix (n × n) (n × n) ℂ` (`η.PosSemidef`, `η.trace = 1`,
`η * η = η`) realizing `Φ` via `(m × (n × n)) ≃ (n × (m × n))`. -/
theorem exists_stinespring_of_isCPTP [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty n]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsCPTP Φ) :
    ∃ (V : unitaryGroup (n × (m × n)) ℂ) (η : Matrix (n × n) (n × n) ℂ),
      η.PosSemidef ∧ η.trace = 1 ∧ η * η = η ∧
        Φ = stinespringSuperoperator
          ((V : Matrix (n × (m × n)) (n × (m × n)) ℂ).submatrix id
            ((Equiv.prodAssoc m n n).symm.trans
              (((Equiv.prodComm m n).prodCongr (Equiv.refl n)).trans
                (Equiv.prodAssoc n m n))))
          η := by
  obtain ⟨K, rfl, hK⟩ := exists_kraus_of_isCPTP hΦ
  obtain ⟨a₀⟩ := ‹Nonempty n›
  let e : (m × (n × n)) ≃ (n × (m × n)) :=
    (Equiv.prodAssoc m n n).symm.trans
      (((Equiv.prodComm m n).prodCongr (Equiv.refl n)).trans (Equiv.prodAssoc n m n))
  let s : Set (m × (n × n)) := {x | x.2 = (a₀, a₀)}
  let v : (m × (n × n)) → EuclideanSpace ℂ (n × (m × n)) :=
    fun x ↦ WithLp.toLp 2 (fun y ↦ if x.2 = (a₀, a₀) then K y.2 y.1 x.1 else 0)
  have hv : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨⟨i, p₁⟩, hp₁⟩ ⟨⟨j, p₂⟩, hp₂⟩
    have hp₁' : p₁ = (a₀, a₀) := hp₁
    have hp₂' : p₂ = (a₀, a₀) := hp₂
    have hinner : ⟪s.domRestrict v ⟨(i, p₁), hp₁⟩, s.domRestrict v ⟨(j, p₂), hp₂⟩⟫_ℂ =
        if i = j then 1 else 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [Set.domRestrict_apply, v, hp₁', hp₂', ↓reduceIte, dotProduct, Pi.star_apply,
        Fintype.sum_prod_type]
      have hgram := congr_fun (congr_fun hK i) j
      simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
        mul_comm, Matrix.one_apply] at hgram
      rw [← hgram, Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
    rw [hinner]
    by_cases hij : i = j
    · subst hij; simp [hp₁', hp₂']
    · have hne : (⟨(i, p₁), hp₁⟩ : s) ≠ ⟨(j, p₂), hp₂⟩ :=
        fun h ↦ hij (Prod.ext_iff.mp (Subtype.ext_iff.mp h)).1
      simp [hij, hne]
  have hcard :
      Module.finrank ℂ (EuclideanSpace ℂ (n × (m × n))) = Fintype.card (m × (n × n)) := by
    rw [finrank_euclideanSpace]
    exact Fintype.card_congr e.symm
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hcard
  let U₀ : Matrix (n × (m × n)) (m × (n × n)) ℂ := Matrix.of fun row col ↦ (b col).ofLp row
  have hU₀ : U₀ᴴ * U₀ = 1 := by
    ext col₁ col₂
    rw [Matrix.mul_apply]
    have hon := orthonormal_iff_ite.mp b.orthonormal col₁ col₂
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hon
    simpa [U₀, dotProduct, Pi.star_apply, Matrix.one_apply, mul_comm] using hon
  have hU₀_col : ∀ (i : m) (c : n) (r : m × n), U₀ (c, r) (i, (a₀, a₀)) = K r c i := by
    intro i c r
    change (b (i, (a₀, a₀))).ofLp (c, r) = K r c i
    rw [hb (i, (a₀, a₀)) rfl]
    simp [v]
  let Vmat : Matrix (n × (m × n)) (n × (m × n)) ℂ := U₀.submatrix id e.symm
  have hVmat : Vmat ∈ unitaryGroup (n × (m × n)) ℂ := by
    rw [mem_unitaryGroup_iff']
    change Vmatᴴ * Vmat = 1
    calc
      Vmatᴴ * Vmat = (U₀ᴴ * U₀).submatrix e.symm e.symm := by
        ext x y
        simp only [Vmat, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq]
      _ = (1 : Matrix (m × (n × n)) (m × (n × n)) ℂ).submatrix e.symm e.symm := by rw [hU₀]
      _ = 1 := by ext x y; simp [Matrix.one_apply]
  let V : unitaryGroup (n × (m × n)) ℂ := ⟨Vmat, hVmat⟩
  let u : (n × n) → ℂ := fun p ↦ if p = (a₀, a₀) then 1 else 0
  let η : Matrix (n × n) (n × n) ℂ := vecMulVec (star u) u
  have hηPos : η.PosSemidef := posSemidef_vecMulVec_star_self u
  have hηTr : η.trace = 1 := by
    simp [η, trace, diag_apply, vecMulVec_apply, u]
  have hηPure : η * η = η := by
    ext p q
    simp [η, Matrix.mul_apply, vecMulVec_apply, u]
  refine ⟨V, η, hηPos, hηTr, hηPure, ?_⟩
  have hVsub : (V : Matrix (n × (m × n)) (n × (m × n)) ℂ).submatrix id e = U₀ := by
    ext x y
    simp [V, Vmat]
  ext X c d
  rw [stinespringSuperoperator_apply, hVsub, partialTraceRight_apply, Matrix.krausChannel_apply,
    Matrix.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single (a₀, a₀)
      (fun q _ hq ↦ by simp [Matrix.mul_apply, η, vecMulVec_apply, u, hq])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  conv_rhs =>
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    arg 1
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_eq_single (a₀, a₀)
      (fun p _ hp ↦ by simp [η, vecMulVec_apply, u, hp]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [Matrix.mul_apply, η, vecMulVec_apply, u, conjTranspose_apply, hU₀_col]

end KrausAndStinespring

/-! ### 2. Unitary and Partial-Trace Quantum Channels -/

section CanonicalChannels

variable {m n : Type*}

private lemma unitaryMap_eq_kraus [Fintype m] (U : Matrix m m ℂ) :
    unitaryMap U = Matrix.krausChannel (fun _ : Unit ↦ U) := by
  ext X i j
  simp [unitaryMap_apply, Matrix.krausChannel_apply]

/-- Every conjugation map `PaperLib.QuantumChannel.unitaryMap U` is completely positive. -/
theorem isCompletelyPositive_unitaryMap [Fintype m] (U : Matrix m m ℂ) :
    IsCompletelyPositive (unitaryMap U) := by
  rw [unitaryMap_eq_kraus]
  exact isCompletelyPositive_krausChannel _

/-- Every unitary conjugation map `PaperLib.QuantumChannel.unitaryMap U` (`U ∈ unitaryGroup m ℂ`)
is trace-preserving. -/
theorem isTracePreserving_unitaryMap [Fintype m] [DecidableEq m] {U : Matrix m m ℂ}
    (hU : U ∈ unitaryGroup m ℂ) : IsTracePreserving (unitaryMap U) := by
  rw [unitaryMap_eq_kraus, isTracePreserving_krausChannel_iff, Finset.sum_const,
    Finset.card_univ, Fintype.card_unit, one_smul]
  exact mem_unitaryGroup_iff'.mp hU

/-- Right partial trace `partialTraceRight` bundled as a `ℂ`-linear superoperator
`Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix m m ℂ`. -/
def partialTraceRightLinearMap [Fintype n] :
    Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun := partialTraceRight
  map_add' := partialTraceRight_add
  map_smul' := partialTraceRight_smul

/-- Definitional expansion of `QuantumChannel.partialTraceRightLinearMap`. -/
theorem partialTraceRightLinearMap_def [Fintype n] (Y : Matrix (m × n) (m × n) ℂ) :
    (partialTraceRightLinearMap : Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix m m ℂ) Y =
      partialTraceRight Y := by
  rfl

/-- Evaluation of `QuantumChannel.partialTraceRightLinearMap`. -/
@[simp, grind =]
theorem partialTraceRightLinearMap_apply [Fintype n] (Y : Matrix (m × n) (m × n) ℂ) :
    (partialTraceRightLinearMap : Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix m m ℂ) Y =
      partialTraceRight Y := by
  rfl

/-- Right partial trace is completely positive. -/
theorem isCompletelyPositive_partialTraceRightLinearMap [Fintype n] :
    IsCompletelyPositive
      (partialTraceRightLinearMap : Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix m m ℂ) := by
  rw [isCompletelyPositive_iff]
  intro k Z hZ
  let e : ((Fin k × m) × n) ≃ (Fin k × (m × n)) := Equiv.prodAssoc (Fin k) m n
  have heq : tensorId (Fin k)
      (partialTraceRightLinearMap : Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix m m ℂ) Z =
      partialTraceRight (Z.submatrix e e) := by
    ext ⟨r, i⟩ ⟨s, j⟩
    simp [partialTraceRight_apply, e]
  rw [heq]
  exact (hZ.submatrix e).partialTraceRight

/-- Right partial trace is trace-preserving. -/
theorem isTracePreserving_partialTraceRightLinearMap [Fintype m] [Fintype n] :
    IsTracePreserving
      (partialTraceRightLinearMap : Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix m m ℂ) :=
  (isTracePreserving_iff _).mpr fun Y ↦ trace_partialTraceRight Y

/-- Right partial trace is a quantum channel (`IsCPTP`). -/
theorem isCPTP_partialTraceRightLinearMap [Fintype m] [Fintype n] :
    IsCPTP
      (partialTraceRightLinearMap : Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix m m ℂ) :=
  (isCPTP_iff _).mpr
    ⟨isCompletelyPositive_partialTraceRightLinearMap,
      isTracePreserving_partialTraceRightLinearMap⟩

/-- Left partial trace `partialTraceLeft` bundled as a `ℂ`-linear superoperator
`Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix n n ℂ`. -/
def partialTraceLeftLinearMap [Fintype m] :
    Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun := partialTraceLeft
  map_add' := partialTraceLeft_add
  map_smul' := partialTraceLeft_smul

/-- Definitional expansion of `QuantumChannel.partialTraceLeftLinearMap`. -/
theorem partialTraceLeftLinearMap_def [Fintype m] (Y : Matrix (m × n) (m × n) ℂ) :
    (partialTraceLeftLinearMap : Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix n n ℂ) Y =
      partialTraceLeft Y := by
  rfl

/-- Evaluation of `QuantumChannel.partialTraceLeftLinearMap`. -/
@[simp, grind =]
theorem partialTraceLeftLinearMap_apply [Fintype m] (Y : Matrix (m × n) (m × n) ℂ) :
    (partialTraceLeftLinearMap : Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix n n ℂ) Y =
      partialTraceLeft Y := by
  rfl

/-- Left partial trace is completely positive. -/
theorem isCompletelyPositive_partialTraceLeftLinearMap [Fintype m] :
    IsCompletelyPositive
      (partialTraceLeftLinearMap : Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix n n ℂ) := by
  rw [isCompletelyPositive_iff]
  intro k Z hZ
  let e : (m × (Fin k × n)) ≃ (Fin k × (m × n)) :=
    (Equiv.prodComm m (Fin k × n)).trans
      ((Equiv.prodAssoc (Fin k) n m).trans ((Equiv.refl (Fin k)).prodCongr (Equiv.prodComm n m)))
  have heq : tensorId (Fin k)
      (partialTraceLeftLinearMap : Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix n n ℂ) Z =
      partialTraceLeft (Z.submatrix e e) := by
    ext ⟨r, a⟩ ⟨s, b⟩
    simp [partialTraceLeft_apply, e]
  rw [heq]
  exact (hZ.submatrix e).partialTraceLeft

/-- Left partial trace is trace-preserving. -/
theorem isTracePreserving_partialTraceLeftLinearMap [Fintype m] [Fintype n] :
    IsTracePreserving
      (partialTraceLeftLinearMap : Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix n n ℂ) :=
  (isTracePreserving_iff _).mpr fun Y ↦ trace_partialTraceLeft Y

/-- Left partial trace is a quantum channel (`IsCPTP`). -/
theorem isCPTP_partialTraceLeftLinearMap [Fintype m] [Fintype n] :
    IsCPTP
      (partialTraceLeftLinearMap : Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix n n ℂ) :=
  (isCPTP_iff _).mpr
    ⟨isCompletelyPositive_partialTraceLeftLinearMap,
      isTracePreserving_partialTraceLeftLinearMap⟩

end CanonicalChannels

end QuantumChannel
