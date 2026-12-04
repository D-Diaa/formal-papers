module

public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import PaperLib.InformationTheory.QuantumEntropy.KrausRepresentation
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Multipartite Quantum Channels, Tensor POVMs, Kraus Representations, and Compactness

For finite-dimensional matrix algebras `Matrix m m 𝕜` over `[RCLike 𝕜]` (`ℝ` or `ℂ`), this module
develops:

1. **Tensor-product POVMs and measure-and-prepare channels**: product POVMs `Matrix.piPOVM`,
   Born-rule outcome probabilities `Matrix.povmBornProb`, classical-quantum measure-and-prepare
   channels `Matrix.povmChannel`, and their characterization of channels with diagonal range.
2. **Kraus complete-positivity sufficiency on `Matrix`**: explicit
   `Matrix.isCompletelyPositiveMap_krausChannel` for arbitrary finite Kraus families over `ℂ`
   (complementing `KrausRepresentation`).
3. **Multipartite tensor products of quantum maps**: linearity-based tensor product
   `Matrix.piQuantumMap`, compatibility with `Matrix.piKronecker` and `Matrix.krausChannel`,
   closure under complete positivity, trace preservation, and quantum channels, and functoriality
   under identity and composition.
4. **Compactness of states, effects, POVMs, and quantum channels**: entrywise matrix bounds from
   positive semidefiniteness, compactness of density matrices, POVM effects, and finite POVMs,
   identification `Matrix.toCLM` between linear and continuous linear matrix maps, and compactness
   and sequential compactness of the set of quantum channels.

## Main declarations

- `Matrix.piKronecker_sum`, `Matrix.piPOVM`, `Matrix.piPOVM_def`, `Matrix.piPOVM_apply`,
  `Matrix.isPOVM_piPOVM`, `Matrix.povmBornProb`, `Matrix.povmBornProb_def`,
  `Matrix.povmBornProb_apply`, `Matrix.povmBornProb_eq_re_dotProduct_mulVec`,
  `Matrix.IsPOVM.povmBornProb_nonneg`, `Matrix.IsPOVM.sum_povmBornProb_eq_one`,
  `Matrix.povmChannel`, `Matrix.povmChannel_def`, `Matrix.povmChannel_apply`,
  `Matrix.isQuantumChannel_povmChannel`, `Matrix.exists_isPOVM_of_diagonal_range`.
- `Matrix.isCompletelyPositiveMap_krausChannel`.
- `Matrix.piQuantumMap`, `Matrix.piQuantumMap_def`, `Matrix.piQuantumMap_apply`,
  `Matrix.piQuantumMap_single`, `Matrix.piQuantumMap_piKronecker`,
  `Matrix.piQuantumMap_krausChannel`, `Matrix.IsCompletelyPositiveMap.piQuantumMap`,
  `Matrix.IsTracePreservingMap.piQuantumMap`, `Matrix.IsQuantumChannel.piQuantumMap`,
  `Matrix.piQuantumMap_id`, `Matrix.piQuantumMap_comp`.
- `Matrix.toCLM`, `Matrix.toCLM_def`, `Matrix.toCLM_apply`, `Matrix.toCLM_symm_apply`,
  `Matrix.PosSemidef.norm_apply_le_re_trace`, `Matrix.isClosed_posSemidef`,
  `Matrix.isCompact_isDensityMatrix`, `Matrix.isCompact_isEffect`, `Matrix.isCompact_isPOVM`,
  `Matrix.exists_subseq_tendsto_isPOVM`, `Matrix.isCompact_isQuantumChannel`,
  `Matrix.exists_subseq_tendsto_isQuantumChannel`.
-/

public section

noncomputable section

open scoped ComplexOrder MatrixOrder Topology

namespace Matrix

/-! ### Section 1: Tensor-Product POVMs, Born Probabilities, and Measure-and-Prepare Channels -/

section TensorPOVM

/-- Multi-factor Kronecker product distributes over finite sums at each subsystem. -/
theorem piKronecker_sum {V : Type*} [Fintype V] [DecidableEq V] {ι α : V → Type*}
    [∀ i, Fintype (ι i)] {𝕜 : Type*} [CommSemiring 𝕜]
    (M : ∀ i, ι i → Matrix (α i) (α i) 𝕜) :
    piKronecker (fun i ↦ ∑ x : ι i, M i x) =
      ∑ j : ∀ i, ι i, piKronecker (fun i ↦ M i (j i)) := by
  ext σ τ
  simp only [piKronecker_apply, Matrix.sum_apply]
  exact Fintype.prod_sum fun i x ↦ M i x (σ i) (τ i)

/-- Tensor-product POVM `j ↦ ⨂ i, P i (j i)` built from local POVM families `P i`. -/
def piPOVM {V : Type*} [Fintype V] {ι α : V → Type*} {𝕜 : Type*} [CommMonoid 𝕜]
    (P : ∀ i, ι i → Matrix (α i) (α i) 𝕜) :
    (∀ i, ι i) → Matrix (∀ i, α i) (∀ i, α i) 𝕜 :=
  fun j ↦ piKronecker (fun i ↦ P i (j i))

/-- Definitional expansion of `Matrix.piPOVM`. -/
theorem piPOVM_def {V : Type*} [Fintype V] {ι α : V → Type*} {𝕜 : Type*} [CommMonoid 𝕜]
    (P : ∀ i, ι i → Matrix (α i) (α i) 𝕜) :
    piPOVM P = fun j ↦ piKronecker (fun i ↦ P i (j i)) := by rfl

/-- Evaluation of `Matrix.piPOVM` at a multi-index outcome `j`. -/
@[simp, grind =]
theorem piPOVM_apply {V : Type*} [Fintype V] {ι α : V → Type*} {𝕜 : Type*} [CommMonoid 𝕜]
    (P : ∀ i, ι i → Matrix (α i) (α i) 𝕜) (j : ∀ i, ι i) :
    piPOVM P j = piKronecker (fun i ↦ P i (j i)) := by rfl

/-- The tensor product `piPOVM P` of local POVMs `P i` is a POVM on the composite system. -/
theorem isPOVM_piPOVM {V : Type*} [Fintype V] [DecidableEq V] {ι α : V → Type*}
    [∀ i, Fintype (ι i)] [∀ i, Finite (α i)] [∀ i, DecidableEq (α i)]
    {𝕜 : Type*} [RCLike 𝕜] {P : ∀ i, ι i → Matrix (α i) (α i) 𝕜}
    (hP : ∀ i, IsPOVM (P i)) : IsPOVM (piPOVM P) := by
  refine ⟨fun j ↦ PosSemidef.piKronecker fun i ↦ (hP i).1 (j i), ?_⟩
  simp_rw [piPOVM_apply]
  rw [← piKronecker_sum]
  simp_rw [fun i ↦ (hP i).2]
  exact piKronecker_one

end TensorPOVM

section BornAndPOVMChannel

/-- Born-rule outcome probability `j ↦ Re Tr (P j * |ψ⟩⟨ψ|)` for a family `P` and vector `ψ`. -/
def povmBornProb {ι m 𝕜 : Type*} [Fintype m] [RCLike 𝕜]
    (P : ι → Matrix m m 𝕜) (ψ : m → 𝕜) : ι → ℝ :=
  fun j ↦ RCLike.re ((P j * pureVecDensity ψ).trace)

/-- Definitional expansion of `Matrix.povmBornProb`. -/
theorem povmBornProb_def {ι m 𝕜 : Type*} [Fintype m] [RCLike 𝕜]
    (P : ι → Matrix m m 𝕜) (ψ : m → 𝕜) :
    povmBornProb P ψ = fun j ↦ RCLike.re ((P j * pureVecDensity ψ).trace) := by rfl

/-- Evaluation of `Matrix.povmBornProb` at an outcome `j`. -/
@[simp, grind =]
theorem povmBornProb_apply {ι m 𝕜 : Type*} [Fintype m] [RCLike 𝕜]
    (P : ι → Matrix m m 𝕜) (ψ : m → 𝕜) (j : ι) :
    povmBornProb P ψ j = RCLike.re ((P j * pureVecDensity ψ).trace) := by rfl

/-- Born-rule probability equals the quadratic expectation `Re ⟨ψ, P j ψ⟩`. -/
theorem povmBornProb_eq_re_dotProduct_mulVec {ι m 𝕜 : Type*} [Fintype m] [RCLike 𝕜]
    (P : ι → Matrix m m 𝕜) (ψ : m → 𝕜) (j : ι) :
    povmBornProb P ψ j = RCLike.re (star ψ ⬝ᵥ (P j *ᵥ ψ)) := by
  rw [povmBornProb_apply]
  congr 1
  simp only [trace, diag_apply, Matrix.mul_apply, pureVecDensity_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- Every Born-rule outcome weight of a POVM is nonnegative. -/
theorem IsPOVM.povmBornProb_nonneg {ι m 𝕜 : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [RCLike 𝕜] {P : ι → Matrix m m 𝕜} (hP : IsPOVM P) (ψ : m → 𝕜) (j : ι) :
    0 ≤ povmBornProb P ψ j := by
  rw [povmBornProb_eq_re_dotProduct_mulVec]
  exact (RCLike.nonneg_iff.mp ((hP.1 j).dotProduct_mulVec_nonneg ψ)).1

/-- For any unit vector `ψ` (`star ψ ⬝ᵥ ψ = 1`), the Born-rule probabilities of a POVM sum to `1`.
-/
theorem IsPOVM.sum_povmBornProb_eq_one {ι m 𝕜 : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [RCLike 𝕜] {P : ι → Matrix m m 𝕜} (hP : IsPOVM P) {ψ : m → 𝕜} (hψ : star ψ ⬝ᵥ ψ = 1) :
    ∑ j, povmBornProb P ψ j = 1 := by
  have htr : (pureVecDensity ψ).trace = 1 := by
    rw [← hψ]
    simp only [trace, diag_apply, pureVecDensity_apply, dotProduct, Pi.star_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  simp_rw [povmBornProb_apply, ← map_sum, ← trace_sum, ← Finset.sum_mul, hP.2, Matrix.one_mul, htr,
    RCLike.one_re]

/-- Classical-quantum measure-and-prepare channel `ρ ↦ diag (j ↦ Tr (P j * ρ))` associated to a
matrix family `P : ι → Matrix m m 𝕜`. -/
def povmChannel {ι m 𝕜 : Type*} [DecidableEq ι] [Fintype m] [CommSemiring 𝕜]
    (P : ι → Matrix m m 𝕜) : Matrix m m 𝕜 →ₗ[𝕜] Matrix ι ι 𝕜 where
  toFun ρ := diagonal fun j ↦ (P j * ρ).trace
  map_add' ρ₁ ρ₂ := by
    ext a b
    simp only [Matrix.add_apply, diagonal_apply, Matrix.mul_add, trace_add]
    split_ifs <;> simp
  map_smul' c ρ := by
    ext a b
    simp only [Matrix.smul_apply, diagonal_apply, Matrix.mul_smul, trace_smul, smul_eq_mul,
      RingHom.id_apply]
    split_ifs <;> simp

/-- Definitional expansion of `Matrix.povmChannel`. -/
theorem povmChannel_def {ι m 𝕜 : Type*} [DecidableEq ι] [Fintype m] [CommSemiring 𝕜]
    (P : ι → Matrix m m 𝕜) :
    povmChannel P =
      { toFun := fun ρ ↦ diagonal fun j ↦ (P j * ρ).trace
        map_add' := fun ρ₁ ρ₂ ↦ by
          ext a b
          simp only [Matrix.add_apply, diagonal_apply, Matrix.mul_add, trace_add]
          split_ifs <;> simp
        map_smul' := fun c ρ ↦ by
          ext a b
          simp only [Matrix.smul_apply, diagonal_apply, Matrix.mul_smul, trace_smul, smul_eq_mul,
            RingHom.id_apply]
          split_ifs <;> simp } := by rfl

/-- Evaluation of `Matrix.povmChannel` on a matrix `ρ`. -/
@[simp, grind =]
theorem povmChannel_apply {ι m 𝕜 : Type*} [DecidableEq ι] [Fintype m] [CommSemiring 𝕜]
    (P : ι → Matrix m m 𝕜) (ρ : Matrix m m 𝕜) :
    povmChannel P ρ = diagonal fun j ↦ (P j * ρ).trace := by rfl

/-- Every finite POVM induces a quantum channel `povmChannel P` (proved via spectral square roots
and a Kraus decomposition). -/
theorem isQuantumChannel_povmChannel {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m]
    [DecidableEq m] {P : ι → Matrix m m ℂ} (hP : IsPOVM P) :
    IsQuantumChannel (povmChannel P) := by
  let R : ι → Matrix m m ℂ := fun j ↦ CFC.sqrt (P j)
  have hR_mul (j : ι) : R j * R j = P j := CFC.sqrt_mul_sqrt_self (P j) (hP.1 j).nonneg
  have hR_herm (j : ι) : (R j).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (P j))).isHermitian
  let K : ι × m → Matrix ι m ℂ := fun p a b ↦ if a = p.1 then R p.1 p.2 b else 0
  have hK_sum : ∑ p : ι × m, (K p)ᴴ * K p = 1 := by
    ext b₁ b₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type]
    have hinner (j : ι) (k : m) :
        (∑ a : ι, star (K (j, k) a b₁) * K (j, k) a b₂) = R j b₁ k * R j k b₂ := by
      rw [Finset.sum_eq_single j]
      · have hst : star (R j k b₁) = R j b₁ k := by
          simpa [conjTranspose_apply] using congr_fun₂ (hR_herm j).eq b₁ k
        simp [K, hst]
      · intro a _ haj; simp [K, haj]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    simp_rw [hinner]
    have hR_eq : ∑ j : ι, ∑ k : m, R j b₁ k * R j k b₂ = (∑ j : ι, P j) b₁ b₂ := by
      rw [Matrix.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hR_mul j, Matrix.mul_apply]
    rw [hR_eq, hP.2]
  have h_eq : povmChannel P = krausChannel K := by
    ext1 ρ
    ext a₁ a₂
    simp only [povmChannel_apply, krausChannel_apply, Matrix.sum_apply, diagonal_apply,
      Fintype.sum_prod_type]
    by_cases ha : a₁ = a₂
    · subst ha
      simp only [↓reduceIte]
      have hterm (j : ι) (k : m) :
          (K (j, k) * ρ * (K (j, k))ᴴ) a₁ a₁ =
            if a₁ = j then ∑ b₁ : m, ∑ b₂ : m, R j k b₁ * ρ b₁ b₂ * R j b₂ k else 0 := by
        split_ifs with hj
        · subst hj
          simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
          have hst : star (R a₁ k b₂) = R a₁ b₂ k := by
            simpa [conjTranspose_apply] using congr_fun₂ (hR_herm a₁).eq b₂ k
          simp [K, hst, mul_assoc]
        · simp only [Matrix.mul_apply, conjTranspose_apply]
          refine Finset.sum_eq_zero fun b₂ _ ↦ ?_
          simp [K, hj]
      simp_rw [hterm]
      rw [Finset.sum_eq_single a₁]
      · simp only [↓reduceIte, trace, diag_apply, Matrix.mul_apply]
        have hswap : (∑ k : m, ∑ b₁ : m, ∑ b₂ : m, R a₁ k b₁ * ρ b₁ b₂ * R a₁ b₂ k) =
            ∑ b₂ : m, ∑ b₁ : m, (∑ k : m, R a₁ b₂ k * R a₁ k b₁) * ρ b₁ b₂ := by
          rw [Finset.sum_comm]
          refine (Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_comm).trans ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b₂ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hswap]
        refine Finset.sum_congr rfl fun b₂ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ ?_
        rw [← hR_mul a₁, Matrix.mul_apply]
      · intro j _ hja
        exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hja.symm
      · intro ha₁; exact False.elim (ha₁ (Finset.mem_univ a₁))
    · simp only [ha, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [Matrix.mul_apply, conjTranspose_apply]
      refine Finset.sum_eq_zero fun b₂ _ ↦ ?_
      by_cases h2 : a₂ = j
      · have h1 : a₁ ≠ j := fun h ↦ ha (h.trans h2.symm)
        simp [K, h1]
      · simp [K, h2]
  rw [h_eq]
  exact isQuantumChannel_krausChannel hK_sum

/-- Converse for diagonal-valued quantum channels: every quantum channel `Φ` taking values in
diagonal matrices equals `povmChannel P` for the POVM `P j = adjointMap Φ (Matrix.single j j 1)`.
-/
theorem exists_isPOVM_of_diagonal_range {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m]
    [DecidableEq m] {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hΦ : IsQuantumChannel Φ)
    (hdiag : ∀ ρ : Matrix m m ℂ, ∃ d : ι → ℂ, Φ ρ = diagonal d) :
    ∃ P : ι → Matrix m m ℂ, IsPOVM P ∧ Φ = povmChannel P := by
  let P : ι → Matrix m m ℂ := fun j ↦ adjointMap Φ (Matrix.single j j 1)
  have hsingle_psd (j : ι) : (Matrix.single j j (1 : ℂ)).PosSemidef := by
    have heq : Matrix.single j j (1 : ℂ) = pureVecDensity (Pi.single j 1) := by
      ext a b
      simp only [pureVecDensity_apply, Pi.single_apply, Matrix.single_apply]
      by_cases ha : j = a <;> by_cases hb : j = b <;> simp [ha, hb, eq_comm]
    rw [heq]
    exact pureVecDensity_posSemidef _
  have hsum_single : (∑ j : ι, Matrix.single j j (1 : ℂ)) = 1 := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr ?_
      exact fun h ↦ absurd (h.1.symm.trans h.2) hab
  have hPOVM : IsPOVM P := by
    refine ⟨fun j ↦ hΦ.isPositiveMap.adjointMap (hsingle_psd j), ?_⟩
    simp_rw [P, ← map_sum, hsum_single, hΦ.isTracePreservingMap.adjointMap_one]
  refine ⟨P, hPOVM, ?_⟩
  ext1 ρ
  obtain ⟨d, hd⟩ := hdiag ρ
  have htr (j : ι) : (P j * ρ).trace = d j := by
    rw [trace_mul_adjointMap_eq, hd]
    simp [trace, diag_apply, Matrix.mul_apply, Matrix.single_apply, diagonal_apply]
  ext a b
  rw [hd, povmChannel_apply]
  simp only [diagonal_apply, htr]

end BornAndPOVMChannel

/-! ### Section 2: Choi–Kraus Characterization on `Matrix` -/

section ChoiKrausBridge

/-- Every finite Kraus map `krausChannel K` over `ℂ` is completely positive. -/
private
theorem isCompletelyPositiveMap_krausChannel {ι m n : Type*} [Fintype ι] [Fintype m] [Finite n]
    (K : ι → Matrix n m ℂ) : IsCompletelyPositiveMap (krausChannel K) := by
  classical
  have := Fintype.ofFinite n
  intro k X hX
  let W : ι → Matrix (Fin k × n) (Fin k × m) ℂ :=
    fun r p q ↦ if p.1 = q.1 then K r p.2 q.2 else 0
  have hsum : idTensorMap (Fin k) (krausChannel K) X = ∑ r : ι, W r * X * (W r)ᴴ := by
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [idTensorMap_apply, krausChannel_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b]
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_mul, Finset.sum_eq_single a]
      · simp [W, submatrix_apply, ← Finset.sum_mul]
      · intro c _ hca; exact Finset.sum_eq_zero fun p _ ↦ by simp [W, hca.symm]
      · intro ha; exact False.elim (ha (Finset.mem_univ a))
    · intro d _ hdb; exact Finset.sum_eq_zero fun q _ ↦ by simp [W, hdb.symm]
    · intro hb; exact False.elim (hb (Finset.mem_univ b))
  rw [hsum]
  exact posSemidef_sum _ fun r _ ↦ hX.mul_mul_conjTranspose_same (W r)

end ChoiKrausBridge

/-! ### Section 3: Multipartite Tensor Product of Quantum Maps -/

section TensorQuantumMaps

/-- Multipartite tensor product `⨂ i, Φ i` of linear maps
`Φ i : Matrix (α i) (α i) 𝕜 →ₗ[𝕜] Matrix (β i) (β i) 𝕜`, defined on matrix units by
`Matrix.single σ σ' 1 ↦ piKronecker (fun i ↦ Φ i (Matrix.single (σ i) (σ' i) 1))`. -/
def piQuantumMap {V : Type*} [Fintype V] [DecidableEq V] {α β : V → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {𝕜 : Type*} [CommRing 𝕜]
    (Φ : ∀ i, Matrix (α i) (α i) 𝕜 →ₗ[𝕜] Matrix (β i) (β i) 𝕜) :
    Matrix (∀ i, α i) (∀ i, α i) 𝕜 →ₗ[𝕜] Matrix (∀ i, β i) (∀ i, β i) 𝕜 where
  toFun X := ∑ σ, ∑ σ', X σ σ' • piKronecker (fun i ↦ Φ i (Matrix.single (σ i) (σ' i) 1))
  map_add' X Y := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun σ' _ ↦ ?_
    rw [smul_smul]

/-- Definitional expansion of `Matrix.piQuantumMap`. -/
theorem piQuantumMap_def {V : Type*} [Fintype V] [DecidableEq V] {α β : V → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {𝕜 : Type*} [CommRing 𝕜]
    (Φ : ∀ i, Matrix (α i) (α i) 𝕜 →ₗ[𝕜] Matrix (β i) (β i) 𝕜) :
    piQuantumMap Φ =
      { toFun := fun X ↦
          ∑ σ, ∑ σ', X σ σ' • piKronecker (fun i ↦ Φ i (Matrix.single (σ i) (σ' i) 1))
        map_add' := fun X Y ↦ by
          simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c X ↦ by
          simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun σ' _ ↦ ?_
          rw [smul_smul] } := by rfl

/-- Evaluation of `Matrix.piQuantumMap` on a matrix `X`. -/
@[simp, grind =]
theorem piQuantumMap_apply {V : Type*} [Fintype V] [DecidableEq V] {α β : V → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {𝕜 : Type*} [CommRing 𝕜]
    (Φ : ∀ i, Matrix (α i) (α i) 𝕜 →ₗ[𝕜] Matrix (β i) (β i) 𝕜)
    (X : Matrix (∀ i, α i) (∀ i, α i) 𝕜) :
    piQuantumMap Φ X =
      ∑ σ, ∑ σ', X σ σ' • piKronecker (fun i ↦ Φ i (Matrix.single (σ i) (σ' i) 1)) := by rfl

private lemma single_eq_piKronecker {V : Type*} [Fintype V] {α : V → Type*}
    [∀ i, DecidableEq (α i)] [DecidableEq (∀ i, α i)] {𝕜 : Type*} [CommMonoidWithZero 𝕜]
    (σ σ' : ∀ i, α i) :
    Matrix.single σ σ' (1 : 𝕜) = piKronecker (fun i ↦ Matrix.single (σ i) (σ' i) (1 : 𝕜)) := by
  ext τ τ'
  rw [piKronecker_apply, Matrix.single_apply]
  by_cases h : σ = τ ∧ σ' = τ'
  · rcases h with ⟨rfl, rfl⟩
    simp
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
    have hex : ∃ i : V, ¬(σ i = τ i ∧ σ' i = τ' i) := by
      by_contra hall
      push Not at hall
      exact h ⟨funext fun i ↦ (hall i).1, funext fun i ↦ (hall i).2⟩
    obtain ⟨i, hi⟩ := hex
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm

/-- Action of `Matrix.piQuantumMap` on a standard matrix unit `Matrix.single σ σ' 1`. -/
theorem piQuantumMap_single {V : Type*} [Fintype V] [DecidableEq V] {α β : V → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {𝕜 : Type*} [CommRing 𝕜]
    (Φ : ∀ i, Matrix (α i) (α i) 𝕜 →ₗ[𝕜] Matrix (β i) (β i) 𝕜) (σ σ' : ∀ i, α i) :
    piQuantumMap Φ (Matrix.single σ σ' 1) =
      piKronecker (fun i ↦ Φ i (Matrix.single (σ i) (σ' i) 1)) := by
  rw [piQuantumMap_apply, Finset.sum_eq_single σ]
  · rw [Finset.sum_eq_single σ']
    · simp
    · intro τ' _ hτ'; simp [Ne.symm hτ']
    · intro hσ'; exact False.elim (hσ' (Finset.mem_univ σ'))
  · intro τ _ hτ
    refine Finset.sum_eq_zero fun τ' _ ↦ ?_
    simp [Ne.symm hτ]
  · intro hσ; exact False.elim (hσ (Finset.mem_univ σ))

/-- `Matrix.piQuantumMap` sends multi-factor Kronecker products to multi-factor Kronecker
products. -/
theorem piQuantumMap_piKronecker {V : Type*} [Fintype V] [DecidableEq V] {α β : V → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {𝕜 : Type*} [CommRing 𝕜]
    (Φ : ∀ i, Matrix (α i) (α i) 𝕜 →ₗ[𝕜] Matrix (β i) (β i) 𝕜)
    (A : ∀ i, Matrix (α i) (α i) 𝕜) :
    piQuantumMap Φ (piKronecker A) = piKronecker (fun i ↦ Φ i (A i)) := by
  have hA (i : V) : A i = ∑ p : α i × α i, A i p.1 p.2 • Matrix.single p.1 p.2 (1 : 𝕜) := by
    conv_lhs => rw [matrix_eq_sum_single (A i)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [smul_single, smul_eq_mul, mul_one]
  let e : (∀ i, α i × α i) ≃ (∀ i, α i) × (∀ i, α i) :=
    { toFun := fun g ↦ (fun i ↦ (g i).1, fun i ↦ (g i).2)
      invFun := fun p i ↦ (p.1 i, p.2 i)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  ext τ τ'
  rw [piQuantumMap_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, piKronecker_apply, smul_eq_mul]
  have hcoord (i : V) :
      Φ i (A i) (τ i) (τ' i) =
        ∑ p : α i × α i, A i p.1 p.2 * Φ i (Matrix.single p.1 p.2 1) (τ i) (τ' i) := by
    conv_lhs => rw [hA i]
    rw [map_sum]
    simp only [Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul]
  simp_rw [hcoord]
  rw [Fintype.prod_sum, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun σ' _ ↦ ?_
  rw [Finset.prod_mul_distrib]
  rfl

private lemma linearMap_eq_of_eq_on_single {m n 𝕜 : Type*} [Finite m] [DecidableEq m]
    [CommRing 𝕜] {F G : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜}
    (h : ∀ i j : m, F (Matrix.single i j 1) = G (Matrix.single i j 1)) : F = G := by
  have := Fintype.ofFinite m
  ext1 X
  have hX : X = ∑ i, ∑ j, X i j • Matrix.single i j (1 : 𝕜) := by
    conv_lhs => rw [matrix_eq_sum_single X]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_single, smul_eq_mul, mul_one]
  conv_lhs => rw [hX]
  conv_rhs => rw [hX]
  simp only [map_sum, map_smul, h]

/-- The tensor product of Kraus maps is the Kraus map of the tensor-product Kraus operators
`piIsometry (fun i ↦ K i (r i))`. -/
theorem piQuantumMap_krausChannel {V : Type*} [Fintype V] [DecidableEq V] {κ α β : V → Type*}
    [∀ i, Fintype (κ i)] [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {𝕜 : Type*}
    [RCLike 𝕜] (K : ∀ i, κ i → Matrix (β i) (α i) 𝕜) :
    piQuantumMap (fun i ↦ krausChannel (K i)) =
      krausChannel (fun r : ∀ i, κ i ↦ piIsometry (fun i ↦ K i (r i))) := by
  refine linearMap_eq_of_eq_on_single fun σ σ' ↦ ?_
  rw [piQuantumMap_single]
  have hunit : Matrix.single σ σ' (1 : 𝕜) =
      piIsometry (fun i ↦ Matrix.single (σ i) (σ' i) (1 : 𝕜)) := by
    rw [single_eq_piKronecker]
    ext τ₁ τ₂
    simp
  conv_rhs => rw [krausChannel_apply, hunit]
  have hterm (r : ∀ i, κ i) :
      piIsometry (fun i ↦ K i (r i)) * piIsometry (fun i ↦ Matrix.single (σ i) (σ' i) (1 : 𝕜)) *
          (piIsometry (fun i ↦ K i (r i)))ᴴ =
        piKronecker (fun i ↦ K i (r i) * Matrix.single (σ i) (σ' i) (1 : 𝕜) * (K i (r i))ᴴ) := by
    rw [piIsometry_conjTranspose, piIsometry_mul, piIsometry_mul]
    ext τ₁ τ₂
    simp
  simp_rw [hterm]
  conv_lhs => simp only [krausChannel_apply]; rw [piKronecker_sum]

/-- The tensor product of completely positive maps over `ℂ` is completely positive. -/
theorem IsCompletelyPositiveMap.piQuantumMap {V : Type*} [Fintype V] [DecidableEq V]
    {α β : V → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Finite (β i)]
    {Φ : ∀ i, Matrix (α i) (α i) ℂ →ₗ[ℂ] Matrix (β i) (β i) ℂ}
    (hΦ : ∀ i, IsCompletelyPositiveMap (Φ i)) :
    IsCompletelyPositiveMap (piQuantumMap Φ) := by
  have (i : V) := Fintype.ofFinite (β i)
  have hK : ∀ i, ∃ K : α i × β i → Matrix (β i) (α i) ℂ, Φ i = krausChannel K :=
    fun i ↦ (isCompletelyPositiveMap_iff_exists_kraus (Φ i)).mp (hΦ i)
  choose K hK using hK
  have hΦ_eq : Φ = fun i ↦ krausChannel (K i) := funext hK
  rw [hΦ_eq, piQuantumMap_krausChannel]
  exact isCompletelyPositiveMap_krausChannel _

/-- The tensor product of trace-preserving maps is trace-preserving. -/
theorem IsTracePreservingMap.piQuantumMap {V : Type*} [Fintype V] [DecidableEq V]
    {α β : V → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Fintype (β i)]
    {𝕜 : Type*} [RCLike 𝕜] {Φ : ∀ i, Matrix (α i) (α i) 𝕜 →ₗ[𝕜] Matrix (β i) (β i) 𝕜}
    (hΦ : ∀ i, IsTracePreservingMap (Φ i)) :
    IsTracePreservingMap (piQuantumMap Φ) := by
  intro X
  have hX : X = ∑ σ, ∑ σ', X σ σ' • Matrix.single σ σ' (1 : 𝕜) := by
    conv_lhs => rw [matrix_eq_sum_single X]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun σ' _ ↦ ?_
    rw [smul_single, smul_eq_mul, mul_one]
  conv_lhs => rw [hX]
  conv_rhs => rw [hX]
  simp only [map_sum, map_smul, trace_sum, trace_smul, smul_eq_mul, piQuantumMap_single,
    trace_piKronecker]
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun σ' _ ↦ ?_
  rw [single_eq_piKronecker, trace_piKronecker]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ hΦ i _

/-- The tensor product of quantum channels is a quantum channel. -/
theorem IsQuantumChannel.piQuantumMap {V : Type*} [Fintype V] [DecidableEq V]
    {α β : V → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Fintype (β i)]
    {Φ : ∀ i, Matrix (α i) (α i) ℂ →ₗ[ℂ] Matrix (β i) (β i) ℂ}
    (hΦ : ∀ i, IsQuantumChannel (Φ i)) :
    IsQuantumChannel (piQuantumMap Φ) :=
  ⟨IsCompletelyPositiveMap.piQuantumMap fun i ↦ (hΦ i).1,
    IsTracePreservingMap.piQuantumMap fun i ↦ (hΦ i).2⟩

/-- The tensor product of identity maps is the identity map. -/
@[simp]
theorem piQuantumMap_id {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {𝕜 : Type*} [CommRing 𝕜] :
    piQuantumMap (fun i ↦ (LinearMap.id : Matrix (α i) (α i) 𝕜 →ₗ[𝕜] Matrix (α i) (α i) 𝕜)) =
      LinearMap.id := by
  refine linearMap_eq_of_eq_on_single fun σ σ' ↦ ?_
  rw [piQuantumMap_single, LinearMap.id_apply]
  exact (single_eq_piKronecker σ σ').symm

/-- Functoriality of `Matrix.piQuantumMap` under subsystem composition. -/
theorem piQuantumMap_comp {V : Type*} [Fintype V] [DecidableEq V] {α β γ : V → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Fintype (β i)]
    [∀ i, DecidableEq (β i)] {𝕜 : Type*} [CommRing 𝕜]
    (Ψ : ∀ i, Matrix (β i) (β i) 𝕜 →ₗ[𝕜] Matrix (γ i) (γ i) 𝕜)
    (Φ : ∀ i, Matrix (α i) (α i) 𝕜 →ₗ[𝕜] Matrix (β i) (β i) 𝕜) :
    piQuantumMap (fun i ↦ (Ψ i).comp (Φ i)) = (piQuantumMap Ψ).comp (piQuantumMap Φ) := by
  refine linearMap_eq_of_eq_on_single fun σ σ' ↦ ?_
  rw [LinearMap.comp_apply, piQuantumMap_single, piQuantumMap_single, piQuantumMap_piKronecker]
  rfl

end TensorQuantumMaps

/-! ### Section 4: Compactness of Density Matrices, POVMs, and Quantum Channels -/

section Compactness

/-- Canonical `ℂ`-linear equivalence between linear and continuous linear maps on finite square
matrices over `ℂ`. -/
def toCLM {m n : Type*} [Finite m] :
    (Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) ≃ₗ[ℂ] (Matrix m m ℂ →L[ℂ] Matrix n n ℂ) :=
  LinearMap.toContinuousLinearMap

/-- Definitional expansion of `Matrix.toCLM`. -/
theorem toCLM_def {m n : Type*} [Finite m] :
    (toCLM (m := m) (n := n)) = LinearMap.toContinuousLinearMap := by rfl

/-- Evaluation of `Matrix.toCLM Φ` agrees with `Φ`. -/
@[simp, grind =]
theorem toCLM_apply {m n : Type*} [Finite m]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (X : Matrix m m ℂ) :
    toCLM Φ X = Φ X := by rfl

/-- The inverse of `Matrix.toCLM` forgets continuity. -/
@[simp, grind =]
theorem toCLM_symm_apply {m n : Type*} [Finite m]
    (Φ : Matrix m m ℂ →L[ℂ] Matrix n n ℂ) :
    toCLM.symm Φ = (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) := by rfl

private lemma mul_star_eq_ofReal_norm_sq {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    z * star z = ((‖z‖ ^ 2 : ℝ) : 𝕜) := by
  rw [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow]

private lemma PosSemidef.two_mul_norm_apply_le_re_trace {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    {A : Matrix m m 𝕜} (hA : A.PosSemidef) {i j : m} (hij : i ≠ j) :
    2 * ‖A i j‖ ≤ RCLike.re A.trace := by
  classical
  have hdiag (k : m) : 0 ≤ RCLike.re (A k k) := by
    have hk : 0 ≤ star (Pi.single k (1 : 𝕜)) ⬝ᵥ (A *ᵥ Pi.single k 1) :=
      hA.dotProduct_mulVec_nonneg _
    have hval : star (Pi.single k (1 : 𝕜)) ⬝ᵥ (A *ᵥ Pi.single k 1) = A k k := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hval] at hk
    exact (RCLike.nonneg_iff.mp hk).1
  by_cases hzero : ‖A i j‖ = 0
  · rw [hzero, mul_zero]
    simp only [trace, diag_apply, map_sum]
    exact Finset.sum_nonneg fun l _ ↦ hdiag l
  · let z : 𝕜 := star (A i j) / (‖A i j‖ : 𝕜)
    let v : m → 𝕜 := Pi.single i 1 - Pi.single j z
    have hquad : 0 ≤ RCLike.re (star v ⬝ᵥ (A *ᵥ v)) :=
      (RCLike.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg v)).1
    have hznorm : star z * z = 1 := by
      have hsz : star z = A i j / (‖A i j‖ : 𝕜) := by
        simp [z, star_div₀, RCLike.star_def, RCLike.conj_ofReal]
      rw [hsz]
      calc (A i j / (‖A i j‖ : 𝕜)) * (star (A i j) / (‖A i j‖ : 𝕜))
          = (A i j * star (A i j)) / ((‖A i j‖ : 𝕜) * (‖A i j‖ : 𝕜)) := by ring
        _ = ((‖A i j‖ ^ 2 : ℝ) : 𝕜) / ((‖A i j‖ ^ 2 : ℝ) : 𝕜) := by
            rw [mul_star_eq_ofReal_norm_sq, ← RCLike.ofReal_mul, sq]
        _ = 1 := div_self (by rw [RCLike.ofReal_ne_zero]; positivity)
    have hAz : A i j * z = (‖A i j‖ : 𝕜) := by
      simp only [z, mul_div_assoc', mul_star_eq_ofReal_norm_sq, sq, RCLike.ofReal_mul]
      exact mul_div_cancel_right₀ _ (RCLike.ofReal_ne_zero.mpr hzero)
    have hval : star v ⬝ᵥ (A *ᵥ v) = A i i - A i j * z - star z * A j i + (star z * z) * A j j := by
      have hsum_v (k : m) : (A *ᵥ v) k = A k i - A k j * z := by
        simp only [Matrix.mulVec, dotProduct, v, Pi.sub_apply, mul_sub]
        rw [Finset.sum_sub_distrib, Finset.sum_eq_single i, Finset.sum_eq_single j]
        · simp
        · intro l _ hlj; simp [hlj]
        · intro hj; exact False.elim (hj (Finset.mem_univ j))
        · intro l _ hli; simp [hli]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      simp only [dotProduct, hsum_v, v, Pi.star_apply, Pi.sub_apply, star_sub]
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, Finset.sum_eq_single i, Finset.sum_eq_single j]
      · simp only [Pi.single_eq_same, star_one, one_mul]
        ring
      · intro l _ hlj; simp [hlj]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
      · intro l _ hli; simp [hli]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    have hre_zAji : RCLike.re (star z * A j i) = ‖A i j‖ := by
      rw [← hA.isHermitian.apply j i, ← star_mul, RCLike.star_def, RCLike.conj_re,
        hAz, RCLike.ofReal_re]
    rw [hval, hznorm, one_mul, hAz, map_add, map_sub, map_sub, RCLike.ofReal_re,
      hre_zAji] at hquad
    have hsum_ij : RCLike.re (A i i) + RCLike.re (A j j) ≤ RCLike.re A.trace := by
      simp only [trace, diag_apply, map_sum]
      have hsub : ({i, j} : Finset m) ⊆ Finset.univ := Finset.subset_univ _
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ _ ↦ hdiag l
      rwa [Finset.sum_pair hij] at hsum
    linarith

/-- Entrywise norm bound for a positive semidefinite matrix in terms of its real trace:
`‖A i j‖ ≤ RCLike.re A.trace` for all `i, j`. -/
theorem PosSemidef.norm_apply_le_re_trace {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    {A : Matrix m m 𝕜} (hA : A.PosSemidef) (i j : m) :
    ‖A i j‖ ≤ RCLike.re A.trace := by
  classical
  have hdiag (k : m) : 0 ≤ RCLike.re (A k k) := by
    have hk : 0 ≤ star (Pi.single k (1 : 𝕜)) ⬝ᵥ (A *ᵥ Pi.single k 1) :=
      hA.dotProduct_mulVec_nonneg _
    have hval : star (Pi.single k (1 : 𝕜)) ⬝ᵥ (A *ᵥ Pi.single k 1) = A k k := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hval] at hk
    exact (RCLike.nonneg_iff.mp hk).1
  by_cases hij : i = j
  · subst hij
    have hre : A i i = ((RCLike.re (A i i) : ℝ) : 𝕜) :=
      (RCLike.conj_eq_iff_re.mp (by simpa [RCLike.star_def] using hA.isHermitian.apply i i)).symm
    rw [hre, RCLike.norm_ofReal, abs_of_nonneg (hdiag i)]
    simp only [trace, diag_apply, map_sum]
    exact Finset.single_le_sum (fun l _ ↦ hdiag l) (Finset.mem_univ i)
  · have h2 := hA.two_mul_norm_apply_le_re_trace hij
    linarith [norm_nonneg (A i j)]

/-- The cone of positive semidefinite matrices `{A : Matrix m m 𝕜 | A.PosSemidef}` is closed. -/
theorem isClosed_posSemidef {𝕜 m : Type*} [RCLike 𝕜] :
    IsClosed {A : Matrix m m 𝕜 | A.PosSemidef} :=
  isClosed_setOfPred_posSemidef

/-- The set of density matrices `{ρ : Matrix m m 𝕜 | ρ.IsDensityMatrix}` is compact. -/
theorem isCompact_isDensityMatrix {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] :
    IsCompact {ρ : Matrix m m 𝕜 | ρ.IsDensityMatrix} := by
  have hclosed : IsClosed {ρ : Matrix m m 𝕜 | ρ.IsDensityMatrix} := by
    have heq : {ρ : Matrix m m 𝕜 | ρ.IsDensityMatrix} =
        {ρ : Matrix m m 𝕜 | ρ.PosSemidef} ∩ {ρ : Matrix m m 𝕜 | ρ.trace = 1} := by
      ext ρ
      simp [isDensityMatrix_iff]
    rw [heq]
    have htr : IsClosed {ρ : Matrix m m 𝕜 | ρ.trace = 1} :=
      isClosed_eq continuous_id.matrix_trace continuous_const
    exact isClosed_posSemidef.inter htr
  have hsub : {ρ : Matrix m m 𝕜 | ρ.IsDensityMatrix} ⊆
      (Metric.closedBall (0 : 𝕜) 1).matrix := by
    intro ρ hρ i j
    simp only [Metric.mem_closedBall, dist_zero_right]
    have hle := hρ.posSemidef.norm_apply_le_re_trace i j
    rwa [hρ.re_trace] at hle
  have hcomp : IsCompact ((Metric.closedBall (0 : 𝕜) 1).matrix : Set (Matrix m m 𝕜)) := by
    have : ProperSpace 𝕜 := FiniteDimensional.proper ℝ 𝕜
    exact (isCompact_closedBall (0 : 𝕜) 1).matrix
  exact hcomp.of_isClosed_subset hclosed hsub

private lemma IsEffect.norm_apply_le_one {𝕜 m : Type*} [RCLike 𝕜] [Finite m] [DecidableEq m]
    {P : Matrix m m 𝕜} (hP : P.IsEffect) (i j : m) : ‖P i j‖ ≤ 1 := by
  have := Fintype.ofFinite m
  have hdiag (k : m) : 0 ≤ RCLike.re (P k k) ∧ RCLike.re (P k k) ≤ 1 := by
    let v : m → 𝕜 := Pi.single k 1
    have h0 : 0 ≤ star v ⬝ᵥ (P *ᵥ v) := hP.posSemidef.dotProduct_mulVec_nonneg v
    have h1 : 0 ≤ star v ⬝ᵥ ((1 - P) *ᵥ v) := hP.one_sub.posSemidef.dotProduct_mulVec_nonneg v
    have hv0 : star v ⬝ᵥ (P *ᵥ v) = P k k := by
      simp [v, dotProduct, Matrix.mulVec, Pi.single_apply]
    have hv1 : star v ⬝ᵥ ((1 - P) *ᵥ v) = 1 - P k k := by
      simp [v, dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hv0] at h0
    rw [hv1] at h1
    have h0r := (RCLike.nonneg_iff.mp h0).1
    have h1r := (RCLike.nonneg_iff.mp h1).1
    rw [map_sub, RCLike.one_re, sub_nonneg] at h1r
    exact ⟨h0r, h1r⟩
  by_cases hij : i = j
  · subst hij
    have hre : P i i = ((RCLike.re (P i i) : ℝ) : 𝕜) :=
      (RCLike.conj_eq_iff_re.mp (by simpa [RCLike.star_def] using hP.isHermitian.apply i i)).symm
    rw [hre, RCLike.norm_ofReal, abs_of_nonneg (hdiag i).1]
    exact (hdiag i).2
  · let p' : Fin 2 → m := ![i, j]
    let Q : Matrix (Fin 2) (Fin 2) 𝕜 := P.submatrix p' p'
    have hQ : Q.PosSemidef := hP.posSemidef.submatrix p'
    have h2 := hQ.two_mul_norm_apply_le_re_trace (by decide : (0 : Fin 2) ≠ 1)
    have htr : RCLike.re Q.trace ≤ 2 := by
      simp only [Q, trace, diag_apply, submatrix_apply, Fin.sum_univ_two, p',
        Matrix.cons_val_zero, Matrix.cons_val_one, map_add]
      linarith [(hdiag i).2, (hdiag j).2]
    have hQ01 : Q 0 1 = P i j := rfl
    rw [hQ01] at h2
    linarith

/-- The set of POVM effects `{P : Matrix m m 𝕜 | P.IsEffect}` is compact. -/
theorem isCompact_isEffect {𝕜 m : Type*} [RCLike 𝕜] [Finite m] [DecidableEq m] :
    IsCompact {P : Matrix m m 𝕜 | P.IsEffect} := by
  have := Fintype.ofFinite m
  have hclosed : IsClosed {P : Matrix m m 𝕜 | P.IsEffect} := by
    have heq : {P : Matrix m m 𝕜 | P.IsEffect} =
        {P : Matrix m m 𝕜 | P.PosSemidef} ∩ {P : Matrix m m 𝕜 | (1 - P).PosSemidef} := by
      ext P
      simp [isEffect_iff]
    rw [heq]
    exact isClosed_posSemidef.inter
      (isClosed_posSemidef.preimage (continuous_const.sub continuous_id))
  have hsub : {P : Matrix m m 𝕜 | P.IsEffect} ⊆
      (Metric.closedBall (0 : 𝕜) 1).matrix := fun P hP i j ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hP.norm_apply_le_one i j
  have hcomp : IsCompact ((Metric.closedBall (0 : 𝕜) 1).matrix : Set (Matrix m m 𝕜)) := by
    have : ProperSpace 𝕜 := FiniteDimensional.proper ℝ 𝕜
    exact (isCompact_closedBall (0 : 𝕜) 1).matrix
  exact hcomp.of_isClosed_subset hclosed hsub

/-- The set of finite POVMs `{P : ι → Matrix m m 𝕜 | IsPOVM P}` is compact. -/
theorem isCompact_isPOVM {𝕜 ι m : Type*} [RCLike 𝕜] [Fintype ι] [Finite m] [DecidableEq m] :
    IsCompact {P : ι → Matrix m m 𝕜 | IsPOVM P} := by
  have := Fintype.ofFinite m
  have hclosed : IsClosed {P : ι → Matrix m m 𝕜 | IsPOVM P} := by
    have heq : {P : ι → Matrix m m 𝕜 | IsPOVM P} =
        (⋂ i : ι, {P : ι → Matrix m m 𝕜 | (P i).PosSemidef}) ∩
          {P : ι → Matrix m m 𝕜 | ∑ i : ι, P i = 1} := by
      ext P
      simp [isPOVM_iff]
    have hsum : Continuous fun P : ι → Matrix m m 𝕜 ↦ ∑ i : ι, P i := by
      classical
      suffices ∀ s : Finset ι, Continuous fun P : ι → Matrix m m 𝕜 ↦ ∑ i ∈ s, P i from
        this Finset.univ
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (continuous_apply a).add ih
    rw [heq]
    refine (isClosed_iInter fun i ↦ ?_).inter (isClosed_eq hsum continuous_const)
    exact isClosed_posSemidef.preimage
      (continuous_apply i : Continuous fun P : ι → Matrix m m 𝕜 ↦ P i)
  have hsub : {P : ι → Matrix m m 𝕜 | IsPOVM P} ⊆
      Set.pi Set.univ fun _ : ι ↦ (Metric.closedBall (0 : 𝕜) 1).matrix := by
    intro P hP i _ r c
    simpa [Metric.mem_closedBall, dist_zero_right] using (hP.isEffect i).norm_apply_le_one r c
  have hcomp :
      IsCompact (Set.pi Set.univ fun _ : ι ↦
        ((Metric.closedBall (0 : 𝕜) 1).matrix : Set (Matrix m m 𝕜))) := by
    have : ProperSpace 𝕜 := FiniteDimensional.proper ℝ 𝕜
    exact isCompact_univ_pi fun _ ↦ (isCompact_closedBall (0 : 𝕜) 1).matrix
  exact hcomp.of_isClosed_subset hclosed hsub

private def matrixFamilyHomeomorph {𝕜 ι m : Type*} [TopologicalSpace 𝕜] :
    (ι → Matrix m m 𝕜) ≃ₜ (ι → m → m → 𝕜) where
  toFun P i r c := P i r c
  invFun f i := Matrix.of (f i)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    continuous_pi fun i ↦ continuous_pi fun r ↦ continuous_pi fun c ↦
      (continuous_apply_apply r c).comp
        (continuous_apply i : Continuous fun P : ι → Matrix m m 𝕜 ↦ P i)
  continuous_invFun := continuous_pi fun i ↦ continuous_matrix fun r c ↦
    (continuous_apply c).comp ((continuous_apply r).comp (continuous_apply i))

/-- Every sequence of finite POVMs admits a convergent subsequence whose limit is a POVM. -/
theorem exists_subseq_tendsto_isPOVM {𝕜 ι m : Type*} [RCLike 𝕜] [Fintype ι] [Finite m]
    [DecidableEq m] (P : ℕ → ι → Matrix m m 𝕜) (hP : ∀ k, IsPOVM (P k)) :
    ∃ Q : ι → Matrix m m 𝕜, IsPOVM Q ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (P ∘ φ) Filter.atTop (nhds Q) := by
  let E := matrixFamilyHomeomorph (𝕜 := 𝕜) (ι := ι) (m := m)
  have hcomp : IsCompact (E '' {R : ι → Matrix m m 𝕜 | IsPOVM R}) :=
    isCompact_isPOVM.image E.continuous
  have hmem (k : ℕ) : E (P k) ∈ E '' {R : ι → Matrix m m 𝕜 | IsPOVM R} := ⟨P k, hP k, rfl⟩
  obtain ⟨g, ⟨Q, hQ, rfl⟩, φ, hφ, htend⟩ := hcomp.tendsto_subseq hmem
  refine ⟨Q, hQ, φ, hφ, ?_⟩
  have ht := (E.symm.continuous.continuousAt.tendsto).comp htend
  simpa [Function.comp_def, E] using ht

private def evalSingleEquiv {m n : Type*} [Fintype m] [DecidableEq m] :
    (Matrix m m ℂ →L[ℂ] Matrix n n ℂ) ≃ₗ[ℂ] (m × m → n → n → ℂ) where
  toFun Φ p r c := Φ (Matrix.single p.1 p.2 1) r c
  invFun F := LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ ∑ p : m × m, X p.1 p.2 • Matrix.of (F p)
      map_add' := fun X Y ↦ by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c X ↦ by
        simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun p _ ↦ (smul_smul c (X p.1 p.2) (Matrix.of (F p))).symm }
  left_inv Φ := by
    ext1 X
    change ∑ p : m × m, X p.1 p.2 • Φ (Matrix.single p.1 p.2 1) = Φ X
    have hX : X = ∑ p : m × m, X p.1 p.2 • Matrix.single p.1 p.2 (1 : ℂ) := by
      conv_lhs =>
        rw [matrix_eq_sum_single X, ← Fintype.sum_prod_type (f := fun p : m × m ↦
          Matrix.single p.1 p.2 (X p.1 p.2))]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [smul_single, smul_eq_mul, mul_one]
    conv_rhs => rw [hX]
    simp only [map_sum, map_smul]
  right_inv F := by
    ext p i j
    change (∑ q : m × m, (Matrix.single p.1 p.2 (1 : ℂ)) q.1 q.2 • Matrix.of (F q)) i j = F p i j
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp
      have hne : ¬(p.1 = q.1 ∧ p.2 = q.2) := fun h ↦ hqp (Prod.ext h.1.symm h.2.symm)
      simp [hne]
    · intro hp; exact False.elim (hp (Finset.mem_univ p))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def evalSingleHomeomorph {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] :
    (Matrix m m ℂ →L[ℂ] Matrix n n ℂ) ≃ₜ (m × m → n → n → ℂ) where
  toEquiv := evalSingleEquiv.toEquiv
  continuous_toFun :=
    continuous_pi fun p ↦ continuous_pi fun r ↦ continuous_pi fun c ↦
      (continuous_apply_apply r c).comp (continuous_eval_const (Matrix.single p.1 p.2 1))
  continuous_invFun := evalSingleEquiv.symm.toLinearMap.continuous_of_finiteDimensional

private lemma polarization_scalar (x y x' y' : ℂ) :
    (x + y) * star (x' + y') - (x - y) * star (x' - y') +
      Complex.I * ((x + Complex.I * y) * star (x' + Complex.I * y') -
        (x - Complex.I * y) * star (x' - Complex.I * y')) = 4 * (x * star y') := by
  simp only [star_add, star_sub, star_mul, Complex.star_def, Complex.conj_I]
  ring_nf
  simp [Complex.I_sq]
  ring

private lemma single_eq_polarization {m : Type*} [DecidableEq m] (i j : m) :
    (4 : ℂ) • Matrix.single i j (1 : ℂ) =
      pureVecDensity ((Pi.single i 1 : m → ℂ) + Pi.single j 1) -
        pureVecDensity ((Pi.single i 1 : m → ℂ) - Pi.single j 1) +
        Complex.I • (pureVecDensity ((Pi.single i 1 : m → ℂ) + Pi.single j Complex.I) -
          pureVecDensity ((Pi.single i 1 : m → ℂ) - Pi.single j Complex.I)) := by
  ext a b
  have hI (k : m) :
      (Pi.single j Complex.I : m → ℂ) k = Complex.I * (Pi.single j 1 : m → ℂ) k := by
    by_cases hk : k = j <;> simp [hk]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, pureVecDensity_apply,
    Pi.add_apply, Pi.sub_apply, hI, smul_eq_mul]
  rw [polarization_scalar]
  by_cases ha : i = a <;> by_cases hb : j = b <;> simp [ha, hb, eq_comm]

private lemma re_trace_pureVecDensity_single_add_le {m : Type*} [Fintype m] [DecidableEq m]
    (i j : m) {c₁ c₂ : ℂ} (hc₁ : ‖c₁‖ ≤ 1) (hc₂ : ‖c₂‖ ≤ 1) :
    RCLike.re (pureVecDensity ((Pi.single i c₁ : m → ℂ) + Pi.single j c₂)).trace ≤ 4 := by
  rw [re_trace_pureVecDensity]
  let u₁ : m → ℂ := Pi.single i c₁
  let u₂ : m → ℂ := Pi.single j c₂
  have hpoint (k : m) :
      ‖(u₁ + u₂) k‖ ^ 2 ≤ 2 * ‖u₁ k‖ ^ 2 + 2 * ‖u₂ k‖ ^ 2 := by
    have htri := norm_add_le (u₁ k) (u₂ k)
    have hsq : (‖u₁ k‖ + ‖u₂ k‖) ^ 2 ≤ 2 * ‖u₁ k‖ ^ 2 + 2 * ‖u₂ k‖ ^ 2 := by
      nlinarith [sq_nonneg (‖u₁ k‖ - ‖u₂ k‖)]
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
  have hsum1 : ∑ k : m, ‖u₁ k‖ ^ 2 = ‖c₁‖ ^ 2 := by
    rw [Finset.sum_eq_single i]
    · simp [u₁]
    · intro k _ hki; simp [u₁, hki]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hsum2 : ∑ k : m, ‖u₂ k‖ ^ 2 = ‖c₂‖ ^ 2 := by
    rw [Finset.sum_eq_single j]
    · simp [u₂]
    · intro k _ hkj; simp [u₂, hkj]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  calc ∑ k : m, ‖(u₁ + u₂) k‖ ^ 2
      ≤ ∑ k : m, (2 * ‖u₁ k‖ ^ 2 + 2 * ‖u₂ k‖ ^ 2) :=
        Finset.sum_le_sum fun k _ ↦ hpoint k
    _ = 2 * ‖c₁‖ ^ 2 + 2 * ‖c₂‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum1, hsum2]
    _ ≤ 4 := by
        have hc₁sq : ‖c₁‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg c₁]
        have hc₂sq : ‖c₂‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg c₂]
        linarith

private lemma IsQuantumChannel.norm_apply_single_le_four {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsQuantumChannel Φ)
    (i j : m) (a b : n) : ‖Φ (Matrix.single i j 1) a b‖ ≤ 4 := by
  have hbound (c₁ c₂ : ℂ) (hc₁ : ‖c₁‖ ≤ 1) (hc₂ : ‖c₂‖ ≤ 1) :
      ‖Φ (pureVecDensity ((Pi.single i c₁ : m → ℂ) + Pi.single j c₂)) a b‖ ≤ 4 := by
    let v : m → ℂ := Pi.single i c₁ + Pi.single j c₂
    have hpsd := hΦ.isPositiveMap (pureVecDensity_posSemidef v)
    have hle := hpsd.norm_apply_le_re_trace a b
    rw [hΦ.isTracePreservingMap] at hle
    exact hle.trans (re_trace_pureVecDensity_single_add_le i j hc₁ hc₂)
  have h1 := hbound 1 1 (by simp) (by simp)
  have h2 : ‖Φ (pureVecDensity ((Pi.single i 1 : m → ℂ) - Pi.single j 1)) a b‖ ≤ 4 := by
    simpa [sub_eq_add_neg, Pi.single_neg] using hbound 1 (-1) (by simp) (by simp)
  have h3 := hbound 1 Complex.I (by simp) (by simp)
  have h4 :
      ‖Φ (pureVecDensity ((Pi.single i 1 : m → ℂ) - Pi.single j Complex.I)) a b‖ ≤ 4 := by
    simpa [sub_eq_add_neg, Pi.single_neg] using hbound 1 (-Complex.I) (by simp) (by simp)
  let A₁ := Φ (pureVecDensity ((Pi.single i 1 : m → ℂ) + Pi.single j 1)) a b
  let A₂ := Φ (pureVecDensity ((Pi.single i 1 : m → ℂ) - Pi.single j 1)) a b
  let A₃ := Φ (pureVecDensity ((Pi.single i 1 : m → ℂ) + Pi.single j Complex.I)) a b
  let A₄ := Φ (pureVecDensity ((Pi.single i 1 : m → ℂ) - Pi.single j Complex.I)) a b
  have hpol : (4 : ℂ) * Φ (Matrix.single i j 1) a b = A₁ - A₂ + Complex.I * (A₃ - A₄) := by
    have h := congr_fun₂ (congrArg Φ (single_eq_polarization i j)) a b
    rw [map_smul, map_add, map_sub, map_smul, map_sub] at h
    simpa [A₁, A₂, A₃, A₄, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      smul_eq_mul] using h
  have hnorm : 4 * ‖Φ (Matrix.single i j 1) a b‖ ≤ 16 := by
    calc 4 * ‖Φ (Matrix.single i j 1) a b‖
        = ‖(4 : ℂ) * Φ (Matrix.single i j 1) a b‖ := by
            rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
      _ = ‖A₁ - A₂ + Complex.I * (A₃ - A₄)‖ := by rw [hpol]
      _ ≤ ‖A₁ - A₂‖ + ‖Complex.I * (A₃ - A₄)‖ := norm_add_le _ _
      _ ≤ (‖A₁‖ + ‖A₂‖) + 1 * (‖A₃‖ + ‖A₄‖) := by
            refine add_le_add (norm_sub_le _ _) ?_
            rw [norm_mul, Complex.norm_I]
            exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) zero_le_one
      _ ≤ (4 + 4) + 1 * (4 + 4) := by linarith
      _ = 16 := by norm_num
  linarith

private lemma isClosed_isQuantumChannel {m n : Type*} [Fintype m] [Fintype n] :
    IsClosed {Φ : Matrix m m ℂ →L[ℂ] Matrix n n ℂ |
      IsQuantumChannel (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)} := by
  have heq :
      {Φ : Matrix m m ℂ →L[ℂ] Matrix n n ℂ |
          IsQuantumChannel (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)} =
        (⋂ (k : ℕ) (X : {X : Matrix (Fin k × m) (Fin k × m) ℂ // X.PosSemidef}),
          {Φ : Matrix m m ℂ →L[ℂ] Matrix n n ℂ |
            (idTensorMap (Fin k) (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) X.1).PosSemidef}) ∩
          ⋂ A : Matrix m m ℂ,
            {Φ : Matrix m m ℂ →L[ℂ] Matrix n n ℂ | (Φ A).trace = A.trace} := by
    ext Φ
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Subtype.forall,
      isQuantumChannel_iff, isCompletelyPositiveMap_iff, isPositiveMap_iff,
      isTracePreservingMap_iff]
    rfl
  rw [heq]
  refine (isClosed_iInter fun k ↦ isClosed_iInter fun X ↦ ?_).inter (isClosed_iInter fun A ↦ ?_)
  · refine isClosed_posSemidef.preimage (continuous_matrix fun p q ↦ ?_)
    have hcont : Continuous fun Φ : Matrix m m ℂ →L[ℂ] Matrix n n ℂ ↦
        Φ (X.1.submatrix (p.1, ·) (q.1, ·)) p.2 q.2 :=
      (continuous_apply q.2).comp ((continuous_apply p.2).comp (continuous_eval_const _))
    simpa [idTensorMap_apply] using hcont
  · exact isClosed_eq (continuous_eval_const A).matrix_trace continuous_const

/-- The set of quantum channels `Matrix m m ℂ →L[ℂ] Matrix n n ℂ` is compact. -/
theorem isCompact_isQuantumChannel {m n : Type*} [Fintype m] [Fintype n] :
    IsCompact
      {Φ : Matrix m m ℂ →L[ℂ] Matrix n n ℂ |
        IsQuantumChannel (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)} := by
  classical
  let E := evalSingleHomeomorph (m := m) (n := n)
  let S : Set (Matrix m m ℂ →L[ℂ] Matrix n n ℂ) :=
    {Φ | IsQuantumChannel (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)}
  have hclosed_img : IsClosed (E '' S) := E.isClosed_image.mpr isClosed_isQuantumChannel
  have hsub_img : E '' S ⊆
      Set.pi Set.univ fun _ : m × m ↦ Set.pi Set.univ fun _ : n ↦
        Set.pi Set.univ fun _ : n ↦ Metric.closedBall (0 : ℂ) 4 := by
    rintro _ ⟨Φ, hΦ, rfl⟩ p _ a _ b _
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖Φ (Matrix.single p.1 p.2 1) a b‖ ≤ 4
    exact hΦ.norm_apply_single_le_four p.1 p.2 a b
  have hcomp_box :
      IsCompact (Set.pi Set.univ fun _ : m × m ↦ Set.pi Set.univ fun _ : n ↦
        Set.pi Set.univ fun _ : n ↦ Metric.closedBall (0 : ℂ) 4) := by
    have : ProperSpace ℂ := FiniteDimensional.proper ℝ ℂ
    exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
      isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) 4
  have hcomp_img : IsCompact (E '' S) := hcomp_box.of_isClosed_subset hclosed_img hsub_img
  have hpre : E.symm '' (E '' S) = S := by
    ext Φ
    simp [E]
  change IsCompact S
  rw [← hpre]
  exact hcomp_img.image E.symm.continuous

/-- Every sequence of quantum channels admits a pointwise-convergent subsequence whose limit is
a quantum channel. -/
theorem exists_subseq_tendsto_isQuantumChannel {m n : Type*} [Fintype m] [Fintype n]
    (Φ : ℕ → Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (hΦ : ∀ k, IsQuantumChannel (Φ k)) :
    ∃ Ψ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ, IsQuantumChannel Ψ ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ X : Matrix m m ℂ, Filter.Tendsto (fun k ↦ Φ (φ k) X) Filter.atTop (nhds (Ψ X)) := by
  classical
  let E := evalSingleHomeomorph (m := m) (n := n)
  let S : Set (Matrix m m ℂ →L[ℂ] Matrix n n ℂ) :=
    {T | IsQuantumChannel (T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)}
  have hcomp_img : IsCompact (E '' S) := isCompact_isQuantumChannel.image E.continuous
  have hmem (k : ℕ) : E (toCLM (Φ k)) ∈ E '' S :=
    ⟨toCLM (Φ k), hΦ k, rfl⟩
  obtain ⟨g, ⟨T, hT, rfl⟩, φ, hφ, htend⟩ := hcomp_img.tendsto_subseq hmem
  refine ⟨(T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ), hT, φ, hφ, fun X ↦ ?_⟩
  have htend_clm : Filter.Tendsto (fun k ↦ toCLM (Φ (φ k))) Filter.atTop (nhds T) := by
    have ht := (E.symm.continuous.continuousAt.tendsto).comp htend
    simpa [Function.comp_def, E] using ht
  have ht := ((continuous_eval_const X).continuousAt.tendsto).comp htend_clm
  simpa [Function.comp_def, toCLM_apply] using ht

end Compactness

end Matrix
