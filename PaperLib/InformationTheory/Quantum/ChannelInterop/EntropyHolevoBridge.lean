module

public import PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement
public import PaperLib.LinearAlgebra.QuantumInformation.QuantumChannel.Defs
public import PaperLib.InformationTheory.QuantumEntropy.Fidelity
public import PaperLib.InformationTheory.QuantumEntropy.AccessibleInformation
public import PaperLib.InformationTheory.Entropy.FannesAudenaert

import PaperLib.InformationTheory.Quantum.ChannelInterop.DiamondTraceBridge
import PaperLib.LinearAlgebra.QuantumInformation.CPTPInterop.KrausChoiBridge
import PaperLib.Analysis.Matrix.MirskySingularValue
import PaperLib.InformationTheory.QuantumEntropy.BlockDiagonal
import PaperLib.InformationTheory.QuantumEntropy.StrongSubadditivity
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.KyFan
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Von Neumann Entropy, Umegaki Relative Entropy, Holevo's Bound, and Fannes–Audenaert Continuity

This module establishes finite-dimensional cross-stack interoperability bridges between
Hilbert-space density operators (`QuantumInformation.IsDensityOperator`), matrix von Neumann and
Umegaki entropies (`Matrix.vonNeumannEntropy`, `Matrix.relativeEntropy`), CPTP quantum channels
(`PaperLib.QuantumChannel.IsCPTP`, `Matrix.krausChannel`, `stinespringChannel`), accessible
information (`Matrix.accessibleInfo`), and discrete classical Shannon/KL theory (`PMF`,
`pmfShannonEntropyReal`, `InformationTheory.klDiv`, `InformationTheory.pmfTVDist`) under standard
Lean axioms:

1. **Hilbert-space von Neumann entropy and classical PMF diagonal reduction**:
   `hilbertVonNeumannEntropy`, `hilbertVonNeumannEntropy_eq_toMatrix`,
   `hilbertVonNeumannEntropy_linearIsometryEquiv_conj`,
   `isDensityMatrix_toMatrix_of_isDensityOperator`, `hilbertVonNeumannEntropy_nonneg`,
   `hilbertVonNeumannEntropy_le_log_finrank`, `hilbertVonNeumannEntropy_concave_sum`,
   `diagonalOfPMF`, `isDensityMatrix_diagonalOfPMF`, `vonNeumannEntropy_diagonalOfPMF_eq_shannon`,
   and `relativeEntropy_diagonalOfPMF`.
2. **Klein's inequality, Umegaki faithfulness, and Lindblad–Uhlmann CPTP monotonicity**:
   `vonNeumannEntropy_klein_umegaki_nonneg`, `partialTraceRight_monotonicity_relativeEntropy`, and
   `cptp_monotonicity_relativeEntropy`.
3. **POVM measurement channels, quantum Pinsker inequality, and Holevo's accessible-information
   bound**:
   `povmMeasureChannel`, `isCPTP_povmMeasureChannel`, `povmBornPMF`,
   `povmMeasureChannel_eq_diagonalOfPMF_povmBornPMF`, `quantum_pinsker_traceDist_sq_le`,
   `holevoChi`, `holevoChi_nonneg`, and `accessibleInfo_le_holevoChi`.
4. **Bipartite subadditivity and the Araki–Lieb triangle inequality**:
   `vonNeumannEntropy_subadditivity_arakiLieb`.
5. **Mirsky spectral reduction, quantum Fannes–Audenaert continuity, and qubit witnesses**:
   `eigenvaluePMF`, `vonNeumannEntropy_eq_shannon_eigenvaluePMF`,
   `pmfTVDist_eigenvaluePMF_le_traceDist`, `abs_vonNeumannEntropy_sub_le_spectral_fannesAudenaert`,
   and `abs_vonNeumannEntropy_sub_le_fannesAudenaert`.

## Main declarations

- `PaperLib.InformationTheory.Quantum.ChannelInterop.hilbertVonNeumannEntropy`
- `PaperLib.InformationTheory.Quantum.ChannelInterop.hilbertVonNeumannEntropy_eq_toMatrix`
- `PaperLib.InformationTheory.Quantum.ChannelInterop.diagonalOfPMF`
- `PaperLib.InformationTheory.Quantum.ChannelInterop.vonNeumannEntropy_diagonalOfPMF_eq_shannon`
- `PaperLib.InformationTheory.Quantum.ChannelInterop.relativeEntropy_diagonalOfPMF`
- `PaperLib.InformationTheory.Quantum.ChannelInterop.vonNeumannEntropy_klein_umegaki_nonneg`
- `PaperLib.InformationTheory.Quantum.ChannelInterop.cptp_monotonicity_relativeEntropy`
- `PaperLib.InformationTheory.Quantum.ChannelInterop.povmMeasureChannel`
- `PaperLib.InformationTheory.Quantum.ChannelInterop.quantum_pinsker_traceDist_sq_le`
- `PaperLib.InformationTheory.Quantum.ChannelInterop.holevoChi`
- `PaperLib.InformationTheory.Quantum.ChannelInterop.accessibleInfo_le_holevoChi`
- `PaperLib.InformationTheory.Quantum.ChannelInterop.vonNeumannEntropy_subadditivity_arakiLieb`
- `PaperLib.InformationTheory.Quantum.ChannelInterop.eigenvaluePMF`
- `PaperLib.InformationTheory.Quantum.ChannelInterop.pmfTVDist_eigenvaluePMF_le_traceDist`
- `PaperLib.InformationTheory.Quantum.ChannelInterop.abs_vonNeumannEntropy_sub_le_fannesAudenaert`

## References

- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press (2018),
  doi:10.1017/9781316848142, isbn:978-1-107-18056-7.
- M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, Cambridge
  University Press (2000), isbn:978-0-521-63503-5.
- A. S. Holevo, *Bounds for the quantity of information available by a quantum communication
  channel*, Probl. Peredachi Inf. **9** (1973), 3–11.
- G. Lindblad, *Completely positive maps and entropy inequalities*, Comm. Math. Phys. **40**
  (1975), 147–151, doi:10.1007/bf01609396.
- A. Uhlmann, *Relative entropy and the Wigner-Yanase-Dyson-Lieb concavity in an interpolation
  theory*, Comm. Math. Phys. **54** (1977), 21–32.
- K. M. R. Audenaert, *A sharp continuity estimate for the von Neumann entropy*, J. Phys. A **40**
  (2007), 8127–8136, doi:10.1088/1751-8113/40/28/s18.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace Kronecker Matrix MatrixOrder NNReal

namespace PaperLib.InformationTheory.Quantum.ChannelInterop

open PaperLib.LinearAlgebra.QuantumInformation.CPTPInterop

/-! ### Section 1: Hilbert-Space von Neumann Entropy and Classical PMF Diagonal Reduction -/

section HilbertEntropyAndDiagonalPMF

/-- Basis-independent **von Neumann entropy** $S(\rho) = -\mathrm{Tr}(\rho \log \rho)$ of a linear
operator $\rho : H \to_{\mathbb{C}} H$ on a finite-dimensional complex Hilbert space $H$. -/
def hilbertVonNeumannEntropy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (ρ : H →ₗ[ℂ] H) : ℝ :=
  (LinearMap.toMatrix (stdOrthonormalBasis ℂ H).toBasis
    (stdOrthonormalBasis ℂ H).toBasis ρ).vonNeumannEntropy

private lemma toMatrix_orthonormalBasis_change {H m n : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (b₁ : OrthonormalBasis m ℂ H) (b₂ : OrthonormalBasis n ℂ H) (ρ : H →ₗ[ℂ] H) :
    ∃ W : Matrix n m ℂ, Wᴴ * W = 1 ∧
      LinearMap.toMatrix b₂.toBasis b₂.toBasis ρ =
        W * LinearMap.toMatrix b₁.toBasis b₁.toBasis ρ * Wᴴ := by
  let W : Matrix n m ℂ := Matrix.of fun i j ↦ ⟪b₂ i, b₁ j⟫_ℂ
  have hW : Wᴴ * W = 1 := by
    ext j₁ j₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [W, Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def,
      inner_conj_symm]
    rw [b₂.sum_inner_mul_inner, orthonormal_iff_ite.mp b₁.orthonormal j₁ j₂]
  refine ⟨W, hW, ?_⟩
  ext i₁ i₂
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, W, Matrix.conjTranspose_apply, Matrix.of_apply,
    LinearMap.toMatrix_apply, b₁.coe_toBasis_repr_apply, b₂.coe_toBasis_repr_apply,
    b₁.coe_toBasis, b₂.coe_toBasis, b₁.repr_apply_apply, b₂.repr_apply_apply, RCLike.star_def]
  have hb₂ (k : n) : b₂ k = ∑ j : m, ⟪b₁ j, b₂ k⟫_ℂ • b₁ j := by
    simpa only [b₁.repr_apply_apply] using (b₁.sum_repr (b₂ k)).symm
  conv_lhs => rw [hb₂ i₂, map_sum, inner_sum]
  conv_lhs =>
    arg 2; ext j₂
    rw [map_smul, inner_smul_right, hb₂ i₁, sum_inner]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [inner_smul_left, inner_conj_symm (b₂ i₁) (b₁ j₁), inner_conj_symm (b₁ j₂) (b₂ i₂)]
  ring

/-- In any orthonormal basis `b : OrthonormalBasis n ℂ H`, `hilbertVonNeumannEntropy ρ` agrees with
the matrix von Neumann entropy of `LinearMap.toMatrix b.toBasis b.toBasis ρ`. -/
theorem hilbertVonNeumannEntropy_eq_toMatrix {H n : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Fintype n] [DecidableEq n]
    (b : OrthonormalBasis n ℂ H) (ρ : H →ₗ[ℂ] H) :
    hilbertVonNeumannEntropy ρ =
      (LinearMap.toMatrix b.toBasis b.toBasis ρ).vonNeumannEntropy := by
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H,
      hilbertVonNeumannEntropy ρ =
        (LinearMap.toMatrix b₀.toBasis b₀.toBasis ρ).vonNeumannEntropy :=
    ⟨stdOrthonormalBasis ℂ H, rfl⟩
  obtain ⟨W, hW, hmat⟩ := toMatrix_orthonormalBasis_change b₀ b ρ
  rw [hb₀, hmat, Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hW]

/-- Unitary invariance of `hilbertVonNeumannEntropy` under any linear isometric equivalence
$U : H \simeq_{\ell i} K$. -/
theorem hilbertVonNeumannEntropy_linearIsometryEquiv_conj {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    (U : H ≃ₗᵢ[ℂ] K) (ρ : H →ₗ[ℂ] H) :
    hilbertVonNeumannEntropy (U.toLinearMap ∘ₗ ρ ∘ₗ U.symm.toLinearMap) =
      hilbertVonNeumannEntropy ρ := by
  obtain ⟨b⟩ : Nonempty (OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H) :=
    ⟨stdOrthonormalBasis ℂ H⟩
  let bK : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ K := b.map U
  rw [hilbertVonNeumannEntropy_eq_toMatrix bK, hilbertVonNeumannEntropy_eq_toMatrix b]
  congr 1
  ext i j
  simp only [LinearMap.toMatrix_apply, bK.coe_toBasis_repr_apply, bK.coe_toBasis,
    bK.repr_apply_apply, b.coe_toBasis_repr_apply, b.coe_toBasis, b.repr_apply_apply,
    LinearMap.comp_apply, bK, b.map_apply]
  change ⟪U (b i), U (ρ (U.symm (U (b j))))⟫_ℂ = ⟪b i, ρ (b j)⟫_ℂ
  rw [U.symm_apply_apply, U.inner_map_map]

/-- Representing a Hilbert-space density operator `QuantumInformation.IsDensityOperator ρ` in any
orthonormal basis yields a `Matrix.IsDensityMatrix`. -/
theorem isDensityMatrix_toMatrix_of_isDensityOperator {H n : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Fintype n] [DecidableEq n]
    (b : OrthonormalBasis n ℂ H) {ρ : H →ₗ[ℂ] H} (hρ : QuantumInformation.IsDensityOperator ρ) :
    (LinearMap.toMatrix b.toBasis b.toBasis ρ).IsDensityMatrix :=
  (isDensityOperator_iff_toMatrix_isDensityMatrix b ρ).mp hρ

/-- The von Neumann entropy of a Hilbert-space density operator is nonnegative. -/
theorem hilbertVonNeumannEntropy_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {ρ : H →ₗ[ℂ] H} (hρ : QuantumInformation.IsDensityOperator ρ) :
    0 ≤ hilbertVonNeumannEntropy ρ := by
  obtain ⟨b⟩ : Nonempty (OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H) :=
    ⟨stdOrthonormalBasis ℂ H⟩
  rw [hilbertVonNeumannEntropy_eq_toMatrix b]
  exact (isDensityMatrix_toMatrix_of_isDensityOperator b hρ).vonNeumannEntropy_nonneg

/-- The von Neumann entropy of a Hilbert-space density operator on $H$ is bounded above by
$\log(\dim_{\mathbb{C}} H)$. -/
theorem hilbertVonNeumannEntropy_le_log_finrank {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {ρ : H →ₗ[ℂ] H}
    (hρ : QuantumInformation.IsDensityOperator ρ) :
    hilbertVonNeumannEntropy ρ ≤ Real.log (Module.finrank ℂ H) := by
  obtain ⟨b⟩ : Nonempty (OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H) :=
    ⟨stdOrthonormalBasis ℂ H⟩
  rw [hilbertVonNeumannEntropy_eq_toMatrix b]
  simpa [Fintype.card_fin] using
    (isDensityMatrix_toMatrix_of_isDensityOperator b hρ).vonNeumannEntropy_le_log_card

/-- Concavity of `hilbertVonNeumannEntropy` over convex combinations of density operators. -/
theorem hilbertVonNeumannEntropy_concave_sum {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (s : Finset ι) {p : ι → ℝ}
    {ρ : ι → (H →ₗ[ℂ] H)} (hp : ∀ i ∈ s, 0 ≤ p i) (hp₁ : ∑ i ∈ s, p i = 1)
    (hρ : ∀ i ∈ s, QuantumInformation.IsDensityOperator (ρ i)) :
    ∑ i ∈ s, p i * hilbertVonNeumannEntropy (ρ i) ≤
      hilbertVonNeumannEntropy (∑ i ∈ s, p i • ρ i) := by
  obtain ⟨b⟩ : Nonempty (OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H) :=
    ⟨stdOrthonormalBasis ℂ H⟩
  have hmap : LinearMap.toMatrix b.toBasis b.toBasis (∑ i ∈ s, p i • ρ i) =
      ∑ i ∈ s, p i • LinearMap.toMatrix b.toBasis b.toBasis (ρ i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ext r c
    simp only [Matrix.smul_apply, LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply,
      b.coe_toBasis, b.repr_apply_apply, LinearMap.smul_apply, ← Complex.coe_smul,
      inner_smul_right, smul_eq_mul]
  rw [hilbertVonNeumannEntropy_eq_toMatrix b, hmap]
  simp_rw [hilbertVonNeumannEntropy_eq_toMatrix b]
  exact Matrix.sum_mul_vonNeumannEntropy_le s hp hp₁ fun i hi ↦
    (isDensityMatrix_toMatrix_of_isDensityOperator b (hρ i hi)).posSemidef

private lemma isDensityMatrix_diagonal_complex {A : Type*} [Fintype A] [DecidableEq A]
    {d : A → ℝ} :
    (Matrix.diagonal fun a : A ↦ (d a : ℂ)).IsDensityMatrix ↔ (∀ a, 0 ≤ d a) ∧ ∑ a, d a = 1 :=
  Matrix.isDensityMatrix_diagonal_iff (𝕜 := ℂ)

private lemma vonNeumannEntropy_diagonal_complex {A : Type*} [Fintype A] [DecidableEq A]
    (d : A → ℝ) :
    (Matrix.diagonal fun a : A ↦ (d a : ℂ)).vonNeumannEntropy =
      ∑ a : A, Real.negMulLog (d a) :=
  Matrix.vonNeumannEntropy_diagonal (𝕜 := ℂ) d

/-- Diagonal density matrix `Matrix.diagonal (fun a ↦ ((p a).toReal : ℂ))` canonically embedding a
discrete probability mass function `p : PMF A` into `Matrix A A ℂ`. -/
def diagonalOfPMF {A : Type*} [DecidableEq A] (p : PMF A) : Matrix A A ℂ :=
  Matrix.diagonal fun a : A ↦ ((p a).toReal : ℂ)

/-- Definitional unfolding of `diagonalOfPMF`. -/
theorem diagonalOfPMF_def {A : Type*} [DecidableEq A] (p : PMF A) :
    diagonalOfPMF p = Matrix.diagonal fun a : A ↦ ((p a).toReal : ℂ) := by rfl

/-- For every `p : PMF A` on a finite alphabet `A`, `diagonalOfPMF p` is a quantum density
matrix. -/
theorem isDensityMatrix_diagonalOfPMF {A : Type*} [Fintype A] [DecidableEq A] (p : PMF A) :
    (diagonalOfPMF p).IsDensityMatrix := by
  rw [diagonalOfPMF_def]
  exact isDensityMatrix_diagonal_complex.mpr
    ⟨fun _ ↦ ENNReal.toReal_nonneg, PMF.sum_toReal_eq_one p⟩

/-- Exact diagonal reduction of von Neumann entropy: `S(diagonalOfPMF p)` equals the real-valued
discrete Shannon entropy `InformationTheory.pmfShannonEntropyReal p`. -/
@[simp, grind =]
theorem vonNeumannEntropy_diagonalOfPMF_eq_shannon {A : Type*} [Fintype A] [DecidableEq A]
    (p : PMF A) :
    (diagonalOfPMF p).vonNeumannEntropy = pmfShannonEntropyReal p := by
  rw [diagonalOfPMF_def, vonNeumannEntropy_diagonal_complex, pmfShannonEntropyReal_def]

private lemma cfc_diagonal_complex {A : Type*} [Fintype A] [DecidableEq A] (d : A → ℝ)
    (f : ℝ → ℝ) :
    cfc f (Matrix.diagonal fun a : A ↦ (d a : ℂ)) =
      Matrix.diagonal fun a : A ↦ (f (d a) : ℂ) := by
  have hH : (Matrix.diagonal fun a : A ↦ (d a : ℂ)).IsHermitian := by
    ext i j; by_cases hij : i = j <;> simp [hij, Ne.symm]
  refine Matrix.toEuclideanLin.injective ((EuclideanSpace.basisFun A ℂ).toBasis.ext fun k ↦ ?_)
  have heig :
      Matrix.toEuclideanLin (Matrix.diagonal fun a ↦ (d a : ℂ))
        (EuclideanSpace.basisFun A ℂ k) = (d k : ℂ) • EuclideanSpace.basisFun A ℂ k := by
    ext j
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
      PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply, PiLp.ofLp_single,
      Pi.single_apply, mul_ite, mul_one, mul_zero]
    by_cases hjk : j = k <;> simp [hjk]
  simp only [OrthonormalBasis.coe_toBasis]
  rw [hH.toEuclideanLin_cfc_apply_of_apply_eq_smul f heig]
  ext j
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
    PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply, PiLp.ofLp_single,
    Pi.single_apply, mul_ite, mul_one, mul_zero]
  by_cases hjk : j = k <;> simp [hjk]

private lemma ker_diagonalOfPMF_le_iff {A : Type*} [Fintype A] [DecidableEq A] (p q : PMF A) :
    LinearMap.ker (diagonalOfPMF q).mulVecLin ≤ LinearMap.ker (diagonalOfPMF p).mulVecLin ↔
      p.support ⊆ q.support := by
  refine ⟨fun hker a ha ↦ ?_, fun hsub v hv ↦ ?_⟩
  · rw [PMF.mem_support_iff] at ha ⊢
    intro hqa
    let v : A → ℂ := Pi.single a 1
    have hvq : (diagonalOfPMF q).mulVecLin v = 0 := by
      ext b
      simp only [Matrix.mulVecLin_apply, diagonalOfPMF_def, Matrix.mulVec_diagonal, v,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Pi.zero_apply]
      split_ifs with hba
      · subst hba; simp [hqa]
      · rfl
    have hvp := congrFun (hker hvq) a
    simp only [Matrix.mulVecLin_apply, diagonalOfPMF_def, Matrix.mulVec_diagonal, v,
      Pi.single_eq_same, mul_one, Pi.zero_apply, Complex.ofReal_eq_zero] at hvp
    exact ha (((ENNReal.toReal_eq_zero_iff (p a)).mp hvp).resolve_right (p.apply_ne_top a))
  · simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    ext a
    have hva := congrFun hv a
    simp only [diagonalOfPMF_def, Matrix.mulVec_diagonal, Pi.zero_apply] at hva ⊢
    by_cases hpa : p a = 0
    · simp [hpa]
    · have hqa : q a ≠ 0 := hsub ((p.mem_support_iff a).mpr hpa)
      have hqr : ((q a).toReal : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos hqa (q.apply_ne_top a)).ne'
      have hva0 : v a = 0 := (mul_eq_zero.mp hva).resolve_left hqr
      simp [hva0]

private lemma toEReal_ofReal_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    (ENNReal.ofReal x).toEReal = (x : EReal) := by
  rw [ENNReal.ofReal]
  change ((x.toNNReal : ℝ) : EReal) = (x : EReal)
  rw [Real.coe_toNNReal x hx]

private lemma toEReal_mono_le {a b : ℝ≥0∞} (hab : a ≤ b) : a.toEReal ≤ b.toEReal := by
  rcases eq_or_ne b ⊤ with rfl | hb
  · exact le_top
  · have ha : a ≠ ⊤ := ne_top_of_le_ne_top hb hab
    lift a to ℝ≥0 using ha
    lift b to ℝ≥0 using hb
    exact EReal.coe_le_coe_iff.mpr (NNReal.coe_le_coe.mpr (ENNReal.coe_le_coe.mp hab))

/-- Exact diagonal reduction of Umegaki relative entropy: on any finite measurable singleton space,
`Matrix.relativeEntropy (diagonalOfPMF p) (diagonalOfPMF q)` coincides in `EReal` (including the
infinite support-mismatch value `⊤`) with classical Kullback–Leibler divergence
`(InformationTheory.klDiv p.toMeasure q.toMeasure).toEReal`. -/
theorem relativeEntropy_diagonalOfPMF {A : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (p q : PMF A) :
    Matrix.relativeEntropy (diagonalOfPMF p) (diagonalOfPMF q) =
      (klDiv p.toMeasure q.toMeasure).toEReal := by
  have hac_iff : p.toMeasure ≪ q.toMeasure ↔ p.support ⊆ q.support := by
    refine ⟨fun hac a ha ↦ ?_, fun hsub ↦ Measure.AbsolutelyContinuous.mk fun s hs hqs ↦ ?_⟩
    · rw [PMF.mem_support_iff] at ha ⊢
      intro hqa
      have h0 : q.toMeasure {a} = 0 := by
        rw [q.toMeasure_apply_singleton a (measurableSet_singleton a), hqa]
      have hp0 := hac h0
      rw [p.toMeasure_apply_singleton a (measurableSet_singleton a)] at hp0
      exact ha hp0
    · rw [p.toMeasure_apply hs]
      rw [q.toMeasure_apply hs, tsum_eq_zero_iff] at hqs
      refine tsum_eq_zero_iff.mpr fun a ↦ ?_
      by_cases has : a ∈ s
      · have hqa : q a = 0 := by simpa [has] using hqs a
        have hpa : p a = 0 := by
          by_contra hne
          exact hsub ((p.mem_support_iff a).mpr hne) hqa
        simp [has, hpa]
      · simp [has]
  by_cases hsub : p.support ⊆ q.support
  · have hker : LinearMap.ker (diagonalOfPMF q).mulVecLin ≤
        LinearMap.ker (diagonalOfPMF p).mulVecLin :=
      (ker_diagonalOfPMF_le_iff p q).mpr hsub
    have hac : p.toMeasure ≪ q.toMeasure := hac_iff.mpr hsub
    rw [Matrix.relativeEntropy_of_ker_le hker, diagonalOfPMF_def, diagonalOfPMF_def,
      cfc_diagonal_complex _ Real.log, cfc_diagonal_complex _ Real.log]
    have hdiag : (Matrix.diagonal fun a : A ↦ ((p a).toReal : ℂ)) *
        (Matrix.diagonal (fun a : A ↦ (Real.log (p a).toReal : ℂ)) -
          Matrix.diagonal (fun a : A ↦ (Real.log (q a).toReal : ℂ))) =
        Matrix.diagonal fun a : A ↦
          (((p a).toReal * Real.log ((p a).toReal / (q a).toReal) : ℝ) : ℂ) := by
      rw [Matrix.diagonal_sub, Matrix.diagonal_mul_diagonal]
      congr 1
      ext a
      by_cases hpa : p a = 0
      · simp [hpa]
      · have hqa : q a ≠ 0 := hsub ((p.mem_support_iff a).mpr hpa)
        have hp_pos : 0 < (p a).toReal := ENNReal.toReal_pos hpa (p.apply_ne_top a)
        have hq_pos : 0 < (q a).toReal := ENNReal.toReal_pos hqa (q.apply_ne_top a)
        rw [Real.log_div hp_pos.ne' hq_pos.ne']
        push_cast
        ring
    rw [hdiag, Matrix.trace_diagonal]
    simp only [map_sum, RCLike.re_eq_complex_re, Complex.ofReal_re]
    have hkl : klDiv p.toMeasure q.toMeasure =
        ENNReal.ofReal (∑ a : A, (p a).toReal * Real.log ((p a).toReal / (q a).toReal)) := by
      rw [klDiv_of_ac_of_integrable hac Integrable.of_finite,
        integral_fintype Integrable.of_finite]
      simp only [probReal_univ, add_sub_cancel_right, smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hp_sing : p.toMeasure.real {a} = (p a).toReal := by
        rw [Measure.real, p.toMeasure_apply_singleton a (measurableSet_singleton a)]
      rw [hp_sing]
      by_cases hpa : p a = 0
      · simp [hpa]
      · have hqa : q a ≠ 0 := hsub ((p.mem_support_iff a).mpr hpa)
        have hqm : q.toMeasure {a} ≠ 0 := by
          rwa [q.toMeasure_apply_singleton a (measurableSet_singleton a)]
        rw [Measure.llr_eq_log_real_div_real_singleton _ _ a hqm (measure_ne_top _ _),
          hp_sing, Measure.real,
          q.toMeasure_apply_singleton a (measurableSet_singleton a)]
    have hnn : 0 ≤ ∑ a : A, (p a).toReal * Real.log ((p a).toReal / (q a).toReal) := by
      have h0 := (isDensityMatrix_diagonalOfPMF p).relativeEntropy_nonneg
        (isDensityMatrix_diagonalOfPMF q)
      rw [Matrix.relativeEntropy_of_ker_le hker, diagonalOfPMF_def, diagonalOfPMF_def,
        cfc_diagonal_complex _ Real.log, cfc_diagonal_complex _ Real.log, hdiag,
        Matrix.trace_diagonal] at h0
      simp only [map_sum, RCLike.re_eq_complex_re, Complex.ofReal_re] at h0
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at h0
      exact h0
    rw [hkl, toEReal_ofReal_of_nonneg hnn]
  · have hker : ¬ LinearMap.ker (diagonalOfPMF q).mulVecLin ≤
        LinearMap.ker (diagonalOfPMF p).mulVecLin :=
      mt (ker_diagonalOfPMF_le_iff p q).mp hsub
    have hnac : ¬ p.toMeasure ≪ q.toMeasure := mt hac_iff.mp hsub
    rw [Matrix.relativeEntropy_of_not_ker_le hker, klDiv_of_not_ac hnac]
    rfl

end HilbertEntropyAndDiagonalPMF

/-! ### Section 2: Klein's Inequality, Umegaki Faithfulness, and Lindblad–Uhlmann Monotonicity -/

section KleinAndCPTPMonotonicity

/-- **Klein's inequality and Umegaki nonnegativity/faithfulness**: for any positive semidefinite
matrices $\rho, \sigma \in M_A(\mathbb{K})$,
$\mathrm{Re}\,\mathrm{Tr}(\rho - \sigma) \le D(\rho \Vert \sigma)$ with equality if and only if
$\rho = \sigma$; whenever $\rho$ and $\sigma$ are density matrices, $0 \le D(\rho \Vert \sigma)$
and $D(\rho \Vert \sigma) = 0 \leftrightarrow \rho = \sigma$. -/
theorem vonNeumannEntropy_klein_umegaki_nonneg {𝕜 A : Type*} [RCLike 𝕜] [Fintype A] [DecidableEq A]
    (ρ σ : Matrix A A 𝕜) :
    (ρ.PosSemidef → σ.PosSemidef →
      ((RCLike.re (ρ.trace - σ.trace) : ℝ) : EReal) ≤ Matrix.relativeEntropy ρ σ ∧
      (((RCLike.re (ρ.trace - σ.trace) : ℝ) : EReal) = Matrix.relativeEntropy ρ σ ↔ ρ = σ)) ∧
    (ρ.IsDensityMatrix → σ.IsDensityMatrix →
      0 ≤ Matrix.relativeEntropy ρ σ ∧ (Matrix.relativeEntropy ρ σ = 0 ↔ ρ = σ)) :=
  ⟨fun hρ hσ ↦ ⟨hρ.re_trace_sub_trace_le_relativeEntropy hσ,
      hρ.re_trace_sub_trace_eq_relativeEntropy_iff hσ⟩,
   fun hρ hσ ↦ ⟨hρ.relativeEntropy_nonneg hσ, hρ.relativeEntropy_eq_zero_iff hσ⟩⟩

private lemma posSemidef_mulVec_eq_zero_iff_re_dotProduct {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    {P : Matrix n n 𝕜} (hP : P.PosSemidef) (x : n → 𝕜) :
    P *ᵥ x = 0 ↔ RCLike.re (star x ⬝ᵥ (P *ᵥ x)) = 0 := by
  classical
  refine ⟨fun h ↦ by simp [h], fun h0 ↦ ?_⟩
  obtain ⟨S, hSh, hSS⟩ : ∃ S : Matrix n n 𝕜, S.IsHermitian ∧ S * S = P := by
    refine ⟨cfc Real.sqrt P,
      Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.sqrt P), ?_⟩
    have hfin := P.finite_real_spectrum
    rw [← cfc_mul _ _ P (hfin.continuousOn _) (hfin.continuousOn _)]
    refine (cfc_congr fun t ht ↦ ?_).trans (cfc_id' ℝ P hP.isHermitian.isSelfAdjoint)
    rw [hP.isHermitian.spectrum_real_eq_range_eigenvalues] at ht
    obtain ⟨i, rfl⟩ := ht
    exact Real.mul_self_sqrt (hP.eigenvalues_nonneg i)
  have hnorm : star (S *ᵥ x) ⬝ᵥ (S *ᵥ x) = star x ⬝ᵥ (P *ᵥ x) := by
    rw [Matrix.star_mulVec, hSh.eq, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hSS,
      Matrix.dotProduct_mulVec]
  have hsum : ∑ i : n, ‖(S *ᵥ x) i‖ ^ 2 = 0 := by
    have h1 : RCLike.re (star (S *ᵥ x) ⬝ᵥ (S *ᵥ x)) = ∑ i : n, ‖(S *ᵥ x) i‖ ^ 2 := by
      simp only [dotProduct, map_sum, Pi.star_apply, RCLike.star_def, RCLike.conj_mul,
        ← RCLike.ofReal_pow, RCLike.ofReal_re]
    rw [← h1, hnorm, h0]
  have hSx : S *ᵥ x = 0 := by
    ext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg ‖(S *ᵥ x) j‖).mp
      hsum i (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
  rw [← hSS, ← Matrix.mulVec_mulVec, hSx, Matrix.mulVec_zero]

private lemma ker_partialTraceRight_le_of_ker_le {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] {M N : Matrix (m × n) (m × n) 𝕜}
    (hN : N.PosSemidef)
    (hker : LinearMap.ker N.mulVecLin ≤ LinearMap.ker M.mulVecLin) :
    LinearMap.ker N.partialTraceRight.mulVecLin ≤
      LinearMap.ker M.partialTraceRight.mulVecLin := by
  classical
  intro x hx
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
  have hsub (e : n) : (N.submatrix (·, e) (·, e)).PosSemidef := hN.submatrix (·, e)
  have hsum_N : ∑ e : n, RCLike.re (star x ⬝ᵥ ((N.submatrix (·, e) (·, e)) *ᵥ x)) = 0 := by
    have heq : N.partialTraceRight = ∑ e : n, N.submatrix (·, e) (·, e) := by
      ext i j; simp [Matrix.partialTraceRight_apply, Matrix.sum_apply]
    have h0 : RCLike.re (star x ⬝ᵥ (N.partialTraceRight *ᵥ x)) = 0 := by simp [hx]
    rw [heq, Matrix.sum_mulVec, dotProduct_sum, map_sum] at h0
    exact h0
  have he_zero (e : n) : M *ᵥ (fun p : m × n ↦ if p.2 = e then x p.1 else 0) = 0 := by
    let xe : m × n → 𝕜 := fun p ↦ if p.2 = e then x p.1 else 0
    have hquad_eq : star xe ⬝ᵥ (N *ᵥ xe) =
        star x ⬝ᵥ ((N.submatrix (·, e) (·, e)) *ᵥ x) := by
      simp only [xe, dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type,
        Matrix.submatrix_apply]
      rw [Finset.sum_comm, Finset.sum_eq_single e]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [↓reduceIte]
        congr 1
        rw [Finset.sum_comm, Finset.sum_eq_single e]
        · simp
        · intro e' _ he'; simp [he']
        · intro h; exact absurd (Finset.mem_univ e) h
      · intro e' _ he'; simp [he']
      · intro h; exact absurd (Finset.mem_univ e) h
    have hre0 : RCLike.re (star xe ⬝ᵥ (N *ᵥ xe)) = 0 := by
      rw [hquad_eq]
      exact (Finset.sum_eq_zero_iff_of_nonneg fun e' _ ↦
        (hsub e').re_dotProduct_nonneg x).mp hsum_N e (Finset.mem_univ e)
    have hNxe : N *ᵥ xe = 0 := (posSemidef_mulVec_eq_zero_iff_re_dotProduct hN xe).mpr hre0
    exact hker hNxe
  ext i
  rw [Matrix.mulVec, dotProduct]
  simp only [Matrix.partialTraceRight_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun e _ ↦ ?_).trans Finset.sum_const_zero
  have hi := congrFun (he_zero e) (i, e)
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.zero_apply] at hi
  rw [← hi]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single e]
  · simp
  · intro e' _ he'; simp [he']
  · intro h; exact absurd (Finset.mem_univ e) h

private lemma cfc_add_smul_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {P : Matrix n n 𝕜} (hP : P.IsHermitian) (c : ℝ) (f : ℝ → ℝ) :
    cfc f (P + c • (1 : Matrix n n 𝕜)) = cfc (fun x : ℝ ↦ f (x + c)) P := by
  have hPc : (P + c • (1 : Matrix n n 𝕜)).IsHermitian :=
    hP.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all c))
  refine Matrix.toEuclideanLin.injective (hP.eigenvectorBasis.toBasis.ext fun k ↦ ?_)
  simp only [OrthonormalBasis.coe_toBasis]
  have heigP : P.toEuclideanLin (hP.eigenvectorBasis k) =
      (hP.eigenvalues k : 𝕜) • hP.eigenvectorBasis k := by
    refine WithLp.ofLp_injective 2 ?_
    simpa only [Matrix.toLpLin_apply, WithLp.ofLp_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜)] using
      hP.mulVec_eigenvectorBasis k
  have heigPc : (P + c • (1 : Matrix n n 𝕜)).toEuclideanLin (hP.eigenvectorBasis k) =
      ((hP.eigenvalues k + c : ℝ) : 𝕜) • hP.eigenvectorBasis k := by
    rw [map_add, LinearMap.add_apply, heigP]
    have hc1 : (c • (1 : Matrix n n 𝕜)).toEuclideanLin (hP.eigenvectorBasis k) =
        (c : 𝕜) • hP.eigenvectorBasis k := by
      ext i
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
        RCLike.real_smul_eq_coe_mul]
    rw [hc1, ← add_smul, RCLike.ofReal_add]
  rw [hPc.toEuclideanLin_cfc_apply_of_apply_eq_smul f heigPc,
    hP.toEuclideanLin_cfc_apply_of_apply_eq_smul (fun x : ℝ ↦ f (x + c)) heigP]

private lemma tendsto_finset_sum_nhds {α β : Type*} {l : Filter β} (s : Finset α)
    (g : α → β → ℝ) (v : α → ℝ) (h : ∀ a ∈ s, Tendsto (g a) l (𝓝 (v a))) :
    Tendsto (fun b ↦ ∑ a ∈ s, g a b) l (𝓝 (∑ a ∈ s, v a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun a' ha' ↦ h a' (Finset.mem_insert_of_mem ha'))

private lemma tendsto_re_relativeEntropy_shift {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {P Q : Matrix n n 𝕜} (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hker : LinearMap.ker Q.mulVecLin ≤ LinearMap.ker P.mulVecLin)
    {s : ℝ} (_hs : 0 < s) :
    Tendsto (fun t : ℝ ↦
      RCLike.re ((P + (t * s) • (1 : Matrix n n 𝕜)) *
        (cfc Real.log (P + (t * s) • (1 : Matrix n n 𝕜)) -
          cfc Real.log (Q + (t * s) • (1 : Matrix n n 𝕜)))).trace)
      (𝓝[>] 0) (𝓝 (RCLike.re (P * (cfc Real.log P - cfc Real.log Q)).trace)) := by
  have hexp (c : ℝ) :
      RCLike.re ((P + c • (1 : Matrix n n 𝕜)) *
        (cfc Real.log (P + c • (1 : Matrix n n 𝕜)) -
          cfc Real.log (Q + c • (1 : Matrix n n 𝕜)))).trace =
      ∑ i : n, ∑ j : n,
        (((hP.1.eigenvalues i + c) * Real.log (hP.1.eigenvalues i + c) -
          (hP.1.eigenvalues i + c) * Real.log (hQ.1.eigenvalues j + c)) *
          ‖⟪hP.1.eigenvectorBasis i, hQ.1.eigenvectorBasis j⟫_𝕜‖ ^ 2) := by
    have hPc : (P + c • (1 : Matrix n n 𝕜)).IsHermitian :=
      hP.1.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all c))
    have hshift : P + c • (1 : Matrix n n 𝕜) = cfc (fun x : ℝ ↦ x + c) P := by
      have hid := cfc_add_smul_one hP.1 c (fun x : ℝ ↦ x)
      rw [cfc_id' ℝ _ hPc.isSelfAdjoint] at hid
      exact hid
    have hterm : (P + c • (1 : Matrix n n 𝕜)) *
        (cfc Real.log (P + c • (1 : Matrix n n 𝕜)) -
          cfc Real.log (Q + c • (1 : Matrix n n 𝕜))) =
        cfc (fun x : ℝ ↦ (x + c) * Real.log (x + c)) P * cfc (fun _ : ℝ ↦ (1 : ℝ)) Q -
          cfc (fun x : ℝ ↦ x + c) P * cfc (fun y : ℝ ↦ Real.log (y + c)) Q := by
      rw [mul_sub, hPc.mul_cfc, cfc_add_smul_one hP.1 c (fun x ↦ x * Real.log x),
        cfc_const_one ℝ Q hQ.1.isSelfAdjoint, Matrix.mul_one,
        cfc_add_smul_one hQ.1 c Real.log, ← hshift]
    rw [hterm, Matrix.trace_sub, map_sub,
      Matrix.IsHermitian.re_trace_cfc_mul_cfc hP.1 hQ.1,
      Matrix.IsHermitian.re_trace_cfc_mul_cfc hP.1 hQ.1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hexp0 : RCLike.re (P * (cfc Real.log P - cfc Real.log Q)).trace =
      ∑ i : n, ∑ j : n,
        ((hP.1.eigenvalues i * Real.log (hP.1.eigenvalues i) -
          hP.1.eigenvalues i * Real.log (hQ.1.eigenvalues j)) *
          ‖⟪hP.1.eigenvectorBasis i, hQ.1.eigenvectorBasis j⟫_𝕜‖ ^ 2) := by
    simpa [zero_smul, add_zero] using hexp 0
  simp_rw [hexp, hexp0]
  refine tendsto_finset_sum_nhds _ _ _ fun i _ ↦ tendsto_finset_sum_nhds _ _ _ fun j _ ↦ ?_
  by_cases hij : ⟪hP.1.eigenvectorBasis i, hQ.1.eigenvectorBasis j⟫_𝕜 = 0
  · simp [hij]
  · rcases (hQ.eigenvalues_nonneg j).eq_or_lt with hbj0 | hbj_pos
    · have hai0 : hP.1.eigenvalues i = 0 :=
        hP.1.eigenvalues_eq_zero_of_inner_ne_zero hQ.1 hker hij hbj0.symm
      simp [hai0, ← hbj0]
    · have hcont : ContinuousAt
          (fun t : ℝ ↦ ((hP.1.eigenvalues i + t * s) * Real.log (hP.1.eigenvalues i + t * s) -
            (hP.1.eigenvalues i + t * s) * Real.log (hQ.1.eigenvalues j + t * s)) *
            ‖⟪hP.1.eigenvectorBasis i, hQ.1.eigenvectorBasis j⟫_𝕜‖ ^ 2) 0 := by
        have hmulLog : Continuous (fun x : ℝ ↦ x * Real.log x) :=
          Real.continuous_negMulLog.neg.congr fun x ↦ by simp [Real.negMulLog]
        have hc1 : ContinuousAt (fun t : ℝ ↦
            (hP.1.eigenvalues i + t * s) * Real.log (hP.1.eigenvalues i + t * s)) 0 :=
          (hmulLog.comp (continuous_const.add (continuous_id.mul continuous_const))).continuousAt
        have hc2 : ContinuousAt (fun t : ℝ ↦ hP.1.eigenvalues i + t * s) 0 :=
          (continuous_const.add (continuous_id.mul continuous_const)).continuousAt
        have hc3 : ContinuousAt (fun t : ℝ ↦ Real.log (hQ.1.eigenvalues j + t * s)) 0 :=
          (Real.continuousAt_log (by simp [hbj_pos.ne'])).comp
            (continuous_const.add (continuous_id.mul continuous_const)).continuousAt
        exact ((hc1.sub (hc2.mul hc3)).mul continuousAt_const)
      simpa [zero_mul, add_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds

private lemma posDef_add_smul_one_of_posSemidef {𝕜 n : Type*} [RCLike 𝕜]
    [Finite n] [DecidableEq n] {P : Matrix n n 𝕜} (hP : P.PosSemidef) {t : ℝ} (ht : 0 < t) :
    (P + t • (1 : Matrix n n 𝕜)).PosDef := by
  let _ := Fintype.ofFinite n
  have hQ : (t • (1 : Matrix n n 𝕜)).PosDef := Matrix.PosDef.one.smul ht
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hP.1.add hQ.isHermitian) fun x hx ↦ ?_
  rw [Matrix.add_mulVec, dotProduct_add]
  exact add_pos_of_nonneg_of_pos (hP.dotProduct_mulVec_nonneg x) (hQ.dotProduct_mulVec_pos hx)

/-- **Unconditional partial-trace monotonicity of Umegaki relative entropy**: for *all* positive
semidefinite bipartite matrices $M, N \in M_{B \times E}(\mathbb{K})$ (including rank-deficient /
singular states), $D(\mathrm{Tr}_E M \Vert \mathrm{Tr}_E N) \le D(M \Vert N)$. -/
theorem partialTraceRight_monotonicity_relativeEntropy {𝕜 B E : Type*} [RCLike 𝕜]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {M N : Matrix (B × E) (B × E) 𝕜} (hM : M.PosSemidef) (hN : N.PosSemidef) :
    Matrix.relativeEntropy M.partialTraceRight N.partialTraceRight ≤
      Matrix.relativeEntropy M N := by
  rcases isEmpty_or_nonempty E with hE | hE
  · have hM0 : M = 0 := Subsingleton.elim _ _
    have hN0 : N = 0 := Subsingleton.elim _ _
    subst hM0; subst hN0
    have hp : (0 : Matrix (B × E) (B × E) 𝕜).partialTraceRight = 0 := by
      ext b₁ b₂; simp [Matrix.partialTraceRight_apply]
    simp [hp]
  · by_cases hker : LinearMap.ker N.mulVecLin ≤ LinearMap.ker M.mulVecLin
    · have hker_pt : LinearMap.ker N.partialTraceRight.mulVecLin ≤
          LinearMap.ker M.partialTraceRight.mulVecLin :=
        ker_partialTraceRight_le_of_ker_le hN hker
      rw [Matrix.relativeEntropy_of_ker_le hker_pt, Matrix.relativeEntropy_of_ker_le hker,
        EReal.coe_le_coe_iff]
      have hcard_pos : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr Fintype.card_pos
      have hpt_shift (P : Matrix (B × E) (B × E) 𝕜) (t : ℝ) :
          (P + t • (1 : Matrix (B × E) (B × E) 𝕜)).partialTraceRight =
            P.partialTraceRight + (t * Fintype.card E) • (1 : Matrix B B 𝕜) := by
        ext b₁ b₂
        simp only [Matrix.partialTraceRight_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply, Prod.mk.injEq, and_true, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, RCLike.real_smul_eq_coe_mul]
        by_cases hb : b₁ = b₂ <;> simp [hb, mul_comm]
      have hstep (t : ℝ) (ht : 0 < t) :
          RCLike.re ((M.partialTraceRight + (t * Fintype.card E) • (1 : Matrix B B 𝕜)) *
            (cfc Real.log (M.partialTraceRight + (t * Fintype.card E) • (1 : Matrix B B 𝕜)) -
              cfc Real.log (N.partialTraceRight +
                (t * Fintype.card E) • (1 : Matrix B B 𝕜)))).trace ≤
          RCLike.re ((M + (t * 1) • (1 : Matrix (B × E) (B × E) 𝕜)) *
            (cfc Real.log (M + (t * 1) • (1 : Matrix (B × E) (B × E) 𝕜)) -
              cfc Real.log (N + (t * 1) • (1 : Matrix (B × E) (B × E) 𝕜)))).trace := by
        have hMt := posDef_add_smul_one_of_posSemidef hM ht
        have hNt := posDef_add_smul_one_of_posSemidef hN ht
        simpa only [mul_one, hpt_shift M t, hpt_shift N t] using
          hMt.re_relativeEntropy_partialTraceRight_le hNt
      have hlimL := tendsto_re_relativeEntropy_shift hM.partialTraceRight hN.partialTraceRight
        hker_pt hcard_pos
      have hlimR := tendsto_re_relativeEntropy_shift hM hN hker zero_lt_one
      exact le_of_tendsto_of_tendsto hlimL hlimR (eventually_nhdsWithin_of_forall hstep)
    · rw [Matrix.relativeEntropy_of_not_ker_le hker]
      exact le_top

/-- **Lindblad–Uhlmann quantum data-processing inequality**: every completely positive
trace-preserving linear map $\Phi : M_A(\mathbb{C}) \to M_B(\mathbb{C})$ contracts Umegaki relative
entropy on *all* positive semidefinite matrices $\rho, \sigma \in M_A(\mathbb{C})$:
`D(Φ(ρ) ‖ Φ(σ)) ≤ D(ρ ‖ σ)`. -/
theorem cptp_monotonicity_relativeEntropy {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    (hΦ : QuantumChannel.IsCPTP Φ) {ρ σ : Matrix A A ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    Matrix.relativeEntropy (Φ ρ) (Φ σ) ≤ Matrix.relativeEntropy ρ σ := by
  have hchoi := (QuantumChannel.isCPTP_iff_choiMatrix Φ).mp hΦ
  obtain ⟨K, hK, rfl⟩ := (krausChannel_iff_choiPosSemidef_partialTraceOne Φ).mpr hchoi
  let V := (stinespringKrausEquiv A B (A × B)).symm K
  have hVK : stinespringKrausEquiv A B (A × B) V = K :=
    (stinespringKrausEquiv A B (A × B)).apply_symm_apply K
  have hV : Vᴴ * V = 1 := by
    rw [conjTranspose_mul_self_eq_sum_stinespringKraus, hVK, hK]
  have hch : Matrix.krausChannel K = stinespringChannel V := by
    rw [stinespringChannel_eq_krausChannel, hVK]
  rw [hch, stinespringChannel_apply, stinespringChannel_apply,
    ← Matrix.relativeEntropy_conj_of_conjTranspose_mul_self hV ρ σ]
  exact partialTraceRight_monotonicity_relativeEntropy
    (hρ.mul_mul_conjTranspose_same V) (hσ.mul_mul_conjTranspose_same V)

end KleinAndCPTPMonotonicity

/-! ### Section 3: POVM Measurement Channels, Quantum Pinsker, and Holevo's Bound -/

section POVMChannelPinskerAndHolevo

/-- Quantum-to-classical **POVM measurement channel**
$\mathcal{M}_M : M_A(\mathbb{C}) \to M_\kappa(\mathbb{C})$ sending $X$ to the diagonal matrix of
complex outcome traces $\mathrm{diag}(\mathrm{Tr}(X M_k))_{k \in \kappa}$. -/
def povmMeasureChannel {κ A : Type*} [DecidableEq κ] [Fintype A]
    (M : κ → Matrix A A ℂ) : Matrix A A ℂ →ₗ[ℂ] Matrix κ κ ℂ where
  toFun X := Matrix.diagonal fun k : κ ↦ (X * M k).trace
  map_add' X Y := by
    ext k₁ k₂
    by_cases hk : k₁ = k₂ <;> simp [hk, add_mul, Matrix.trace_add]
  map_smul' c X := by
    ext k₁ k₂
    by_cases hk : k₁ = k₂ <;> simp [hk]

/-- Pointwise evaluation of `povmMeasureChannel`. -/
@[simp, grind =]
theorem povmMeasureChannel_apply {κ A : Type*} [DecidableEq κ] [Fintype A]
    (M : κ → Matrix A A ℂ) (X : Matrix A A ℂ) :
    povmMeasureChannel M X = Matrix.diagonal fun k : κ ↦ (X * M k).trace := by rfl

/-- Every finite POVM `hM : Matrix.IsFinitePOVM M` induces a completely positive trace-preserving
measurement channel `QuantumChannel.IsCPTP (povmMeasureChannel M)`. -/
theorem isCPTP_povmMeasureChannel {κ A : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype A] [DecidableEq A] {M : κ → Matrix A A ℂ} (hM : Matrix.IsFinitePOVM M) :
    QuantumChannel.IsCPTP (povmMeasureChannel M) := by
  have hex (k : κ) := Matrix.exists_rankOne_sum_eq_of_posSemidef (hM.posSemidef k)
  choose w hw using hex
  let K : (κ × A) → Matrix κ A ℂ := fun p ↦
    Matrix.of fun k' a ↦ if k' = p.1 then star ((w p.1 p.2).ofLp a) else 0
  have hK_sum : ∑ p : κ × A, (K p)ᴴ * K p = 1 := by
    rw [Fintype.sum_prod_type]
    have hk_eq (k : κ) : ∑ r : A, (K (k, r))ᴴ * K (k, r) = M k := by
      rw [hw k]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ext a₁ a₂
      rw [Matrix.mul_apply, Finset.sum_eq_single k]
      · simp [K]
      · intro k' _ hk'; simp [K, hk']
      · intro h; exact absurd (Finset.mem_univ k) h
    simp_rw [hk_eq]
    exact hM.sum_eq_one
  have hchan_eq : povmMeasureChannel M = Matrix.krausChannel K := by
    ext X k₁ k₂
    rw [povmMeasureChannel_apply, Matrix.krausChannel_apply, Matrix.sum_apply,
      Fintype.sum_prod_type]
    by_cases hk : k₁ = k₂
    · subst hk
      rw [Matrix.diagonal_apply_eq, Finset.sum_eq_single k₁]
      · rw [hw k₁, Matrix.mul_sum, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Matrix.trace_mul_ketBra]
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply, K, Matrix.of_apply, ↓reduceIte, star_star,
          Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
        refine Finset.sum_congr rfl fun a₁ _ ↦ by ring
      · intro k _ hk'
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        simp [Matrix.mul_apply, K, hk'.symm]
      · intro h; exact absurd (Finset.mem_univ k₁) h
    · rw [Matrix.diagonal_apply_ne _ hk]
      symm
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hk1 : k₁ = k
      · subst hk1; simp [Matrix.mul_apply, K, Ne.symm hk]
      · simp [Matrix.mul_apply, K, hk1]
  rw [hchan_eq]
  exact (isCPTP_krausChannel_iff K).mpr hK_sum

/-- Canonical Born outcome probability mass function `PMF κ` induced by a density matrix `ρ` and a
finite POVM `M`. -/
def povmBornPMF {κ A : Type*} [Fintype κ] [Fintype A] [DecidableEq A]
    {ρ : Matrix A A ℂ} (hρ : ρ.IsDensityMatrix) {M : κ → Matrix A A ℂ}
    (hM : Matrix.IsFinitePOVM M) : PMF κ :=
  PMF.ofFintype (fun k : κ ↦ ENNReal.ofReal (Matrix.bornProb ρ (M k))) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦
      Matrix.bornProb_nonneg hρ.posSemidef (hM.posSemidef k),
      Matrix.sum_bornProb_eq_one hρ hM, ENNReal.ofReal_one])

/-- Pointwise evaluation `(povmBornPMF hρ hM k).toReal = Matrix.bornProb ρ (M k)`. -/
@[simp, grind =]
theorem povmBornPMF_apply {κ A : Type*} [Fintype κ] [Fintype A] [DecidableEq A]
    {ρ : Matrix A A ℂ} (hρ : ρ.IsDensityMatrix) {M : κ → Matrix A A ℂ}
    (hM : Matrix.IsFinitePOVM M) (k : κ) :
    (povmBornPMF hρ hM k).toReal = Matrix.bornProb ρ (M k) := by
  change (ENNReal.ofReal (Matrix.bornProb ρ (M k))).toReal = _
  exact ENNReal.toReal_ofReal (Matrix.bornProb_nonneg hρ.posSemidef (hM.posSemidef k))

/-- On any density matrix `ρ`, `povmMeasureChannel M ρ` coincides with
`diagonalOfPMF (povmBornPMF hρ hM)`. -/
theorem povmMeasureChannel_eq_diagonalOfPMF_povmBornPMF {κ A : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype A] [DecidableEq A]
    {ρ : Matrix A A ℂ} (hρ : ρ.IsDensityMatrix) {M : κ → Matrix A A ℂ}
    (hM : Matrix.IsFinitePOVM M) :
    povmMeasureChannel M ρ = diagonalOfPMF (povmBornPMF hρ hM) := by
  ext k₁ k₂
  by_cases hk : k₁ = k₂
  · subst hk
    simp only [povmMeasureChannel_apply, diagonalOfPMF_def, Matrix.diagonal_apply_eq,
      povmBornPMF_apply, Matrix.bornProb_def]
    have hHerm_prod_tr : star (ρ * M k₁).trace = (ρ * M k₁).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, (hM.isHermitian k₁).eq,
        hρ.isHermitian.eq, Matrix.trace_mul_comm]
    exact (RCLike.conj_eq_iff_re.mp hHerm_prod_tr).symm
  · simp [povmMeasureChannel_apply, diagonalOfPMF_def, hk]

/-- **Quantum Pinsker's inequality**: for any density matrices $\rho, \sigma \in M_A(\mathbb{C})$,
$2\,T(\rho, \sigma)^2 \le D(\rho \Vert \sigma)$ in $\overline{\mathbb{R}}$, proved by passing to the
two-outcome Helstrom POVM channel and applying Lindblad–Uhlmann CPTP monotonicity together with
classical binary Pinsker. -/
theorem quantum_pinsker_traceDist_sq_le {A : Type*} [Fintype A] [DecidableEq A]
    {ρ σ : Matrix A A ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    ((2 * Matrix.traceDist ρ σ ^ 2 : ℝ) : EReal) ≤ Matrix.relativeEntropy ρ σ := by
  let P : Matrix A A ℂ := Matrix.helstromProjector ρ σ
  have hP_eff : P.IsEffect := Matrix.isEffect_helstromProjector ρ σ
  let M : Bool → Matrix A A ℂ := fun b ↦ if b then P else 1 - P
  have hM : Matrix.IsFinitePOVM M := by
    refine Matrix.isFinitePOVM_iff.mpr ⟨fun b ↦ ?_, ?_⟩
    · cases b
      · exact hP_eff.2
      · exact hP_eff.1
    · rw [Fintype.sum_bool]
      simp [M]
  let p : PMF Bool := povmBornPMF hρ hM
  let q : PMF Bool := povmBornPMF hσ hM
  have hp_true : p.toMeasure.real {true} = Matrix.bornProb ρ P := by
    rw [Measure.real, p.toMeasure_apply_singleton true (measurableSet_singleton true)]
    simp [p, M]
  have hq_true : q.toMeasure.real {true} = Matrix.bornProb σ P := by
    rw [Measure.real, q.toMeasure_apply_singleton true (measurableSet_singleton true)]
    simp [q, M]
  have hdiff : p.toMeasure.real {true} - q.toMeasure.real {true} = Matrix.traceDist ρ σ := by
    rw [hp_true, hq_true, Matrix.bornProb_def, Matrix.bornProb_def, ← map_sub,
      ← Matrix.trace_sub, ← Matrix.sub_mul, Matrix.trace_mul_comm (ρ - σ) P]
    exact hρ.re_trace_helstromProjector_mul_sub hσ
  have hkl_le : ENNReal.ofReal (2 * Matrix.traceDist ρ σ ^ 2) ≤
      klDiv p.toMeasure q.toMeasure := by
    rw [← hdiff]
    exact (ofReal_two_mul_sq_sub_le_binaryKL
      ⟨p.toMeasure.real {true}, by simp⟩ ⟨q.toMeasure.real {true}, by simp⟩).trans
      (binaryKL_measureReal_le_klDiv p.toMeasure q.toMeasure
        (measurableSet_singleton true))
  have hereal : ((2 * Matrix.traceDist ρ σ ^ 2 : ℝ) : EReal) ≤
      (klDiv p.toMeasure q.toMeasure).toEReal := by
    rw [← toEReal_ofReal_of_nonneg (by positivity)]
    exact toEReal_mono_le hkl_le
  refine hereal.trans ?_
  rw [← relativeEntropy_diagonalOfPMF p q,
    ← povmMeasureChannel_eq_diagonalOfPMF_povmBornPMF hρ hM,
    ← povmMeasureChannel_eq_diagonalOfPMF_povmBornPMF hσ hM]
  exact cptp_monotonicity_relativeEntropy (isCPTP_povmMeasureChannel hM)
    hρ.posSemidef hσ.posSemidef

/-- The **Holevo $\chi$-quantity** (in nats) of a finite quantum state ensemble $(\pi, \rho)$:
$\chi(\pi, \rho) = S(\bar{\rho}) - \sum_j \pi_j S(\rho_j)$, where $\bar{\rho} = \sum_j \pi_j \rho_j$
is `Matrix.ensembleAvgState π ρ`. -/
def holevoChi {ι A 𝕜 : Type*} [Fintype ι] [Fintype A] [DecidableEq A] [RCLike 𝕜]
    (π : ι → ℝ) (ρ : ι → Matrix A A 𝕜) : ℝ :=
  (Matrix.ensembleAvgState π ρ).vonNeumannEntropy - ∑ j : ι, π j * (ρ j).vonNeumannEntropy

/-- Definitional unfolding of `holevoChi`. -/
theorem holevoChi_def {ι A 𝕜 : Type*} [Fintype ι] [Fintype A] [DecidableEq A] [RCLike 𝕜]
    (π : ι → ℝ) (ρ : ι → Matrix A A 𝕜) :
    holevoChi π ρ =
      (Matrix.ensembleAvgState π ρ).vonNeumannEntropy -
        ∑ j : ι, π j * (ρ j).vonNeumannEntropy := by rfl

/-- Nonnegativity of the Holevo $\chi$-quantity for any quantum state ensemble, by concavity of
von Neumann entropy. -/
theorem holevoChi_nonneg {ι A 𝕜 : Type*} [Fintype ι] [Fintype A] [DecidableEq A] [RCLike 𝕜]
    {π : ι → ℝ} {ρ : ι → Matrix A A 𝕜} (hens : Matrix.IsQuantumEnsemble π ρ) :
    0 ≤ holevoChi π ρ := by
  rw [holevoChi_def, sub_nonneg, Matrix.ensembleAvgState_def]
  exact Matrix.sum_mul_vonNeumannEntropy_le Finset.univ
    (fun j _ ↦ hens.prob_nonneg j) hens.sum_prob_eq_one
    (fun j _ ↦ (hens.isDensityMatrix j).posSemidef)

private lemma holevoChi_eq_sum_re_relativeEntropy {ι A 𝕜 : Type*} [Fintype ι]
    [Fintype A] [DecidableEq A] [RCLike 𝕜] {π : ι → ℝ} {ρ : ι → Matrix A A 𝕜}
    (hens : Matrix.IsQuantumEnsemble π ρ) :
    holevoChi π ρ = ∑ j : ι, π j *
      (-(ρ j).vonNeumannEntropy -
        RCLike.re (ρ j * cfc Real.log (Matrix.ensembleAvgState π ρ)).trace) := by
  set ρbar : Matrix A A 𝕜 := Matrix.ensembleAvgState π ρ
  have hρbar_dm : ρbar.IsDensityMatrix := hens.isDensityMatrix_ensembleAvgState
  have hsum_log : ∑ j : ι, π j * RCLike.re (ρ j * cfc Real.log ρbar).trace =
      -ρbar.vonNeumannEntropy := by
    rw [hρbar_dm.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log, neg_neg]
    have hlin : ρbar * cfc Real.log ρbar = ∑ j : ι, π j • (ρ j * cfc Real.log ρbar) := by
      simp only [ρbar, Matrix.ensembleAvgState_def, Matrix.sum_mul, Matrix.smul_mul]
    rw [hlin, Matrix.trace_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.trace_smul, RCLike.real_smul_eq_coe_mul, RCLike.mul_re, RCLike.ofReal_re,
      RCLike.ofReal_im, zero_mul, sub_zero]
  have halg : ∑ j : ι, π j * (-(ρ j).vonNeumannEntropy -
      RCLike.re (ρ j * cfc Real.log ρbar).trace) =
      -(∑ j : ι, π j * (ρ j).vonNeumannEntropy) -
        ∑ j : ι, π j * RCLike.re (ρ j * cfc Real.log ρbar).trace := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [halg, hsum_log, holevoChi_def]
  ring

private lemma ker_ensembleAvgState_le_of_pos {ι A 𝕜 : Type*} [Fintype ι]
    [Fintype A] [RCLike 𝕜] {π : ι → ℝ} {ρ : ι → Matrix A A 𝕜}
    (hens : Matrix.IsQuantumEnsemble π ρ) {j : ι} (hj : 0 < π j) :
    LinearMap.ker (Matrix.ensembleAvgState π ρ).mulVecLin ≤ LinearMap.ker (ρ j).mulVecLin := by
  classical
  have hrest : (Matrix.ensembleAvgState π ρ - π j • ρ j).PosSemidef := by
    have heq : Matrix.ensembleAvgState π ρ - π j • ρ j =
        ∑ i ∈ Finset.univ.erase j, π i • ρ i := by
      rw [Matrix.ensembleAvgState_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        add_sub_cancel_left]
    rw [heq]
    exact Matrix.posSemidef_sum _ fun i _ ↦
      (hens.isDensityMatrix i).posSemidef.smul (hens.prob_nonneg i)
  intro v hv
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
  have hsmul : (π j • ρ j) *ᵥ v = 0 :=
    ((hens.isDensityMatrix j).posSemidef.smul hj.le).mulVec_eq_zero_of_posSemidef_sub hrest hv
  rw [Matrix.smul_mulVec, smul_eq_zero] at hsmul
  exact hsmul.resolve_left hj.ne'

private lemma ensembleMutualInfo_eq_holevoChi_povmMeasureChannel {ι κ A : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype A] [DecidableEq A]
    {π : ι → ℝ} {ρ : ι → Matrix A A ℂ} (hens : Matrix.IsQuantumEnsemble π ρ)
    {M : κ → Matrix A A ℂ} (hM : Matrix.IsFinitePOVM M) :
    Matrix.ensembleMutualInfo π ρ M =
      holevoChi π (fun j ↦ povmMeasureChannel M (ρ j)) := by
  have havg_eq : Matrix.ensembleAvgState π (fun j ↦ povmMeasureChannel M (ρ j)) =
      Matrix.diagonal fun k : κ ↦ ((∑ j : ι, π j * Matrix.bornProb (ρ j) (M k) : ℝ) : ℂ) := by
    have hmap : Matrix.ensembleAvgState π (fun j ↦ povmMeasureChannel M (ρ j)) =
        povmMeasureChannel M (Matrix.ensembleAvgState π ρ) := by
      simp only [Matrix.ensembleAvgState_def, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ext k₁ k₂
      simp [Complex.real_smul]
    rw [hmap, povmMeasureChannel_eq_diagonalOfPMF_povmBornPMF
      hens.isDensityMatrix_ensembleAvgState hM, diagonalOfPMF_def]
    congr 1
    ext k
    rw [povmBornPMF_apply, Matrix.bornProb_ensembleAvgState]
  have hS_avg :
      (Matrix.ensembleAvgState π (fun j ↦ povmMeasureChannel M (ρ j))).vonNeumannEntropy =
        ∑ k : κ, Real.negMulLog (∑ j : ι, π j * Matrix.bornProb (ρ j) (M k)) := by
    rw [havg_eq, vonNeumannEntropy_diagonal_complex]
  have hS_j (j : ι) : (povmMeasureChannel M (ρ j)).vonNeumannEntropy =
      ∑ k : κ, Real.negMulLog (Matrix.bornProb (ρ j) (M k)) := by
    rw [povmMeasureChannel_eq_diagonalOfPMF_povmBornPMF (hens.isDensityMatrix j) hM,
      diagonalOfPMF_def, vonNeumannEntropy_diagonal_complex]
    simp only [povmBornPMF_apply]
  have hjoint : ∑ j : ι, ∑ k : κ, Real.negMulLog (π j * Matrix.bornProb (ρ j) (M k)) =
      (∑ j : ι, π j * ∑ k : κ, Real.negMulLog (Matrix.bornProb (ρ j) (M k))) +
        ∑ j : ι, Real.negMulLog (π j) := by
    have hrow (j : ι) : ∑ k : κ, Real.negMulLog (π j * Matrix.bornProb (ρ j) (M k)) =
        π j * (∑ k : κ, Real.negMulLog (Matrix.bornProb (ρ j) (M k))) +
          Real.negMulLog (π j) := by
      simp_rw [Real.negMulLog_mul (π j)]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        Matrix.sum_bornProb_eq_one (hens.isDensityMatrix j) hM, one_mul]
      ring
    simp_rw [hrow, Finset.sum_add_distrib]
  rw [Matrix.ensembleMutualInfo_def, holevoChi_def, hS_avg, hjoint]
  simp_rw [hS_j]
  ring

/-- **Holevo's accessible-information theorem (1973)**: for any finite quantum state ensemble
$(\pi, \rho)$ on $M_A(\mathbb{C})$, the accessible information $\mathrm{Acc}(\pi, \rho)$ (supremum
of classical-quantum Shannon mutual information over all finite POVMs) is bounded above by the
Holevo $\chi$-quantity: `Matrix.accessibleInfo π ρ ≤ holevoChi π ρ`. -/
theorem accessibleInfo_le_holevoChi {ι A : Type*} [Fintype ι] [Fintype A] [DecidableEq A]
    {π : ι → ℝ} {ρ : ι → Matrix A A ℂ} (hens : Matrix.IsQuantumEnsemble π ρ) :
    Matrix.accessibleInfo π ρ ≤ holevoChi π ρ := by
  classical
  rw [Matrix.accessibleInfo_le_iff hens]
  intro n M hM
  rw [ensembleMutualInfo_eq_holevoChi_povmMeasureChannel hens hM]
  set Φ := povmMeasureChannel M
  have hΦ : PaperLib.QuantumChannel.IsCPTP Φ := isCPTP_povmMeasureChannel hM
  have hens_out : Matrix.IsQuantumEnsemble π (fun j ↦ Φ (ρ j)) :=
    Matrix.isQuantumEnsemble_iff.mpr ⟨hens.prob_nonneg, hens.sum_prob_eq_one, fun j ↦
      isDensityMatrix_diagonalOfPMF (povmBornPMF (hens.isDensityMatrix j) hM) |> fun h ↦ by
        rwa [← povmMeasureChannel_eq_diagonalOfPMF_povmBornPMF (hens.isDensityMatrix j) hM] at h⟩
  have havg_map :
      Matrix.ensembleAvgState π (fun j ↦ Φ (ρ j)) = Φ (Matrix.ensembleAvgState π ρ) := by
    simp only [Matrix.ensembleAvgState_def, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ext k₁ k₂; simp [Complex.real_smul]
  rw [holevoChi_eq_sum_re_relativeEntropy hens_out, holevoChi_eq_sum_re_relativeEntropy hens]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rcases (hens.prob_nonneg j).eq_or_lt with hj0 | hj_pos
  · simp [← hj0]
  · refine mul_le_mul_of_nonneg_left ?_ hj_pos.le
    have hker_in := ker_ensembleAvgState_le_of_pos hens hj_pos
    have hker_out := ker_ensembleAvgState_le_of_pos hens_out hj_pos
    have hmono := cptp_monotonicity_relativeEntropy hΦ (hens.isDensityMatrix j).posSemidef
      hens.isDensityMatrix_ensembleAvgState.posSemidef
    have hout_eq :=
      (hens_out.isDensityMatrix j).isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker_out
    have hin_eq :=
      (hens.isDensityMatrix j).isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker_in
    rw [← havg_map, hout_eq, hin_eq, EReal.coe_le_coe_iff] at hmono
    exact hmono

end POVMChannelPinskerAndHolevo

/-! ### Section 4: Bipartite Subadditivity and the Araki–Lieb Triangle Inequality -/

section SubadditivityAndArakiLieb

private lemma trace_submatrix_equiv_eq {𝕜 α β : Type*} [AddCommMonoid 𝕜] [Fintype α] [Fintype β]
    (e : α ≃ β) (M : Matrix β β 𝕜) :
    (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e fun x ↦ M x x

/-- **Bipartite subadditivity and Araki–Lieb triangle inequality (1970)**: for every bipartite
density matrix $\rho \in M_{A \times B}(\mathbb{K})$ with reduced marginals
$\rho_A = \mathrm{Tr}_B(\rho)$ and $\rho_B = \mathrm{Tr}_A(\rho)$,
$|S(\rho_A) - S(\rho_B)| \le S(\rho) \le S(\rho_A) + S(\rho_B)$. -/
theorem vonNeumannEntropy_subadditivity_arakiLieb {𝕜 A B : Type*} [RCLike 𝕜]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {ρ : Matrix (A × B) (A × B) 𝕜} (hρ : ρ.IsDensityMatrix) :
    ρ.vonNeumannEntropy ≤
      ρ.partialTraceRight.vonNeumannEntropy + ρ.partialTraceLeft.vonNeumannEntropy ∧
    |ρ.partialTraceRight.vonNeumannEntropy - ρ.partialTraceLeft.vonNeumannEntropy| ≤
      ρ.vonNeumannEntropy := by
  refine ⟨hρ.posSemidef.vonNeumannEntropy_le_partialTraceRight_add_partialTraceLeft hρ.trace, ?_⟩
  obtain ⟨V, hVR, hVtr⟩ := hρ.posSemidef.exists_purification
  let R := A × B
  have hpure_dm : (V * Vᴴ).IsDensityMatrix :=
    Matrix.isDensityMatrix_iff.mpr
      ⟨Matrix.posSemidef_self_mul_conjTranspose V, hVtr.trans hρ.trace⟩
  have hS_AB_eq_R : ρ.vonNeumannEntropy = (V * Vᴴ).partialTraceLeft.vonNeumannEntropy := by
    rw [← hVR, Matrix.vonNeumannEntropy_partialTraceRight_eq_partialTraceLeft_of_pure V]
  let e₁ : A × (B × R) ≃ (A × B) × R := (Equiv.prodAssoc A B R).symm
  let W₁ : Matrix (A × (B × R)) Unit 𝕜 := V.submatrix e₁ id
  have hW₁_prod : W₁ * W₁ᴴ = (V * Vᴴ).submatrix e₁ e₁ := by
    ext p q; simp [Matrix.mul_apply, W₁]
  have hW₁_right : (W₁ * W₁ᴴ).partialTraceRight = ρ.partialTraceRight := by
    ext a₁ a₂
    simp only [hW₁_prod, Matrix.partialTraceRight_apply, Matrix.submatrix_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simpa only [Matrix.partialTraceRight_apply, e₁, Equiv.prodAssoc_symm_apply] using
      congr_fun₂ hVR (a₁, b) (a₂, b)
  let σBR : Matrix (B × R) (B × R) 𝕜 := (W₁ * W₁ᴴ).partialTraceLeft
  have hσBR_psd : σBR.PosSemidef := (Matrix.posSemidef_self_mul_conjTranspose W₁).partialTraceLeft
  have hσBR_tr : σBR.trace = 1 := by
    rw [Matrix.trace_partialTraceLeft, hW₁_prod, trace_submatrix_equiv_eq e₁, hpure_dm.trace]
  have hσBR_B : σBR.partialTraceRight = ρ.partialTraceLeft := by
    ext b₁ b₂
    simp only [σBR, hW₁_prod, Matrix.partialTraceRight_apply, Matrix.partialTraceLeft_apply,
      Matrix.submatrix_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simpa only [Matrix.partialTraceRight_apply, e₁, Equiv.prodAssoc_symm_apply] using
      congr_fun₂ hVR (a, b₁) (a, b₂)
  have hσBR_R : σBR.partialTraceLeft = (V * Vᴴ).partialTraceLeft := by
    ext r₁ r₂
    simp only [σBR, hW₁_prod, Matrix.partialTraceLeft_apply, Matrix.submatrix_apply,
      Fintype.sum_prod_type, e₁, Equiv.prodAssoc_symm_apply]
    exact Finset.sum_comm
  have h1 : ρ.partialTraceRight.vonNeumannEntropy ≤
      ρ.partialTraceLeft.vonNeumannEntropy + ρ.vonNeumannEntropy := by
    have hsub1 := hσBR_psd.vonNeumannEntropy_le_partialTraceRight_add_partialTraceLeft hσBR_tr
    have hpure1 : ρ.partialTraceRight.vonNeumannEntropy = σBR.vonNeumannEntropy := by
      rw [← hW₁_right, Matrix.vonNeumannEntropy_partialTraceRight_eq_partialTraceLeft_of_pure W₁]
    rw [← hpure1, hσBR_B, hσBR_R, ← hS_AB_eq_R] at hsub1
    exact hsub1
  let e₂ : B × (A × R) ≃ (A × B) × R :=
    (Equiv.prodAssoc B A R).symm.trans ((Equiv.prodComm B A).prodCongr (Equiv.refl R))
  let W₂ : Matrix (B × (A × R)) Unit 𝕜 := V.submatrix e₂ id
  have hW₂_prod : W₂ * W₂ᴴ = (V * Vᴴ).submatrix e₂ e₂ := by
    ext p q; simp [Matrix.mul_apply, W₂]
  have hW₂_right : (W₂ * W₂ᴴ).partialTraceRight = ρ.partialTraceLeft := by
    ext b₁ b₂
    simp only [hW₂_prod, Matrix.partialTraceRight_apply, Matrix.partialTraceLeft_apply,
      Matrix.submatrix_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simpa only [Matrix.partialTraceRight_apply, e₂, Equiv.trans_apply,
      Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.prodComm_apply,
      Prod.swap_prod_mk, Equiv.refl_apply] using congr_fun₂ hVR (a, b₁) (a, b₂)
  let σAR : Matrix (A × R) (A × R) 𝕜 := (W₂ * W₂ᴴ).partialTraceLeft
  have hσAR_psd : σAR.PosSemidef := (Matrix.posSemidef_self_mul_conjTranspose W₂).partialTraceLeft
  have hσAR_tr : σAR.trace = 1 := by
    rw [Matrix.trace_partialTraceLeft, hW₂_prod, trace_submatrix_equiv_eq e₂, hpure_dm.trace]
  have hσAR_A : σAR.partialTraceRight = ρ.partialTraceRight := by
    ext a₁ a₂
    simp only [σAR, hW₂_prod, Matrix.partialTraceRight_apply, Matrix.partialTraceLeft_apply,
      Matrix.submatrix_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simpa only [Matrix.partialTraceRight_apply, e₂, Equiv.trans_apply,
      Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.prodComm_apply,
      Prod.swap_prod_mk, Equiv.refl_apply] using congr_fun₂ hVR (a₁, b) (a₂, b)
  have hσAR_R : σAR.partialTraceLeft = (V * Vᴴ).partialTraceLeft := by
    ext r₁ r₂
    simp only [σAR, hW₂_prod, Matrix.partialTraceLeft_apply, Matrix.submatrix_apply,
      Fintype.sum_prod_type, e₂, Equiv.trans_apply, Equiv.prodAssoc_symm_apply,
      Equiv.prodCongr_apply, Prod.map_apply, Equiv.prodComm_apply, Equiv.refl_apply]
    rfl
  have h2 : ρ.partialTraceLeft.vonNeumannEntropy ≤
      ρ.partialTraceRight.vonNeumannEntropy + ρ.vonNeumannEntropy := by
    have hsub2 := hσAR_psd.vonNeumannEntropy_le_partialTraceRight_add_partialTraceLeft hσAR_tr
    have hpure2 : ρ.partialTraceLeft.vonNeumannEntropy = σAR.vonNeumannEntropy := by
      rw [← hW₂_right, Matrix.vonNeumannEntropy_partialTraceRight_eq_partialTraceLeft_of_pure W₂]
    rw [← hpure2, hσAR_A, hσAR_R, ← hS_AB_eq_R] at hsub2
    exact hsub2
  rw [abs_sub_le_iff]
  exact ⟨by linarith, by linarith⟩

end SubadditivityAndArakiLieb

/-! ### Section 5: Mirsky Spectral Reduction, Quantum Fannes–Audenaert, and Qubit Witnesses -/

section QuantumFannesAudenaert

private lemma sum_eigenvalues₀_eq_re_trace {𝕜 A : Type*} [RCLike 𝕜] [Fintype A] [DecidableEq A]
    {ρ : Matrix A A 𝕜} (hρ : ρ.IsHermitian) :
    ∑ k : Fin (Fintype.card A), hρ.eigenvalues₀ k = RCLike.re ρ.trace := by
  have htr := hρ.trace_eq_sum_eigenvalues
  have hre : RCLike.re ρ.trace = ∑ a : A, hρ.eigenvalues a := by
    rw [htr, map_sum]
    simp
  rw [hre]
  exact (Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card A))).symm
    hρ.eigenvalues₀).symm

/-- Decreasingly ordered **eigenvalue probability mass function**
$\lambda^\downarrow(\rho) \in \mathrm{PMF}(\mathrm{Fin}\,|A|)$ of a density matrix
$\rho \in M_A(\mathbb{K})$. -/
def eigenvaluePMF {𝕜 A : Type*} [RCLike 𝕜] [Fintype A] [DecidableEq A]
    {ρ : Matrix A A 𝕜} (hρ : ρ.IsDensityMatrix) : PMF (Fin (Fintype.card A)) :=
  PMF.ofFintype (fun k ↦ ENNReal.ofReal (hρ.isHermitian.eigenvalues₀ k)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hρ.posSemidef.eigenvalues₀_nonneg k,
      sum_eigenvalues₀_eq_re_trace hρ.isHermitian, hρ.re_trace, ENNReal.ofReal_one])

/-- Pointwise evaluation `(eigenvaluePMF hρ k).toReal = hρ.isHermitian.eigenvalues₀ k`. -/
@[simp, grind =]
theorem eigenvaluePMF_apply {𝕜 A : Type*} [RCLike 𝕜] [Fintype A] [DecidableEq A]
    {ρ : Matrix A A 𝕜} (hρ : ρ.IsDensityMatrix) (k : Fin (Fintype.card A)) :
    (eigenvaluePMF hρ k).toReal = hρ.isHermitian.eigenvalues₀ k := by
  change (ENNReal.ofReal (hρ.isHermitian.eigenvalues₀ k)).toReal = _
  exact ENNReal.toReal_ofReal (hρ.posSemidef.eigenvalues₀_nonneg k)

/-- The von Neumann entropy of a density matrix coincides with the discrete Shannon entropy of its
sorted eigenvalue distribution `eigenvaluePMF hρ`. -/
@[grind =]
theorem vonNeumannEntropy_eq_shannon_eigenvaluePMF {𝕜 A : Type*} [RCLike 𝕜]
    [Fintype A] [DecidableEq A] {ρ : Matrix A A 𝕜} (hρ : ρ.IsDensityMatrix) :
    ρ.vonNeumannEntropy = pmfShannonEntropyReal (eigenvaluePMF hρ) := by
  rw [hρ.isHermitian.vonNeumannEntropy_eq_sum_negMulLog, pmfShannonEntropyReal_def]
  simp_rw [eigenvaluePMF_apply]
  exact Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card A))).symm
    (fun k ↦ Real.negMulLog (hρ.isHermitian.eigenvalues₀ k))

/-- **Mirsky eigenvalue total-variation contraction**: for any two density matrices
$\rho, \sigma \in M_A(\mathbb{K})$, the total variation distance between their decreasingly ordered
eigenvalue distributions is bounded above by their trace distance:
`pmfTVDist (eigenvaluePMF hρ) (eigenvaluePMF hσ) ≤ Matrix.traceDist ρ σ`. -/
theorem pmfTVDist_eigenvaluePMF_le_traceDist {𝕜 A : Type*} [RCLike 𝕜]
    [Fintype A] [DecidableEq A] {ρ σ : Matrix A A 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    pmfTVDist (eigenvaluePMF hρ) (eigenvaluePMF hσ) ≤ Matrix.traceDist ρ σ := by
  rw [pmfTVDist_def, traceDist_eq_half_traceNorm_sub]
  simp_rw [eigenvaluePMF_apply, ← Matrix.singularValues_toEuclideanLin_of_posSemidef hρ.posSemidef,
    ← Matrix.singularValues_toEuclideanLin_of_posSemidef hσ.posSemidef]
  have hm : Module.finrank 𝕜 (EuclideanSpace 𝕜 A) = Fintype.card A := finrank_euclideanSpace
  have hmir := LinearMap.sum_abs_singularValues_sub_le_nuclear ρ.toEuclideanLin σ.toEuclideanLin
    hm hm le_rfl
  have hnuc : TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜
      (EuclideanSpace 𝕜 A) (EuclideanSpace 𝕜 A) (ρ.toEuclideanLin - σ.toEuclideanLin) =
      (ρ - σ).traceNorm := by
    rw [← map_sub, Matrix.traceNorm_def]
    exact (((ρ - σ).toEuclideanLin).kyFanSum_eq_nuclear
      ((Submodule.finrank_le _).trans_eq hm)).symm
  rw [hnuc] at hmir
  linarith

/-- **Spectral quantum Fannes–Audenaert inequality**: for any two density matrices
$\rho, \sigma \in M_A(\mathbb{K})$,
$|S(\rho) - S(\sigma)| \le T_{\mathrm{spec}} \log(|A| - 1) + h_2(T_{\mathrm{spec}})$, where
$T_{\mathrm{spec}} = d_{\mathrm{TV}}(\lambda^\downarrow(\rho), \lambda^\downarrow(\sigma)) \le
T(\rho, \sigma)$. -/
theorem abs_vonNeumannEntropy_sub_le_spectral_fannesAudenaert {𝕜 A : Type*} [RCLike 𝕜]
    [Fintype A] [DecidableEq A] {ρ σ : Matrix A A 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    |ρ.vonNeumannEntropy - σ.vonNeumannEntropy| ≤
      pmfTVDist (eigenvaluePMF hρ) (eigenvaluePMF hσ) *
        Real.log ((Fintype.card A : ℝ) - 1) +
        Real.binEntropy (pmfTVDist (eigenvaluePMF hρ) (eigenvaluePMF hσ)) := by
  rw [vonNeumannEntropy_eq_shannon_eigenvaluePMF hρ,
    vonNeumannEntropy_eq_shannon_eigenvaluePMF hσ]
  simpa [Fintype.card_fin] using
    abs_pmfShannonEntropyReal_sub_le_fannesAudenaert
      (eigenvaluePMF hρ) (eigenvaluePMF hσ)

private lemma monotoneOn_fannesAudenaert_bound {d : ℕ} (hd : 2 ≤ d) :
    MonotoneOn (fun ε : ℝ ↦ ε * Real.log ((d : ℝ) - 1) + Real.binEntropy ε)
      (Set.Icc 0 (1 - (d : ℝ)⁻¹)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
    linarith
  have h1d_lt1 : 1 - (d : ℝ)⁻¹ < 1 := by
    have : 0 < (d : ℝ)⁻¹ := inv_pos.mpr hd_pos
    linarith
  have hcont : Continuous (fun ε : ℝ ↦ ε * Real.log ((d : ℝ) - 1) + Real.binEntropy ε) :=
    (continuous_id.mul continuous_const).add Real.binEntropy_continuous
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 - (d : ℝ)⁻¹)) hcont.continuousOn ?_ ?_
  · intro ε hε
    rw [interior_Icc, Set.mem_Ioo] at hε
    have hd_lin : HasDerivAt (fun x : ℝ ↦ x * Real.log ((d : ℝ) - 1))
        (1 * Real.log ((d : ℝ) - 1)) ε := (hasDerivAt_id ε).mul_const _
    exact (hd_lin.add (Real.hasDerivAt_binEntropy hε.1.ne'
      (hε.2.trans h1d_lt1).ne)).differentiableAt.differentiableWithinAt
  · intro ε hε
    rw [interior_Icc, Set.mem_Ioo] at hε
    have hε0 : 0 < ε := hε.1
    have hε1 : ε < 1 := hε.2.trans h1d_lt1
    have hd_lin : HasDerivAt (fun x : ℝ ↦ x * Real.log ((d : ℝ) - 1))
        (1 * Real.log ((d : ℝ) - 1)) ε := (hasDerivAt_id ε).mul_const _
    have hsum_deriv : HasDerivAt (fun x : ℝ ↦ x * Real.log ((d : ℝ) - 1) + Real.binEntropy x)
        (1 * Real.log ((d : ℝ) - 1) + (Real.log (1 - ε) - Real.log ε)) ε :=
      hd_lin.add (Real.hasDerivAt_binEntropy hε0.ne' hε1.ne)
    rw [hsum_deriv.deriv, one_mul]
    have hratio : 1 / ((d : ℝ) - 1) ≤ (1 - ε) / ε := by
      rw [div_le_div_iff₀ hd1_pos hε0]
      have hmul : ε * d ≤ d - 1 := by
        have := mul_le_mul_of_nonneg_right hε.2.le hd_pos.le
        have hr : (1 - (d : ℝ)⁻¹) * d = d - 1 := by field_simp [hd_pos.ne']
        linarith
      linarith
    have hlog := Real.log_le_log (one_div_pos.mpr hd1_pos) hratio
    rw [Real.log_div one_ne_zero hd1_pos.ne', Real.log_one,
      Real.log_div (sub_pos.mpr hε1).ne' hε0.ne'] at hlog
    linarith

/-- **Audenaert's sharp quantum Fannes–Audenaert continuity bound (2007)**: for any two density
matrices $\rho, \sigma \in M_A(\mathbb{K})$ with trace distance
$T(\rho, \sigma) \le 1 - |A|^{-1}$,
$|S(\rho) - S(\sigma)| \le T(\rho, \sigma) \log(|A| - 1) + h_2(T(\rho, \sigma))$. -/
theorem abs_vonNeumannEntropy_sub_le_fannesAudenaert {𝕜 A : Type*} [RCLike 𝕜]
    [Fintype A] [DecidableEq A] {ρ σ : Matrix A A 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hT : Matrix.traceDist ρ σ ≤ 1 - (Fintype.card A : ℝ)⁻¹) :
    |ρ.vonNeumannEntropy - σ.vonNeumannEntropy| ≤
      Matrix.traceDist ρ σ * Real.log ((Fintype.card A : ℝ) - 1) +
        Real.binEntropy (Matrix.traceDist ρ σ) := by
  have _ : Nonempty A := hρ.nonempty
  by_cases hd : Fintype.card A ≤ 1
  · have hsub : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp hd
    rcases ‹Nonempty A› with ⟨a₀⟩
    have hρ_eq_σ : ρ = σ := by
      ext i j
      rw [Subsingleton.elim i a₀, Subsingleton.elim j a₀]
      have h1 : ρ.trace = 1 := hρ.trace
      have h2 : σ.trace = 1 := hσ.trace
      rw [Matrix.trace, Fintype.sum_subsingleton _ a₀, Matrix.diag_apply] at h1 h2
      exact h1.trans h2.symm
    subst hρ_eq_σ
    simp
  · have hd2 : 2 ≤ Fintype.card A := by omega
    have hspec := abs_vonNeumannEntropy_sub_le_spectral_fannesAudenaert hρ hσ
    have htv_le := pmfTVDist_eigenvaluePMF_le_traceDist hρ hσ
    have htv_nn := pmfTVDist_nonneg (eigenvaluePMF hρ) (eigenvaluePMF hσ)
    exact hspec.trans <| monotoneOn_fannesAudenaert_bound hd2
      ⟨htv_nn, htv_le.trans hT⟩ ⟨htv_nn.trans htv_le, hT⟩ htv_le

/-- Concrete non-vacuity and sharpness witness on `Fin 2`:
1. the uniform orthogonal pure-state ensemble on `Fin 2` saturates Holevo's bound with
   `accessibleInfo π ρ = holevoChi π ρ = Real.log 2 > 0`;
2. the pure state $|0\rangle\langle 0|$ and maximally mixed state $\frac{1}{2} I_2$ lie at trace
   distance $T = \frac{1}{2} = 1 - 2^{-1}$ and saturate Audenaert's quantum Fannes–Audenaert bound
   with exact equality $|S(\rho_0) - S(\tau_2)| = \log 2 = T \log(2 - 1) + h_2(T)$. -/
private theorem exists_qubit_entropy_holevo_fannes_witness :
    ∃ (π : Fin 2 → ℝ) (ρ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      (ρ₀ τ₂ : Matrix (Fin 2) (Fin 2) ℂ),
      Matrix.IsQuantumEnsemble π ρ ∧
      Matrix.accessibleInfo π ρ = holevoChi π ρ ∧
      holevoChi π ρ = Real.log 2 ∧
      ρ₀.IsDensityMatrix ∧ τ₂.IsDensityMatrix ∧
      Matrix.traceDist ρ₀ τ₂ = 1 / 2 ∧
      |ρ₀.vonNeumannEntropy - τ₂.vonNeumannEntropy| =
        Matrix.traceDist ρ₀ τ₂ * Real.log ((Fintype.card (Fin 2) : ℝ) - 1) +
          Real.binEntropy (Matrix.traceDist ρ₀ τ₂) := by
  let b : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
    EuclideanSpace.basisFun (Fin 2) ℂ
  let π : Fin 2 → ℝ := fun _ ↦ (Fintype.card (Fin 2) : ℝ)⁻¹
  let ρ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun j ↦ Matrix.ketBra (b j)
  have hens : Matrix.IsQuantumEnsemble π ρ :=
    Matrix.isQuantumEnsemble_uniform_pure fun j ↦ b.orthonormal.1 j
  have havg : Matrix.ensembleAvgState π ρ =
      (Fintype.card (Fin 2) : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Matrix.ensembleAvgState_def, ← Finset.smul_sum]
    have hsum : ∑ j : Fin 2, ρ j = 1 := (Matrix.isFinitePOVM_orthonormalBasis b).sum_eq_one
    rw [hsum]
  have hS_pure (j : Fin 2) : (ρ j).vonNeumannEntropy = 0 := by
    have hHerm : (ρ j).IsHermitian := Matrix.isHermitian_ketBra (b j)
    have hidem : ρ j * ρ j = ρ j := by
      ext x y
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases j <;> fin_cases x <;> fin_cases y <;>
        simp [ρ, b, Matrix.ketBra_apply, EuclideanSpace.basisFun_apply]
    exact hHerm.vonNeumannEntropy_of_isIdempotentElem hidem
  have hchi : holevoChi π ρ = Real.log 2 := by
    rw [holevoChi_def, havg, Matrix.vonNeumannEntropy_inv_card_smul_one]
    simp [hS_pure, Fintype.card_fin]
  have hacc : Matrix.accessibleInfo π ρ = Real.log 2 := by
    simpa [π, ρ, Fintype.card_fin] using Matrix.accessibleInfo_orthonormalBasis b
  let ρ₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
  let τ₂ : Matrix (Fin 2) (Fin 2) ℂ :=
    (Fintype.card (Fin 2) : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hρ₀_dm : ρ₀.IsDensityMatrix := by
    have hdiag : ρ₀ = Matrix.diagonal (fun i : Fin 2 ↦ ((![(1 : ℝ), 0] i) : ℂ)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ρ₀]
    rw [hdiag, isDensityMatrix_diagonal_complex]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    rw [Fin.sum_univ_two]; norm_num
  have hτ₂_dm : τ₂.IsDensityMatrix := Matrix.isDensityMatrix_inv_card_smul_one
  have htd : Matrix.traceDist ρ₀ τ₂ = 1 / 2 := by
    rw [traceDist_eq_half_traceNorm_sub, ← schattenNorm_one_eq_traceNorm,
      Matrix.schattenNorm_one_eq_re_trace_sqrt_conjTranspose_mul]
    have hgram : (ρ₀ - τ₂)ᴴ * (ρ₀ - τ₂) = ((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;>
        simp [ρ₀, τ₂, Fintype.card_fin, Complex.real_smul] <;> norm_num
    have hsqrt : CFC.sqrt (((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      refine CFC.sqrt_unique ?_ ?_
      · ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp <;> norm_num
      · rw [Matrix.nonneg_iff_posSemidef]
        have hsm : (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
            (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
          ext i j; simp [Complex.real_smul]
        rw [hsm]
        exact Matrix.PosSemidef.one.smul (by norm_num)
    rw [hgram, hsqrt, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    norm_num
  have hS_ρ₀ : ρ₀.vonNeumannEntropy = 0 := by
    have hdiag : ρ₀ = Matrix.diagonal (fun i : Fin 2 ↦ ((![(1 : ℝ), 0] i) : ℂ)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ρ₀]
    rw [hdiag, vonNeumannEntropy_diagonal_complex, Fin.sum_univ_two]
    simp
  have hS_τ₂ : τ₂.vonNeumannEntropy = Real.log 2 := by
    simpa [τ₂, Fintype.card_fin] using
      (Matrix.vonNeumannEntropy_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2))
  have hfannes_eq : |ρ₀.vonNeumannEntropy - τ₂.vonNeumannEntropy| =
      Matrix.traceDist ρ₀ τ₂ * Real.log ((Fintype.card (Fin 2) : ℝ) - 1) +
        Real.binEntropy (Matrix.traceDist ρ₀ τ₂) := by
    rw [hS_ρ₀, hS_τ₂, zero_sub, abs_neg, abs_of_nonneg (Real.log_nonneg (by norm_num)),
      htd, Fintype.card_fin, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one,
      mul_zero, zero_add, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.negMulLog, one_div, Real.log_inv]
    ring
  exact ⟨π, ρ, ρ₀, τ₂, hens, hacc.trans hchi.symm, hchi, hρ₀_dm, hτ₂_dm, htd, hfannes_eq⟩

end QuantumFannesAudenaert

end PaperLib.InformationTheory.Quantum.ChannelInterop
