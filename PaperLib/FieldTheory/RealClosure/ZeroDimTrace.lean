module

public import PaperLib.FieldTheory.IsAlgClosed.RationalUnivariateRep
public import PaperLib.FieldTheory.RealClosure.HermiteTraceForm
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.Matrix.HermitianSignature.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.QuadraticAlgebra
import TauCeti.FieldTheory.RealClosure.AlgebraicClosed
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Trace.Exact
import TauCeti.LinearAlgebra.Trace.Pi
import TauCeti.RingTheory.NormTrace.BaseChange

/-!
# Multivariate Hermite Trace Forms: Rank, Signature, and Separating Certificates

This module develops the linear-algebraic and real-algebraic theory of weighted trace symmetric
bilinear and quadratic forms on zero-dimensional multivariate polynomial quotients
`MvPolynomial σ K ⧸ I` (Hermite's method; Basu--Pollack--Roy, Theorem 4.72):

1. **Sylvester's law of inertia, rank, and spectral formulas for symmetric bilinear forms**:
   basis-independent rank and signature of Gram matrices
   (`LinearMap.BilinForm.finrank_range_eq_rank_toMatrix`,
   `LinearMap.BilinForm.rank_toMatrix_eq_of_basis`,
   `LinearMap.BilinForm.signature_toMatrix_eq_of_basis`),
   rank invariance under field base change (`LinearMap.BilinForm.rank_baseChange`) and surjective
   pullback (`LinearMap.BilinForm.finrank_range_comp_surjective`), and eigenvalue counts for
   Hermitian and real symmetric matrices (`Matrix.IsHermitian.rank_eq_card_eigenvalues_ne_zero`,
   `Matrix.IsHermitian.signature_eq_card_pos_sub_card_neg`,
   `Matrix.IsHermitian.signature_eq_matrix_signature`).
2. **Multivariate trace-form rank theorem (all characteristics and characteristic zero)**:
   scalar base change of `Algebra.weightedTraceBilin` in arbitrary characteristic
   (`Algebra.weightedTraceBilin_baseChange`), the exact characteristic-free rank formula counting
   points `z ∈ zeroLocus Ω I` with `h(z) ≠ 0` and `(pointMultiplicity I_Ω z : Ω) ≠ 0`
   (`MvPolynomial.finrank_range_weightedTraceBilin`), its characteristic-zero and unit-weight
   specializations (`MvPolynomial.finrank_range_weightedTraceBilin_of_charZero`,
   `MvPolynomial.finrank_range_traceForm_of_charZero`), and Gram-matrix counterparts.
3. **Local nilpotent trace scaling and the multivariate Hermite signature theorem**:
   the filtration trace formula for finite-dimensional commutative algebras with a nilpotent maximal
   ideal (`Algebra.trace_local_eq_nat_mul_trace_residue`), finite-product signature additivity
   (`Algebra.signature_weightedTraceQuadForm_pi`), the multivariate Hermite / Basu--Pollack--Roy
   signature theorem over ordered fields embedding into real closed fields
   (`MvPolynomial.signature_weightedTraceQuadForm`, `MvPolynomial.signature_traceQuadForm`),
   Gram-matrix and `ℝ` specializations, and the trace-rank separating-form criterion
   (`MvPolynomial.injOn_eval_zeroLocus_iff_natDegree_rurSquarefreePart_eq_finrank_range_traceForm`).
4. **Non-vacuity and characteristic-`p` sharpness witnesses**:
   a non-radical four-dimensional ideal in `ℚ[X₀, X₁]` with both real and non-real complex roots
   verifying rank, signature, and separating certification simultaneously, together with a
   characteristic-`2` witness in `(ZMod 2)[X₀]` demonstrating sharpness of `[CharZero K]`.

## Main declarations

- `LinearMap.BilinForm.finrank_range_eq_rank_toMatrix`,
  `LinearMap.BilinForm.rank_toMatrix_eq_of_basis`,
  `LinearMap.BilinForm.signature_toMatrix_eq_of_basis`,
  `LinearMap.BilinForm.rank_baseChange`, `LinearMap.BilinForm.finrank_range_comp_surjective`.
- `Matrix.IsHermitian.rank_eq_card_eigenvalues_ne_zero`,
  `Matrix.IsHermitian.signature_eq_card_pos_sub_card_neg`,
  `Matrix.IsHermitian.signature_eq_matrix_signature`.
- `Algebra.weightedTraceBilin_baseChange`, `Algebra.weightedTraceBilin_comp_algEquiv`,
  `MvPolynomial.finrank_range_weightedTraceBilin`,
  `MvPolynomial.finrank_range_weightedTraceBilin_of_charZero`,
  `MvPolynomial.finrank_range_traceForm_of_charZero`,
  `MvPolynomial.rank_toMatrix_weightedTraceBilin`,
  `MvPolynomial.rank_toMatrix_weightedTraceBilin_of_charZero`,
  `MvPolynomial.rank_toMatrix_traceForm_of_charZero`.
- `Algebra.finrank_residue_dvd_finrank_of_isNilpotent`,
  `Algebra.finrank_div_finrank_residue_pos_of_isNilpotent`,
  `Algebra.trace_local_eq_nat_mul_trace_residue`,
  `Algebra.signature_weightedTraceQuadForm_pi`,
  `MvPolynomial.signature_weightedTraceQuadForm`, `MvPolynomial.signature_traceQuadForm`,
  `MvPolynomial.signature_toMatrix_weightedTraceBilin`, `MvPolynomial.signature_toMatrix_traceForm`,
  `MvPolynomial.signature_weightedTraceQuadForm_real`, `MvPolynomial.signature_traceQuadForm_real`,
  `MvPolynomial.signature_isHermitian_toMatrix_weightedTraceBilin_real`,
  `MvPolynomial.injOn_eval_zeroLocus_iff_natDegree_rurSquarefreePart_eq_finrank_range_traceForm`,
  `MvPolynomial.injOn_eval_zeroLocus_iff_natDegree_rurSquarefreePart_eq_rank_toMatrix_traceForm`.
- `MvPolynomial.rat_fin2_nonRadical_rank_signature_witness`,
  `MvPolynomial.zmod_two_fin1_sq_traceForm_rank_zero_witness`.
-/

public section

open scoped TensorProduct

noncomputable section

/-! ### 1. Sylvester's Law of Inertia, Matrix Rank/Signature, and Pullback Invariance -/

namespace LinearMap.BilinForm

section BasisInvariance

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- The rank of the Gram matrix `B.toMatrix b` in any finite basis `b` equals the dimension of
`LinearMap.range B`. -/
theorem finrank_range_eq_rank_toMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K M) (B : LinearMap.BilinForm K M) :
    Module.finrank K (LinearMap.range B) = (B.toMatrix b).rank := by
  have hmat : LinearMap.toMatrix b b.dualBasis B = Matrix.transpose (B.toMatrix b) := by
    ext i j
    simp [LinearMap.toMatrix_apply, Matrix.transpose_apply]
  rw [← LinearMap.rank_toMatrix B b b.dualBasis, hmat, Matrix.rank_transpose]

/-- Basis independence of the Gram-matrix rank `(B.toMatrix b).rank` over a field. -/
theorem rank_toMatrix_eq_of_basis {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (b₁ : Module.Basis ι₁ K M) (b₂ : Module.Basis ι₂ K M)
    (B : LinearMap.BilinForm K M) :
    (B.toMatrix b₁).rank = (B.toMatrix b₂).rank := by
  rw [← finrank_range_eq_rank_toMatrix b₁, finrank_range_eq_rank_toMatrix b₂]

/-- Basis independence of the Gram-matrix signature `(B.toMatrix b).signature` over an ordered
field (Sylvester's law of inertia). -/
theorem signature_toMatrix_eq_of_basis [LinearOrder K] {ι₁ ι₂ : Type*} [Fintype ι₁]
    [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] (b₁ : Module.Basis ι₁ K M)
    (b₂ : Module.Basis ι₂ K M) (B : LinearMap.BilinForm K M) :
    (B.toMatrix b₁).signature = (B.toMatrix b₂).signature := by
  rw [← QuadraticForm.signature_toQuadraticMap_eq_matrix_signature b₁,
    QuadraticForm.signature_toQuadraticMap_eq_matrix_signature b₂]

/-- Scalar extension of a bilinear form on a finite-dimensional vector space along any field
extension preserves the rank `Module.finrank K (LinearMap.range B)`. -/
theorem rank_baseChange (Ω : Type*) [Field Ω] [Algebra K Ω] [FiniteDimensional K M]
    (B : LinearMap.BilinForm K M) :
    Module.finrank Ω (LinearMap.range (B.baseChange Ω)) = Module.finrank K (LinearMap.range B) := by
  let b := Module.finBasis K M
  rw [finrank_range_eq_rank_toMatrix (b.baseChange Ω) (B.baseChange Ω),
    LinearMap.BilinForm.toMatrix_baseChange, Matrix.rank_map, finrank_range_eq_rank_toMatrix b]

end BasisInvariance

section PullbackInvariance

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- Pulling back a bilinear form along a surjective linear map preserves the dimension of its
range. -/
theorem finrank_range_comp_surjective {φ : M →ₗ[K] N} (hφ : Function.Surjective φ)
    (B : LinearMap.BilinForm K N) :
    Module.finrank K (LinearMap.range (B.comp φ φ)) = Module.finrank K (LinearMap.range B) := by
  have hcomp : (B.comp φ φ : M →ₗ[K] Module.Dual K M) = φ.dualMap.comp (LinearMap.comp B φ) := by
    ext x y
    rfl
  have hdual_inj : Function.Injective φ.dualMap := by
    intro f g hfg
    ext y
    obtain ⟨x, rfl⟩ := hφ y
    exact LinearMap.congr_fun hfg x
  rw [hcomp, LinearMap.range_comp,
    LinearMap.range_comp_of_range_eq_top B (LinearMap.range_eq_top.mpr hφ)]
  exact (Submodule.equivMapOfInjective φ.dualMap hdual_inj (LinearMap.range B)).finrank_eq.symm

end PullbackInvariance

end LinearMap.BilinForm

namespace Matrix.IsHermitian

section SpectralRankSignature

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]

/-- **Spectral rank formula**: the rank of a Hermitian (in particular real symmetric) matrix equals
the number of its nonzero eigenvalues. -/
theorem rank_eq_card_eigenvalues_ne_zero [DecidableEq ι] {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    A.rank = Fintype.card {i : ι // hA.eigenvalues i ≠ 0} := by
  classical
  have hspec : A = (hA.eigenvectorUnitary : Matrix ι ι 𝕜) *
      Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
      (star (hA.eigenvectorUnitary : Matrix ι ι 𝕜)) := by
    simpa only [Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hU : IsUnit (hA.eigenvectorUnitary : Matrix ι ι 𝕜).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp Unitary.isUnit_coe
  have hUstar : IsUnit (star (hA.eigenvectorUnitary : Matrix ι ι 𝕜)).det := by
    rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose]
    exact hU.map (starRingEnd 𝕜)
  conv_lhs => rw [hspec]
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hUstar,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hU, Matrix.rank_diagonal]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ ?_)
  simp [Function.comp_apply]

/-- **Spectral signature formula**: the signature of a Hermitian (in particular real symmetric)
matrix equals the count of strictly positive eigenvalues minus the count of strictly negative
eigenvalues. -/
theorem signature_eq_card_pos_sub_card_neg [DecidableEq ι] {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) :
    hA.signature =
      (Fintype.card {i : ι // 0 < hA.eigenvalues i} : ℤ) -
        (Fintype.card {i : ι // hA.eigenvalues i < 0} : ℤ) := by
  rw [hA.signature_def]
  have hpos : (Fintype.card {i : ι // 0 < hA.eigenvalues i} : ℤ) =
      ∑ i : ι, if 0 < hA.eigenvalues i then (1 : ℤ) else 0 := by
    rw [Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> rfl
  have hneg : (Fintype.card {i : ι // hA.eigenvalues i < 0} : ℤ) =
      ∑ i : ι, if hA.eigenvalues i < 0 then (1 : ℤ) else 0 := by
    rw [Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> rfl
  rw [hpos, hneg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases lt_trichotomy (hA.eigenvalues i) 0 with hlt | heq | hgt
  · simp [hlt, hlt.not_gt]
  · simp [heq]
  · simp [hgt, hgt.not_gt]

/-- For a real symmetric matrix `M : Matrix ι ι ℝ`, its Hermitian eigenvalue signature
`hM.signature` coincides with the quadratic-form matrix signature `Matrix.signature M`. -/
theorem signature_eq_matrix_signature {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    hM.signature = Matrix.signature M := by
  have hmap : M.map ((↑) : ℝ → ℝ) = M := by ext i j; rfl
  have hM' : (M.map ((↑) : ℝ → ℝ)).IsHermitian := hmap.symm ▸ hM
  have heq : hM'.signature = hM.signature := by
    have : ∀ {B : Matrix ι ι ℝ} (hB : B.IsHermitian), B = M → hB.signature = hM.signature := by
      rintro B hB rfl
      rfl
    exact this hM' hmap
  exact heq.symm.trans hM'.signature_map_ofReal

end SpectralRankSignature

end Matrix.IsHermitian

/-! ### 2. Multivariate Trace Bilinear Form: Exact Rank in All Characteristics and Char Zero -/

namespace Algebra

section WeightedTraceBilinBaseChange

variable {R E A : Type*} [CommRing R] [CommRing E] [Algebra R E] [CommRing A] [Algebra R A]

/-- Scalar extension of `Algebra.weightedTraceBilin R A g` along `E` holds in every characteristic
for free commutative algebras `A`. -/
theorem weightedTraceBilin_baseChange [Module.Free R A] (g : A) :
    (weightedTraceBilin R A g).baseChange E =
      weightedTraceBilin E (E ⊗[R] A) (1 ⊗ₜ[R] g) := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ hx₁ hx₂ => simp only [map_add, hx₁, hx₂]
  | tmul c₁ a₁ =>
    apply LinearMap.ext
    intro y
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]
    | tmul c₂ a₂ =>
      rw [LinearMap.BilinForm.baseChange_tmul, weightedTraceBilin_apply, weightedTraceBilin_apply,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        show (c₁ * c₂) ⊗ₜ[R] (g * (a₁ * a₂)) = (c₁ * c₂) • ((1 : E) ⊗ₜ[R] (g * (a₁ * a₂))) by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
        map_smul, TauCeti.Algebra.trace_baseChange_tmul, smul_eq_mul, Algebra.smul_def, mul_comm]

/-- Transport of `Algebra.weightedTraceBilin` along an `R`-algebra isomorphism `e : A ≃ₐ[R] B`. -/
theorem weightedTraceBilin_comp_algEquiv {B : Type*} [CommRing B] [Algebra R B]
    (e : A ≃ₐ[R] B) (g : A) :
    (weightedTraceBilin R B (e g)).comp e.toLinearMap e.toLinearMap =
      weightedTraceBilin R A g := by
  ext x y
  change Algebra.trace R B (e g * (e x * e y)) = Algebra.trace R A (g * (x * y))
  rw [← map_mul, ← map_mul, Algebra.trace_eq_of_algEquiv e]

end WeightedTraceBilinBaseChange

end Algebra

namespace MvPolynomial

section WeightedTraceRank

variable {K Ω σ : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Finite σ]

private lemma finrank_range_weightedTraceBilin_of_isAlgClosed [DecidableEq Ω]
    (I : Ideal (MvPolynomial σ Ω)) [FiniteDimensional Ω (MvPolynomial σ Ω ⧸ I)]
    (h : MvPolynomial σ Ω) :
    Module.finrank Ω (LinearMap.range
        (Algebra.weightedTraceBilin Ω (MvPolynomial σ Ω ⧸ I) (Ideal.Quotient.mk I h))) =
      ((finite_zeroLocus_of_finiteDimensional (K := Ω) I).toFinset.filter fun z ↦
        eval z h ≠ 0 ∧ (pointMultiplicity I z : Ω) ≠ 0).card := by
  let hfin := finite_zeroLocus_of_finiteDimensional (K := Ω) I
  let _ : Fintype (zeroLocus Ω I) := hfin.fintype
  let _ : DecidableEq (zeroLocus Ω I) := Classical.decEq _
  let ev : (MvPolynomial σ Ω ⧸ I) →ₐ[Ω] (zeroLocus Ω I → Ω) :=
    AlgHom.pi fun z : zeroLocus Ω I ↦ (zeroLocusEquivAlgHom Ω I).symm z
  have hev_surj : Function.Surjective ev.toLinearMap := by
    intro c
    let g : ∀ z : zeroLocus Ω I, localFactor I z :=
      fun z ↦ algebraMap Ω (localFactor I z) (c z)
    refine ⟨(artinianProdEquiv I).symm g, funext fun z ↦ ?_⟩
    change (zeroLocusEquivAlgHom Ω I).symm z ((artinianProdEquiv I).symm g) = c z
    have hcomp : (zeroLocusEquivAlgHom Ω I).symm z ((artinianProdEquiv I).symm g) =
        localFactorEval I z (artinianProdEquiv I ((artinianProdEquiv I).symm g) z) := by
      rw [artinianProdEquiv_apply, localFactorEval_mk]
    rw [hcomp, AlgEquiv.apply_symm_apply]
    exact AlgHom.commutes (localFactorEval I z) (c z)
  let w : zeroLocus Ω I → Ω := fun z ↦ (pointMultiplicity I z.1 : Ω) * eval z.1 h
  let D : LinearMap.BilinForm Ω (zeroLocus Ω I → Ω) := Matrix.toBilin' (Matrix.diagonal w)
  have hB_eq : Algebra.weightedTraceBilin Ω (MvPolynomial σ Ω ⧸ I) (Ideal.Quotient.mk I h) =
      D.comp ev.toLinearMap ev.toLinearMap := by
    ext u v
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective v
    rw [Algebra.weightedTraceBilin_apply, ← map_mul, ← map_mul]
    have htr := algebraMap_trace_lmul_eq_sum (K := Ω) (Ω := Ω) I (h * (p * q))
    have hmap_id : MvPolynomial.map (algebraMap Ω Ω) = RingHom.id (MvPolynomial σ Ω) :=
      RingHom.ext fun r ↦ by rw [Algebra.algebraMap_self, MvPolynomial.map_id]; rfl
    rw [hmap_id, Ideal.map_id, RingHom.id_apply, Algebra.algebraMap_self, RingHom.id_apply] at htr
    rw [htr, LinearMap.BilinForm.comp_apply]
    change ∑ z ∈ hfin.toFinset, (pointMultiplicity I z : Ω) * eval z (h * (p * q)) =
      D (ev (Ideal.Quotient.mk I p)) (ev (Ideal.Quotient.mk I q))
    rw [← Finset.sum_coe_sort hfin.toFinset]
    have hD : D (ev (Ideal.Quotient.mk I p)) (ev (Ideal.Quotient.mk I q)) =
        ∑ z : zeroLocus Ω I, (pointMultiplicity I z.1 : Ω) * eval z.1 (h * (p * q)) := by
      dsimp only [D]
      rw [Matrix.toBilin'_apply]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.sum_eq_single z
        (fun j _ hne ↦ by simp [hne.symm])
        (fun hnot ↦ absurd (Finset.mem_univ z) hnot)]
      simp only [Matrix.diagonal_apply_eq, w, ev, AlgHom.pi_apply,
        zeroLocusEquivAlgHom_symm_apply_mk, aeval_eq_eval, map_mul]
      ring
    rw [hD]
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun z ↦ hfin.mem_toFinset) _ _ fun _ ↦ rfl
  rw [hB_eq, LinearMap.BilinForm.finrank_range_comp_surjective hev_surj D,
    LinearMap.BilinForm.finrank_range_eq_rank_toMatrix (Pi.basisFun Ω _) D,
    LinearMap.BilinForm.toMatrix_basisFun, LinearMap.BilinForm.toMatrix'_toBilin',
    Matrix.rank_diagonal]
  have hcard : Fintype.card {z : zeroLocus Ω I // w z ≠ 0} =
      Fintype.card {z : hfin.toFinset // eval z.1 h ≠ 0 ∧ (pointMultiplicity I z.1 : Ω) ≠ 0} := by
    refine Fintype.card_congr
      { toFun := fun ⟨z, hz⟩ ↦ ⟨⟨z.1, hfin.mem_toFinset.mpr z.2⟩,
          (mul_ne_zero_iff.mp hz).2, (mul_ne_zero_iff.mp hz).1⟩
        invFun := fun ⟨z, hz⟩ ↦ ⟨⟨z.1, hfin.mem_toFinset.mp z.2⟩,
          mul_ne_zero hz.2 hz.1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hcard, Fintype.card_subtype, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_coe_sort hfin.toFinset]

/-- **Exact characteristic-free multivariate trace-form rank theorem**: for a zero-dimensional
ideal `I ⊆ MvPolynomial σ K` over an arbitrary field `K` and algebraically closed extension
`Ω / K`, the rank of `Algebra.weightedTraceBilin K (MvPolynomial σ K ⧸ I) (mk I h)` equals the
number of points `z ∈ zeroLocus Ω I` at which both `h(z) ≠ 0` and the algebraic multiplicity
`pointMultiplicity I_Ω z` is nonzero in `Ω`. -/
theorem finrank_range_weightedTraceBilin [DecidableEq Ω] (I : Ideal (MvPolynomial σ K))
    [FiniteDimensional K (MvPolynomial σ K ⧸ I)] (h : MvPolynomial σ K) :
    Module.finrank K (LinearMap.range
        (Algebra.weightedTraceBilin K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I h))) =
      ((finite_zeroLocus_of_finiteDimensional (K := Ω) I).toFinset.filter fun z ↦
        eval z (h.map (algebraMap K Ω)) ≠ 0 ∧
        (pointMultiplicity (I.map (MvPolynomial.map (algebraMap K Ω))) z : Ω) ≠ 0).card := by
  let IΩ := I.map (MvPolynomial.map (algebraMap K Ω))
  let hΩ := h.map (algebraMap K Ω)
  have _ : FiniteDimensional Ω (MvPolynomial σ Ω ⧸ IΩ) :=
    finiteDimensional_quotient_map_algebraMap I
  let e := baseChangeQuotientEquiv Ω I
  have he_h : e (1 ⊗ₜ[K] Ideal.Quotient.mk I h) = Ideal.Quotient.mk IΩ hΩ :=
    baseChangeQuotientEquiv_apply_one_tmul I h
  rw [← LinearMap.BilinForm.rank_baseChange Ω, Algebra.weightedTraceBilin_baseChange,
    ← Algebra.weightedTraceBilin_comp_algEquiv e, he_h,
    LinearMap.BilinForm.finrank_range_comp_surjective e.surjective,
    finrank_range_weightedTraceBilin_of_isAlgClosed IΩ hΩ]
  congr 1
  ext z
  simp [IΩ, hΩ]

/-- **Characteristic-zero multivariate trace-form rank theorem**: over a characteristic-zero field
`K`, the rank of the `h`-weighted trace bilinear form on `MvPolynomial σ K ⧸ I` equals the number
of points `z ∈ zeroLocus Ω I` where `h(z) ≠ 0`. -/
theorem finrank_range_weightedTraceBilin_of_charZero [CharZero K] [DecidableEq Ω]
    (I : Ideal (MvPolynomial σ K)) [FiniteDimensional K (MvPolynomial σ K ⧸ I)]
    (h : MvPolynomial σ K) :
    Module.finrank K (LinearMap.range
        (Algebra.weightedTraceBilin K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I h))) =
      ((finite_zeroLocus_of_finiteDimensional (K := Ω) I).toFinset.filter fun z ↦
        eval z (h.map (algebraMap K Ω)) ≠ 0).card := by
  have _ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have _ : FiniteDimensional Ω (MvPolynomial σ Ω ⧸ I.map (MvPolynomial.map (algebraMap K Ω))) :=
    finiteDimensional_quotient_map_algebraMap I
  rw [finrank_range_weightedTraceBilin (Ω := Ω) I h]
  congr 1
  ext z
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
  refine ⟨fun ⟨hz, hh, _⟩ ↦ ⟨hz, hh⟩, fun ⟨hz, hh⟩ ↦ ⟨hz, hh, ?_⟩⟩
  exact Nat.cast_ne_zero.mpr
    (pointMultiplicity_pos_of_mem _ (by simpa [zeroLocus_map_algebraMap] using hz)).ne'

/-- **Characteristic-zero unweighted trace-form rank theorem**: over a characteristic-zero field
`K`, the rank of `Algebra.traceForm K (MvPolynomial σ K ⧸ I)` equals the number of distinct
geometric points `|zeroLocus Ω I|`. -/
theorem finrank_range_traceForm_of_charZero [CharZero K] (I : Ideal (MvPolynomial σ K))
    [FiniteDimensional K (MvPolynomial σ K ⧸ I)] :
    Module.finrank K (LinearMap.range (Algebra.traceForm K (MvPolynomial σ K ⧸ I))) =
      (finite_zeroLocus_of_finiteDimensional (K := Ω) I).toFinset.card := by
  classical
  have h1 : Algebra.traceForm K (MvPolynomial σ K ⧸ I) =
      Algebra.weightedTraceBilin K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I 1) := by
    rw [map_one, Algebra.weightedTraceBilin_one]
  rw [h1, finrank_range_weightedTraceBilin_of_charZero (Ω := Ω) I 1]
  simp

/-- Gram-matrix rank formula for `Algebra.weightedTraceBilin` in arbitrary characteristic. -/
theorem rank_toMatrix_weightedTraceBilin [DecidableEq Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : Ideal (MvPolynomial σ K)) [FiniteDimensional K (MvPolynomial σ K ⧸ I)]
    (b : Module.Basis ι K (MvPolynomial σ K ⧸ I)) (h : MvPolynomial σ K) :
    ((Algebra.weightedTraceBilin K (MvPolynomial σ K ⧸ I)
        (Ideal.Quotient.mk I h)).toMatrix b).rank =
      ((finite_zeroLocus_of_finiteDimensional (K := Ω) I).toFinset.filter fun z ↦
        eval z (h.map (algebraMap K Ω)) ≠ 0 ∧
        (pointMultiplicity (I.map (MvPolynomial.map (algebraMap K Ω))) z : Ω) ≠ 0).card := by
  rw [← LinearMap.BilinForm.finrank_range_eq_rank_toMatrix b,
    finrank_range_weightedTraceBilin (Ω := Ω) I h]

/-- Gram-matrix rank formula for `Algebra.weightedTraceBilin` in characteristic zero. -/
theorem rank_toMatrix_weightedTraceBilin_of_charZero [CharZero K] [DecidableEq Ω] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (I : Ideal (MvPolynomial σ K))
    [FiniteDimensional K (MvPolynomial σ K ⧸ I)]
    (b : Module.Basis ι K (MvPolynomial σ K ⧸ I)) (h : MvPolynomial σ K) :
    ((Algebra.weightedTraceBilin K (MvPolynomial σ K ⧸ I)
        (Ideal.Quotient.mk I h)).toMatrix b).rank =
      ((finite_zeroLocus_of_finiteDimensional (K := Ω) I).toFinset.filter fun z ↦
        eval z (h.map (algebraMap K Ω)) ≠ 0).card := by
  rw [← LinearMap.BilinForm.finrank_range_eq_rank_toMatrix b,
    finrank_range_weightedTraceBilin_of_charZero (Ω := Ω) I h]

/-- Gram-matrix rank formula for `Algebra.traceForm` in characteristic zero. -/
theorem rank_toMatrix_traceForm_of_charZero [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : Ideal (MvPolynomial σ K)) [FiniteDimensional K (MvPolynomial σ K ⧸ I)]
    (b : Module.Basis ι K (MvPolynomial σ K ⧸ I)) :
    ((Algebra.traceForm K (MvPolynomial σ K ⧸ I)).toMatrix b).rank =
      (finite_zeroLocus_of_finiteDimensional (K := Ω) I).toFinset.card := by
  rw [← LinearMap.BilinForm.finrank_range_eq_rank_toMatrix b,
    finrank_range_traceForm_of_charZero (Ω := Ω) I]

end WeightedTraceRank

end MvPolynomial

/-! ### 3. Local Nilpotent Trace Scaling, Product Signatures, and Multivariate Hermite Signature -/

namespace Algebra

section LocalNilpotentTrace

variable {R L : Type*} [Field R] [CommRing L] [Algebra R L] [FiniteDimensional R L]

private def idealMulLeftL (J : Ideal L) (a : L) : ↥J →ₗ[L] ↥J where
  toFun x := ⟨a * x.1, J.mul_mem_left a x.2⟩
  map_add' x y := Subtype.ext (mul_add a x.1 y.1)
  map_smul' b x := Subtype.ext (mul_left_comm a b x.1)

private lemma gradedPiece_finrank_and_trace (𝔪 : Ideal L) [𝔪.IsMaximal] (J : Ideal L) :
    let N : Submodule L ↥J := Submodule.comap J.subtype (𝔪 * J)
    let Q := ↥J ⧸ N
    let _ : Field (L ⧸ 𝔪) := Ideal.Quotient.field 𝔪
    ∃ d : ℕ,
      Module.finrank R Q = d * Module.finrank R (L ⧸ 𝔪) ∧
        ∀ a : L,
          LinearMap.trace R Q
              ((N.mapQ N (idealMulLeftL J a) (fun x hx ↦ by
                rw [Submodule.mem_comap, Submodule.mem_comap]
                rw [Submodule.mem_comap] at hx
                exact (𝔪 * J).mul_mem_left a hx)).restrictScalars R) =
            (d : R) * Algebra.trace R (L ⧸ 𝔪) (Ideal.Quotient.mk 𝔪 a) := by
  intro N Q _
  let φ : L →ₐ[R] Module.End R Q := Algebra.lsmul R R Q
  have hker : ∀ x ∈ 𝔪, φ x = 0 := by
    intro x hx
    refine LinearMap.ext fun v ↦ ?_
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective N v
    change Submodule.Quotient.mk (⟨x * y.1, J.mul_mem_left x y.2⟩ : ↥J) = (0 : Q)
    rw [Submodule.Quotient.mk_eq_zero]
    exact Ideal.mul_mem_mul hx y.2
  let ψ : (L ⧸ 𝔪) →ₐ[R] Module.End R Q := Ideal.Quotient.liftₐ 𝔪 φ hker
  let _ : Module (L ⧸ 𝔪) Q := Module.compHom Q ψ.toRingHom
  have _ : IsScalarTower R (L ⧸ 𝔪) Q :=
    IsScalarTower.of_algebraMap_smul fun r v ↦ by
      change ψ (algebraMap R (L ⧸ 𝔪) r) v = r • v
      rw [ψ.commutes]
      rfl
  have _ : FiniteDimensional R ↥J :=
    Module.Finite.of_injective (J.subtype.restrictScalars R) Subtype.val_injective
  have _ : FiniteDimensional R Q :=
    Module.Finite.of_surjective (N.mkQ.restrictScalars R) (Submodule.mkQ_surjective N)
  have _ : FiniteDimensional (L ⧸ 𝔪) Q := Module.Finite.of_restrictScalars_finite R (L ⧸ 𝔪) Q
  let d := Module.finrank (L ⧸ 𝔪) Q
  let b : Module.Basis (Fin d) (L ⧸ 𝔪) Q := Module.finBasis (L ⧸ 𝔪) Q
  let e : Q ≃ₗ[R] (Fin d → L ⧸ 𝔪) := b.equivFun.restrictScalars R
  refine ⟨d, ?_, fun a ↦ ?_⟩
  · rw [mul_comm, Module.finrank_mul_finrank R (L ⧸ 𝔪) Q]
  · let T : Module.End R Q :=
      (N.mapQ N (idealMulLeftL J a) (fun x hx ↦ by
        rw [Submodule.mem_comap, Submodule.mem_comap]
        rw [Submodule.mem_comap] at hx
        exact (𝔪 * J).mul_mem_left a hx)).restrictScalars R
    have hT_smul : ∀ v : Q, T v = (Ideal.Quotient.mk 𝔪 a) • v := by
      intro v
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective N v
      rfl
    have hconj : e.conj T =
        LinearMap.piMap (fun _ : Fin d ↦ Algebra.lmul R (L ⧸ 𝔪) (Ideal.Quotient.mk 𝔪 a)) := by
      refine LinearMap.ext fun f ↦ funext fun i ↦ ?_
      change b.equivFun (T (e.symm f)) i = Ideal.Quotient.mk 𝔪 a * f i
      rw [hT_smul, b.equivFun.map_smul, Pi.smul_apply, smul_eq_mul,
        show b.equivFun (e.symm f) = f from e.apply_symm_apply f]
    rw [← LinearMap.trace_conj' T e, hconj, LinearMap.trace_piMap]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Algebra.trace_apply]

private lemma ideal_filtration_finrank_and_trace (𝔪 : Ideal L) [𝔪.IsMaximal] :
    ∀ (n : ℕ) (J : Ideal L), 𝔪 ^ n * J = ⊥ →
      ∃ d : ℕ,
        Module.finrank R ↥J = d * Module.finrank R (L ⧸ 𝔪) ∧
          ∀ a : L,
            LinearMap.trace R ↥J ((idealMulLeftL J a).restrictScalars R) =
              (d : R) * Algebra.trace R (L ⧸ 𝔪) (Ideal.Quotient.mk 𝔪 a) := by
  intro n
  induction n with
  | zero =>
    intro J hJ
    rw [pow_zero, Ideal.one_eq_top, Ideal.top_mul] at hJ
    subst hJ
    have _ : Subsingleton ↥(⊥ : Ideal L) :=
      ⟨fun x y ↦ Subtype.ext (by rw [Ideal.mem_bot.mp x.2, Ideal.mem_bot.mp y.2])⟩
    refine ⟨0, ?_, fun a ↦ ?_⟩
    · rw [zero_mul, Module.finrank_zero_of_subsingleton]
    · rw [Nat.cast_zero, zero_mul,
        show (idealMulLeftL (⊥ : Ideal L) a).restrictScalars R = 0 from
          LinearMap.ext fun _ ↦ Subsingleton.elim _ _,
        map_zero]
  | succ n ih =>
    intro J hJ
    have hJ' : 𝔪 ^ n * (𝔪 * J) = ⊥ := by
      rwa [← mul_assoc, ← pow_succ]
    obtain ⟨d', hdim', htr'⟩ := ih (𝔪 * J) hJ'
    obtain ⟨d₀, hdim₀, htr₀⟩ := gradedPiece_finrank_and_trace (R := R) 𝔪 J
    have _ : FiniteDimensional R ↥J :=
      Module.Finite.of_injective (J.subtype.restrictScalars R) Subtype.val_injective
    have _ : FiniteDimensional R ↥(𝔪 * J) :=
      Module.Finite.of_injective ((𝔪 * J).subtype.restrictScalars R) Subtype.val_injective
    let N : Submodule L ↥J := Submodule.comap J.subtype (𝔪 * J)
    let Q := ↥J ⧸ N
    let i : ↥(𝔪 * J) →ₗ[R] ↥J := (Submodule.inclusion Ideal.mul_le_right).restrictScalars R
    let π : ↥J →ₗ[R] Q := N.mkQ.restrictScalars R
    have hi_inj : Function.Injective i := Submodule.inclusion_injective Ideal.mul_le_right
    have hπ_surj : Function.Surjective π := Submodule.mkQ_surjective N
    have hex : Function.Exact i π := by
      intro x
      change Submodule.Quotient.mk x = (0 : Q) ↔
        ∃ y : ↥(𝔪 * J), (⟨y.1, Ideal.mul_le_right y.2⟩ : ↥J) = x
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨fun hx ↦ ⟨⟨x.1, hx⟩, Subtype.ext rfl⟩, fun ⟨y, hy⟩ ↦ by rw [← hy]; exact y.2⟩
    refine ⟨d' + d₀, ?_, fun a ↦ ?_⟩
    · have hker : LinearMap.ker π = LinearMap.range i := by
        ext x; exact hex x
      have hrank := LinearMap.finrank_range_add_finrank_ker π
      rw [LinearMap.range_eq_top.mpr hπ_surj, finrank_top, hker,
        LinearMap.finrank_range_of_inj hi_inj, hdim₀, hdim'] at hrank
      linarith
    · let fQ : Module.End R Q :=
        (N.mapQ N (idealMulLeftL J a) (fun x hx ↦ by
          rw [Submodule.mem_comap, Submodule.mem_comap]
          rw [Submodule.mem_comap] at hx
          exact (𝔪 * J).mul_mem_left a hx)).restrictScalars R
      have hcomm_i : (idealMulLeftL J a).restrictScalars R ∘ₗ i =
          i ∘ₗ (idealMulLeftL (𝔪 * J) a).restrictScalars R := by
        ext x; rfl
      have hcomm_π : π ∘ₗ (idealMulLeftL J a).restrictScalars R = fQ ∘ₗ π := by
        ext x; rfl
      rw [LinearMap.trace_eq_add_of_exact hi_inj hπ_surj hex hcomm_i hcomm_π,
        htr' a, htr₀ a, Nat.cast_add, add_mul]

/-- For a finite-dimensional commutative `R`-algebra `L` with a nilpotent maximal ideal `𝔪`, the
residue-field degree `finrank R (L ⧸ 𝔪)` divides `finrank R L`. -/
theorem finrank_residue_dvd_finrank_of_isNilpotent (𝔪 : Ideal L) [𝔪.IsMaximal]
    (h𝔪 : IsNilpotent 𝔪) :
    Module.finrank R (L ⧸ 𝔪) ∣ Module.finrank R L := by
  obtain ⟨n, hn⟩ := h𝔪
  have htop : 𝔪 ^ n * (⊤ : Ideal L) = ⊥ := by
    rw [hn, Ideal.zero_eq_bot, Ideal.bot_mul]
  obtain ⟨d, hdim, _⟩ := ideal_filtration_finrank_and_trace (R := R) 𝔪 n ⊤ htop
  let e : ↥(⊤ : Ideal L) ≃ₗ[R] L := (Submodule.topEquiv (R := L) (M := L)).restrictScalars R
  rw [← e.finrank_eq]
  exact ⟨d, by rw [hdim, mul_comm]⟩

/-- For a finite-dimensional commutative `R`-algebra `L` with a nilpotent maximal ideal `𝔪`, the
quotient `finrank R L / finrank R (L ⧸ 𝔪)` is strictly positive. -/
theorem finrank_div_finrank_residue_pos_of_isNilpotent (𝔪 : Ideal L) [𝔪.IsMaximal]
    (h𝔪 : IsNilpotent 𝔪) :
    0 < Module.finrank R L / Module.finrank R (L ⧸ 𝔪) := by
  let _ : Field (L ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  have _ : FiniteDimensional R (L ⧸ 𝔪) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ R 𝔪).toLinearMap Ideal.Quotient.mk_surjective
  have _ : Nontrivial L := RingHom.domain_nontrivial (Ideal.Quotient.mk 𝔪)
  have hposL : 0 < Module.finrank R L := Module.finrank_pos
  have hposk : 0 < Module.finrank R (L ⧸ 𝔪) := Module.finrank_pos
  obtain ⟨d, hd⟩ := finrank_residue_dvd_finrank_of_isNilpotent (R := R) 𝔪 h𝔪
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, mul_zero] at hd
    omega
  rw [hd, Nat.mul_div_cancel_left d hposk]
  exact hd_pos

/-- **Local nilpotent trace scaling theorem**: for any finite-dimensional commutative `R`-algebra
`L` with a nilpotent maximal ideal `𝔪`, the trace on `L` is an integer multiple
`m = finrank R L / finrank R (L ⧸ 𝔪) > 0` of the trace on the residue field `L ⧸ 𝔪`. -/
theorem trace_local_eq_nat_mul_trace_residue (𝔪 : Ideal L) [𝔪.IsMaximal]
    (h𝔪 : IsNilpotent 𝔪) (a : L) :
    Algebra.trace R L a =
      ((Module.finrank R L / Module.finrank R (L ⧸ 𝔪) : ℕ) : R) *
        Algebra.trace R (L ⧸ 𝔪) (Ideal.Quotient.mk 𝔪 a) := by
  let _ : Field (L ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  have _ : FiniteDimensional R (L ⧸ 𝔪) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ R 𝔪).toLinearMap Ideal.Quotient.mk_surjective
  obtain ⟨n, hn⟩ := h𝔪
  have htop : 𝔪 ^ n * (⊤ : Ideal L) = ⊥ := by
    rw [hn, Ideal.zero_eq_bot, Ideal.bot_mul]
  obtain ⟨d, hdim, htr⟩ := ideal_filtration_finrank_and_trace (R := R) 𝔪 n ⊤ htop
  let e : ↥(⊤ : Ideal L) ≃ₗ[R] L := (Submodule.topEquiv (R := L) (M := L)).restrictScalars R
  have hLdim : Module.finrank R L = d * Module.finrank R (L ⧸ 𝔪) := by
    rw [← e.finrank_eq]
    exact hdim
  have hd : Module.finrank R L / Module.finrank R (L ⧸ 𝔪) = d := by
    rw [hLdim, Nat.mul_div_cancel d Module.finrank_pos]
  rw [hd, ← htr a, Algebra.trace_apply]
  have hconj : e.conj ((idealMulLeftL (⊤ : Ideal L) a).restrictScalars R) =
      Algebra.lmul R L a := by
    ext x; rfl
  rw [← hconj, LinearMap.trace_conj']

end LocalNilpotentTrace

section PiSignature

private lemma signature_weightedTraceQuadForm_congr {R A B : Type*} [Field R] [LinearOrder R]
    [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] (e : A ≃ₐ[R] B) (g : A) :
    QuadraticForm.signature (weightedTraceQuadForm R A g) =
      QuadraticForm.signature (weightedTraceQuadForm R B (e g)) :=
  QuadraticForm.signature_eq_of_equiv ⟨weightedTraceQuadFormCongr e g⟩

private lemma signature_weightedTraceQuadForm_fin {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] :
    ∀ (n : ℕ) (A : Fin n → Type*) [∀ i, CommRing (A i)] [∀ i, Algebra K (A i)]
      [∀ i, FiniteDimensional K (A i)] (g : ∀ i, A i),
      (weightedTraceQuadForm K (∀ i, A i) g).signature =
        ∑ i : Fin n, (weightedTraceQuadForm K (A i) (g i)).signature := by
  intro n
  induction n with
  | zero =>
    intro A _ _ _ g
    have _ : Subsingleton (∀ i : Fin 0, A i) := inferInstance
    rw [show weightedTraceQuadForm K (∀ i : Fin 0, A i) g = 0 from
      QuadraticMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero]; rfl,
      QuadraticForm.signature_zero, Finset.univ_eq_empty, Finset.sum_empty]
  | succ n ih =>
    intro A _ _ _ g
    let e : (A 0 × ∀ i : Fin n, A i.succ) ≃ₐ[K] (∀ i : Fin (n + 1), A i) :=
      { toFun := fun p i ↦ Fin.cases p.1 p.2 i
        invFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun f ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        map_mul' := fun p q ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        map_add' := fun p q ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        commutes' := fun r ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i }
    have heg : e (g 0, fun i ↦ g i.succ) = g := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
    conv_lhs => rw [← heg]
    rw [← signature_weightedTraceQuadForm_congr e (g 0, fun i ↦ g i.succ),
      signature_weightedTraceQuadForm_prod, ih (fun i ↦ A i.succ) (fun i ↦ g i.succ),
      Fin.sum_univ_succ]

/-- Finite-product signature additivity of `Algebra.weightedTraceQuadForm`. -/
theorem signature_weightedTraceQuadForm_pi {K ι : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype ι] (A : ι → Type*) [∀ i, CommRing (A i)]
    [∀ i, Algebra K (A i)] [∀ i, FiniteDimensional K (A i)] (g : ∀ i, A i) :
    (weightedTraceQuadForm K (∀ i, A i) g).signature =
      ∑ i : ι, (weightedTraceQuadForm K (A i) (g i)).signature := by
  let σ : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let e : (∀ i : ι, A i) ≃ₐ[K] (∀ j : Fin (Fintype.card ι), A (σ.symm j)) :=
    { toFun := fun f j ↦ f (σ.symm j)
      invFun := fun f i ↦ Eq.mp (congrArg A (σ.symm_apply_apply i)) (f (σ i))
      left_inv := fun f ↦ funext fun i ↦ by
        have aux : ∀ {x y : ι} (h : x = y), Eq.mp (congrArg A h) (f x) = f y := by
          rintro x _ rfl; rfl
        exact aux (σ.symm_apply_apply i)
      right_inv := fun f ↦ funext fun j ↦ by
        have aux : ∀ {x y : Fin (Fintype.card ι)} (h : x = y) (h' : σ.symm x = σ.symm y),
            Eq.mp (congrArg A h') (f x) = f y := by
          rintro x _ rfl _; rfl
        exact aux (σ.apply_symm_apply j) (σ.symm_apply_apply (σ.symm j))
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  rw [signature_weightedTraceQuadForm_congr e g,
    signature_weightedTraceQuadForm_fin (Fintype.card ι) (fun j ↦ A (σ.symm j)) (e g)]
  exact Fintype.sum_equiv σ.symm _ _ fun _ ↦ rfl

end PiSignature

end Algebra

namespace MvPolynomial

section MultivariateSignature

private lemma nilradical_pow_finrank_succ_eq_bot_of_field {R A : Type*} [Field R] [CommRing A]
    [Algebra R A] [FiniteDimensional R A] :
    nilradical A ^ (Module.finrank R A + 1) = ⊥ := by
  have _ : IsArtinianRing A := IsArtinianRing.of_finite R A
  have hle : nilradical A ≤ Ring.jacobson A :=
    nilradical_eq_sInf A ▸ le_sInf fun _I hI ↦ sInf_le (Ideal.IsMaximal.isPrime ⟨hI⟩)
  obtain ⟨N, hN⟩ := IsSemiprimaryRing.isNilpotent (R := A)
  have hnilN : nilradical A ^ N = ⊥ :=
    eq_bot_iff.mpr ((Ideal.pow_right_mono hle N).trans_eq (hN.trans Ideal.zero_eq_bot))
  have hstab : ∀ k : ℕ, nilradical A ^ k = nilradical A ^ (k + 1) → nilradical A ^ k = ⊥ := by
    intro k hk
    have hconst : ∀ m : ℕ, nilradical A ^ (k + m) = nilradical A ^ k := fun m ↦ by
      induction m with
      | zero => simp
      | succ j ihj => rw [← add_assoc, pow_succ, ihj, ← pow_succ, ← hk]
    rw [← hconst N]
    exact eq_bot_iff.mpr ((Ideal.pow_le_pow_right (Nat.le_add_left N k)).trans_eq hnilN)
  have hex : ∃ k ≤ Module.finrank R A, nilradical A ^ k = nilradical A ^ (k + 1) := by
    by_contra hnone
    push Not at hnone
    have hbound : ∀ k ≤ Module.finrank R A + 1,
        Module.finrank R ((nilradical A ^ k : Ideal A).restrictScalars R) + k ≤
          Module.finrank R A := by
      intro k
      induction k with
      | zero => intro _; simp [Submodule.finrank_le]
      | succ j ihj =>
        intro hj
        have h1 := ihj (Nat.le_of_succ_le hj)
        have hlt_id : nilradical A ^ (j + 1) < nilradical A ^ j :=
          lt_of_le_of_ne (Ideal.pow_le_pow_right (Nat.le_succ j))
            (hnone j (Nat.lt_succ_iff.mp hj)).symm
        have hlt : ((nilradical A ^ (j + 1) : Ideal A).restrictScalars R) <
            ((nilradical A ^ j : Ideal A).restrictScalars R) := hlt_id
        have h2 := Submodule.finrank_lt_finrank_of_lt hlt
        omega
    have := hbound (Module.finrank R A + 1) le_rfl
    omega
  obtain ⟨k, hk_le, hk_eq⟩ := hex
  exact eq_bot_iff.mpr
    ((Ideal.pow_le_pow_right (Nat.le_succ_of_le hk_le)).trans_eq (hstab k hk_eq))

private lemma signature_weightedTraceQuadForm_local_pow {R A : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [CommRing A] [Algebra R A] [FiniteDimensional R A]
    (M : Ideal A) [M.IsMaximal] {k : ℕ} (hk : 0 < k) (g : A) :
    (Algebra.weightedTraceQuadForm R (A ⧸ M ^ k) (Ideal.Quotient.mk (M ^ k) g)).signature =
      (Algebra.weightedTraceQuadForm R (A ⧸ M) (Ideal.Quotient.mk M g)).signature := by
  let L := A ⧸ M ^ k
  let _ : Field (A ⧸ M) := Ideal.Quotient.field M
  have _ : FiniteDimensional R L :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ R (M ^ k)).toLinearMap
      Ideal.Quotient.mk_surjective
  have _ : FiniteDimensional R (A ⧸ M) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ R M).toLinearMap Ideal.Quotient.mk_surjective
  let π : L →ₐ[R] A ⧸ M :=
    Ideal.Quotient.liftₐ (M ^ k) (Ideal.Quotient.mkₐ R M) fun a ha ↦ by
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_le_self hk.ne' ha
  have hπ_mk : ∀ a : A, π (Ideal.Quotient.mk (M ^ k) a) = Ideal.Quotient.mk M a := fun _ ↦ rfl
  have hπ_surj : Function.Surjective π := fun y ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk (M ^ k) a, rfl⟩
  let 𝔪 : Ideal L := RingHom.ker π.toRingHom
  have h𝔪_eq : 𝔪 = M.map (Ideal.Quotient.mk (M ^ k)) := by
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hπ_mk,
      Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
    refine ⟨fun ha ↦ ⟨a, ha, rfl⟩, ?_⟩
    rintro ⟨b, hb, hba⟩
    have hsub : b - a ∈ M := Ideal.pow_le_self hk.ne' (Ideal.Quotient.eq.mp hba)
    simpa only [sub_sub_cancel] using M.sub_mem hb hsub
  have _ : 𝔪.IsMaximal := RingHom.ker_isMaximal_of_surjective π.toRingHom hπ_surj
  have h𝔪_nil : IsNilpotent 𝔪 :=
    ⟨k, by rw [h𝔪_eq, ← Ideal.map_pow, Ideal.map_quotient_self, Ideal.zero_eq_bot]⟩
  let e : (L ⧸ 𝔪) ≃ₐ[R] A ⧸ M := Ideal.quotientKerAlgEquivOfSurjective hπ_surj
  have he_mk : ∀ x : L, e (Ideal.Quotient.mk 𝔪 x) = π x :=
    Ideal.quotientKerAlgEquivOfSurjective_mk hπ_surj
  let m : ℕ := Module.finrank R L / Module.finrank R (L ⧸ 𝔪)
  have hm_pos : 0 < (m : R) :=
    Nat.cast_pos.mpr (Algebra.finrank_div_finrank_residue_pos_of_isNilpotent (R := R) 𝔪 h𝔪_nil)
  have hval : ∀ x : L,
      ((m : R) • Algebra.weightedTraceQuadForm R (A ⧸ M) (Ideal.Quotient.mk M g))
          (π.toLinearMap x) =
        Algebra.weightedTraceQuadForm R L (Ideal.Quotient.mk (M ^ k) g) x := by
    intro x
    change (m : R) * Algebra.trace R (A ⧸ M) (Ideal.Quotient.mk M g * (π x * π x)) =
      Algebra.trace R L (Ideal.Quotient.mk (M ^ k) g * (x * x))
    rw [Algebra.trace_local_eq_nat_mul_trace_residue (R := R) 𝔪 h𝔪_nil,
      ← Algebra.trace_eq_of_algEquiv e, he_mk, map_mul π, map_mul π, hπ_mk]
  rw [QuadraticForm.signature_eq_of_comp_surjective π.toLinearMap hπ_surj hval,
    QuadraticForm.signature_smul_of_pos _ hm_pos]

private lemma signature_weightedTraceQuadForm_of_isRealClosed {R σ : Type*} [Field R]
    [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] (I : Ideal (MvPolynomial σ R))
    [FiniteDimensional R (MvPolynomial σ R ⧸ I)] (h : MvPolynomial σ R) :
    QuadraticForm.signature
        (Algebra.weightedTraceQuadForm R (MvPolynomial σ R ⧸ I) (Ideal.Quotient.mk I h)) =
      (((finite_zeroLocus_of_finiteDimensional (K := R) I).toFinset.filter fun z ↦
        0 < eval z h).card : ℤ) -
      (((finite_zeroLocus_of_finiteDimensional (K := R) I).toFinset.filter fun z ↦
        eval z h < 0).card : ℤ) := by
  classical
  open scoped TauCeti.RealClosure in
  let A := MvPolynomial σ R ⧸ I
  let d := Module.finrank R A
  have _ : IsArtinianRing A := IsArtinianRing.of_finite R A
  have _ : Finite (MaximalSpectrum A) := inferInstance
  let _ : Fintype (MaximalSpectrum A) := Fintype.ofFinite (MaximalSpectrum A)
  have hnil : nilradical A ^ (d + 1) = ⊥ := nilradical_pow_finrank_succ_eq_bot_of_field
  let ψ : A ≃ₐ[R] ∀ M : MaximalSpectrum A, A ⧸ M.asIdeal ^ (d + 1) :=
    ((AlgEquiv.quotientBot A A).symm.trans
      ((Ideal.quotientEquivAlgOfEq A hnil.symm).trans
        (IsArtinianRing.quotNilradicalPowEquivPi A (d + 1)))).restrictScalars R
  have _ : ∀ M : MaximalSpectrum A, FiniteDimensional R (A ⧸ M.asIdeal ^ (d + 1)) := fun M ↦
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ R (M.asIdeal ^ (d + 1))).toLinearMap
      Ideal.Quotient.mk_surjective
  have hψ_apply : ∀ (a : A) (M : MaximalSpectrum A), ψ a M = Ideal.Quotient.mk _ a := fun _ _ ↦ rfl
  rw [Algebra.signature_weightedTraceQuadForm_congr ψ (Ideal.Quotient.mk I h),
    Algebra.signature_weightedTraceQuadForm_pi]
  have hloc : ∀ M : MaximalSpectrum A,
      (Algebra.weightedTraceQuadForm R (A ⧸ M.asIdeal ^ (d + 1))
        (ψ (Ideal.Quotient.mk I h) M)).signature =
      (Algebra.weightedTraceQuadForm R (A ⧸ M.asIdeal)
        (Ideal.Quotient.mk M.asIdeal (Ideal.Quotient.mk I h))).signature := fun M ↦ by
    rw [hψ_apply]
    exact signature_weightedTraceQuadForm_local_pow M.asIdeal (Nat.succ_pos d) _
  simp_rw [hloc]
  let P : MaximalSpectrum A → Prop := fun M ↦ Nonempty ((A ⧸ M.asIdeal) ≃ₐ[R] R)
  have hsplit : ∑ M : MaximalSpectrum A,
      (Algebra.weightedTraceQuadForm R (A ⧸ M.asIdeal)
        (Ideal.Quotient.mk M.asIdeal (Ideal.Quotient.mk I h))).signature =
      ∑ M ∈ Finset.univ.filter P,
        (Algebra.weightedTraceQuadForm R (A ⧸ M.asIdeal)
          (Ideal.Quotient.mk M.asIdeal (Ideal.Quotient.mk I h))).signature := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
    have hzero : ∑ M ∈ Finset.univ.filter (fun M ↦ ¬ P M),
        (Algebra.weightedTraceQuadForm R (A ⧸ M.asIdeal)
          (Ideal.Quotient.mk M.asIdeal (Ideal.Quotient.mk I h))).signature = 0 := by
      refine Finset.sum_eq_zero fun M hM ↦ ?_
      have hnot : ¬ Nonempty ((A ⧸ M.asIdeal) ≃ₐ[R] R) := (Finset.mem_filter.mp hM).2
      let _ : Field (A ⧸ M.asIdeal) := Ideal.Quotient.field M.asIdeal
      have _ : FiniteDimensional R (A ⧸ M.asIdeal) :=
        Module.Finite.of_surjective (Ideal.Quotient.mkₐ R M.asIdeal).toLinearMap
          Ideal.Quotient.mk_surjective
      have _ : Algebra.IsAlgebraic R (A ⧸ M.asIdeal) := Algebra.IsAlgebraic.of_finite R _
      have hquad : Nonempty ((A ⧸ M.asIdeal) ≃ₐ[R] QuadraticAlgebra R (-1) 0) :=
        (IsAlgClosed.nonempty_algEquiv_or_of_finrank_eq_two (F := R)
          (F' := QuadraticAlgebra R (-1) 0) (A ⧸ M.asIdeal)
          (QuadraticAlgebra.finrank_eq_two (-1 : R) 0)).resolve_left hnot
      obtain ⟨eQ⟩ := hquad
      rw [QuadraticForm.signature_eq_of_equiv ⟨Algebra.weightedTraceQuadFormCongr eQ _⟩,
        Algebra.signature_weightedTraceQuadForm_quadraticAlgebra_neg_one]
    rw [hzero, add_zero]
  rw [hsplit]
  let hfin := finite_zeroLocus_of_finiteDimensional (K := R) I
  let toMax : zeroLocus R I → MaximalSpectrum A := fun z ↦
    ⟨RingHom.ker ((zeroLocusEquivAlgHom R I).symm z).toRingHom,
      RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨algebraMap R A c, AlgHom.commutes _ c⟩⟩
  have htoMax_P : ∀ z : zeroLocus R I, P (toMax z) := fun z ↦ by
    have hsurj : Function.Surjective ((zeroLocusEquivAlgHom R I).symm z) :=
      fun c ↦ ⟨algebraMap R A c, AlgHom.commutes _ c⟩
    exact ⟨Ideal.quotientKerAlgEquivOfSurjective hsurj⟩
  have htoMax_inj : Function.Injective toMax := by
    intro z₁ z₂ hz
    apply (zeroLocusEquivAlgHom R I).symm.injective
    apply AlgHom.ext
    intro a
    let φ₁ := (zeroLocusEquivAlgHom R I).symm z₁
    let φ₂ := (zeroLocusEquivAlgHom R I).symm z₂
    have hker_eq : RingHom.ker φ₁.toRingHom = RingHom.ker φ₂.toRingHom :=
      congrArg MaximalSpectrum.asIdeal hz
    have hmem : a - algebraMap R A (φ₁ a) ∈ RingHom.ker φ₁.toRingHom := by
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, AlgHom.commutes,
        Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    rw [hker_eq, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
      AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at hmem
    exact hmem.symm
  have htoMax_surj : ∀ M : MaximalSpectrum A, P M → ∃ z : zeroLocus R I, toMax z = M := by
    rintro M ⟨eM⟩
    let φ : A →ₐ[R] R := eM.toAlgHom.comp (Ideal.Quotient.mkₐ R M.asIdeal)
    refine ⟨zeroLocusEquivAlgHom R I φ, MaximalSpectrum.ext ?_⟩
    change RingHom.ker ((zeroLocusEquivAlgHom R I).symm (zeroLocusEquivAlgHom R I φ)).toRingHom =
      M.asIdeal
    rw [Equiv.symm_apply_apply]
    ext a
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, φ, AlgHom.comp_apply,
      Ideal.Quotient.mkₐ_eq_mk, AlgEquiv.coe_toAlgHom, map_eq_zero_iff eM eM.injective,
      Ideal.Quotient.eq_zero_iff_mem]
  let eZ : hfin.toFinset ≃ Finset.univ.filter P :=
    Equiv.ofBijective
      (fun z ↦ ⟨toMax ⟨z.1, hfin.mem_toFinset.mp z.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, htoMax_P _⟩⟩)
      ⟨fun z₁ z₂ h ↦ Subtype.ext
          (congrArg (Subtype.val : zeroLocus R I → σ → R) (htoMax_inj (congrArg Subtype.val h))),
       fun ⟨M, hM⟩ ↦ by
         obtain ⟨z, rfl⟩ := htoMax_surj M (Finset.mem_filter.mp hM).2
         exact ⟨⟨z.1, hfin.mem_toFinset.mpr z.2⟩, Subtype.ext rfl⟩⟩
  rw [← Finset.sum_coe_sort (Finset.univ.filter P),
    ← Fintype.sum_equiv eZ (fun z : hfin.toFinset ↦ (SignType.sign (eval z.1 h) : ℤ))]
  · rw [Finset.sum_coe_sort hfin.toFinset (fun z ↦ (SignType.sign (eval z h) : ℤ))]
    have hpos : ((hfin.toFinset.filter fun z ↦ 0 < eval z h).card : ℤ) =
        ∑ z ∈ hfin.toFinset, if 0 < eval z h then (1 : ℤ) else 0 := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      split_ifs <;> rfl
    have hneg : ((hfin.toFinset.filter fun z ↦ eval z h < 0).card : ℤ) =
        ∑ z ∈ hfin.toFinset, if eval z h < 0 then (1 : ℤ) else 0 := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      split_ifs <;> rfl
    rw [hpos, hneg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rcases lt_trichotomy (eval z h) 0 with hlt | heq | hgt
    · simp [hlt, hlt.not_gt, sign_neg hlt]
    · simp [heq]
    · simp [hgt, hgt.not_gt, sign_pos hgt]
  · intro z
    let z' : zeroLocus R I := ⟨z.1, hfin.mem_toFinset.mp z.2⟩
    have hsurj : Function.Surjective ((zeroLocusEquivAlgHom R I).symm z') :=
      fun c ↦ ⟨algebraMap R A c, AlgHom.commutes _ c⟩
    let eR : (A ⧸ (toMax z').asIdeal) ≃ₐ[R] R := Ideal.quotientKerAlgEquivOfSurjective hsurj
    have heR_h : eR (Ideal.Quotient.mk (toMax z').asIdeal (Ideal.Quotient.mk I h)) =
        eval z.1 h := by
      change Ideal.quotientKerAlgEquivOfSurjective hsurj (Ideal.Quotient.mk _ _) = _
      rw [Ideal.quotientKerAlgEquivOfSurjective_mk, zeroLocusEquivAlgHom_symm_apply_mk,
        aeval_eq_eval]
    change (SignType.sign (eval z.1 h) : ℤ) =
      (Algebra.weightedTraceQuadForm R (A ⧸ (toMax z').asIdeal)
        (Ideal.Quotient.mk (toMax z').asIdeal (Ideal.Quotient.mk I h))).signature
    rw [QuadraticForm.signature_eq_of_equiv ⟨Algebra.weightedTraceQuadFormCongr eR _⟩, heR_h,
      Algebra.signature_weightedTraceQuadForm_self]

section GeneralRealClosed

variable {K R σ : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] [Algebra K R]

/-- **Multivariate Hermite / Basu--Pollack--Roy Signature Theorem (BPR Theorem 4.72)**:
for a zero-dimensional ideal `I ⊆ MvPolynomial σ K` over an ordered field `K` with a strictly
monotone embedding into a real closed field `R`, the signature of the `h`-weighted trace quadratic
form equals `#{z ∈ zeroLocus R I | h(z) > 0} - #{z ∈ zeroLocus R I | h(z) < 0}`. -/
theorem signature_weightedTraceQuadForm (hι : StrictMono (algebraMap K R))
    (I : Ideal (MvPolynomial σ K)) [FiniteDimensional K (MvPolynomial σ K ⧸ I)]
    (h : MvPolynomial σ K) :
    QuadraticForm.signature
        (Algebra.weightedTraceQuadForm K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I h)) =
      (((finite_zeroLocus_of_finiteDimensional (K := R) I).toFinset.filter fun z ↦
        0 < eval z (h.map (algebraMap K R))).card : ℤ) -
      (((finite_zeroLocus_of_finiteDimensional (K := R) I).toFinset.filter fun z ↦
        eval z (h.map (algebraMap K R)) < 0).card : ℤ) := by
  let IR := I.map (MvPolynomial.map (algebraMap K R))
  let hR := h.map (algebraMap K R)
  have _ : FiniteDimensional R (MvPolynomial σ R ⧸ IR) :=
    finiteDimensional_quotient_map_algebraMap I
  let e := baseChangeQuotientEquiv R I
  have he_h : e (1 ⊗ₜ[K] Ideal.Quotient.mk I h) = Ideal.Quotient.mk IR hR :=
    baseChangeQuotientEquiv_apply_one_tmul I h
  rw [← Algebra.signature_weightedTraceQuadForm_baseChange hι,
    Algebra.signature_weightedTraceQuadForm_congr e (1 ⊗ₜ[K] Ideal.Quotient.mk I h), he_h,
    signature_weightedTraceQuadForm_of_isRealClosed IR hR]
  have hfin_eq : (finite_zeroLocus_of_finiteDimensional (K := R) IR).toFinset =
      (finite_zeroLocus_of_finiteDimensional (K := R) I).toFinset := by
    ext z; simp [IR]
  rw [hfin_eq]

/-- **Unweighted multivariate Hermite root-counting theorem**: the signature of
`Algebra.traceQuadForm K (MvPolynomial σ K ⧸ I)` equals the number of real-closed solutions
`|zeroLocus R I|`. -/
theorem signature_traceQuadForm (hι : StrictMono (algebraMap K R))
    (I : Ideal (MvPolynomial σ K)) [FiniteDimensional K (MvPolynomial σ K ⧸ I)] :
    QuadraticForm.signature (Algebra.traceQuadForm K (MvPolynomial σ K ⧸ I)) =
      ((finite_zeroLocus_of_finiteDimensional (K := R) I).toFinset.card : ℤ) := by
  have h1 : Algebra.traceQuadForm K (MvPolynomial σ K ⧸ I) =
      Algebra.weightedTraceQuadForm K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I 1) := by
    rw [map_one, Algebra.weightedTraceQuadForm_one]
  rw [h1, signature_weightedTraceQuadForm hι I 1]
  have hpos : ((finite_zeroLocus_of_finiteDimensional (K := R) I).toFinset.filter fun z ↦
      (0 : R) < eval z ((1 : MvPolynomial σ K).map (algebraMap K R))) =
      (finite_zeroLocus_of_finiteDimensional (K := R) I).toFinset := by
    ext z; simp
  have hneg : ((finite_zeroLocus_of_finiteDimensional (K := R) I).toFinset.filter fun z ↦
      eval z ((1 : MvPolynomial σ K).map (algebraMap K R)) < (0 : R)) = ∅ := by
    ext z; simp [not_lt.mpr zero_le_one]
  rw [hpos, hneg, Finset.card_empty, Nat.cast_zero, sub_zero]

/-- Gram-matrix signature version of the multivariate Hermite theorem for any finite basis `b`. -/
theorem signature_toMatrix_weightedTraceBilin (hι : StrictMono (algebraMap K R)) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (I : Ideal (MvPolynomial σ K))
    [FiniteDimensional K (MvPolynomial σ K ⧸ I)]
    (b : Module.Basis ι K (MvPolynomial σ K ⧸ I)) (h : MvPolynomial σ K) :
    ((Algebra.weightedTraceBilin K (MvPolynomial σ K ⧸ I)
        (Ideal.Quotient.mk I h)).toMatrix b).signature =
      (((finite_zeroLocus_of_finiteDimensional (K := R) I).toFinset.filter fun z ↦
        0 < eval z (h.map (algebraMap K R))).card : ℤ) -
      (((finite_zeroLocus_of_finiteDimensional (K := R) I).toFinset.filter fun z ↦
        eval z (h.map (algebraMap K R)) < 0).card : ℤ) := by
  rw [← QuadraticForm.signature_toQuadraticMap_eq_matrix_signature b,
    ← Algebra.weightedTraceQuadForm_def, signature_weightedTraceQuadForm hι I h]

/-- Gram-matrix signature version of the unweighted multivariate Hermite root-counting theorem. -/
theorem signature_toMatrix_traceForm (hι : StrictMono (algebraMap K R)) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (I : Ideal (MvPolynomial σ K)) [FiniteDimensional K (MvPolynomial σ K ⧸ I)]
    (b : Module.Basis ι K (MvPolynomial σ K ⧸ I)) :
    ((Algebra.traceForm K (MvPolynomial σ K ⧸ I)).toMatrix b).signature =
      ((finite_zeroLocus_of_finiteDimensional (K := R) I).toFinset.card : ℤ) := by
  rw [← QuadraticForm.signature_toQuadraticMap_eq_matrix_signature b, ← Algebra.traceQuadForm_def,
    signature_traceQuadForm hι I]

end GeneralRealClosed

section RealSpecialization

variable {K σ : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Algebra K ℝ]

/-- Real specialization (`R = ℝ`) of the multivariate Hermite signature theorem. -/
theorem signature_weightedTraceQuadForm_real (hι : StrictMono (algebraMap K ℝ))
    (I : Ideal (MvPolynomial σ K)) [FiniteDimensional K (MvPolynomial σ K ⧸ I)]
    (h : MvPolynomial σ K) :
    QuadraticForm.signature
        (Algebra.weightedTraceQuadForm K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I h)) =
      (((finite_zeroLocus_of_finiteDimensional (K := ℝ) I).toFinset.filter fun z ↦
        0 < eval z (h.map (algebraMap K ℝ))).card : ℤ) -
      (((finite_zeroLocus_of_finiteDimensional (K := ℝ) I).toFinset.filter fun z ↦
        eval z (h.map (algebraMap K ℝ)) < 0).card : ℤ) :=
  signature_weightedTraceQuadForm (R := ℝ) hι I h

/-- Real specialization (`R = ℝ`) of the unweighted multivariate Hermite root-counting theorem. -/
theorem signature_traceQuadForm_real (hι : StrictMono (algebraMap K ℝ))
    (I : Ideal (MvPolynomial σ K)) [FiniteDimensional K (MvPolynomial σ K ⧸ I)] :
    QuadraticForm.signature (Algebra.traceQuadForm K (MvPolynomial σ K ⧸ I)) =
      ((finite_zeroLocus_of_finiteDimensional (K := ℝ) I).toFinset.card : ℤ) :=
  signature_traceQuadForm (R := ℝ) hι I

/-- Spectral Hermitian signature of the real symmetric Gram matrix of `weightedTraceBilin` on
`MvPolynomial σ ℝ ⧸ I`. -/
theorem signature_isHermitian_toMatrix_weightedTraceBilin_real {ι : Type*} [Fintype ι]
    [DecidableEq ι] (I : Ideal (MvPolynomial σ ℝ))
    [FiniteDimensional ℝ (MvPolynomial σ ℝ ⧸ I)]
    (b : Module.Basis ι ℝ (MvPolynomial σ ℝ ⧸ I)) (h : MvPolynomial σ ℝ) :
    let M :=
      (Algebra.weightedTraceBilin ℝ (MvPolynomial σ ℝ ⧸ I) (Ideal.Quotient.mk I h)).toMatrix b
    let hM : M.IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr
        ((LinearMap.BilinForm.isSymm_toMatrix_iff_isSymm b).mpr
          (Algebra.weightedTraceBilin_isSymm ℝ (MvPolynomial σ ℝ ⧸ I) (Ideal.Quotient.mk I h)))
    hM.signature =
      (((finite_zeroLocus_of_finiteDimensional (K := ℝ) I).toFinset.filter fun z ↦
        0 < eval z h).card : ℤ) -
      (((finite_zeroLocus_of_finiteDimensional (K := ℝ) I).toFinset.filter fun z ↦
        eval z h < 0).card : ℤ) := by
  intro M hM
  rw [hM.signature_eq_matrix_signature,
    signature_toMatrix_weightedTraceBilin (R := ℝ) strictMono_id I b h]
  have hid : h.map (algebraMap ℝ ℝ) = h := by
    rw [Algebra.algebraMap_self, MvPolynomial.map_id]
  rw [hid]

end RealSpecialization

section SeparatingCertificate

variable {K Ω σ : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Finite σ]

/-- **Trace-rank separating-form certificate**: over a characteristic-zero field `K`, a polynomial
`f` separates `zeroLocus Ω I` iff `(rurSquarefreePart I f).natDegree` equals the rank of
`Algebra.traceForm K (MvPolynomial σ K ⧸ I)`. -/
theorem injOn_eval_zeroLocus_iff_natDegree_rurSquarefreePart_eq_finrank_range_traceForm
    (I : Ideal (MvPolynomial σ K)) [FiniteDimensional K (MvPolynomial σ K ⧸ I)]
    (f : MvPolynomial σ K) :
    Set.InjOn (fun z : σ → Ω ↦ eval z (f.map (algebraMap K Ω))) (zeroLocus Ω I) ↔
      (rurSquarefreePart I f).natDegree =
        Module.finrank K (LinearMap.range (Algebra.traceForm K (MvPolynomial σ K ⧸ I))) := by
  rw [injOn_eval_zeroLocus_iff_natDegree_rurSquarefreePart_eq_card (Ω := Ω) I f,
    finrank_range_traceForm_of_charZero (Ω := Ω) I]

/-- Gram-matrix version of the trace-rank separating-form certificate. -/
theorem injOn_eval_zeroLocus_iff_natDegree_rurSquarefreePart_eq_rank_toMatrix_traceForm
    {ι : Type*} [Fintype ι] [DecidableEq ι] (I : Ideal (MvPolynomial σ K))
    [FiniteDimensional K (MvPolynomial σ K ⧸ I)]
    (b : Module.Basis ι K (MvPolynomial σ K ⧸ I)) (f : MvPolynomial σ K) :
    Set.InjOn (fun z : σ → Ω ↦ eval z (f.map (algebraMap K Ω))) (zeroLocus Ω I) ↔
      (rurSquarefreePart I f).natDegree =
        ((Algebra.traceForm K (MvPolynomial σ K ⧸ I)).toMatrix b).rank := by
  rw [injOn_eval_zeroLocus_iff_natDegree_rurSquarefreePart_eq_finrank_range_traceForm (Ω := Ω) I f,
    LinearMap.BilinForm.finrank_range_eq_rank_toMatrix b]

end SeparatingCertificate

end MultivariateSignature

/-! ### 4. Concrete Non-Vacuity and Characteristic-`p` Sharpness Witnesses -/

section Witnesses

private def fin2TriangularEquiv {K : Type*} [Field K] (p b : Polynomial K) :
    let I : Ideal (MvPolynomial (Fin 2) K) :=
      Ideal.span {Polynomial.aeval (X (0 : Fin 2)) p, X 1 - Polynomial.aeval (X 0) b}
    (MvPolynomial (Fin 2) K ⧸ I) ≃ₐ[K] AdjoinRoot p := by
  intro I
  let r := AdjoinRoot.root p
  let Φ : MvPolynomial (Fin 2) K →ₐ[K] AdjoinRoot p := aeval ![r, Polynomial.aeval r b]
  have hcompΦ : Φ.comp (Polynomial.aeval (X (0 : Fin 2))) = Polynomial.aeval r := by
    apply Polynomial.algHom_ext; simp [Φ]
  have hIΦ : ∀ q ∈ I, Φ q = 0 := fun q hq ↦ (Ideal.span_le.mpr (by
    rintro g (rfl | rfl)
    · rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      change (Φ.comp (Polynomial.aeval (X (0 : Fin 2)))) p = 0
      rw [hcompΦ, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    · rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub]
      change Φ (X 1) - (Φ.comp (Polynomial.aeval (X (0 : Fin 2)))) b = 0
      rw [hcompΦ]; simp [Φ]) : I ≤ RingHom.ker Φ.toRingHom) hq
  let φ : (MvPolynomial (Fin 2) K ⧸ I) →ₐ[K] AdjoinRoot p := Ideal.Quotient.liftₐ I Φ hIΦ
  have hφ_mk : ∀ q : MvPolynomial (Fin 2) K, φ (Ideal.Quotient.mk I q) = Φ q := fun _ ↦ rfl
  have hcompQ : (Ideal.Quotient.mkₐ K I).comp (Polynomial.aeval (X (0 : Fin 2))) =
      Polynomial.aeval (Ideal.Quotient.mk I (X 0)) := by apply Polynomial.algHom_ext; simp
  have hpI : Polynomial.aeval (Ideal.Quotient.mk I (X (0 : Fin 2))) p = 0 := by
    rw [← hcompQ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert _ _)
  let ψ : AdjoinRoot p →ₐ[K] (MvPolynomial (Fin 2) K ⧸ I) :=
    AdjoinRoot.liftAlgHom p (Algebra.ofId K _) (Ideal.Quotient.mk I (X 0))
      (by simpa [Polynomial.aeval_def] using hpI)
  have hX1 : Ideal.Quotient.mk I (X 1) = Polynomial.aeval (Ideal.Quotient.mk I (X 0)) b := by
    have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp) :
      X 1 - Polynomial.aeval (X (0 : Fin 2)) b ∈ I)
    rw [map_sub, sub_eq_zero] at h0
    simpa only [← hcompQ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] using h0
  refine AlgEquiv.ofAlgHom φ ψ (by
    apply AdjoinRoot.algHom_ext
    change φ (ψ r) = r
    rw [show ψ r = Ideal.Quotient.mk I (X 0) from AdjoinRoot.liftAlgHom_root _ _ _ _, hφ_mk]
    simp [Φ, r]) ?_
  apply Ideal.Quotient.algHom_ext; ext i; fin_cases i
  · change ψ (φ (Ideal.Quotient.mk I (X 0))) = Ideal.Quotient.mk I (X 0)
    rw [hφ_mk, show Φ (X 0) = r by simp [Φ, r]]
    exact AdjoinRoot.liftAlgHom_root _ _ _ _
  · have hcompψ : ψ.comp (Polynomial.aeval r) =
        Polynomial.aeval (Ideal.Quotient.mk I (X (0 : Fin 2))) := by
      apply Polynomial.algHom_ext; simp [ψ, r]
    change ψ (φ (Ideal.Quotient.mk I (X 1))) = Ideal.Quotient.mk I (X 1)
    rw [hφ_mk, show Φ (X 1) = Polynomial.aeval r b by simp [Φ], hX1]
    exact AlgHom.congr_fun hcompψ b

private def fin1QuotientEquiv {K : Type*} [Field K] (p : Polynomial K) :
    let I : Ideal (MvPolynomial (Fin 1) K) := Ideal.span {Polynomial.aeval (X (0 : Fin 1)) p}
    (MvPolynomial (Fin 1) K ⧸ I) ≃ₐ[K] AdjoinRoot p := by
  intro I
  let r := AdjoinRoot.root p
  let Φ : MvPolynomial (Fin 1) K →ₐ[K] AdjoinRoot p := aeval ![r]
  have hcompΦ : Φ.comp (Polynomial.aeval (X (0 : Fin 1))) = Polynomial.aeval r := by
    apply Polynomial.algHom_ext; simp [Φ]
  have hIΦ : ∀ q ∈ I, Φ q = 0 := fun q hq ↦ (Ideal.span_le.mpr (by
    rintro g rfl
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    change (Φ.comp (Polynomial.aeval (X (0 : Fin 1)))) p = 0
    rw [hcompΦ, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]) : I ≤ RingHom.ker Φ.toRingHom) hq
  let φ : (MvPolynomial (Fin 1) K ⧸ I) →ₐ[K] AdjoinRoot p := Ideal.Quotient.liftₐ I Φ hIΦ
  have hφ_mk : ∀ q : MvPolynomial (Fin 1) K, φ (Ideal.Quotient.mk I q) = Φ q := fun _ ↦ rfl
  have hcompQ : (Ideal.Quotient.mkₐ K I).comp (Polynomial.aeval (X (0 : Fin 1))) =
      Polynomial.aeval (Ideal.Quotient.mk I (X 0)) := by apply Polynomial.algHom_ext; simp
  have hpI : Polynomial.aeval (Ideal.Quotient.mk I (X (0 : Fin 1))) p = 0 := by
    rw [← hcompQ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  let ψ : AdjoinRoot p →ₐ[K] (MvPolynomial (Fin 1) K ⧸ I) :=
    AdjoinRoot.liftAlgHom p (Algebra.ofId K _) (Ideal.Quotient.mk I (X 0))
      (by simpa [Polynomial.aeval_def] using hpI)
  refine AlgEquiv.ofAlgHom φ ψ (by
    apply AdjoinRoot.algHom_ext
    change φ (ψ r) = r
    rw [show ψ r = Ideal.Quotient.mk I (X 0) from AdjoinRoot.liftAlgHom_root _ _ _ _, hφ_mk]
    simp [Φ, r]) ?_
  apply Ideal.Quotient.algHom_ext; ext i; fin_cases i
  change ψ (φ (Ideal.Quotient.mk I (X 0))) = Ideal.Quotient.mk I (X 0)
  rw [hφ_mk, show Φ (X 0) = r by simp [Φ, r]]
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

/-- **Non-radical real-and-complex witness over `ℚ[X₀, X₁]`**:
`I = (X₀ ^ 2 * (X₀ ^ 2 + 1), X₁ - (X₀ + 1))` is a non-radical `4`-dimensional ideal with complex
zero locus `{![0, 1], ![I, I + 1], ![-I, -I + 1]}` (`3` points) and real zero locus `{![0, 1]}`
(`1` double point), simultaneously verifying the rank formula, signature formula, negative-weight
signature, and separating-form trace-rank certificate. -/
theorem rat_fin2_nonRadical_rank_signature_witness :
    let I : Ideal (MvPolynomial (Fin 2) ℚ) :=
      Ideal.span {X 0 ^ 2 * (X 0 ^ 2 + 1), X 1 - (X 0 + 1)}
    let _ : FiniteDimensional ℚ (MvPolynomial (Fin 2) ℚ ⧸ I) := by
      let p : Polynomial ℚ := Polynomial.X ^ 2 * (Polynomial.X ^ 2 + 1)
      have hp : p ≠ 0 := by
        have hdeg : p.natDegree = 4 := by dsimp only [p]; compute_degree!
        exact Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < p.natDegree)
      have hI : I = Ideal.span {Polynomial.aeval (X (0 : Fin 2)) p,
          X 1 - Polynomial.aeval (X 0) (Polynomial.X + 1 : Polynomial ℚ)} := by simp [I, p]
      have _ : FiniteDimensional ℚ (AdjoinRoot p) := (AdjoinRoot.powerBasis hp).finite
      exact Module.Finite.equiv
        (((Ideal.quotientEquivAlgOfEq ℚ hI).trans
          (fin2TriangularEquiv p (Polynomial.X + 1))).symm.toLinearEquiv)
    ¬ I.IsRadical ∧
      Module.finrank ℚ (MvPolynomial (Fin 2) ℚ ⧸ I) = 4 ∧
      zeroLocus ℂ I = {![(0 : ℂ), 1], ![Complex.I, Complex.I + 1], ![-Complex.I, -Complex.I + 1]} ∧
      zeroLocus ℝ I = {![(0 : ℝ), 1]} ∧
      Module.finrank ℚ (LinearMap.range (Algebra.traceForm ℚ (MvPolynomial (Fin 2) ℚ ⧸ I))) = 3 ∧
      QuadraticForm.signature (Algebra.traceQuadForm ℚ (MvPolynomial (Fin 2) ℚ ⧸ I)) = 1 ∧
      Module.finrank ℚ (LinearMap.range
        (Algebra.weightedTraceBilin ℚ (MvPolynomial (Fin 2) ℚ ⧸ I) (Ideal.Quotient.mk I (X 0)))) =
        2 ∧
      QuadraticForm.signature
        (Algebra.weightedTraceQuadForm ℚ (MvPolynomial (Fin 2) ℚ ⧸ I) (Ideal.Quotient.mk I (X 0))) =
        0 ∧
      QuadraticForm.signature
        (Algebra.weightedTraceQuadForm ℚ (MvPolynomial (Fin 2) ℚ ⧸ I)
          (Ideal.Quotient.mk I (-X 1))) = -1 ∧
      (rurSquarefreePart I (X 0)).natDegree = 3 := by
  classical
  intro I hfd
  let p : Polynomial ℚ := Polynomial.X ^ 2 * (Polynomial.X ^ 2 + 1)
  have hpdeg : p.natDegree = 4 := by dsimp only [p]; compute_degree!
  have hp : p ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < p.natDegree)
  have hI : I = Ideal.span {Polynomial.aeval (X (0 : Fin 2)) p,
      X 1 - Polynomial.aeval (X 0) (Polynomial.X + 1 : Polynomial ℚ)} := by simp [I, p]
  let e : (MvPolynomial (Fin 2) ℚ ⧸ I) ≃ₐ[ℚ] AdjoinRoot p :=
    (Ideal.quotientEquivAlgOfEq ℚ hI).trans (fin2TriangularEquiv p (Polynomial.X + 1))
  have hfin : Module.finrank ℚ (MvPolynomial (Fin 2) ℚ ⧸ I) = 4 := by
    rw [e.toLinearEquiv.finrank_eq, (AdjoinRoot.powerBasis hp).finrank,
      AdjoinRoot.powerBasis_dim, hpdeg]
  have hnotrad : ¬ I.IsRadical := by
    intro hrad
    have hsq_mem : (X (0 : Fin 2) * (X 0 ^ 2 + 1)) ^ 2 ∈ I := by
      have hgen : X (0 : Fin 2) ^ 2 * (X 0 ^ 2 + 1) ∈ I := Ideal.subset_span (Set.mem_insert _ _)
      have hmul := I.mul_mem_right (X (0 : Fin 2) ^ 2 + 1) hgen
      convert hmul using 1
      ring
    have hmem : X (0 : Fin 2) * (X 0 ^ 2 + 1) ∈ I := hrad ⟨2, hsq_mem⟩
    have h0 : Ideal.Quotient.mk I (X (0 : Fin 2) * (X 0 ^ 2 + 1)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    have he0 : e (Ideal.Quotient.mk I (X (0 : Fin 2) * (X 0 ^ 2 + 1))) = 0 := by rw [h0, map_zero]
    have he_eq : e (Ideal.Quotient.mk I (X (0 : Fin 2) * (X 0 ^ 2 + 1))) =
        AdjoinRoot.mk p (Polynomial.X * (Polynomial.X ^ 2 + 1)) := by
      simp only [e, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk, fin2TriangularEquiv]
      let v : Fin 2 → AdjoinRoot p :=
        ![AdjoinRoot.root p, Polynomial.aeval (AdjoinRoot.root p) (Polynomial.X + 1 : Polynomial ℚ)]
      change aeval v (X (0 : Fin 2) * (X 0 ^ 2 + 1)) = _
      simp only [map_mul, map_add, map_pow, map_one, aeval_X, AdjoinRoot.mk_X]
      simp only [v, Matrix.cons_val_zero]
    rw [he_eq] at he0
    have hdvd : p ∣ Polynomial.X * (Polynomial.X ^ 2 + 1) := AdjoinRoot.mk_eq_zero.mp he0
    have hqne : (Polynomial.X * (Polynomial.X ^ 2 + 1) : Polynomial ℚ) ≠ 0 := by
      have hqd : (Polynomial.X * (Polynomial.X ^ 2 + 1) : Polynomial ℚ).natDegree = 3 := by
        compute_degree!
      exact Polynomial.ne_zero_of_natDegree_gt
        (by omega : 0 < (Polynomial.X * (Polynomial.X ^ 2 + 1) : Polynomial ℚ).natDegree)
    have hle := Polynomial.natDegree_le_of_dvd hdvd hqne
    have hqd : (Polynomial.X * (Polynomial.X ^ 2 + 1) : Polynomial ℚ).natDegree = 3 := by
      compute_degree!
    omega
  have hZC : zeroLocus ℂ I =
      {![(0 : ℂ), 1], ![Complex.I, Complex.I + 1], ![-Complex.I, -Complex.I + 1]} := by
    ext x
    simp only [I, zeroLocus_span, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq, map_mul, map_pow, map_add, map_sub, aeval_X, map_one,
      mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
    constructor
    · rintro ⟨h0 | hI2, hx1⟩
      · left; ext i; fin_cases i <;> simp [h0, hx1]
      · have hfac : (x 0 - Complex.I) * (x 0 + Complex.I) = 0 := by
          linear_combination hI2 - Complex.I_sq
        rcases mul_eq_zero.mp hfac with hm | hp'
        · have hx0 : x 0 = Complex.I := sub_eq_zero.mp hm
          right; left; ext i; fin_cases i <;> simp [hx0, hx1]
        · have hx0 : x 0 = -Complex.I := eq_neg_of_add_eq_zero_left hp'
          right; right; ext i; fin_cases i <;> simp [hx0, hx1]
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, by simp⟩
      · exact ⟨Or.inr (by simp [Complex.I_sq]), by simp⟩
      · exact ⟨Or.inr (by simp [Complex.I_sq]), by simp⟩
  have hZR : zeroLocus ℝ I = {![(0 : ℝ), 1]} := by
    ext x
    simp only [I, zeroLocus_span, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      Set.mem_insert_iff, forall_eq_or_imp, forall_eq, map_mul, map_pow, map_add, map_sub,
      aeval_X, map_one, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
    constructor
    · rintro ⟨h0 | hpos, hx1⟩
      · ext i; fin_cases i <;> simp [h0, hx1]
      · exfalso; nlinarith [sq_nonneg (x 0)]
    · rintro rfl; exact ⟨Or.inl rfl, by simp⟩
  have hsetC : (finite_zeroLocus_of_finiteDimensional (K := ℂ) I).toFinset =
      {![(0 : ℂ), 1], ![Complex.I, Complex.I + 1], ![-Complex.I, -Complex.I + 1]} := by
    ext x; simp [hZC]
  have hsetR : (finite_zeroLocus_of_finiteDimensional (K := ℝ) I).toFinset = {![(0 : ℝ), 1]} := by
    ext x; simp [hZR]
  have hne01 : (![(0 : ℂ), 1] : Fin 2 → ℂ) ≠ ![Complex.I, Complex.I + 1] := fun h ↦ by
    have h0 := congrFun h 0
    simp only [Matrix.cons_val_zero] at h0
    exact Complex.I_ne_zero h0.symm
  have hne02 : (![(0 : ℂ), 1] : Fin 2 → ℂ) ≠ ![-Complex.I, -Complex.I + 1] := fun h ↦ by
    have h0 := congrFun h 0
    simp only [Matrix.cons_val_zero] at h0
    exact Complex.I_ne_zero (neg_eq_zero.mp h0.symm)
  have hne12 : (![Complex.I, Complex.I + 1] : Fin 2 → ℂ) ≠ ![-Complex.I, -Complex.I + 1] :=
    fun h ↦ by
      have h0 := congrFun h 0
      simp only [Matrix.cons_val_zero] at h0
      exact Complex.I_ne_zero (by linear_combination h0 / 2)
  have hcardC : (finite_zeroLocus_of_finiteDimensional (K := ℂ) I).toFinset.card = 3 := by
    rw [hsetC, Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_pair hne12]
  have hrk1 : Module.finrank ℚ (LinearMap.range
      (Algebra.traceForm ℚ (MvPolynomial (Fin 2) ℚ ⧸ I))) = 3 := by
    rw [finrank_range_traceForm_of_charZero (Ω := ℂ) I, hcardC]
  have hsig1 : QuadraticForm.signature (Algebra.traceQuadForm ℚ (MvPolynomial (Fin 2) ℚ ⧸ I)) =
      1 := by
    rw [signature_traceQuadForm_real Rat.cast_strictMono I, hsetR, Finset.card_singleton]
    rfl
  have hrkX0 : Module.finrank ℚ (LinearMap.range
      (Algebra.weightedTraceBilin ℚ (MvPolynomial (Fin 2) ℚ ⧸ I)
        (Ideal.Quotient.mk I (X 0)))) = 2 := by
    rw [finrank_range_weightedTraceBilin_of_charZero (Ω := ℂ) I (X 0), hsetC]
    have hf : ({![(0 : ℂ), 1], ![Complex.I, Complex.I + 1], ![-Complex.I, -Complex.I + 1]} :
        Finset (Fin 2 → ℂ)).filter
        (fun z ↦ eval z ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ).map (algebraMap ℚ ℂ)) ≠ 0) =
        {![Complex.I, Complex.I + 1], ![-Complex.I, -Complex.I + 1]} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, map_X, eval_X]
      constructor
      · rintro ⟨rfl | rfl | rfl, hne⟩
        · simp at hne
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), by simp [Complex.I_ne_zero]⟩
        · exact ⟨Or.inr (Or.inr rfl), by simp [Complex.I_ne_zero]⟩
    rw [hf, Finset.card_pair hne12]
  have hsigX0 : QuadraticForm.signature
      (Algebra.weightedTraceQuadForm ℚ (MvPolynomial (Fin 2) ℚ ⧸ I)
        (Ideal.Quotient.mk I (X 0))) = 0 := by
    rw [signature_weightedTraceQuadForm_real Rat.cast_strictMono I (X 0), hsetR]
    simp [Finset.filter_singleton]
  have hsigNegX1 : QuadraticForm.signature
      (Algebra.weightedTraceQuadForm ℚ (MvPolynomial (Fin 2) ℚ ⧸ I)
        (Ideal.Quotient.mk I (-X 1))) = -1 := by
    rw [signature_weightedTraceQuadForm_real Rat.cast_strictMono I (-X 1), hsetR]
    simp [Finset.filter_singleton]
  have hsepX0 : Set.InjOn (fun z : Fin 2 → ℂ ↦ eval z ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ).map
      (algebraMap ℚ ℂ))) (zeroLocus ℂ I) := by
    intro z₁ hz₁ z₂ hz₂ heq
    rw [hZC, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hz₁ hz₂
    simp only [map_X, eval_X] at heq
    rcases hz₁ with rfl | rfl | rfl <;> rcases hz₂ with rfl | rfl | rfl <;>
      simp only [Matrix.cons_val_zero] at heq ⊢
    · exact absurd heq.symm Complex.I_ne_zero
    · exact absurd (neg_eq_zero.mp heq.symm) Complex.I_ne_zero
    · exact absurd heq Complex.I_ne_zero
    · exact absurd (by linear_combination heq / 2 : Complex.I = 0) Complex.I_ne_zero
    · exact absurd (neg_eq_zero.mp heq) Complex.I_ne_zero
    · exact absurd (by linear_combination -heq / 2 : Complex.I = 0) Complex.I_ne_zero
  have hdegX0 : (rurSquarefreePart I (X 0)).natDegree = 3 := by
    rw [(injOn_eval_zeroLocus_iff_natDegree_rurSquarefreePart_eq_finrank_range_traceForm
      (Ω := ℂ) I (X 0)).mp hsepX0, hrk1]
  exact ⟨hnotrad, hfin, hZC, hZR, hrk1, hsig1, hrkX0, hsigX0, hsigNegX1, hdegX0⟩

/-- **Characteristic-`2` sharpness witness**: in `(ZMod 2)[X₀]` with `I = (X₀ ^ 2)`, the quotient
has dimension `2` and `1` geometric point over `AlgebraicClosure (ZMod 2)` of multiplicity `2`,
while `Algebra.traceForm` has rank `0`, confirming sharpness of `[CharZero K]` in
`MvPolynomial.finrank_range_traceForm_of_charZero`. -/
theorem zmod_two_fin1_sq_traceForm_rank_zero_witness :
    let I : Ideal (MvPolynomial (Fin 1) (ZMod 2)) := Ideal.span {X 0 ^ 2}
    let _ : FiniteDimensional (ZMod 2) (MvPolynomial (Fin 1) (ZMod 2) ⧸ I) := by
      have hI : I = Ideal.span {(Polynomial.aeval (X (0 : Fin 1))
          (Polynomial.X ^ 2 : Polynomial (ZMod 2)))} := by simp [I]
      have _ : FiniteDimensional (ZMod 2) (AdjoinRoot (Polynomial.X ^ 2 : Polynomial (ZMod 2))) :=
        (AdjoinRoot.powerBasis (pow_ne_zero 2 Polynomial.X_ne_zero)).finite
      exact Module.Finite.equiv
        (((Ideal.quotientEquivAlgOfEq (ZMod 2) hI).trans
          (fin1QuotientEquiv _)).symm.toLinearEquiv)
    Module.finrank (ZMod 2) (MvPolynomial (Fin 1) (ZMod 2) ⧸ I) = 2 ∧
      (finite_zeroLocus_of_finiteDimensional (K := AlgebraicClosure (ZMod 2)) I).toFinset.card = 1 ∧
      pointMultiplicity
          (I.map (MvPolynomial.map (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))))) 0 = 2 ∧
      Module.finrank (ZMod 2) (LinearMap.range
        (Algebra.traceForm (ZMod 2) (MvPolynomial (Fin 1) (ZMod 2) ⧸ I))) = 0 := by
  classical
  intro I hfd
  let Ω := AlgebraicClosure (ZMod 2)
  let p : Polynomial (ZMod 2) := Polynomial.X ^ 2
  have hp : p ≠ 0 := pow_ne_zero 2 Polynomial.X_ne_zero
  have hI : I = Ideal.span {Polynomial.aeval (X (0 : Fin 1)) p} := by simp [I, p]
  let e : (MvPolynomial (Fin 1) (ZMod 2) ⧸ I) ≃ₐ[ZMod 2] AdjoinRoot p :=
    (Ideal.quotientEquivAlgOfEq (ZMod 2) hI).trans (fin1QuotientEquiv p)
  have hfin : Module.finrank (ZMod 2) (MvPolynomial (Fin 1) (ZMod 2) ⧸ I) = 2 := by
    rw [e.toLinearEquiv.finrank_eq, (AdjoinRoot.powerBasis hp).finrank,
      AdjoinRoot.powerBasis_dim, Polynomial.natDegree_X_pow]
  have hZ : zeroLocus Ω I = {0} := by
    ext x
    simp only [I, zeroLocus_span, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq,
      map_pow, aeval_X, sq_eq_zero_iff]
    exact ⟨fun hx ↦ funext fun i ↦ by fin_cases i; exact hx, fun hx ↦ by subst hx; rfl⟩
  have hset : (finite_zeroLocus_of_finiteDimensional (K := Ω) I).toFinset = {0} := by
    ext x; simp [hZ]
  have hcard : (finite_zeroLocus_of_finiteDimensional (K := Ω) I).toFinset.card = 1 := by
    rw [hset, Finset.card_singleton]
  have hmult : pointMultiplicity (I.map (MvPolynomial.map (algebraMap (ZMod 2) Ω))) 0 = 2 := by
    have _ : FiniteDimensional Ω
        (MvPolynomial (Fin 1) Ω ⧸ I.map (MvPolynomial.map (algebraMap (ZMod 2) Ω))) :=
      finiteDimensional_quotient_map_algebraMap I
    have hsum := sum_pointMultiplicity_eq_finrank (I.map (MvPolynomial.map (algebraMap (ZMod 2) Ω)))
    rw [finrank_quotient_map_algebraMap, hfin] at hsum
    have hsetΩ : (finite_zeroLocus_of_finiteDimensional (K := Ω)
        (I.map (MvPolynomial.map (algebraMap (ZMod 2) Ω)))).toFinset = {0} := by
      ext x; simp [hZ]
    rw [hsetΩ, Finset.sum_singleton] at hsum
    exact hsum
  have h2zero : (2 : Ω) = 0 := by
    have h2z : (2 : ZMod 2) = 0 := by decide
    rw [← map_ofNat (algebraMap (ZMod 2) Ω) 2, h2z, map_zero]
  have hrk : Module.finrank (ZMod 2) (LinearMap.range
      (Algebra.traceForm (ZMod 2) (MvPolynomial (Fin 1) (ZMod 2) ⧸ I))) = 0 := by
    have h1 : Algebra.traceForm (ZMod 2) (MvPolynomial (Fin 1) (ZMod 2) ⧸ I) =
        Algebra.weightedTraceBilin (ZMod 2) (MvPolynomial (Fin 1) (ZMod 2) ⧸ I)
          (Ideal.Quotient.mk I 1) := by
      rw [map_one, Algebra.weightedTraceBilin_one]
    rw [h1, finrank_range_weightedTraceBilin (Ω := Ω) I 1, hset]
    simp [hmult, h2zero]
  exact ⟨hfin, hcard, hmult, hrk⟩

end Witnesses

end MvPolynomial

end
