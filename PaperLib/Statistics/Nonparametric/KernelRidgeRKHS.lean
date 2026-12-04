module

public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import PaperLib.Analysis.PositiveDefinite.MercerExpansion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Kernel Ridge Regression and Reproducing Kernel Hilbert Spaces

This module develops a unified statistical foundation for kernel methods and reproducing kernel
Hilbert spaces (RKHSs) over `ℝ`, built directly on Mathlib's `RKHS` and `Matrix.PosSemidef`
interfaces together with the positive-definite kernel, Mercer spectral expansion, and radial
basis function libraries. All proofs use only the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Statistics.IsPosDefKernel`: real positive-definite (positive-semidefinite) kernels, with
  `Statistics.isPosDefKernel_def`, `Statistics.isPosDefKernel_iff_posSemidef`, and the finite
  quadratic-form characterization `Statistics.isPosDefKernel_iff`.
- `Statistics.ReproducingKernelHilbertSpace`: predicate asserting that a real scalar `RKHS` has
  reproducing kernel `K`, together with reproducing evaluation `Statistics.rkhs_eval_eq_inner`,
  kernel-section inner products `Statistics.ReproducingKernelHilbertSpace.inner_kerFun`, and
  the Cauchy–Schwarz evaluation bound `Statistics.ReproducingKernelHilbertSpace.abs_apply_le`.
- `Statistics.aronszajn_rkhs_existsUnique`: Moore–Aronszajn existence and canonical isometric
  uniqueness of the RKHS associated with any positive-definite kernel.
- `Statistics.kimeldorfWahba_representer`: Kimeldorf–Wahba generalized representer theorem for
  strictly monotone norm-regularized empirical objectives.
- `Statistics.kernelRidge_unique_minimizer`: positive definiteness and invertibility of the
  regularized Gram matrix $G + n\lambda I_n$, together with the closed-form unique global
  minimizer of kernel ridge regression.
- `Statistics.mercer_expansion_trace`: Mercer's spectral expansion, absolute and uniform
  convergence on $X \times X$, and the trace identity $\sum_{k=0}^\infty \lambda_k =
  \int_X K(x, x)\,d\mu(x)$ on compact metric spaces.
- `Statistics.gaussianRBFKernel`, `Statistics.gaussianKernel_strictPosDef_witness`, and
  `Statistics.sharpness_neg_const_not_isPosDefKernel`: Gaussian radial basis function kernel,
  strict positive definiteness of distinct-node Gram matrices, infinite-dimensionality of the
  Gaussian RKHS, Bochner–Fourier representation of Gaussian quadratic forms, and a negative
  sharpness counterexample.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory Topology
open scoped InnerProductSpace Matrix

namespace Statistics

/-! ### 1. Positive-Definite Kernels -/

/-- A real-valued kernel $K : X \times X \to \mathbb{R}$ is positive definite (positive
semidefinite) if it is positive semidefinite as a kernel matrix `Matrix.PosSemidef K`. -/
def IsPosDefKernel {X : Type*} (K : X → X → ℝ) : Prop :=
  Matrix.PosSemidef K

/-- Definitional unfolding of `Statistics.IsPosDefKernel`. -/
theorem isPosDefKernel_def {X : Type*} (K : X → X → ℝ) :
    IsPosDefKernel K ↔ Matrix.PosSemidef K :=
  Iff.rfl

/-- Bridge between `Statistics.IsPosDefKernel` and `Matrix.PosSemidef`. -/
@[simp]
theorem isPosDefKernel_iff_posSemidef {X : Type*} {K : X → X → ℝ} :
    IsPosDefKernel K ↔ Matrix.PosSemidef K :=
  Iff.rfl

/-- A positive-definite real kernel is symmetric. -/
theorem IsPosDefKernel.symm {X : Type*} {K : X → X → ℝ} (hK : IsPosDefKernel K) (x y : X) :
    K x y = K y x := by
  simpa using hK.isHermitian.apply y x

/-- A positive-definite real kernel is nonnegative on the diagonal. -/
theorem IsPosDefKernel.diag_nonneg {X : Type*} {K : X → X → ℝ} (hK : IsPosDefKernel K) (x : X) :
    0 ≤ K x x :=
  Matrix.PosSemidef.diag_nonneg hK

/-- Every finite sample Gram matrix of a positive-definite kernel is positive semidefinite. -/
theorem IsPosDefKernel.gram_posSemidef {X : Type*} {K : X → X → ℝ} (hK : IsPosDefKernel K)
    {m : ℕ} (x : Fin m → X) :
    (Matrix.of fun i j ↦ K (x i) (x j)).PosSemidef := by
  simpa [Matrix.submatrix] using hK.submatrix x

/-- Characterization of `Statistics.IsPosDefKernel` by symmetry and nonnegativity of all finite
quadratic forms $\sum_{i,j} c_i c_j K(x_i, x_j) \ge 0$. -/
theorem isPosDefKernel_iff {X : Type*} {K : X → X → ℝ} :
    IsPosDefKernel K ↔
      (∀ x y, K x y = K y x) ∧
        ∀ (m : ℕ) (x : Fin m → X) (c : Fin m → ℝ),
          0 ≤ ∑ i, ∑ j, c i * c j * K (x i) (x j) := by
  classical
  constructor
  · intro hK
    refine ⟨hK.symm, fun m x c ↦ ?_⟩
    have hG := (hK.gram_posSemidef x).dotProduct_mulVec_nonneg c
    have hEq : star c ⬝ᵥ (Matrix.of fun i j ↦ K (x i) (x j)) *ᵥ c =
        ∑ i, ∑ j, c i * c j * K (x i) (x j) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Matrix.of_apply,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rwa [hEq] at hG
  · rintro ⟨hsymm, hquad⟩
    rw [isPosDefKernel_iff_posSemidef]
    refine ⟨Matrix.ext fun a b ↦ hsymm b a, fun w ↦ ?_⟩
    let e : Fin w.support.card ≃ w.support := w.support.equivFin.symm
    let x : Fin w.support.card → X := fun i ↦ (e i).1
    let c : Fin w.support.card → ℝ := fun i ↦ w (x i)
    have hsum : (∑ i, ∑ j, c i * c j * K (x i) (x j)) =
        w.sum fun a wa ↦ w.sum fun b wb ↦ star wa * K a b * wb := by
      simp only [Finsupp.sum, ← Finset.sum_coe_sort w.support]
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [c, x]
      rw [star_trivial]
      ring
    exact (hquad w.support.card x c).trans_eq hsum

/-! ### 2. Reproducing Kernel Hilbert Spaces -/

/-- A real Hilbert space `H` carrying an `RKHS ℝ H X ℝ` structure is a reproducing kernel Hilbert
space for a scalar kernel $K : X \times X \to \mathbb{R}$ when its scalar reproducing kernel
satisfies `RKHS.kernel H x y 1 = K x y` for all `x, y : X`. -/
def ReproducingKernelHilbertSpace {X : Type*} (K : X → X → ℝ) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] : Prop :=
  ∀ x y, RKHS.kernel H x y 1 = K x y

/-- Definitional unfolding of `Statistics.ReproducingKernelHilbertSpace`. -/
theorem reproducingKernelHilbertSpace_def {X : Type*} (K : X → X → ℝ) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] :
    ReproducingKernelHilbertSpace K H ↔ ∀ x y, RKHS.kernel H x y 1 = K x y :=
  Iff.rfl

/-- Characterization of `Statistics.ReproducingKernelHilbertSpace` via `RKHS.kernel`. -/
@[simp]
theorem reproducingKernelHilbertSpace_iff {X : Type*} {K : X → X → ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] :
    ReproducingKernelHilbertSpace K H ↔ ∀ x y, RKHS.kernel H x y 1 = K x y :=
  Iff.rfl

/-- Reproducing property for a real scalar RKHS: point evaluation equals the inner product with
the reproducing kernel section `RKHS.kerFun H x 1`. -/
theorem rkhs_eval_eq_inner {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] (f : H) (x : X) :
    f x = ⟪f, RKHS.kerFun H x 1⟫_ℝ := by
  simp [RKHS.inner_kerFun]

/-- Evaluation of a reproducing kernel section `RKHS.kerFun H y 1` at `x` equals `K x y`. -/
theorem ReproducingKernelHilbertSpace.kerFun_apply {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {K : X → X → ℝ}
    (hH : ReproducingKernelHilbertSpace K H) (x y : X) :
    RKHS.kerFun H y 1 x = K x y := by
  rw [RKHS.kerFun_apply, hH x y]

/-- Inner product of reproducing kernel sections recovers the kernel `K`. -/
theorem ReproducingKernelHilbertSpace.inner_kerFun {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {K : X → X → ℝ}
    (hH : ReproducingKernelHilbertSpace K H) (x y : X) :
    ⟪RKHS.kerFun H x 1, RKHS.kerFun H y 1⟫_ℝ = K x y :=
  (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hH).2 x y

/-- Every reproducing kernel of a real RKHS is positive definite. -/
theorem ReproducingKernelHilbertSpace.isPosDefKernel {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {K : X → X → ℝ}
    (hH : ReproducingKernelHilbertSpace K H) :
    IsPosDefKernel K :=
  (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hH).1

/-- Cauchy–Schwarz pointwise evaluation bound in an RKHS:
$|f(x)| \le \sqrt{K(x, x)}\,\|f\|_H$. -/
theorem ReproducingKernelHilbertSpace.abs_apply_le {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {K : X → X → ℝ}
    (hH : ReproducingKernelHilbertSpace K H) (f : H) (x : X) :
    |f x| ≤ Real.sqrt (K x x) * ‖f‖ := by
  have hnorm : ‖RKHS.kerFun H x 1‖ = Real.sqrt (K x x) := by
    have hsq : ‖RKHS.kerFun H x 1‖ ^ 2 = K x x := by
      rw [← real_inner_self_eq_norm_sq, hH.inner_kerFun x x]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  calc
    |f x| = |⟪f, RKHS.kerFun H x 1⟫_ℝ| := by rw [rkhs_eval_eq_inner]
    _ ≤ ‖f‖ * ‖RKHS.kerFun H x 1‖ := abs_real_inner_le_norm f (RKHS.kerFun H x 1)
    _ = Real.sqrt (K x x) * ‖f‖ := by rw [hnorm, mul_comm]

/-! ### 3. Moore–Aronszajn Theorem -/

private lemma rkhs_kernel_eq_of_scalar_eq {X H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ X ℝ]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [RKHS ℝ H₂ X ℝ]
    {K : X → X → ℝ} (h₁ : ReproducingKernelHilbertSpace K H₁)
    (h₂ : ReproducingKernelHilbertSpace K H₂) :
    RKHS.kernel H₁ = RKHS.kernel H₂ := by
  ext x y
  exact (h₁ x y).trans (h₂ x y).symm

/-- **Moore–Aronszajn theorem**: every positive-definite real kernel $K : X \times X \to \mathbb{R}$
is the reproducing kernel of a real reproducing kernel Hilbert space `H`, and any two real RKHSs
with reproducing kernel `K` are related by a unique function-preserving linear isometry
equivalence `U : H₁ ≃ₗᵢ[ℝ] H₂`. -/
theorem aronszajn_rkhs_existsUnique.{u, v, w} {X : Type u} {K : X → X → ℝ}
    (hK : IsPosDefKernel K) :
    (∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : CompleteSpace H) (_ : RKHS ℝ H X ℝ),
        ReproducingKernelHilbertSpace K H) ∧
      ∀ (H₁ : Type v) (H₂ : Type w)
        [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ X ℝ]
        [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [RKHS ℝ H₂ X ℝ],
        ReproducingKernelHilbertSpace K H₁ → ReproducingKernelHilbertSpace K H₂ →
          ∃! U : H₁ ≃ₗᵢ[ℝ] H₂, ∀ f x, U f x = f x := by
  constructor
  · have hpsd : Matrix.PosSemidef K := hK
    refine ⟨hpsd.KolmogorovSpace, inferInstance, inferInstance, inferInstance, hpsd.rkhs, ?_⟩
    intro x y
    exact hpsd.rkhs_kernel_one x y
  · intro H₁ H₂ _ _ _ _ _ _ _ _ h₁ h₂
    have hker : RKHS.kernel H₁ = RKHS.kernel H₂ := rkhs_kernel_eq_of_scalar_eq h₁ h₂
    obtain ⟨U, hU⟩ := (RKHS.exists_linearIsometryEquiv_coe_eq_iff_kernel_eq (𝕜 := ℝ)).mpr hker
    refine ⟨U, hU, fun U' hU' ↦ ?_⟩
    have hclm : U'.toLinearIsometry.toContinuousLinearMap =
        U.toLinearIsometry.toContinuousLinearMap :=
      RKHS.clm_coe_eq_unique hU' hU
    exact LinearIsometryEquiv.ext fun f ↦ DFunLike.congr_fun hclm f

/-! ### 4. Kimeldorf–Wahba Generalized Representer Theorem -/

/-- **Kimeldorf–Wahba generalized representer theorem**: for any sample nodes `x : Fin n → X`,
arbitrary loss `L : (Fin n → ℝ) → ℝ`, and strictly increasing regularization penalty
`Ω : ℝ → ℝ` on $[0, \infty)$, every global minimizer of
$g \mapsto L(g(x_0), \dots, g(x_{n-1})) + \Omega(\|g\|_H)$ lies in the finite-dimensional sample
subspace `RKHS.sampleSubspace H x`, and therefore admits a finite kernel expansion
$f = \sum_{i=0}^{n-1} \alpha_i K_{x_i}$. -/
theorem kimeldorfWahba_representer {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    {n : ℕ} (x : Fin n → X) (L : (Fin n → ℝ) → ℝ) {Ω : ℝ → ℝ}
    (hΩ : StrictMonoOn Ω (Set.Ici 0)) {f : H}
    (hmin : IsMinOn (fun g : H ↦ L (fun i ↦ g (x i)) + Ω ‖g‖) Set.univ f) :
    f ∈ RKHS.sampleSubspace H x ∧ ∃ α : Fin n → ℝ, f = ∑ i, α i • RKHS.kerFun H (x i) 1 := by
  have hobj : RKHS.regObjective (H := H) L Ω x = fun g : H ↦ L (fun i ↦ g (x i)) + Ω ‖g‖ := by
    funext g
    exact RKHS.regObjective_apply L Ω x g
  have hmem : f ∈ RKHS.sampleSubspace H x :=
    RKHS.mem_sampleSubspace_of_isMinOn_regObjective hΩ (hobj.symm ▸ hmin)
  refine ⟨hmem, ?_⟩
  rw [RKHS.sampleSubspace_def] at hmem
  obtain ⟨α, hα⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hmem
  exact ⟨α, hα.symm⟩

/-! ### 5. Kernel Ridge Regression Closed Form -/

/-- **Kernel ridge regression closed form and unique global minimizer**: for $n \ge 1$,
$\lambda > 0$, sample nodes `x : Fin n → X`, responses `y : Fin n → ℝ`, and sample Gram matrix
$G_{ij} = K(x_i, x_j)$, the regularized Gram matrix $A = G + n\lambda I_n$ is strictly positive
definite and invertible, and the kernel expansion
$f^* = \sum_{i=0}^{n-1} \alpha_i K_{x_i}$ with $\alpha = A^{-1} y$ is the unique global minimizer
in `H` of the empirical ridge objective
$J(f) = \frac{1}{n} \sum_{i=0}^{n-1} (f(x_i) - y_i)^2 + \lambda \|f\|_H^2$. -/
theorem kernelRidge_unique_minimizer {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    {K : X → X → ℝ} (hH : ReproducingKernelHilbertSpace K H)
    {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    (x : Fin n → X) (y : Fin n → ℝ) :
    let G : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ K (x i) (x j)
    let A : Matrix (Fin n) (Fin n) ℝ := G + ((n : ℝ) * lam) • (1 : Matrix (Fin n) (Fin n) ℝ)
    let α : Fin n → ℝ := A⁻¹ *ᵥ y
    let fStar : H := ∑ i, α i • RKHS.kerFun H (x i) 1
    let J : H → ℝ := fun f ↦ (1 / (n : ℝ)) * ∑ i, (f (x i) - y i) ^ 2 + lam * ‖f‖ ^ 2
    A.PosDef ∧ IsUnit A ∧ IsMinOn J Set.univ fStar ∧
      ∀ f : H, IsMinOn J Set.univ f → f = fStar := by
  intro G A α fStar J
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hnlam_pos : 0 < (n : ℝ) * lam := mul_pos hn_pos hlam
  have hG_psd : G.PosSemidef := hH.isPosDefKernel.gram_posSemidef x
  have hA_pd : A.PosDef := Matrix.PosDef.posSemidef_add hG_psd (Matrix.PosDef.one.smul hnlam_pos)
  have hA_unit : IsUnit A := hA_pd.isUnit
  have hA_mul_inv : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA_unit)
  have hAα : A *ᵥ α = y := by
    dsimp only [α]
    rw [Matrix.mulVec_mulVec, hA_mul_inv, Matrix.one_mulVec]
  have hfStar_eval : ∀ i : Fin n, fStar (x i) = (G *ᵥ α) i := by
    intro i
    have heval : fStar (x i) = ∑ j, α j * RKHS.kerFun H (x j) 1 (x i) := by
      rw [rkhs_eval_eq_inner]
      simp only [fStar, sum_inner, real_inner_smul_left]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← rkhs_eval_eq_inner]
    rw [heval]
    simp only [Matrix.mulVec, dotProduct, G, Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hH.kerFun_apply, mul_comm]
  have hres : ∀ i : Fin n, fStar (x i) - y i = -((n : ℝ) * lam) * α i := by
    intro i
    have hi := congrFun hAα i
    simp only [A, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at hi
    rw [hfStar_eval i]
    linarith
  have hexcess : ∀ f : H,
      J f - J fStar = (1 / (n : ℝ)) * ∑ i, (f (x i) - fStar (x i)) ^ 2 + lam * ‖f - fStar‖ ^ 2 := by
    intro f
    let h : H := f - fStar
    have hf : f = fStar + h := by simp [h]
    have hinner : ⟪h, fStar⟫_ℝ = ∑ i, α i * h (x i) := by
      simp only [fStar, inner_sum, real_inner_smul_right]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← rkhs_eval_eq_inner]
    have hnorm_sq : ‖f‖ ^ 2 = ‖fStar‖ ^ 2 + 2 * ⟪h, fStar⟫_ℝ + ‖h‖ ^ 2 := by
      rw [hf, norm_add_sq_real, real_inner_comm]
    have hdata : ∑ i, (f (x i) - y i) ^ 2 =
        ∑ i, (fStar (x i) - y i) ^ 2 + 2 * ∑ i, (fStar (x i) - y i) * h (x i) +
          ∑ i, h (x i) ^ 2 := by
      have hterm : ∀ i : Fin n, (f (x i) - y i) ^ 2 =
          (fStar (x i) - y i) ^ 2 + 2 * ((fStar (x i) - y i) * h (x i)) + h (x i) ^ 2 := by
        intro i
        have hfx : f (x i) = fStar (x i) + h (x i) := by
          rw [hf, RKHS.coe_add, Pi.add_apply]
        rw [hfx]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcross : (1 / (n : ℝ)) * (2 * ∑ i, (fStar (x i) - y i) * h (x i)) +
        lam * (2 * ⟪h, fStar⟫_ℝ) = 0 := by
      rw [hinner]
      have hsum : ∑ i, (fStar (x i) - y i) * h (x i) =
          -((n : ℝ) * lam) * ∑ i, α i * h (x i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hres i]; ring
      rw [hsum]
      field_simp [hn_pos.ne']
      ring
    have hsub_eval : ∀ i : Fin n, h (x i) = f (x i) - fStar (x i) := fun i ↦ by
      simp [h, RKHS.coe_sub]
    dsimp only [J]
    rw [hdata, hnorm_sq]
    simp_rw [hsub_eval] at hcross ⊢
    linarith
  have hmin : IsMinOn J Set.univ fStar := by
    rw [isMinOn_univ_iff]
    intro f
    have hdiff := hexcess f
    have hnn : 0 ≤ (1 / (n : ℝ)) * ∑ i, (f (x i) - fStar (x i)) ^ 2 + lam * ‖f - fStar‖ ^ 2 := by
      positivity
    linarith
  refine ⟨hA_pd, hA_unit, hmin, fun f hf ↦ ?_⟩
  have hle : J f ≤ J fStar := (isMinOn_univ_iff.mp hf) fStar
  have hdiff := hexcess f
  have hdata_nn : 0 ≤ (1 / (n : ℝ)) * ∑ i, (f (x i) - fStar (x i)) ^ 2 := by positivity
  have hnorm_le : lam * ‖f - fStar‖ ^ 2 ≤ 0 := by linarith
  have hnorm_sq_eq : ‖f - fStar‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hnorm_le hlam) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq_eq))

/-! ### 6. Mercer's Spectral Expansion and Trace Identity -/

/-- **Mercer's theorem and trace identity**: on a compact metric space `X` equipped with a finite
open-positive Borel measure `μ`, every continuous positive-definite kernel `K : C(X × X, ℝ)`
admits nonnegative antitone summable eigenvalues `lam : ℕ → ℝ` and continuous $L^2(\mu)$-orthogonal
eigenfunctions `e : ℕ → C(X, ℝ)` of the integral operator $T_K$ (normalized to unit $L^2(\mu)$ norm
whenever `0 < lam k`, and identically zero when `lam k = 0`) such that
$\sum_{k=0}^\infty \lambda_k e_k(x) e_k(y) = K(x, y)$ converges both absolutely at every
$(x, y)$ and uniformly in `C(X × X, ℝ)`, and $\sum_{k=0}^\infty \lambda_k =
  \int_X K(x, x)\,d\mu$. -/
theorem mercer_expansion_trace {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {K : C(X × X, ℝ)} (hK : IsPosDefKernel (Function.curry K)) :
    ∃ (lam : ℕ → ℝ) (e : ℕ → C(X, ℝ)),
      (∀ k, 0 ≤ lam k) ∧
      Antitone lam ∧
      Summable lam ∧
      (∑' k, lam k = ∫ x, K (x, x) ∂μ) ∧
      (∀ k, lam k = 0 → e k = 0) ∧
      (∀ j k, j ≠ k → ∫ x, e j x * e k x ∂μ = 0) ∧
      (∀ k, 0 < lam k → ∫ x, (e k x) ^ 2 ∂μ = 1) ∧
      (∀ k x, ∫ y, K (x, y) * e k y ∂μ = lam k * e k x) ∧
      (∀ x y : X, HasSum (fun k ↦ lam k * e k x * e k y) (K (x, y))) ∧
      (∀ x y : X, Summable fun k ↦ |lam k * e k x * e k y|) ∧
      (∀ x y : X, ∑' k, lam k * e k x * e k y = K (x, y)) ∧
      Tendsto (fun N : ℕ ↦
        (⟨fun p : X × X ↦ ∑ k ∈ Finset.range N, lam k * e k p.1 * e k p.2,
          by fun_prop⟩ : C(X × X, ℝ))) atTop (𝓝 K) := by
  have hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef :=
    fun _ x ↦ hK.gram_posSemidef x
  obtain ⟨lam, e, hnn, hanti, hsum, htrace, hzero, horth, hnorm, heig, hhasSum, htend⟩ :=
    MeasureTheory.exists_mercer_expansion_tendsto_continuousMap (μ := μ) hK_psd
  have habs : ∀ x y : X, Summable fun k ↦ |lam k * e k x * e k y| := by
    intro x y
    have hdom : Summable fun k ↦
        (1 / 2 : ℝ) * (lam k * e k x * e k x + lam k * e k y * e k y) :=
      ((hhasSum x x).summable.add (hhasSum y y).summable).mul_left (1 / 2 : ℝ)
    refine Summable.of_nonneg_of_le (fun k ↦ abs_nonneg _) (fun k ↦ ?_) hdom
    have hlam_k : 0 ≤ lam k := hnn k
    have hsq : 0 ≤ (|e k x| - |e k y|) ^ 2 := sq_nonneg _
    have hamgm : |e k x| * |e k y| ≤ (1 / 2 : ℝ) * (e k x * e k x + e k y * e k y) := by
      have : |e k x| ^ 2 = e k x * e k x := by rw [sq_abs, sq]
      have : |e k y| ^ 2 = e k y * e k y := by rw [sq_abs, sq]
      nlinarith
    calc
      |lam k * e k x * e k y| = lam k * (|e k x| * |e k y|) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hlam_k, mul_assoc]
      _ ≤ lam k * ((1 / 2 : ℝ) * (e k x * e k x + e k y * e k y)) :=
        mul_le_mul_of_nonneg_left hamgm hlam_k
      _ = (1 / 2 : ℝ) * (lam k * e k x * e k x + lam k * e k y * e k y) := by ring
  exact ⟨lam, e, hnn, hanti, hsum, htrace, hzero, horth, hnorm, heig, hhasSum, habs,
    fun x y ↦ (hhasSum x y).tsum_eq, htend⟩

/-! ### 7. Gaussian RBF Kernel, Bochner–Fourier Representation, and Sharpness -/

/-- The Gaussian radial basis function (RBF) kernel with bandwidth parameter $\sigma$:
$K_\sigma(x, y) = \exp\!\bigl(-\|x - y\|^2 / (2\sigma^2)\bigr)$. -/
def gaussianRBFKernel (σ : ℝ) {E : Type*} [SeminormedAddCommGroup E] (x y : E) : ℝ :=
  Real.exp (-(‖x - y‖ ^ 2) / (2 * σ ^ 2))

/-- Definitional unfolding of `Statistics.gaussianRBFKernel`. -/
theorem gaussianRBFKernel_def (σ : ℝ) {E : Type*} [SeminormedAddCommGroup E] :
    gaussianRBFKernel σ (E := E) = fun x y ↦ Real.exp (-(‖x - y‖ ^ 2) / (2 * σ ^ 2)) := by
  rfl

/-- Evaluation formula for `Statistics.gaussianRBFKernel`. -/
@[simp]
theorem gaussianRBFKernel_apply (σ : ℝ) {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    gaussianRBFKernel σ x y = Real.exp (-(‖x - y‖ ^ 2) / (2 * σ ^ 2)) := by
  rfl

/-- Bridge expressing `Statistics.gaussianRBFKernel σ` as `RadialBasis.gaussianKernel` with rate
parameter $t = 1 / (2\sigma^2)$. -/
theorem gaussianRBFKernel_eq_radialBasis (σ : ℝ) {E : Type*} [SeminormedAddCommGroup E]
    (x y : E) :
    gaussianRBFKernel σ x y = RadialBasis.gaussianKernel (1 / (2 * σ ^ 2)) x y := by
  rw [gaussianRBFKernel_apply, RadialBasis.gaussianKernel_def]
  congr 1
  ring

private lemma gaussianRBFKernel_bochner_quadForm {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (m : ℕ) (x : Fin m → EuclideanSpace ℝ (Fin d)) (c : Fin m → ℝ) :
    ∑ i, ∑ j, c i * c j * gaussianRBFKernel σ (x i) (x j) =
      (σ ^ 2 / (2 * Real.pi)) ^ ((d : ℝ) / 2) *
        ∫ ξ : EuclideanSpace ℝ (Fin d),
          ‖∑ j, (c j : ℂ) * Complex.exp (Complex.I * ⟪x j, ξ⟫_ℝ)‖ ^ 2 *
            Real.exp (-(σ ^ 2 * ‖ξ‖ ^ 2 / 2)) := by
  let β : ℝ := σ ^ 2 / 2
  have hβ_pos : 0 < β := by positivity
  have hβc : 0 < ((β : ℂ)).re := by rw [Complex.ofReal_re]; exact hβ_pos
  let C : ℝ := (Real.pi / β) ^ ((d : ℝ) / 2)
  have hC_pos : 0 < C := by positivity
  have hpair : ∀ i j : Fin m,
      ((C * gaussianRBFKernel σ (x i) (x j) : ℝ) : ℂ) =
        ∫ ξ : EuclideanSpace ℝ (Fin d),
          Complex.exp (-(β : ℂ) * (‖ξ‖ : ℂ) ^ 2 + Complex.I * (⟪x i - x j, ξ⟫_ℝ : ℂ)) := by
    intro i j
    have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace
      (ι := Fin d) hβc Complex.I (x i - x j)
    rw [Fintype.card_fin] at h; rw [h]
    have hpow : ((Real.pi : ℂ) / (β : ℂ)) ^ ((d : ℂ) / 2) = (C : ℂ) := by
      rw [show ((Real.pi : ℂ) / (β : ℂ)) = ((Real.pi / β : ℝ) : ℂ) by push_cast; rfl,
        show ((d : ℂ) / 2) = (((d : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (by positivity)]
    have harg : Complex.I ^ 2 * (‖x i - x j‖ : ℂ) ^ 2 / (4 * (β : ℂ)) =
        ((-(‖x i - x j‖ ^ 2) / (2 * σ ^ 2) : ℝ) : ℂ) := by
      have hσ_ne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
      rw [Complex.I_sq]; dsimp only [β]; push_cast; field_simp [hσ_ne]; ring
    rw [hpow, harg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, gaussianRBFKernel_apply]
  have hterm_int : ∀ i j : Fin m,
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        (c i : ℂ) * (c j : ℂ) *
          Complex.exp (-(β : ℂ) * (‖ξ‖ : ℂ) ^ 2 + Complex.I * (⟪x i - x j, ξ⟫_ℝ : ℂ))) :=
    fun i j ↦
      (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
        hβc Complex.I (x i - x j)).const_mul _
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦
    ‖∑ j : Fin m, (c j : ℂ) * Complex.exp (Complex.I * ⟪x j, ξ⟫_ℝ)‖ ^ 2 *
      Real.exp (-(σ ^ 2 * ‖ξ‖ ^ 2 / 2))
  have hpoint : ∀ ξ : EuclideanSpace ℝ (Fin d),
      (∑ i : Fin m, ∑ j : Fin m,
        (c i : ℂ) * (c j : ℂ) *
          Complex.exp (-(β : ℂ) * (‖ξ‖ : ℂ) ^ 2 + Complex.I * (⟪x i - x j, ξ⟫_ℝ : ℂ))) =
        (g ξ : ℂ) := by
    intro ξ
    let S : ℂ := ∑ i : Fin m, (c i : ℂ) * Complex.exp (Complex.I * ⟪x i, ξ⟫_ℝ)
    have hconj : starRingEnd ℂ S =
        ∑ j : Fin m, (c j : ℂ) * Complex.exp (-(Complex.I * ⟪x j, ξ⟫_ℝ)) := by
      simp only [S, map_sum, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
      exact Finset.sum_congr rfl fun j _ ↦ by congr 2; ring
    have hexp : ∀ i j : Fin m,
        Complex.exp (-(β : ℂ) * (‖ξ‖ : ℂ) ^ 2 + Complex.I * (⟪x i - x j, ξ⟫_ℝ : ℂ)) =
          ((Real.exp (-(σ ^ 2 * ‖ξ‖ ^ 2 / 2)) : ℝ) : ℂ) * Complex.exp (Complex.I * ⟪x i, ξ⟫_ℝ) *
            Complex.exp (-(Complex.I * ⟪x j, ξ⟫_ℝ)) := fun i j ↦ by
      rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; rw [inner_sub_left]; dsimp only [β]; push_cast; ring
    calc
      ∑ i, ∑ j, (c i : ℂ) * (c j : ℂ) *
          Complex.exp (-(β : ℂ) * (‖ξ‖ : ℂ) ^ 2 + Complex.I * (⟪x i - x j, ξ⟫_ℝ : ℂ))
        = ((Real.exp (-(σ ^ 2 * ‖ξ‖ ^ 2 / 2)) : ℝ) : ℂ) * (S * starRingEnd ℂ S) := by
          rw [hconj, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hexp i j]; ring
      _ = (g ξ : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp only [g, S, Complex.ofReal_mul, Complex.ofReal_pow]; ring
  have hC_ident : C * (∑ i, ∑ j, c i * c j * gaussianRBFKernel σ (x i) (x j)) =
      ∫ ξ : EuclideanSpace ℝ (Fin d), g ξ := by
    apply Complex.ofReal_injective
    have hlhs : ((C * ∑ i, ∑ j, c i * c j * gaussianRBFKernel σ (x i) (x j) : ℝ) : ℂ) =
        ∑ i : Fin m, ∑ j : Fin m,
          (c i : ℂ) * (c j : ℂ) * ((C * gaussianRBFKernel σ (x i) (x j) : ℝ) : ℂ) := by
      push_cast; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlhs]
    calc
      ∑ i, ∑ j, (c i : ℂ) * (c j : ℂ) * ((C * gaussianRBFKernel σ (x i) (x j) : ℝ) : ℂ)
        = ∑ i, ∑ j, ∫ ξ : EuclideanSpace ℝ (Fin d),
            (c i : ℂ) * (c j : ℂ) *
              Complex.exp (-(β : ℂ) * (‖ξ‖ : ℂ) ^ 2 + Complex.I * (⟪x i - x j, ξ⟫_ℝ : ℂ)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [hpair i j, integral_const_mul]
      _ = ∫ ξ : EuclideanSpace ℝ (Fin d),
            ∑ i, ∑ j, (c i : ℂ) * (c j : ℂ) *
              Complex.exp (-(β : ℂ) * (‖ξ‖ : ℂ) ^ 2 + Complex.I * (⟪x i - x j, ξ⟫_ℝ : ℂ)) := by
          symm
          rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm_int i j]
          exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hterm_int i j
      _ = ∫ ξ : EuclideanSpace ℝ (Fin d), (g ξ : ℂ) :=
          integral_congr_ae (Filter.Eventually.of_forall hpoint)
      _ = ((∫ ξ : EuclideanSpace ℝ (Fin d), g ξ : ℝ) : ℂ) := integral_ofReal
  have hC_inv : C⁻¹ = (σ ^ 2 / (2 * Real.pi)) ^ ((d : ℝ) / 2) := by
    dsimp only [C, β]; rw [← Real.inv_rpow (by positivity)]; congr 1
    field_simp [hσ.ne', Real.pi_ne_zero]
  rw [← hC_inv, ← hC_ident, ← mul_assoc, inv_mul_cancel₀ hC_pos.ne', one_mul]

/-- **Gaussian RBF kernel witness theorem**: for $d \ge 1$ and $\sigma > 0$ on $\mathbb{R}^d$:
1. `gaussianRBFKernel σ` is positive definite (`IsPosDefKernel`).
2. Every Gram matrix on pairwise distinct nodes is strictly positive definite (`Matrix.PosDef`).
3. Any RKHS with reproducing kernel `gaussianRBFKernel σ` is infinite-dimensional
   (`¬ FiniteDimensional ℝ H`).
4. Every finite Gaussian quadratic form admits the Bochner–Fourier integral representation
   with spectral density $(\sigma^2 / (2\pi))^{d/2} \exp(-\sigma^2 \|\xi\|^2 / 2)$. -/
theorem gaussianKernel_strictPosDef_witness.{u} {d : ℕ} (hd : 1 ≤ d) {σ : ℝ} (hσ : 0 < σ) :
    IsPosDefKernel (gaussianRBFKernel σ (E := EuclideanSpace ℝ (Fin d))) ∧
      (∀ (m : ℕ) (x : Fin m → EuclideanSpace ℝ (Fin d)),
        Function.Injective x →
          (Matrix.of fun i j ↦ gaussianRBFKernel σ (x i) (x j)).PosDef) ∧
      (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [RKHS ℝ H (EuclideanSpace ℝ (Fin d)) ℝ],
        ReproducingKernelHilbertSpace (gaussianRBFKernel σ) H → ¬ FiniteDimensional ℝ H) ∧
      (∀ (m : ℕ) (x : Fin m → EuclideanSpace ℝ (Fin d)) (c : Fin m → ℝ),
        ∑ i, ∑ j, c i * c j * gaussianRBFKernel σ (x i) (x j) =
          (σ ^ 2 / (2 * Real.pi)) ^ ((d : ℝ) / 2) *
            ∫ ξ : EuclideanSpace ℝ (Fin d),
              ‖∑ j, (c j : ℂ) * Complex.exp (Complex.I * ⟪x j, ξ⟫_ℝ)‖ ^ 2 *
                Real.exp (-(σ ^ 2 * ‖ξ‖ ^ 2 / 2))) := by
  have ht : 0 < (1 / (2 * σ ^ 2) : ℝ) := by positivity
  have hcpd : Matrix.IsStrictlyCPD (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ))
      (RadialBasis.gaussianKernel (1 / (2 * σ ^ 2)) (E := EuclideanSpace ℝ (Fin d))) :=
    RadialBasis.isStrictlyCPD_bot_gaussianKernel ht
  have hcpd_rbf : Matrix.IsStrictlyCPD (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ))
      (gaussianRBFKernel σ (E := EuclideanSpace ℝ (Fin d))) := by
    have hfun : gaussianRBFKernel σ (E := EuclideanSpace ℝ (Fin d)) =
        RadialBasis.gaussianKernel (1 / (2 * σ ^ 2)) (E := EuclideanSpace ℝ (Fin d)) :=
      funext fun x ↦ funext fun y ↦ gaussianRBFKernel_eq_radialBasis σ x y
    rwa [hfun]
  have hgram_pd : ∀ (m : ℕ) (x : Fin m → EuclideanSpace ℝ (Fin d)),
      Function.Injective x →
        (Matrix.of fun i j ↦ gaussianRBFKernel σ (x i) (x j)).PosDef := by
    intro m x hx
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.ext fun i j ↦ hcpd_rbf.symm (x j) (x i), fun c hc ↦ ?_⟩
    cases m with
    | zero => exact (hc (Subsingleton.elim c 0)).elim
    | succ N =>
      have hpos := (Matrix.isStrictlyCPD_iff.mp hcpd_rbf).2 N x hx c hc fun _ _ ↦ by simp_all
      have hEq : star c ⬝ᵥ (Matrix.of fun i j ↦ gaussianRBFKernel σ (x i) (x j)) *ᵥ c =
          ∑ i, ∑ j, c i * c j * gaussianRBFKernel σ (x i) (x j) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Matrix.of_apply,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rwa [hEq]
  have hpsd : IsPosDefKernel (gaussianRBFKernel σ (E := EuclideanSpace ℝ (Fin d))) := by
    rw [isPosDefKernel_iff]
    refine ⟨hcpd_rbf.symm, fun m x c ↦ ?_⟩
    rw [gaussianRBFKernel_bochner_quadForm hσ m x c]
    exact mul_nonneg (by positivity) (integral_nonneg fun ξ ↦ by positivity)
  have hinf : ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [RKHS ℝ H (EuclideanSpace ℝ (Fin d)) ℝ],
      ReproducingKernelHilbertSpace (gaussianRBFKernel σ) H → ¬ FiniteDimensional ℝ H := by
    intro H _ _ _ _ hH hfin
    let m : ℕ := Module.finrank ℝ H + 1
    let idx0 : Fin d := ⟨0, Nat.pos_of_ne_zero (by omega)⟩
    let x : Fin m → EuclideanSpace ℝ (Fin d) :=
      fun i ↦ WithLp.toLp 2 fun _ : Fin d ↦ (i.1 : ℝ)
    have hx_inj : Function.Injective x := by
      intro i j hij
      have h0 : (i.1 : ℝ) = (j.1 : ℝ) :=
        congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp) hij) idx0
      exact Fin.ext (Nat.cast_injective h0)
    have hG_pd := hgram_pd m x hx_inj
    have hli : LinearIndependent ℝ (fun i : Fin m ↦ RKHS.kerFun H (x i) 1) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      by_contra hne
      have hc_ne : c ≠ 0 := fun h0 ↦ hne (fun i ↦ congrFun h0 i)
      have hpos : 0 < star c ⬝ᵥ (Matrix.of fun i j ↦ gaussianRBFKernel σ (x i) (x j)) *ᵥ c :=
        hG_pd.dotProduct_mulVec_pos hc_ne
      have hzero : star c ⬝ᵥ (Matrix.of fun i j ↦ gaussianRBFKernel σ (x i) (x j)) *ᵥ c = 0 := by
        have hnorm0 : ‖∑ i : Fin m, c i • RKHS.kerFun H (x i) 1‖ ^ 2 = 0 := by
          rw [hc, norm_zero, zero_pow two_ne_zero]
        rw [← real_inner_self_eq_norm_sq, sum_inner] at hnorm0
        have hsum_eq : (∑ i : Fin m, ⟪c i • RKHS.kerFun H (x i) 1,
            ∑ j : Fin m, c j • RKHS.kerFun H (x j) 1⟫_ℝ) =
            star c ⬝ᵥ (Matrix.of fun i j ↦ gaussianRBFKernel σ (x i) (x j)) *ᵥ c := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Matrix.of_apply,
            inner_sum, real_inner_smul_left, real_inner_smul_right, hH.inner_kerFun,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rwa [hsum_eq] at hnorm0
      linarith
    have hcard : Fintype.card (Fin m) ≤ Module.finrank ℝ H := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, m] at hcard
    omega
  exact ⟨hpsd, hgram_pd, hinf, gaussianRBFKernel_bochner_quadForm hσ⟩

/-- **Sharpness counterexample**: the constant kernel $K(x, y) = -1$ on any nonempty domain $X$
is not positive definite. -/
theorem sharpness_neg_const_not_isPosDefKernel {X : Type*} [Nonempty X] :
    ¬ IsPosDefKernel (fun _ _ : X ↦ (-1 : ℝ)) := by
  intro hK
  have h := hK.diag_nonneg (Classical.arbitrary X)
  linarith

end Statistics

end

end
