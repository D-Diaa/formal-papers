module

public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Analysis.Spectral.CanonicalSystem.SymplecticProjection
public import PaperLib.Analysis.Spectral.CanonicalSystem.TransferMatrix

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Global Picard–Volterra Monodromy, Lagrange–Green Identity, and Constant Witnesses

Forward Picard–Volterra monodromy theory for two-dimensional canonical differential systems
$J u'(x) = -z H(x) u(x)$ on compact intervals $[a, b] \subset \mathbb{R}$, proved unconditionally
under standard Lean axioms.

## Main definitions

* `PaperLib.CanonicalSystem.IsCanonicalHamiltonianOn`: locally integrable, positive semidefinite
  real $2 \times 2$ canonical Hamiltonians on `[a, b]`.
* `PaperLib.CanonicalSystem.IsTraceNormalizedOn`: trace-normalization predicate
  $\mathrm{tr}\, H(t) = 1$ almost everywhere on `[a, b]`.
* `PaperLib.CanonicalSystem.picardVolterraTerm`: real Picard–Volterra iterates $P_n(t)$.
* `PaperLib.CanonicalSystem.transferMatrix`: entire global transfer matrix $M(a, t; z)$.

## Main results

* `PaperLib.CanonicalSystem.isCanonicalHamiltonianOn_iff_trace`: equivalence between local
  norm-integrability and trace-integrability for positive semidefinite Hamiltonians.
* `PaperLib.CanonicalSystem.norm_picardVolterraTerm_le`: factorial upper bounds on the real
  Picard–Volterra iterates.
* `PaperLib.CanonicalSystem.differentiable_transferMatrix`,
  `PaperLib.CanonicalSystem.transferMatrix_eq_one_add_intervalIntegral`,
  `PaperLib.CanonicalSystem.ae_symplecticJ_mul_deriv_transferMatrix`: entireness, Volterra
  integral representation, and almost everywhere canonical differential equation.
* `PaperLib.CanonicalSystem.eq_transferMatrix_mulVec`,
  `PaperLib.CanonicalSystem.transferMatrix_unique`,
  `PaperLib.CanonicalSystem.transferMatrix_cocycle`: $L^1$-Carathéodory uniqueness and the
  cocycle identity.
* `PaperLib.CanonicalSystem.det_transferMatrix`,
  `PaperLib.CanonicalSystem.lagrangeGreen_transferMatrix`,
  `PaperLib.CanonicalSystem.isTransferMatrixFun_transferMatrix`: symplectic $\mathrm{SL}(2)$
  conservation, exact Lagrange–Green identity, and transfer-matrix $J$-positivity.
* `PaperLib.CanonicalSystem.picardVolterraTerm_const`,
  `PaperLib.CanonicalSystem.transferMatrix_const_one_eq`: closed-form Picard–Volterra iterates
  for constant Hamiltonians and trigonometric formula for $H \equiv I_2$.

## References

* L. de Branges, *Hilbert Spaces of Entire Functions*, Prentice–Hall, Englewood Cliffs, NJ, 1968.
* C. Remling, *Spectral Theory of Canonical Systems*, De Gruyter Studies in Mathematics 70,
  De Gruyter, Berlin, 2018.
-/

public section

open Filter Matrix MeasureTheory Set Topology
open scoped ComplexOrder Matrix.Norms.L2Operator NNReal UpperHalfPlane

open CanonicalSystem

namespace PaperLib.CanonicalSystem

section Helpers

private lemma mat2_ext {α : Type*} {A B : Matrix (Fin 2) (Fin 2) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  rw [← Matrix.ext_iff]; simp only [Fin.forall_fin_two]; exact ⟨⟨h00, h01⟩, ⟨h10, h11⟩⟩

private lemma l2_opNorm_symplecticJReal_mul (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖symplecticJReal * A‖ = ‖A‖ := by
  have hJ : symplecticJRealᴴ * symplecticJReal = 1 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, symplecticJReal_transpose, neg_mul,
      symplecticJReal_sq, neg_neg]
  have hsq : (symplecticJReal * A)ᴴ * (symplecticJReal * A) = Aᴴ * A := by
    rw [Matrix.conjTranspose_mul, mul_assoc, ← mul_assoc symplecticJRealᴴ, hJ, one_mul]
  have hmul : ‖symplecticJReal * A‖ * ‖symplecticJReal * A‖ = ‖A‖ * ‖A‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hsq, Matrix.l2_opNorm_conjTranspose_mul_self]
  nlinarith [norm_nonneg (symplecticJReal * A), norm_nonneg A]

private lemma l2_opNorm_symplecticJ_mul (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖symplecticJ * A‖ = ‖A‖ := by
  have hJ : symplecticJᴴ * symplecticJ = 1 := by
    rw [symplecticJ_conjTranspose, neg_mul, symplecticJ_sq, neg_neg]
  have hsq : (symplecticJ * A)ᴴ * (symplecticJ * A) = Aᴴ * A := by
    rw [Matrix.conjTranspose_mul, mul_assoc, ← mul_assoc symplecticJᴴ, hJ, one_mul]
  have hmul : ‖symplecticJ * A‖ * ‖symplecticJ * A‖ = ‖A‖ * ‖A‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hsq, Matrix.l2_opNorm_conjTranspose_mul_self]
  nlinarith [norm_nonneg (symplecticJ * A), norm_nonneg A]

private lemma l2_opNorm_symplecticJ : ‖symplecticJ‖ = 1 := by
  simpa using l2_opNorm_symplecticJ_mul 1

private lemma l2_opNorm_liftRealMatrix (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖liftRealMatrix A‖ = ‖A‖ := by
  have hns (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have hc (u : Fin 2 → ℂ) (i : Fin 2) : ((EuclideanSpace.equiv (Fin 2) ℂ).symm u).ofLp i = u i :=
    rfl
  have hr (u : Fin 2 → ℝ) (i : Fin 2) : ((EuclideanSpace.equiv (Fin 2) ℝ).symm u).ofLp i = u i :=
    rfl
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v ↦ ?_
    let xr : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i ↦ (v i).re
    let xi : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i ↦ (v i).im
    have hv_sq : ‖v‖ ^ 2 = ‖xr‖ ^ 2 + ‖xi‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, xr, xi, Real.norm_eq_abs, sq_abs, hns (v.ofLp 0), hns (v.ofLp 1)]
      change (v.ofLp 0).re ^ 2 + (v.ofLp 0).im ^ 2 + ((v.ofLp 1).re ^ 2 + (v.ofLp 1).im ^ 2) =
        (v.ofLp 0).re ^ 2 + (v.ofLp 1).re ^ 2 + ((v.ofLp 0).im ^ 2 + (v.ofLp 1).im ^ 2); ring
    have hre (i : Fin 2) : ((liftRealMatrix A *ᵥ v.ofLp) i).re = (A *ᵥ xr.ofLp) i := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, xr]
    have him (i : Fin 2) : ((liftRealMatrix A *ᵥ v.ofLp) i).im = (A *ᵥ xi.ofLp) i := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, xi]
    have hAv_sq : ‖(EuclideanSpace.equiv (Fin 2) ℂ).symm (liftRealMatrix A *ᵥ v.ofLp)‖ ^ 2 =
        ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (A *ᵥ xr.ofLp)‖ ^ 2 +
          ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (A *ᵥ xi.ofLp)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, hc, hr]
      rw [hns, hns, hre 0, hre 1, him 0, him 1]; ring
    have hsq_le : ‖(EuclideanSpace.equiv (Fin 2) ℂ).symm (liftRealMatrix A *ᵥ v.ofLp)‖ ^ 2 ≤
        (‖A‖ * ‖v‖) ^ 2 := by
      have hr2 := pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec A xr) 2
      have hi2 := pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec A xi) 2
      calc ‖(EuclideanSpace.equiv (Fin 2) ℂ).symm (liftRealMatrix A *ᵥ v.ofLp)‖ ^ 2
          = ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (A *ᵥ xr.ofLp)‖ ^ 2 +
              ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (A *ᵥ xi.ofLp)‖ ^ 2 := hAv_sq
        _ ≤ (‖A‖ * ‖xr‖) ^ 2 + (‖A‖ * ‖xi‖) ^ 2 := add_le_add hr2 hi2
        _ = ‖A‖ ^ 2 * (‖xr‖ ^ 2 + ‖xi‖ ^ 2) := by ring
        _ = (‖A‖ * ‖v‖) ^ 2 := by rw [← hv_sq]; ring
    exact le_of_sq_le_sq hsq_le (mul_nonneg (norm_nonneg A) (norm_nonneg v))
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (liftRealMatrix A)) fun x ↦ ?_
    let xc : EuclideanSpace ℂ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℂ)).symm fun i ↦ (x i : ℂ)
    have hxc : ‖xc‖ = ‖x‖ := by
      simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two, xc, WithLp.equiv_symm_apply,
        Complex.norm_real]
    have hAxc : ‖(EuclideanSpace.equiv (Fin 2) ℂ).symm (liftRealMatrix A *ᵥ xc.ofLp)‖ =
        ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (A *ᵥ x.ofLp)‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two, hc, hr]
      have h (i : Fin 2) : (liftRealMatrix A *ᵥ xc.ofLp) i = (((A *ᵥ x.ofLp) i : ℝ) : ℂ) := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, xc]
      rw [h 0, h 1, Complex.norm_real, Complex.norm_real]
    change ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (A *ᵥ x.ofLp)‖ ≤ ‖liftRealMatrix A‖ * ‖x‖
    rw [← hAxc, ← hxc]; exact Matrix.l2_opNorm_mulVec (liftRealMatrix A) xc

private lemma l2_opNorm_symplecticJ_mul_liftRealMatrix (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖symplecticJ * liftRealMatrix A‖ = ‖A‖ := by
  rw [l2_opNorm_symplecticJ_mul, l2_opNorm_liftRealMatrix]

private lemma l2_opNorm_le_sum_abs (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖A‖ ≤ ∑ i : Fin 2, ∑ j : Fin 2, |A i j| := by
  have hr (u : Fin 2 → ℝ) (i : Fin 2) : ((EuclideanSpace.equiv (Fin 2) ℝ).symm u).ofLp i = u i :=
    rfl
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun x ↦ ?_
  have hx0 : |x 0| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
  have hx1 : |x 1| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x 1
  have hrow (i : Fin 2) : |(A *ᵥ x) i| ≤ (|A i 0| + |A i 1|) * ‖x‖ := by
    calc |(A *ᵥ x) i| = |A i 0 * x 0 + A i 1 * x 1| := by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      _ ≤ |A i 0| * |x 0| + |A i 1| * |x 1| := (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ |A i 0| * ‖x‖ + |A i 1| * ‖x‖ := by gcongr
      _ = (|A i 0| + |A i 1|) * ‖x‖ := by ring
  have hsq : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (A *ᵥ x.ofLp)‖ ^ 2 ≤
      ((∑ i : Fin 2, ∑ j : Fin 2, |A i j|) * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, hr]
    have hsum : |(A *ᵥ x.ofLp) 0| + |(A *ᵥ x.ofLp) 1| ≤
        (|A 0 0| + |A 0 1| + (|A 1 0| + |A 1 1|)) * ‖x‖ := by linarith [hrow 0, hrow 1]
    have h01 : ((A *ᵥ x.ofLp) 0) ^ 2 + ((A *ᵥ x.ofLp) 1) ^ 2 ≤
        (|(A *ᵥ x.ofLp) 0| + |(A *ᵥ x.ofLp) 1|) ^ 2 := by
      nlinarith [sq_abs ((A *ᵥ x.ofLp) 0), sq_abs ((A *ᵥ x.ofLp) 1),
        abs_nonneg ((A *ᵥ x.ofLp) 0), abs_nonneg ((A *ᵥ x.ofLp) 1)]
    exact h01.trans (pow_le_pow_left₀ (by positivity) hsum 2)
  exact le_of_sq_le_sq hsq (mul_nonneg (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (norm_nonneg x))

private lemma l2_opNorm_le_two_mul_trace_of_posSemidef {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.PosSemidef) : ‖A‖ ≤ 2 * A.trace := by
  have hsym : A 1 0 = A 0 1 := congrFun₂ hA.isHermitian.eq 0 1
  have h00 : 0 ≤ A 0 0 := hA.diag_nonneg
  have h11 : 0 ≤ A 1 1 := hA.diag_nonneg
  have hpos1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 ![1, 1]
  have hpos2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 ![1, -1]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul, mul_one, hsym] at hpos1 hpos2
  have h01_le : |A 0 1| ≤ (A 0 0 + A 1 1) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have htr : A.trace = A 0 0 + A 1 1 := Matrix.trace_fin_two A
  have hle := l2_opNorm_le_sum_abs A
  simp only [Fin.sum_univ_two, hsym, abs_of_nonneg h00, abs_of_nonneg h11] at hle
  linarith

private lemma l2_opNorm_mulVec_le (M : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    ‖M *ᵥ v‖ ≤ (2 * ‖M‖) * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have h0 := Matrix.norm_apply_le_l2_opNorm M i 0; have h1 := Matrix.norm_apply_le_l2_opNorm M i 1
  have hv0 := norm_le_pi_norm v 0; have hv1 := norm_le_pi_norm v 1
  calc ‖(M *ᵥ v) i‖ = ‖M i 0 * v 0 + M i 1 * v 1‖ := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    _ ≤ ‖M i 0‖ * ‖v 0‖ + ‖M i 1‖ * ‖v 1‖ :=
        (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul])
    _ ≤ ‖M‖ * ‖v‖ + ‖M‖ * ‖v‖ := by gcongr
    _ = (2 * ‖M‖) * ‖v‖ := by ring

private noncomputable def liftRealMatrixCLM :
    Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.mkContinuous
    { toFun := liftRealMatrix
      map_add' := liftRealMatrix_add
      map_smul' := fun r A ↦ by simp [liftRealMatrix_smul] }
    1 (fun A ↦ by simp [l2_opNorm_liftRealMatrix])

private lemma liftRealMatrixCLM_apply (A : Matrix (Fin 2) (Fin 2) ℝ) :
    liftRealMatrixCLM A = liftRealMatrix A := rfl

private noncomputable def entryCLM (𝕜 : Type*) [RCLike 𝕜] (i j : Fin 2) :
    Matrix (Fin 2) (Fin 2) 𝕜 →L[ℝ] 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun A ↦ by rw [one_mul]; exact Matrix.norm_apply_le_l2_opNorm A i j)

private lemma entryCLM_apply {𝕜 : Type*} [RCLike 𝕜] (i j : Fin 2) (A : Matrix (Fin 2) (Fin 2) 𝕜) :
    entryCLM 𝕜 i j A = A i j := rfl

private noncomputable def conjTransposeCLM :
    Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.mkContinuous
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun (r : ℝ) A ↦ by rw [Matrix.conjTranspose_smul, star_trivial]; rfl }
    1 (fun A ↦ by simp [Matrix.l2_opNorm_conjTranspose])

private lemma conjTransposeCLM_apply (A : Matrix (Fin 2) (Fin 2) ℂ) :
    conjTransposeCLM A = Aᴴ := rfl

private noncomputable def mulSymplecticJRealCLM :
    Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ symplecticJReal * A
      map_add' := fun A B ↦ mul_add _ _ _
      map_smul' := fun r A ↦ by simp }
    1 (fun A ↦ by simp [l2_opNorm_symplecticJReal_mul])

private noncomputable def smulComplexMatrixCLM (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ z • M
      map_add' := fun M N ↦ smul_add z M N
      map_smul' := fun (r : ℝ) M ↦ by
        ext i j; change z * ((r : ℂ) * M i j) = (r : ℂ) * (z * M i j); ring }
    ‖z‖ (fun M ↦ by simp [norm_smul])

private noncomputable def mulLeftComplexMatrixCLM (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ A * M
      map_add' := fun M N ↦ mul_add A M N
      map_smul' := fun (r : ℝ) M ↦ by simp }
    ‖A‖ (fun M ↦ norm_mul_le A M)

private noncomputable def mulRightComplexMatrixCLM (B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M * B
      map_add' := fun M N ↦ add_mul M N B
      map_smul' := fun (r : ℝ) M ↦ by simp }
    ‖B‖ (fun M ↦ by rw [mul_comm]; exact norm_mul_le M B)

private lemma intervalIntegrable_of_integrableOn_Icc {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {a b c d : ℝ} (hg : IntegrableOn g (Icc a b))
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (hcd : c ≤ d) :
    IntervalIntegrable g volume c d :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr (hg.mono_set (Icc_subset_Icc hc.1 hd.2))

private lemma aestronglyMeasurable_matrix_iff {𝕜 : Type*} [RCLike 𝕜]
    {F : ℝ → Matrix (Fin 2) (Fin 2) 𝕜} {μ : Measure ℝ} :
    AEStronglyMeasurable F μ ↔ ∀ i j, AEStronglyMeasurable (fun t ↦ F t i j) μ := by
  refine ⟨fun h i j ↦ (continuous_apply_apply i j).comp_aestronglyMeasurable h, fun h ↦ ?_⟩
  let E00 : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![1, 0], ![0, 0]]
  let E01 : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![0, 1], ![0, 0]]
  let E10 : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![0, 0], ![1, 0]]
  let E11 : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![0, 0], ![0, 1]]
  have hdecomp : F = fun t ↦
      F t 0 0 • E00 + F t 0 1 • E01 + F t 1 0 • E10 + F t 1 1 • E11 := by
    ext t i j; fin_cases i <;> fin_cases j <;> simp [E00, E01, E10, E11]
  rw [hdecomp]
  exact (((((continuous_id.smul continuous_const).comp_aestronglyMeasurable (h 0 0)).add
    ((continuous_id.smul continuous_const).comp_aestronglyMeasurable (h 0 1))).add
    ((continuous_id.smul continuous_const).comp_aestronglyMeasurable (h 1 0))).add
    ((continuous_id.smul continuous_const).comp_aestronglyMeasurable (h 1 1)))

private lemma integrableOn_mul_continuousOn_matrix {𝕜 : Type*} [RCLike 𝕜]
    {A M : ℝ → Matrix (Fin 2) (Fin 2) 𝕜} {a b : ℝ}
    (hA : IntegrableOn A (Icc a b)) (hM : ContinuousOn M (Icc a b)) :
    IntegrableOn (fun s ↦ A s * M s) (Icc a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hM
  refine (hA.norm.mul_const (max C 0)).mono'
    (continuous_mul.comp_aestronglyMeasurable
      (hA.aestronglyMeasurable.prodMk (hM.aestronglyMeasurable measurableSet_Icc))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact (norm_mul_le (A s) (M s)).trans
    (mul_le_mul_of_nonneg_left ((hC s hs).trans (le_max_left C 0)) (norm_nonneg _))

private lemma integrableOn_continuousOn_mul_matrix
    {M A : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a b : ℝ}
    (hM : ContinuousOn M (Icc a b)) (hA : IntegrableOn A (Icc a b)) :
    IntegrableOn (fun s ↦ M s * A s) (Icc a b) := by
  have h1 := integrableOn_mul_continuousOn_matrix
    (conjTransposeCLM.integrable_comp hA) (conjTransposeCLM.continuous.comp_continuousOn hM)
  simpa [IntegrableOn, conjTransposeCLM_apply] using conjTransposeCLM.integrable_comp h1

private lemma integrableOn_symplecticJ_mul_liftRealMatrix
    {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ} (hH_int : IntegrableOn H (Icc a b)) :
    IntegrableOn (fun s ↦ symplecticJ * liftRealMatrix (H s)) (Icc a b) :=
  ((mulLeftComplexMatrixCLM symplecticJ).comp liftRealMatrixCLM).integrable_comp hH_int

private lemma integrableOn_smul_complexMatrix {F : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {s : Set ℝ}
    (z : ℂ) (hF : IntegrableOn F s) : IntegrableOn (fun t ↦ z • F t) s :=
  (smulComplexMatrixCLM z).integrable_comp hF

private lemma posSemidef_liftRealMatrix_of_posSemidef {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.PosSemidef) : (liftRealMatrix A).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v ↦ ?_⟩
  · have hT : Aᵀ = A := by simpa using hA.isHermitian.eq
    rw [Matrix.IsHermitian, liftRealMatrix_conjTranspose, hT]
  · let vr : Fin 2 → ℝ := fun i ↦ (v i).re; let vi : Fin 2 → ℝ := fun i ↦ (v i).im
    have hsym : A 1 0 = A 0 1 := congrFun₂ hA.isHermitian.eq 0 1
    have hre_pos : 0 ≤ vr ⬝ᵥ (A *ᵥ vr) := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 vr
    have him_pos : 0 ≤ vi ⬝ᵥ (A *ᵥ vi) := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 vi
    have hval : star v ⬝ᵥ (liftRealMatrix A *ᵥ v) =
        ((vr ⬝ᵥ (A *ᵥ vr) + vi ⬝ᵥ (A *ᵥ vi) : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, liftRealMatrix_apply,
        Pi.star_apply, Complex.star_def]
      apply Complex.ext <;> simp [vr, vi, hsym] <;> ring
    rw [hval, Complex.le_def]; exact ⟨by simpa using add_nonneg hre_pos him_pos, by simp⟩

end Helpers

/-! ### 1. Canonical Hamiltonian Coefficient Predicates -/

section HamiltonianPredicate

/-- A matrix function `H : ℝ → Matrix (Fin 2) (Fin 2) ℝ` is a canonical Hamiltonian on `[a, b]`
if `a ≤ b`, `H` is a.e. strongly measurable on `[a, b]`, `‖H ·‖` is integrable on `[a, b]`, and
`H t` is positive semidefinite at every `t ∈ [a, b]`. -/
def IsCanonicalHamiltonianOn (H : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ) : Prop :=
  a ≤ b ∧ AEStronglyMeasurable H (volume.restrict (Icc a b)) ∧
    IntegrableOn (fun t ↦ ‖H t‖) (Icc a b) ∧ ∀ t ∈ Icc a b, (H t).PosSemidef

/-- A Hamiltonian `H : ℝ → Matrix (Fin 2) (Fin 2) ℝ` is trace-normalized on `[a, b]` if
`(H t).trace = 1` for a.e. `t ∈ [a, b]`. -/
def IsTraceNormalizedOn (H : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Icc a b), (H t).trace = 1

/-- Definitional equation for `IsCanonicalHamiltonianOn`. -/
theorem isCanonicalHamiltonianOn_def (H : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ) :
    IsCanonicalHamiltonianOn H a b =
      (a ≤ b ∧ AEStronglyMeasurable H (volume.restrict (Icc a b)) ∧
        IntegrableOn (fun t ↦ ‖H t‖) (Icc a b) ∧ ∀ t ∈ Icc a b, (H t).PosSemidef) := by rfl

/-- Characterization of `IsCanonicalHamiltonianOn`. -/
theorem isCanonicalHamiltonianOn_iff (H : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ) :
    IsCanonicalHamiltonianOn H a b ↔
      a ≤ b ∧ AEStronglyMeasurable H (volume.restrict (Icc a b)) ∧
        IntegrableOn (fun t ↦ ‖H t‖) (Icc a b) ∧ ∀ t ∈ Icc a b, (H t).PosSemidef := Iff.rfl

/-- Definitional equation for `IsTraceNormalizedOn`. -/
theorem isTraceNormalizedOn_def (H : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ) :
    IsTraceNormalizedOn H a b =
      (∀ᵐ t ∂volume.restrict (Icc a b), (H t).trace = 1) := by rfl

/-- Characterization of `IsTraceNormalizedOn`. -/
theorem isTraceNormalizedOn_iff (H : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ) :
    IsTraceNormalizedOn H a b ↔ ∀ᵐ t ∂volume.restrict (Icc a b), (H t).trace = 1 := Iff.rfl

variable {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ}

/-- Endpoint ordering `a ≤ b` of a canonical Hamiltonian on `[a, b]`. -/
theorem IsCanonicalHamiltonianOn.le (hH : IsCanonicalHamiltonianOn H a b) : a ≤ b := hH.1

/-- Almost everywhere strong measurability of a canonical Hamiltonian on `[a, b]`. -/
theorem IsCanonicalHamiltonianOn.aestronglyMeasurable (hH : IsCanonicalHamiltonianOn H a b) :
    AEStronglyMeasurable H (volume.restrict (Icc a b)) := hH.2.1

/-- Integrability of the operator norm `‖H ·‖` on `[a, b]`. -/
theorem IsCanonicalHamiltonianOn.integrableOn_norm (hH : IsCanonicalHamiltonianOn H a b) :
    IntegrableOn (fun t ↦ ‖H t‖) (Icc a b) := hH.2.2.1

/-- Bochner integrability of a canonical Hamiltonian `H` on `[a, b]`. -/
theorem IsCanonicalHamiltonianOn.integrableOn (hH : IsCanonicalHamiltonianOn H a b) :
    IntegrableOn H (Icc a b) :=
  hH.integrableOn_norm.mono' hH.aestronglyMeasurable (Eventually.of_forall fun _ ↦ le_rfl)

/-- Pointwise positive semidefiniteness of a canonical Hamiltonian on `[a, b]`. -/
theorem IsCanonicalHamiltonianOn.posSemidef (hH : IsCanonicalHamiltonianOn H a b) {t : ℝ}
    (ht : t ∈ Icc a b) : (H t).PosSemidef := hH.2.2.2 t ht

/-- Pointwise Hermitian symmetry of a canonical Hamiltonian on `[a, b]`. -/
theorem IsCanonicalHamiltonianOn.isHermitian (hH : IsCanonicalHamiltonianOn H a b) {t : ℝ}
    (ht : t ∈ Icc a b) : (H t).IsHermitian := (hH.posSemidef ht).isHermitian

/-- Pointwise transpose invariance `(H t)ᵀ = H t` on `[a, b]`. -/
theorem IsCanonicalHamiltonianOn.transpose_eq (hH : IsCanonicalHamiltonianOn H a b) {t : ℝ}
    (ht : t ∈ Icc a b) : (H t)ᵀ = H t := (hH.isHermitian ht).eq

/-- Integrability of `symplecticJReal * H t` on `[a, b]`. -/
theorem IsCanonicalHamiltonianOn.integrableOn_symplecticJReal_mul
    (hH : IsCanonicalHamiltonianOn H a b) :
    IntegrableOn (fun t ↦ symplecticJReal * H t) (Icc a b) :=
  mulSymplecticJRealCLM.integrable_comp hH.integrableOn

/-- Integrability of `‖symplecticJReal * H t‖` on `[a, b]`. -/
theorem IsCanonicalHamiltonianOn.integrableOn_norm_symplecticJReal_mul
    (hH : IsCanonicalHamiltonianOn H a b) :
    IntegrableOn (fun t ↦ ‖symplecticJReal * H t‖) (Icc a b) :=
  hH.integrableOn_symplecticJReal_mul.norm

/-- Integrability of the complex lift `liftRealMatrix (H t)` on `[a, b]`. -/
theorem IsCanonicalHamiltonianOn.integrableOn_liftRealMatrix
    (hH : IsCanonicalHamiltonianOn H a b) :
    IntegrableOn (fun t ↦ liftRealMatrix (H t)) (Icc a b) :=
  liftRealMatrixCLM.integrable_comp hH.integrableOn

/-- Restriction of `IsCanonicalHamiltonianOn` to a subinterval `[c, d] ⊆ [a, b]`. -/
theorem IsCanonicalHamiltonianOn.mono (hH : IsCanonicalHamiltonianOn H a b) {c d : ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) : IsCanonicalHamiltonianOn H c d :=
  have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hac hdb
  ⟨hcd, hH.aestronglyMeasurable.mono_set hsub, hH.integrableOn_norm.mono_set hsub,
    fun _ ht ↦ hH.posSemidef (hsub ht)⟩

/-- Concatenation of `IsCanonicalHamiltonianOn` across `[a, c]` and `[c, b]`. -/
theorem IsCanonicalHamiltonianOn.trans {c : ℝ} (hH₁ : IsCanonicalHamiltonianOn H a c)
    (hH₂ : IsCanonicalHamiltonianOn H c b) : IsCanonicalHamiltonianOn H a b := by
  have hunion : Icc a b = Icc a c ∪ Icc c b := (Icc_union_Icc_eq_Icc hH₁.le hH₂.le).symm
  refine ⟨hH₁.le.trans hH₂.le, ?_, ?_, fun t ht ↦ ?_⟩
  · rw [hunion]; exact aestronglyMeasurable_union_iff.mpr
      ⟨hH₁.aestronglyMeasurable, hH₂.aestronglyMeasurable⟩
  · rw [hunion]; exact hH₁.integrableOn_norm.union hH₂.integrableOn_norm
  · rw [hunion] at ht; rcases ht with ht | ht
    · exact hH₁.posSemidef ht
    · exact hH₂.posSemidef ht

/-- Almost everywhere congruence for `IsCanonicalHamiltonianOn`. -/
theorem IsCanonicalHamiltonianOn.congr_ae {H₁ H₂ : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hH₁ : IsCanonicalHamiltonianOn H₁ a b)
    (hmeas : AEStronglyMeasurable H₂ (volume.restrict (Icc a b)))
    (hae : ∀ᵐ t ∂volume.restrict (Icc a b), H₁ t = H₂ t)
    (hpsd : ∀ t ∈ Icc a b, (H₂ t).PosSemidef) : IsCanonicalHamiltonianOn H₂ a b :=
  ⟨hH₁.le, hmeas, hH₁.integrableOn_norm.congr (hae.mono fun _ ht ↦ by dsimp only; rw [ht]), hpsd⟩

/-- Restriction of `IsTraceNormalizedOn` to a subinterval `[c, d] ⊆ [a, b]`. -/
theorem IsTraceNormalizedOn.mono (htr : IsTraceNormalizedOn H a b) {c d : ℝ}
    (hac : a ≤ c) (hdb : d ≤ b) : IsTraceNormalizedOn H c d :=
  ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hac hdb) htr

/-- Equivalence between `IsCanonicalHamiltonianOn` and entrywise measurability with `L¹` trace. -/
theorem isCanonicalHamiltonianOn_iff_trace :
    IsCanonicalHamiltonianOn H a b ↔
      a ≤ b ∧ (∀ i j, AEStronglyMeasurable (fun t ↦ H t i j) (volume.restrict (Icc a b))) ∧
        IntegrableOn (fun t ↦ (H t).trace) (Icc a b) ∧ ∀ t ∈ Icc a b, (H t).PosSemidef := by
  constructor
  · intro hH
    refine ⟨hH.le, aestronglyMeasurable_matrix_iff.mp hH.aestronglyMeasurable, ?_,
      fun t ht ↦ hH.posSemidef ht⟩
    have htr_meas : AEStronglyMeasurable (fun t ↦ (H t).trace) (volume.restrict (Icc a b)) := by
      rw [show (fun t ↦ (H t).trace) = fun t ↦ H t 0 0 + H t 1 1 from
        funext fun t ↦ Matrix.trace_fin_two (H t)]
      exact ((entryCLM ℝ 0 0).continuous.comp_aestronglyMeasurable hH.aestronglyMeasurable).add
        ((entryCLM ℝ 1 1).continuous.comp_aestronglyMeasurable hH.aestronglyMeasurable)
    refine (hH.integrableOn_norm.mul_const 2).mono' htr_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have h00 : 0 ≤ H t 0 0 := (hH.posSemidef ht).diag_nonneg
    have h11 : 0 ≤ H t 1 1 := (hH.posSemidef ht).diag_nonneg
    have hn0 := Matrix.norm_apply_le_l2_opNorm (H t) 0 0
    have hn1 := Matrix.norm_apply_le_l2_opNorm (H t) 1 1
    rw [Matrix.trace_fin_two, Real.norm_eq_abs, abs_of_nonneg (add_nonneg h00 h11)]
    rw [Real.norm_eq_abs, abs_of_nonneg h00] at hn0
    rw [Real.norm_eq_abs, abs_of_nonneg h11] at hn1; linarith
  · rintro ⟨hab, hmeas, htr, hpsd⟩
    have hmeas_m := aestronglyMeasurable_matrix_iff.mpr hmeas
    refine ⟨hab, hmeas_m, (htr.mul_const 2).mono' hmeas_m.norm ?_, hpsd⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simpa [Real.norm_of_nonneg (norm_nonneg _), mul_comm] using
      l2_opNorm_le_two_mul_trace_of_posSemidef (hpsd t ht)

/-- Measurable positive semidefinite trace-normalized Hamiltonians are canonical on `[a, b]`. -/
theorem isCanonicalHamiltonianOn_of_isTraceNormalizedOn (hab : a ≤ b)
    (hmeas : AEStronglyMeasurable H (volume.restrict (Icc a b)))
    (hpsd : ∀ t ∈ Icc a b, (H t).PosSemidef) (htr : IsTraceNormalizedOn H a b) :
    IsCanonicalHamiltonianOn H a b :=
  isCanonicalHamiltonianOn_iff_trace.mpr ⟨hab, aestronglyMeasurable_matrix_iff.mp hmeas,
    (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := (1 : ℝ))).congr
      (Filter.EventuallyEq.symm htr), hpsd⟩

/-- A constant positive semidefinite matrix defines a canonical Hamiltonian on `[a, b]`. -/
theorem isCanonicalHamiltonianOn_const {C : Matrix (Fin 2) (Fin 2) ℝ}
    (hab : a ≤ b) (hC : C.PosSemidef) : IsCanonicalHamiltonianOn (fun _ ↦ C) a b :=
  ⟨hab, aestronglyMeasurable_const, integrableOn_const (hs := measure_Icc_lt_top.ne),
    fun _ _ ↦ hC⟩

/-- The constant identity matrix `1` defines a canonical Hamiltonian on `[a, b]`. -/
theorem isCanonicalHamiltonianOn_one (hab : a ≤ b) :
    IsCanonicalHamiltonianOn (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) a b :=
  isCanonicalHamiltonianOn_const hab Matrix.PosSemidef.one

/-- A constant rank-one orthogonal projection defines a canonical Hamiltonian on `[a, b]`. -/
theorem isCanonicalHamiltonianOn_of_isRankOneProj {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hab : a ≤ b) (hP : IsRankOneProj P) : IsCanonicalHamiltonianOn (fun _ ↦ P) a b := by
  refine isCanonicalHamiltonianOn_const hab ?_
  obtain ⟨v, _, rfl⟩ := isRankOneProj_iff_exists_orthProjVec.mp hP
  have hmat : orthProjVec v = (v 0 ^ 2 + v 1 ^ 2)⁻¹ • Matrix.vecMulVec v (star v) := by
    apply mat2_ext <;> simp [orthProjVec_apply, Matrix.vecMulVec_apply]
  rw [hmat]; exact (Matrix.posSemidef_vecMulVec_self_star v).smul (inv_nonneg.mpr (by positivity))

end HamiltonianPredicate

/-! ### 2. Picard–Volterra Iterates, Global Transfer Matrix, and Carathéodory Uniqueness -/

section PicardVolterra

/-- Inductive real Picard–Volterra iterates for the canonical differential system:
`P₀(t) = I₂` and `P_{n+1}(t) = ∫_{a}^{t} J H(s) P_n(s) ds`. -/
noncomputable def picardVolterraTerm (H : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (a : ℝ) :
    ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ
  | 0, _ => 1
  | n + 1, t => ∫ s in a..t, (symplecticJReal * H s) * picardVolterraTerm H a n s

/-- Zeroth Picard–Volterra iterate equals the identity matrix `1`. -/
@[simp, grind =]
theorem picardVolterraTerm_zero (H : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (a t : ℝ) :
    picardVolterraTerm H a 0 t = 1 := by rfl

/-- Inductive integral step for the `(n + 1)`-th Picard–Volterra iterate. -/
theorem picardVolterraTerm_succ (H : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (a : ℝ) (n : ℕ) (t : ℝ) :
    picardVolterraTerm H a (n + 1) t =
      ∫ s in a..t, (symplecticJReal * H s) * picardVolterraTerm H a n s := by rfl

/-- Higher Picard–Volterra iterates vanish at the initial endpoint `a`. -/
@[simp, grind =]
theorem picardVolterraTerm_succ_initial (H : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (a : ℝ) (n : ℕ) :
    picardVolterraTerm H a (n + 1) a = 0 := by
  simp [picardVolterraTerm_succ]

private lemma integral_norm_mul_pow_div_factorial {k : ℝ → ℝ} {a b t : ℝ} (hab : a ≤ b)
    (hk : IntegrableOn k (Icc a b)) (ht : t ∈ Icc a b) (n : ℕ) :
    (∫ s in a..t, k s * ((∫ τ in a..s, k τ) ^ n / (n.factorial : ℝ))) =
      (∫ τ in a..t, k τ) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hk_i := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hk
  let L : ℝ → ℝ := fun r ↦ ∫ τ in a..r, k τ
  let Ψ : ℝ → ℝ := fun r ↦ L r ^ (n + 1) / ((n + 1).factorial : ℝ)
  have hL_ac := hk_i.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hΨ_ac : AbsolutelyContinuousOnInterval Ψ a t :=
    (hL_ac.comp_of_contDiffAt (φ := fun y : ℝ ↦ y ^ (n + 1) / ((n + 1).factorial : ℝ))
      fun _ _ ↦ ((contDiff_id.pow (n + 1)).div_const _).contDiffAt).mono
      (by rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2)
  have hcongr : ∀ᵐ s, s ∈ uIoc a t → k s * (L s ^ n / (n.factorial : ℝ)) = deriv Ψ s := by
    filter_upwards [hk_i.ae_hasDerivAt_integral] with s hs hst
    rw [uIoc_of_le ht.1] at hst
    have hdL := hs (uIcc_of_le hab ▸ ⟨hst.1.le, hst.2.trans ht.2⟩) a left_mem_uIcc
    have hfac : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hdΨ : HasDerivAt Ψ (k s * (L s ^ n / (n.factorial : ℝ))) s := by
      refine (((hdL.pow (n + 1)).div_const ((n + 1).factorial : ℝ))).congr_deriv ?_
      rw [hfac, Nat.add_sub_cancel]
      change (((n + 1 : ℕ) : ℝ) * L s ^ n * k s) / (((n : ℝ) + 1) * (n.factorial : ℝ)) =
        k s * (L s ^ n / (n.factorial : ℝ))
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      push_cast; field_simp [hn1]
    exact hdΨ.deriv.symm
  rw [intervalIntegral.integral_congr_ae hcongr, hΨ_ac.integral_deriv_eq_sub]; simp [Ψ, L]

/-- Continuity of each Picard–Volterra iterate `picardVolterraTerm H a n` on `[a, b]`. -/
theorem continuousOn_picardVolterraTerm {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (n : ℕ) :
    ContinuousOn (picardVolterraTerm H a n) (Icc a b) := by
  induction n with
  | zero => exact continuousOn_const
  | succ n ih =>
    have hprim := intervalIntegral.continuousOn_primitive_interval
      (uIcc_of_le hH.le ▸
        integrableOn_mul_continuousOn_matrix hH.integrableOn_symplecticJReal_mul ih)
    rwa [uIcc_of_le hH.le] at hprim

/-- Factorial norm bound on `picardVolterraTerm H a n t` for `t ∈ [a, b]`. -/
theorem norm_picardVolterraTerm_le {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (n : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖picardVolterraTerm H a n t‖ ≤
      (∫ s in a..t, ‖symplecticJReal * H s‖) ^ n / (n.factorial : ℝ) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have hL_cont : ContinuousOn (fun s ↦ ∫ τ in a..s, ‖symplecticJReal * H τ‖) (Icc a b) := by
      have h := intervalIntegral.continuousOn_primitive_interval
        (uIcc_of_le hH.le ▸ hH.integrableOn_norm_symplecticJReal_mul)
      rwa [uIcc_of_le hH.le] at h
    have hpow_cont : ContinuousOn
        (fun s ↦ (∫ τ in a..s, ‖symplecticJReal * H τ‖) ^ n / (n.factorial : ℝ)) (Icc a b) :=
      (hL_cont.pow n).div_const _
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hpow_cont
    have hdom_int : IntervalIntegrable (fun s ↦ ‖symplecticJReal * H s‖ *
        ((∫ τ in a..s, ‖symplecticJReal * H τ‖) ^ n / (n.factorial : ℝ))) volume a t := by
      refine intervalIntegrable_of_integrableOn_Icc
        ((hH.integrableOn_norm_symplecticJReal_mul.mul_const (max C 0)).mono'
          (hH.integrableOn_norm_symplecticJReal_mul.aestronglyMeasurable.mul
            (hpow_cont.aestronglyMeasurable measurableSet_Icc)) ?_)
        (left_mem_Icc.mpr hH.le) ht ht.1
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left ((hC s hs).trans (le_max_left C 0)) (norm_nonneg _)
    have hpt : ∀ᵐ s, s ∈ Ioc a t → ‖(symplecticJReal * H s) * picardVolterraTerm H a n s‖ ≤
        ‖symplecticJReal * H s‖ *
          ((∫ τ in a..s, ‖symplecticJReal * H τ‖) ^ n / (n.factorial : ℝ)) :=
      Eventually.of_forall fun s hs ↦ (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (ih ⟨hs.1.le, hs.2.trans ht.2⟩) (norm_nonneg _))
    rw [picardVolterraTerm_succ]
    exact (intervalIntegral.norm_integral_le_of_norm_le ht.1 hpt hdom_int).trans_eq
      (integral_norm_mul_pow_div_factorial hH.le hH.integrableOn_norm_symplecticJReal_mul ht n)

private lemma integral_norm_symplecticJReal_mul_le {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b t : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (ht : t ∈ Icc a b) :
    ∫ s in a..t, ‖symplecticJReal * H s‖ ≤ ∫ s in a..b, ‖symplecticJReal * H s‖ :=
  intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (intervalIntegrable_of_integrableOn_Icc hH.integrableOn_norm_symplecticJReal_mul
      (left_mem_Icc.mpr hH.le) (right_mem_Icc.mpr hH.le) hH.le)

/-- Uniform factorial norm bound on `picardVolterraTerm H a n t` by the endpoint integral. -/
theorem norm_picardVolterraTerm_le_endpoint {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (n : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖picardVolterraTerm H a n t‖ ≤
      (∫ s in a..b, ‖symplecticJReal * H s‖) ^ n / (n.factorial : ℝ) :=
  (norm_picardVolterraTerm_le hH n ht).trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _)
      (integral_norm_symplecticJReal_mul_le hH ht) n) (by positivity))

/-- The global Picard–Volterra transfer matrix (fundamental solution) $M(a, t; z)$ of the
canonical differential system $J u'(t) = -z H(t) u(t)$ normalized by $M(a, a; z) = I_2$. -/
noncomputable def transferMatrix (H : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (a t : ℝ) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ∑' n : ℕ, z ^ n • liftRealMatrix (picardVolterraTerm H a n t)

/-- Series definition of the global Picard–Volterra transfer matrix. -/
theorem transferMatrix_def (H : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (a t : ℝ) (z : ℂ) :
    transferMatrix H a t z =
      ∑' n : ℕ, z ^ n • liftRealMatrix (picardVolterraTerm H a n t) := by rfl

/-- Initial condition `transferMatrix H a a z = 1`. -/
@[simp, grind =]
theorem transferMatrix_initial (H : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (a : ℝ) (z : ℂ) :
    transferMatrix H a a z = 1 := by
  rw [transferMatrix_def, tsum_eq_single 0]
  · simp
  · intro n hn; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn; simp

/-- Spectral-parameter normalization `transferMatrix H a t 0 = 1`. -/
@[simp, grind =]
theorem transferMatrix_zero (H : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (a t : ℝ) :
    transferMatrix H a t 0 = 1 := by
  rw [transferMatrix_def, tsum_eq_single 0]
  · simp
  · intro n hn; simp [hn]

/-- Absolute summability of the Picard–Volterra power series defining `transferMatrix`. -/
theorem summable_transferMatrix {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) {t : ℝ} (ht : t ∈ Icc a b) (z : ℂ) :
    Summable (fun n : ℕ ↦ z ^ n • liftRealMatrix (picardVolterraTerm H a n t)) := by
  let L : ℝ := ∫ s in a..b, ‖symplecticJReal * H s‖
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial (‖z‖ * L)) fun n ↦ ?_
  rw [norm_smul, norm_pow, l2_opNorm_liftRealMatrix, mul_pow, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (norm_picardVolterraTerm_le_endpoint hH n ht) (by positivity)

/-- Entrywise power-series expansion of `transferMatrix H a t z`. -/
theorem transferMatrix_apply {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) {t : ℝ} (ht : t ∈ Icc a b) (z : ℂ) (i j : Fin 2) :
    transferMatrix H a t z i j = ∑' n : ℕ, z ^ n * (picardVolterraTerm H a n t i j : ℂ) := by
  rw [transferMatrix_def]
  change (entryCLM ℂ i j) (∑' n : ℕ, z ^ n • liftRealMatrix (picardVolterraTerm H a n t)) = _
  rw [ContinuousLinearMap.map_tsum _ (summable_transferMatrix hH ht z)]
  congr 1; ext n; rw [entryCLM_apply]; simp [Matrix.smul_apply]

/-- Complex differentiability of every entry `z ↦ transferMatrix H a t z i j`. -/
theorem differentiable_transferMatrix {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) {t : ℝ} (ht : t ∈ Icc a b) :
    ∀ i j, Differentiable ℂ (fun z ↦ transferMatrix H a t z i j) := by
  intro i j z₀
  let R : ℝ := ‖z₀‖ + 1; let L : ℝ := ∫ s in a..b, ‖symplecticJReal * H s‖
  have hdiff : DifferentiableOn ℂ
      (fun z ↦ ∑' n : ℕ, z ^ n * (picardVolterraTerm H a n t i j : ℂ)) (Metric.ball 0 R) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (Real.summable_pow_div_factorial (R * L))
        (fun n ↦ ((differentiable_pow n).mul_const _).differentiableOn)
      Metric.isOpen_ball fun n z hz ↦ ?_
    have hzR : ‖z‖ ≤ R := (by simpa [Metric.mem_ball, dist_zero_right] using hz : ‖z‖ < R).le
    have hnt : ‖(picardVolterraTerm H a n t i j : ℂ)‖ ≤ L ^ n / (n.factorial : ℝ) := by
      rw [Complex.norm_real]
      exact (Matrix.norm_apply_le_l2_opNorm (picardVolterraTerm H a n t) i j).trans
        (norm_picardVolterraTerm_le_endpoint hH n ht)
    rw [norm_mul, norm_pow, mul_pow, mul_div_assoc]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hzR n) hnt (norm_nonneg _) (by positivity)
  rw [show (fun z ↦ transferMatrix H a t z i j) =
      fun z ↦ ∑' n : ℕ, z ^ n * (picardVolterraTerm H a n t i j : ℂ) from
    funext fun z ↦ transferMatrix_apply hH ht z i j]
  exact hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp [R]))

/-- Realness of `transferMatrix H a t (x : ℂ)` for real spectral parameter `x : ℝ`. -/
theorem transferMatrix_ofReal_im (H : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (a t x : ℝ) (i j : Fin 2) :
    (transferMatrix H a t (x : ℂ) i j).im = 0 := by
  rw [transferMatrix_def]
  by_cases hsum : Summable (fun n : ℕ ↦ (x : ℂ) ^ n • liftRealMatrix (picardVolterraTerm H a n t))
  · let φ : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ := Complex.imCLM.comp (entryCLM ℂ i j)
    change φ (∑' n : ℕ, (x : ℂ) ^ n • liftRealMatrix (picardVolterraTerm H a n t)) = 0
    rw [ContinuousLinearMap.map_tsum _ hsum]
    have hzero (n : ℕ) : φ ((x : ℂ) ^ n • liftRealMatrix (picardVolterraTerm H a n t)) = 0 := by
      change ((entryCLM ℂ i j) ((x : ℂ) ^ n • liftRealMatrix (picardVolterraTerm H a n t))).im = 0
      rw [entryCLM_apply]; simp [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    simp [hzero]
  · simp [tsum_eq_zero_of_not_summable hsum]

/-- Continuity of `x ↦ transferMatrix H a x z` on `[a, b]` for fixed `z : ℂ`. -/
theorem continuousOn_transferMatrix {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (z : ℂ) :
    ContinuousOn (fun x ↦ transferMatrix H a x z) (Icc a b) := by
  let L : ℝ := ∫ s in a..b, ‖symplecticJReal * H s‖
  have htu : TendstoUniformlyOn
      (fun N x ↦ ∑ n ∈ Finset.range N, z ^ n • liftRealMatrix (picardVolterraTerm H a n x))
      (fun x ↦ transferMatrix H a x z) atTop (Icc a b) := by
    refine tendstoUniformlyOn_tsum_nat (Real.summable_pow_div_factorial (‖z‖ * L)) fun n x hx ↦ ?_
    rw [norm_smul, norm_pow, l2_opNorm_liftRealMatrix, mul_pow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (norm_picardVolterraTerm_le_endpoint hH n hx) (by positivity)
  refine htu.continuousOn (Eventually.of_forall fun N ↦ ?_).frequently
  induction N with
  | zero => simp [continuousOn_const]
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add ((smulComplexMatrixCLM (z ^ N)).comp liftRealMatrixCLM |>.continuous
      |>.comp_continuousOn (continuousOn_picardVolterraTerm hH N))

private lemma integrableOn_picardIntegrand {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b) (z : ℂ) (n : ℕ) :
    IntegrableOn (fun s ↦ (symplecticJ * liftRealMatrix (H s)) *
      (z ^ n • liftRealMatrix (picardVolterraTerm H a n s))) (Ioc a x) := by
  have h_real := (integrableOn_mul_continuousOn_matrix hH.integrableOn_symplecticJReal_mul
    (continuousOn_picardVolterraTerm hH n)).mono_set
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hx.2))
  have hcongr : (fun s ↦ (symplecticJ * liftRealMatrix (H s)) *
        (z ^ n • liftRealMatrix (picardVolterraTerm H a n s))) =
      fun s ↦ (smulComplexMatrixCLM (z ^ n))
        (liftRealMatrixCLM ((symplecticJReal * H s) * picardVolterraTerm H a n s)) := by
    ext s; simp only [smulComplexMatrixCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk, liftRealMatrixCLM_apply, mul_smul_comm, liftRealMatrix_mul,
      liftRealMatrix_symplecticJReal]
  rw [hcongr]; exact ((smulComplexMatrixCLM (z ^ n)).comp liftRealMatrixCLM).integrable_comp h_real

private lemma summable_picardIntegrand_integral_norm {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {a b x : ℝ} (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b) (z : ℂ) :
    Summable fun n : ℕ ↦
      ∫ s in Ioc a x, ‖(symplecticJ * liftRealMatrix (H s)) *
        (z ^ n • liftRealMatrix (picardVolterraTerm H a n s))‖ := by
  let L : ℝ := ∫ s in a..b, ‖symplecticJReal * H s‖
  have hL0 : 0 ≤ L := intervalIntegral.integral_nonneg hH.le (fun _ _ ↦ norm_nonneg _)
  refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _))
    (fun n ↦ ?_) ((Real.summable_pow_div_factorial (‖z‖ * L)).mul_left L)
  have hnorm_le : ∀ s ∈ Ioc a x,
      ‖(symplecticJ * liftRealMatrix (H s)) *
          (z ^ n • liftRealMatrix (picardVolterraTerm H a n s))‖ ≤
        ‖symplecticJReal * H s‖ * (‖z‖ ^ n * (L ^ n / (n.factorial : ℝ))) := fun s hs ↦ by
    have hsb : s ∈ Icc a b := ⟨hs.1.le, hs.2.trans hx.2⟩
    refine (norm_mul_le _ _).trans ?_
    rw [l2_opNorm_symplecticJ_mul_liftRealMatrix, l2_opNorm_symplecticJReal_mul, norm_smul,
      norm_pow, l2_opNorm_liftRealMatrix]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (norm_picardVolterraTerm_le_endpoint hH n hsb) (by positivity))
      (norm_nonneg _)
  have hdom : IntegrableOn
      (fun s ↦ ‖symplecticJReal * H s‖ * (‖z‖ ^ n * (L ^ n / (n.factorial : ℝ)))) (Ioc a x) :=
    (hH.integrableOn_norm_symplecticJReal_mul.mono_set
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hx.2))).mul_const _
  have hsub : ∫ s in Ioc a x, ‖symplecticJReal * H s‖ ≤ L := by
    rw [← intervalIntegral.integral_of_le hx.1]
    exact integral_norm_symplecticJReal_mul_le hH hx
  calc ∫ s in Ioc a x, ‖(symplecticJ * liftRealMatrix (H s)) *
          (z ^ n • liftRealMatrix (picardVolterraTerm H a n s))‖
      ≤ ∫ s in Ioc a x, ‖symplecticJReal * H s‖ * (‖z‖ ^ n * (L ^ n / (n.factorial : ℝ))) :=
        setIntegral_mono_on (integrableOn_picardIntegrand hH hx z n).norm hdom
          measurableSet_Ioc hnorm_le
    _ = (∫ s in Ioc a x, ‖symplecticJReal * H s‖) * (‖z‖ ^ n * (L ^ n / (n.factorial : ℝ))) :=
        integral_mul_const _ _
    _ ≤ L * (‖z‖ ^ n * (L ^ n / (n.factorial : ℝ))) :=
        mul_le_mul_of_nonneg_right hsub
          (mul_nonneg (pow_nonneg (norm_nonneg z) n)
            (div_nonneg (pow_nonneg hL0 n) (by positivity)))
    _ = L * ((‖z‖ * L) ^ n / (n.factorial : ℝ)) := by rw [mul_pow, mul_div_assoc]

private lemma picardVolterraTerm_succ_lift_smul {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b) (z : ℂ) (n : ℕ) :
    z ^ (n + 1) • liftRealMatrix (picardVolterraTerm H a (n + 1) x) =
      z • ∫ s in a..x, (symplecticJ * liftRealMatrix (H s)) *
        (z ^ n • liftRealMatrix (picardVolterraTerm H a n s)) := by
  have hi : IntervalIntegrable
      (fun s ↦ (symplecticJReal * H s) * picardVolterraTerm H a n s) volume a x :=
    intervalIntegrable_of_integrableOn_Icc
      (integrableOn_mul_continuousOn_matrix hH.integrableOn_symplecticJReal_mul
        (continuousOn_picardVolterraTerm hH n))
      (left_mem_Icc.mpr hH.le) hx hx.1
  rw [picardVolterraTerm_succ, ← liftRealMatrixCLM_apply,
    ← ContinuousLinearMap.intervalIntegral_comp_comm liftRealMatrixCLM hi]
  have hcongr : (fun s ↦ liftRealMatrixCLM ((symplecticJReal * H s) * picardVolterraTerm H a n s)) =
      fun s ↦ (symplecticJ * liftRealMatrix (H s)) * liftRealMatrix (picardVolterraTerm H a n s) :=
    funext fun s ↦ by
      simp only [liftRealMatrixCLM_apply, liftRealMatrix_mul, liftRealMatrix_symplecticJReal]
  rw [hcongr, pow_succ', mul_smul]
  congr 1
  rw [← intervalIntegral.integral_smul]
  exact intervalIntegral.integral_congr fun s _ ↦ (mul_smul_comm _ _ _).symm

/-- Global Volterra integral equation satisfied by `transferMatrix H a · z` on `[a, b]`. -/
theorem transferMatrix_eq_one_add_intervalIntegral {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (z : ℂ) :
    ∀ x ∈ Icc a b,
      transferMatrix H a x z =
        1 + z • ∫ s in a..x, (symplecticJ * liftRealMatrix (H s)) * transferMatrix H a s z := by
  intro x hx
  let F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun n s ↦ (symplecticJ * liftRealMatrix (H s)) *
      (z ^ n • liftRealMatrix (picardVolterraTerm H a n s))
  have hF_sum := summable_picardIntegrand_integral_norm hH hx z
  have htsum_int : ∑' n : ℕ, ∫ s in a..x, F n s = ∫ s in a..x, ∑' n : ℕ, F n s := by
    simp_rw [intervalIntegral.integral_of_le hx.1]
    exact MeasureTheory.integral_tsum_of_summable_integral_norm
      (integrableOn_picardIntegrand hH hx z) hF_sum
  have hsum_int : Summable fun n : ℕ ↦ ∫ s in a..x, F n s :=
    Summable.of_norm_bounded hF_sum fun n ↦ by
      rw [intervalIntegral.integral_of_le hx.1]; exact norm_integral_le_integral_norm _
  have hcongr_int : (∫ s in a..x, ∑' n : ℕ, F n s) =
      ∫ s in a..x, (symplecticJ * liftRealMatrix (H s)) * transferMatrix H a s z := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le hx.1] at hs
    have hsb : s ∈ Icc a b := ⟨hs.1.le, hs.2.trans hx.2⟩
    let Lm := mulLeftComplexMatrixCLM (symplecticJ * liftRealMatrix (H s))
    change ∑' n : ℕ, Lm (z ^ n • liftRealMatrix (picardVolterraTerm H a n s)) = _
    rw [← ContinuousLinearMap.map_tsum Lm (summable_transferMatrix hH hsb z)]
    rfl
  rw [transferMatrix_def, (summable_transferMatrix hH hx z).tsum_eq_zero_add]
  have h0 : z ^ 0 • liftRealMatrix (picardVolterraTerm H a 0 x) = 1 := by simp
  rw [h0]
  congr 1
  simp_rw [picardVolterraTerm_succ_lift_smul hH hx z]
  change ∑' n : ℕ, (smulComplexMatrixCLM z) (∫ s in a..x, F n s) =
    (smulComplexMatrixCLM z) (∫ s in a..x, (symplecticJ * liftRealMatrix (H s)) *
      transferMatrix H a s z)
  rw [← ContinuousLinearMap.map_tsum (smulComplexMatrixCLM z) hsum_int, htsum_int, hcongr_int]

private lemma ac_and_ae_hasDerivAt_transferMatrix {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (z : ℂ) :
    AbsolutelyContinuousOnInterval (fun x ↦ transferMatrix H a x z) a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt (fun x ↦ transferMatrix H a x z)
          (z • ((symplecticJ * liftRealMatrix (H t)) * transferMatrix H a t z)) t := by
  have hg : IntegrableOn (fun s ↦ z • ((symplecticJ * liftRealMatrix (H s)) *
      transferMatrix H a s z)) (Icc a b) :=
    integrableOn_smul_complexMatrix z
      (integrableOn_mul_continuousOn_matrix
        (integrableOn_symplecticJ_mul_liftRealMatrix hH.integrableOn)
        (continuousOn_transferMatrix hH z))
  exact (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hH.le hg).mpr fun x hx ↦ by
      rw [transferMatrix_initial, transferMatrix_eq_one_add_intervalIntegral hH z x hx,
        ← intervalIntegral.integral_smul]

/-- Absolute continuity of `x ↦ transferMatrix H a x z` on `[a, b]`. -/
theorem absolutelyContinuousOnInterval_transferMatrix
    {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (z : ℂ) :
    AbsolutelyContinuousOnInterval (fun x ↦ transferMatrix H a x z) a b :=
  (ac_and_ae_hasDerivAt_transferMatrix hH z).1

/-- Almost everywhere derivative `M' = z (J H) M` for `transferMatrix H a · z` on `[a, b]`. -/
theorem ae_hasDerivAt_transferMatrix {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (z : ℂ) :
    ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt (fun x ↦ transferMatrix H a x z)
        (z • (symplecticJ * liftRealMatrix (H t)) * transferMatrix H a t z) t := by
  filter_upwards [(ac_and_ae_hasDerivAt_transferMatrix hH z).2] with t ht
  simpa only [smul_mul_assoc] using ht

/-- Almost everywhere canonical ODE `J M' = -z H M` for `transferMatrix` on `[a, b]`. -/
theorem ae_symplecticJ_mul_deriv_transferMatrix {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (z : ℂ) :
    ∀ᵐ t ∂volume.restrict (Icc a b),
      symplecticJ * deriv (fun x ↦ transferMatrix H a x z) t =
        -(z • liftRealMatrix (H t) * transferMatrix H a t z) := by
  filter_upwards [ae_hasDerivAt_transferMatrix hH z] with t ht
  rw [ht.deriv, smul_mul_assoc, mul_smul_comm, ← mul_assoc, ← mul_assoc, symplecticJ_sq]
  simp only [neg_mul, one_mul, smul_neg, smul_mul_assoc]

/-- $L^1$-Carathéodory Lipschitz condition for the matrix canonical system on `[a, b]`. -/
theorem isCaratheodoryLipschitzOn_canonicalSystem {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (z : ℂ) :
    ODE.IsCaratheodoryLipschitzOn
      (fun t (M : Matrix (Fin 2) (Fin 2) ℂ) ↦ z • (symplecticJ * liftRealMatrix (H t)) * M)
      a b (fun t ↦ ‖z‖ * ‖H t‖) := by
  refine ⟨hH.le, hH.integrableOn_norm.const_mul ‖z‖,
    Eventually.of_forall (fun _ ↦ mul_nonneg (norm_nonneg z) (norm_nonneg _)),
    fun M ↦ ?_, ?_, Eventually.of_forall fun t M N ↦ ?_⟩
  · exact ((smulComplexMatrixCLM z).continuous.mul continuous_const).comp_aestronglyMeasurable
      (integrableOn_symplecticJ_mul_liftRealMatrix hH.integrableOn).aestronglyMeasurable
  · simpa only [mul_zero] using integrableOn_zero
  · rw [← mul_sub, smul_mul_assoc, norm_smul]
    calc ‖z‖ * ‖(symplecticJ * liftRealMatrix (H t)) * (M - N)‖
        ≤ ‖z‖ * (‖symplecticJ * liftRealMatrix (H t)‖ * ‖M - N‖) :=
          mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg z)
      _ = ‖z‖ * ‖H t‖ * ‖M - N‖ := by rw [l2_opNorm_symplecticJ_mul_liftRealMatrix, mul_assoc]

/-- Uniqueness of continuous vector Volterra solutions via `transferMatrix H a x z *ᵥ u a`. -/
theorem eq_transferMatrix_mulVec {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (z : ℂ) {u : ℝ → Fin 2 → ℂ}
    (hu : ContinuousOn u (Icc a b))
    (hsol : ∀ x ∈ Icc a b,
      u x = u a + z • ∫ s in a..x, (symplecticJ * liftRealMatrix (H s)) *ᵥ u s) :
    ∀ x ∈ Icc a b, u x = transferMatrix H a x z *ᵥ u a := by
  let f : ℝ → (Fin 2 → ℂ) → (Fin 2 → ℂ) :=
    fun t v ↦ z • ((symplecticJ * liftRealMatrix (H t)) *ᵥ v)
  have hf : ODE.IsCaratheodoryLipschitzOn f a b (fun t ↦ 2 * ‖z‖ * ‖H t‖) := by
    refine ⟨hH.le, hH.integrableOn_norm.const_mul (2 * ‖z‖),
      Eventually.of_forall (fun _ ↦ by positivity), fun v ↦ ?_, ?_,
      Eventually.of_forall fun t v w ↦ ?_⟩
    · have hmulVec : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A *ᵥ v) :=
        continuous_pi fun i ↦ by
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          exact ((continuous_apply_apply i 0).mul continuous_const).add
            ((continuous_apply_apply i 1).mul continuous_const)
      have hsmul : Continuous (fun w : Fin 2 → ℂ ↦ z • w) :=
        continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)
      exact (hsmul.comp hmulVec).comp_aestronglyMeasurable
        (integrableOn_symplecticJ_mul_liftRealMatrix hH.integrableOn).aestronglyMeasurable
    · simpa only [f, Matrix.mulVec_zero, smul_zero] using integrableOn_zero
    · dsimp only [f]
      rw [← smul_sub, ← Matrix.mulVec_sub, norm_smul]
      calc ‖z‖ * ‖(symplecticJ * liftRealMatrix (H t)) *ᵥ (v - w)‖
          ≤ ‖z‖ * ((2 * ‖symplecticJ * liftRealMatrix (H t)‖) * ‖v - w‖) :=
            mul_le_mul_of_nonneg_left (l2_opNorm_mulVec_le _ _) (norm_nonneg z)
        _ = 2 * ‖z‖ * ‖H t‖ * ‖v - w‖ := by rw [l2_opNorm_symplecticJ_mul_liftRealMatrix]; ring
  have hu_sol : ∀ x ∈ Icc a b, u x = u a + ∫ s in a..x, f s (u s) := fun x hx ↦ by
    rw [hsol x hx, ← intervalIntegral.integral_smul]
  let Mv : ℝ → Fin 2 → ℂ := fun x ↦ transferMatrix H a x z *ᵥ u a
  have hMv_cont : ContinuousOn Mv (Icc a b) := continuousOn_pi.mpr fun i ↦ by
    simp only [Mv, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact (((entryCLM ℂ i 0).continuous.comp_continuousOn
      (continuousOn_transferMatrix hH z)).mul_const _).add
      (((entryCLM ℂ i 1).continuous.comp_continuousOn
        (continuousOn_transferMatrix hH z)).mul_const _)
  have hMv_sol : ∀ x ∈ Icc a b, Mv x = u a + ∫ s in a..x, f s (Mv s) := fun x hx ↦ by
    have hi : IntervalIntegrable
        (fun s ↦ (symplecticJ * liftRealMatrix (H s)) * transferMatrix H a s z) volume a x :=
      intervalIntegrable_of_integrableOn_Icc
        (integrableOn_mul_continuousOn_matrix
          (integrableOn_symplecticJ_mul_liftRealMatrix hH.integrableOn)
          (continuousOn_transferMatrix hH z))
        (left_mem_Icc.mpr hH.le) hx hx.1
    let Rv : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] (Fin 2 → ℂ) :=
      LinearMap.mkContinuous
        { toFun := fun M ↦ M *ᵥ u a
          map_add' := fun M N ↦ Matrix.add_mulVec M N (u a)
          map_smul' := fun (r : ℝ) M ↦ by simp [Matrix.smul_mulVec] }
        (2 * ‖u a‖) (fun M ↦ by
          calc ‖M *ᵥ u a‖ ≤ (2 * ‖M‖) * ‖u a‖ := l2_opNorm_mulVec_le M (u a)
            _ = (2 * ‖u a‖) * ‖M‖ := by ring)
    have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm Rv (hi.smul z)
    simp only [Pi.smul_apply] at hcomm
    change transferMatrix H a x z *ᵥ u a = _
    rw [transferMatrix_eq_one_add_intervalIntegral hH z x hx, Matrix.add_mulVec, Matrix.one_mulVec]
    congr 1
    change Rv (z • ∫ s in a..x, (symplecticJ * liftRealMatrix (H s)) * transferMatrix H a s z) = _
    rw [← intervalIntegral.integral_smul, ← hcomm]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    ext i; fin_cases i <;> simp [Rv, f, Mv, Fin.sum_univ_two, Matrix.mul_apply] <;> ring
  intro x hx
  exact (hf.eqOn_forwardSol_of_eq_add_intervalIntegral hu hu_sol hx).trans
    (hf.eqOn_forwardSol_of_eq_add_intervalIntegral hMv_cont hMv_sol hx).symm

/-- Uniqueness of continuous matrix Volterra solutions via `transferMatrix H a x z * U a`. -/
theorem transferMatrix_unique {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (z : ℂ) {U : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hU : ContinuousOn U (Icc a b))
    (hsol : ∀ x ∈ Icc a b,
      U x = U a + z • ∫ s in a..x, (symplecticJ * liftRealMatrix (H s)) * U s) :
    ∀ x ∈ Icc a b, U x = transferMatrix H a x z * U a := by
  intro x hx
  ext i j
  let colCLM : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] (Fin 2 → ℂ) :=
    LinearMap.mkContinuous
      { toFun := fun M k ↦ M k j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 (fun M ↦ by
        rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg M)]
        exact fun k ↦ Matrix.norm_apply_le_l2_opNorm M k j)
  have hcol_apply (M : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin 2) : colCLM M k = M k j := rfl
  let u : ℝ → Fin 2 → ℂ := fun t ↦ colCLM (U t)
  have hu_sol : ∀ t ∈ Icc a b,
      u t = u a + z • ∫ s in a..t, (symplecticJ * liftRealMatrix (H s)) *ᵥ u s := fun t ht ↦ by
    have hi : IntervalIntegrable
        (fun s ↦ (symplecticJ * liftRealMatrix (H s)) * U s) volume a t :=
      intervalIntegrable_of_integrableOn_Icc
        (integrableOn_mul_continuousOn_matrix
          (integrableOn_symplecticJ_mul_liftRealMatrix hH.integrableOn) hU)
        (left_mem_Icc.mpr hH.le) ht ht.1
    have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm colCLM hi
    have hmul (s : ℝ) : colCLM ((symplecticJ * liftRealMatrix (H s)) * U s) =
        (symplecticJ * liftRealMatrix (H s)) *ᵥ u s := by
      ext k; simp [hcol_apply, u, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    have ht_eq := congrArg colCLM (hsol t ht)
    simp only [map_add, colCLM.map_smul, ← hcomm, hmul] at ht_eq
    exact ht_eq
  have hcol := congrFun
    (eq_transferMatrix_mulVec hH z (colCLM.continuous.comp_continuousOn hU) hu_sol x hx) i
  simpa [hcol_apply, u, Matrix.mulVec, dotProduct, Matrix.mul_apply] using hcol

/-- Multiplicative cocycle identity for `transferMatrix` across `a ≤ x₁ ≤ x₂ ≤ b`. -/
theorem transferMatrix_cocycle {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x₁ x₂ : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx₁ : a ≤ x₁) (hx₁₂ : x₁ ≤ x₂) (hx₂ : x₂ ≤ b)
    (z : ℂ) :
    transferMatrix H a x₂ z = transferMatrix H x₁ x₂ z * transferMatrix H a x₁ z := by
  have hint_full : IntegrableOn
      (fun s ↦ (symplecticJ * liftRealMatrix (H s)) * transferMatrix H a s z) (Icc a b) :=
    integrableOn_mul_continuousOn_matrix
      (integrableOn_symplecticJ_mul_liftRealMatrix hH.integrableOn)
      (continuousOn_transferMatrix hH z)
  have hU_sol : ∀ x ∈ Icc x₁ b,
      transferMatrix H a x z =
        transferMatrix H a x₁ z +
          z • ∫ s in x₁..x, (symplecticJ * liftRealMatrix (H s)) * transferMatrix H a s z := by
    intro x hx
    have hax₁ := intervalIntegrable_of_integrableOn_Icc hint_full
      (left_mem_Icc.mpr hH.le) ⟨hx₁, hx₁₂.trans hx₂⟩ hx₁
    have hx₁x := intervalIntegrable_of_integrableOn_Icc hint_full
      ⟨hx₁, hx₁₂.trans hx₂⟩ ⟨hx₁.trans hx.1, hx.2⟩ hx.1
    have hadj := intervalIntegral.integral_add_adjacent_intervals hax₁ hx₁x
    rw [transferMatrix_eq_one_add_intervalIntegral hH z x ⟨hx₁.trans hx.1, hx.2⟩,
      transferMatrix_eq_one_add_intervalIntegral hH z x₁ ⟨hx₁, hx₁₂.trans hx₂⟩, ← hadj, smul_add]
    abel
  exact transferMatrix_unique (hH.mono hx₁ (hx₁₂.trans hx₂) le_rfl) z
    ((continuousOn_transferMatrix hH z).mono (Icc_subset_Icc_left hx₁))
    hU_sol x₂ ⟨hx₁₂, hx₂⟩

/-- Almost everywhere invariance of `transferMatrix` under modification of `H` on `[a, b]`. -/
theorem transferMatrix_congr_ae {H₁ H₂ : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ}
    (hae : ∀ᵐ t ∂volume.restrict (Icc a b), H₁ t = H₂ t) {x : ℝ} (hx : x ∈ Icc a b) (z : ℂ) :
    transferMatrix H₁ a x z = transferMatrix H₂ a x z := by
  have hterm : ∀ n : ℕ, ∀ t ∈ Icc a b,
      picardVolterraTerm H₁ a n t = picardVolterraTerm H₂ a n t := by
    intro n; induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro t ht
      rw [picardVolterraTerm_succ, picardVolterraTerm_succ]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with s hs hst
      rw [uIoc_of_le ht.1] at hst
      have hsb : s ∈ Icc a b := ⟨hst.1.le, hst.2.trans ht.2⟩
      rw [hs hsb, ih s hsb]
  simp only [transferMatrix_def]
  congr 1; ext n; rw [hterm n x hx]

end PicardVolterra

/-! ### 3. Symplectic Determinant, Exact Lagrange–Green Identity, and $J$-Positivity -/

section SymplecticLagrangeGreen

/-- Conservation of determinant `(transferMatrix H a x z).det = 1` for `x ∈ [a, b]`. -/
theorem det_transferMatrix {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b) (z : ℂ) :
    (transferMatrix H a x z).det = 1 := by
  let M : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ transferMatrix H a t z
  have hdetC : ContDiff ℝ 1 (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 0 0 * A 1 1 - A 0 1 * A 1 0) :=
    (((entryCLM ℂ 0 0).contDiff.mul (entryCLM ℂ 1 1).contDiff)).sub
      (((entryCLM ℂ 0 1).contDiff.mul (entryCLM ℂ 1 0).contDiff))
  have hd_ac : AbsolutelyContinuousOnInterval (fun t ↦ (M t).det) a b :=
    ((absolutelyContinuousOnInterval_transferMatrix hH z).comp_of_contDiffAt
      (fun _ _ ↦ hdetC.contDiffAt)).congr fun t _ ↦ (Matrix.det_fin_two (M t)).symm
  have hd_zero : ∀ᵐ t, t ∈ uIcc a b → HasDerivAt (fun s ↦ (M s).det) 0 t := by
    rw [uIcc_of_le hH.le, ← ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ae_hasDerivAt_transferMatrix hH z, ae_restrict_mem measurableSet_Icc]
      with t ht htm
    have h00 := (entryCLM ℂ 0 0).hasFDerivAt.comp_hasDerivAt t ht
    have h11 := (entryCLM ℂ 1 1).hasFDerivAt.comp_hasDerivAt t ht
    have h01 := (entryCLM ℂ 0 1).hasFDerivAt.comp_hasDerivAt t ht
    have h10 := (entryCLM ℂ 1 0).hasFDerivAt.comp_hasDerivAt t ht
    have hd := ((h00.mul h11).sub (h01.mul h10)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ Matrix.det_fin_two (M s))
    have hsym : H t 1 0 = H t 0 1 := congrFun₂ (hH.transpose_eq htm) 0 1
    refine hd.congr_deriv ?_
    simp only [Function.comp_apply, entryCLM_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, smul_eq_mul, symplecticJ_zero_zero, symplecticJ_zero_one,
      symplecticJ_one_zero, symplecticJ_one_one, liftRealMatrix_apply, zero_mul, neg_one_mul,
      zero_add, one_mul, add_zero, hsym]
    ring
  obtain ⟨C, hC⟩ := hd_ac.const_of_ae_hasDerivAt_zero hd_zero
  have hCa := hC a (uIcc_of_le hH.le ▸ left_mem_Icc.mpr hH.le)
  have hCx := hC x (uIcc_of_le hH.le ▸ hx)
  exact hCx.trans (hCa.symm.trans (by simp [M]))

/-- Symplectic conservation
`(transferMatrix H a x z)ᵀ * symplecticJ * transferMatrix H a x z = symplecticJ`. -/
theorem transpose_mul_symplecticJ_mul_transferMatrix {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b) (z : ℂ) :
    (transferMatrix H a x z)ᵀ * symplecticJ * transferMatrix H a x z = symplecticJ :=
  transpose_mul_symplecticJ_mul_of_det_eq_one (det_transferMatrix hH hx z)

/-- Membership of `z ↦ transferMatrix H a x z` in `IsEntireRealSL2` for `x ∈ [a, b]`. -/
theorem isEntireRealSL2_transferMatrix {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b) :
    IsEntireRealSL2 (fun z ↦ transferMatrix H a x z) :=
  (isEntireRealSL2_iff _).mpr
    ⟨differentiable_transferMatrix hH hx, fun z ↦ det_transferMatrix hH hx z,
      fun r i j ↦ transferMatrix_ofReal_im H a x r i j⟩

private lemma lagrangeGreen_deriv_alg (Ht : Matrix (Fin 2) (Fin 2) ℝ) (hHT : Htᵀ = Ht)
    (Mw Mz : Matrix (Fin 2) (Fin 2) ℂ) (w z : ℂ) :
    (w • (symplecticJ * liftRealMatrix Ht) * Mw)ᴴ * symplecticJ * Mz +
        Mwᴴ * symplecticJ * (z • (symplecticJ * liftRealMatrix Ht) * Mz) =
      (starRingEnd ℂ w - z) • (Mwᴴ * liftRealMatrix Ht * Mz) := by
  have hH_herm : (liftRealMatrix Ht)ᴴ = liftRealMatrix Ht := by
    rw [liftRealMatrix_conjTranspose, hHT]
  have ht1 : (w • (symplecticJ * liftRealMatrix Ht) * Mw)ᴴ * symplecticJ * Mz =
      (starRingEnd ℂ w) • (Mwᴴ * liftRealMatrix Ht * Mz) := by
    rw [smul_mul_assoc, Matrix.conjTranspose_smul, Complex.star_def, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, hH_herm, symplecticJ_conjTranspose]
    simp only [smul_mul_assoc, mul_neg, neg_mul, mul_assoc, symplecticJ_sq, neg_neg, one_mul]
  have ht2 : Mwᴴ * symplecticJ * (z • (symplecticJ * liftRealMatrix Ht) * Mz) =
      -(z • (Mwᴴ * liftRealMatrix Ht * Mz)) := by
    simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, ← mul_assoc symplecticJ symplecticJ,
      symplecticJ_sq, neg_mul, mul_neg, one_mul, smul_neg]
  rw [ht1, ht2, ← sub_eq_add_neg, sub_smul]

/-- Exact two-point Lagrange–Green identity for `transferMatrix` on `[a, x]`. -/
theorem lagrangeGreen_transferMatrix {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b) (w z : ℂ) :
    (transferMatrix H a x w)ᴴ * symplecticJ * transferMatrix H a x z - symplecticJ =
      (starRingEnd ℂ w - z) •
        ∫ t in a..x,
          (transferMatrix H a t w)ᴴ * liftRealMatrix (H t) * transferMatrix H a t z := by
  let L : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    (mulRightComplexMatrixCLM symplecticJ).comp conjTransposeCLM
  let G : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun t ↦ (transferMatrix H a t w)ᴴ * symplecticJ * transferMatrix H a t z
  let integrand : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun t ↦ (transferMatrix H a t w)ᴴ * liftRealMatrix (H t) * transferMatrix H a t z
  have hL_ac : AbsolutelyContinuousOnInterval (fun t ↦ L (transferMatrix H a t w)) a b :=
    L.lipschitzWith.comp_absolutelyContinuousOnInterval
      (absolutelyContinuousOnInterval_transferMatrix hH w)
  have hG_ac : AbsolutelyContinuousOnInterval G a x :=
    ((hL_ac.prodMk (absolutelyContinuousOnInterval_transferMatrix hH z)).comp_of_contDiffAt
      (φ := fun p : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ ↦ p.1 * p.2)
      fun _ _ ↦ contDiff_mul.contDiffAt).mono
      (by rw [uIcc_of_le hx.1, uIcc_of_le hH.le]; exact Icc_subset_Icc_right hx.2)
  have hG_deriv : ∀ᵐ t, t ∈ uIoc a x →
      HasDerivAt G ((starRingEnd ℂ w - z) • integrand t) t := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (ae_hasDerivAt_transferMatrix hH w),
      (ae_restrict_iff' measurableSet_Icc).mp (ae_hasDerivAt_transferMatrix hH z)]
      with t htw htz htm
    rw [uIoc_of_le hx.1] at htm
    have htb : t ∈ Icc a b := ⟨htm.1.le, htm.2.trans hx.2⟩
    have htwH := L.hasFDerivAt.comp_hasDerivAt t (htw htb)
    exact (htwH.mul (htz htb)).congr_deriv
      (lagrangeGreen_deriv_alg (H t) (hH.transpose_eq htb) _ _ w z)
  have heq := hG_ac.integral_eq_sub_of_ae_hasDerivAt hG_deriv
  have hGa : G a = symplecticJ := by simp [G]
  rw [intervalIntegral.integral_smul, hGa] at heq
  exact heq.symm

/-- Exact diagonal $J$-form integral formula for `jFormMatrix (transferMatrix H a x z)`. -/
theorem jFormMatrix_transferMatrix {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b) (z : ℂ) :
    jFormMatrix (transferMatrix H a x z) =
      (2 * z.im) •
        ∫ t in a..x,
          (transferMatrix H a t z)ᴴ * liftRealMatrix (H t) * transferMatrix H a t z := by
  rw [jFormMatrix_def, lagrangeGreen_transferMatrix hH hx z z, smul_smul, ← Complex.coe_smul]
  congr 1
  apply Complex.ext
  · simp; ring
  · simp

private lemma posSemidef_intervalIntegral {F : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a x : ℝ}
    (hax : a ≤ x) (hF_int : IntervalIntegrable F volume a x)
    (hF_psd : ∀ t ∈ Icc a x, (F t).PosSemidef) : (∫ t in a..x, F t).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v ↦ ?_⟩
  · rw [Matrix.IsHermitian, ← conjTransposeCLM_apply,
      ← ContinuousLinearMap.intervalIntegral_comp_comm conjTransposeCLM hF_int]
    exact intervalIntegral.integral_congr fun t ht ↦
      (hF_psd t (uIcc_of_le hax ▸ ht)).isHermitian.eq
  · let qCLM : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℂ :=
      LinearMap.mkContinuous
        { toFun := fun A ↦ star v ⬝ᵥ (A *ᵥ v)
          map_add' := fun A B ↦ by rw [Matrix.add_mulVec, dotProduct_add]
          map_smul' := fun (r : ℝ) A ↦ by
            simp only [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul, RingHom.id_apply] }
        (4 * ‖v‖ ^ 2) (fun A ↦ by
          have hv0 : ‖star v 0‖ ≤ ‖v‖ := by simpa using norm_le_pi_norm v 0
          have hv1 : ‖star v 1‖ ≤ ‖v‖ := by simpa using norm_le_pi_norm v 1
          have hAv := l2_opNorm_mulVec_le A v
          calc ‖star v ⬝ᵥ (A *ᵥ v)‖
              = ‖star v 0 * (A *ᵥ v) 0 + star v 1 * (A *ᵥ v) 1‖ := by
                simp [dotProduct, Fin.sum_univ_two]
            _ ≤ ‖star v 0‖ * ‖(A *ᵥ v) 0‖ + ‖star v 1‖ * ‖(A *ᵥ v) 1‖ :=
                (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul])
            _ ≤ ‖v‖ * ‖A *ᵥ v‖ + ‖v‖ * ‖A *ᵥ v‖ := by
                gcongr <;> exact norm_le_pi_norm (A *ᵥ v) _
            _ = 2 * ‖v‖ * ‖A *ᵥ v‖ := by ring
            _ ≤ 2 * ‖v‖ * ((2 * ‖A‖) * ‖v‖) := by gcongr
            _ = 4 * ‖v‖ ^ 2 * ‖A‖ := by ring)
    have hre_comm := ContinuousLinearMap.intervalIntegral_comp_comm (Complex.reCLM.comp qCLM) hF_int
    have him_comm := ContinuousLinearMap.intervalIntegral_comp_comm (Complex.imCLM.comp qCLM) hF_int
    have hre : 0 ≤ (star v ⬝ᵥ ((∫ t in a..x, F t) *ᵥ v)).re := by
      change 0 ≤ (Complex.reCLM.comp qCLM) (∫ t in a..x, F t)
      rw [← hre_comm]
      exact intervalIntegral.integral_nonneg hax fun t ht ↦
        (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hF_psd t ht)).2 v)).1
    have him : (star v ⬝ᵥ ((∫ t in a..x, F t) *ᵥ v)).im = 0 := by
      change (Complex.imCLM.comp qCLM) (∫ t in a..x, F t) = 0
      rw [← him_comm]
      calc ∫ t in a..x, (Complex.imCLM.comp qCLM) (F t)
          = ∫ _ in a..x, (0 : ℝ) := intervalIntegral.integral_congr fun t ht ↦
            (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp
              (hF_psd t (uIcc_of_le hax ▸ ht))).2 v)).2.symm
        _ = 0 := intervalIntegral.integral_zero
    exact Complex.le_def.mpr ⟨hre, him.symm⟩

/-- Positive semidefiniteness of `jFormMatrix (transferMatrix H a x z)` when `0 ≤ z.im`. -/
theorem posSemidef_jFormMatrix_transferMatrix_of_im_nonneg
    {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b) {z : ℂ} (hz : 0 ≤ z.im) :
    (jFormMatrix (transferMatrix H a x z)).PosSemidef := by
  let F : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun t ↦ (transferMatrix H a t z)ᴴ * liftRealMatrix (H t) * transferMatrix H a t z
  have hF_int : IntervalIntegrable F volume a x := by
    have hMz := continuousOn_transferMatrix hH z
    have hR := integrableOn_mul_continuousOn_matrix hH.integrableOn_liftRealMatrix hMz
    have hF_icc : IntegrableOn F (Icc a b) := by
      simpa only [F, mul_assoc, Function.comp_apply, conjTransposeCLM_apply] using
        integrableOn_continuousOn_mul_matrix (conjTransposeCLM.continuous.comp_continuousOn hMz) hR
    exact intervalIntegrable_of_integrableOn_Icc hF_icc (left_mem_Icc.mpr hH.le) hx hx.1
  have hF_psd : ∀ t ∈ Icc a x, (F t).PosSemidef := fun t ht ↦
    (posSemidef_liftRealMatrix_of_posSemidef
      (hH.posSemidef ⟨ht.1, ht.2.trans hx.2⟩)).conjTranspose_mul_mul_same
      (transferMatrix H a t z)
  rw [jFormMatrix_transferMatrix hH hx z]
  exact (posSemidef_intervalIntegral hx.1 hF_int hF_psd).smul (by linarith)

/-- Positive semidefiniteness of `jFormMatrix (transferMatrix H a x z)` on the upper half-plane. -/
theorem posSemidef_jFormMatrix_transferMatrix {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b)
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    (jFormMatrix (transferMatrix H a x z)).PosSemidef :=
  posSemidef_jFormMatrix_transferMatrix_of_im_nonneg hH hx (le_of_lt hz)

/-- Membership of `z ↦ transferMatrix H a x z` in `IsTransferMatrixFun` for `x ∈ [a, b]`. -/
theorem isTransferMatrixFun_transferMatrix {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b) :
    IsTransferMatrixFun (fun z ↦ transferMatrix H a x z) :=
  (isTransferMatrixFun_iff _).mpr
    ⟨isEntireRealSL2_transferMatrix hH hx, transferMatrix_zero H a x,
      fun _ hz ↦ posSemidef_jFormMatrix_transferMatrix hH hx hz⟩

end SymplecticLagrangeGreen

/-! ### 4. Constant-Matrix and Identity Witnesses -/

section ConstantWitnesses

private lemma liftRealMatrix_pow (A : Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ) :
    liftRealMatrix (A ^ n) = liftRealMatrix A ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, liftRealMatrix_mul, ih, pow_succ]

/-- Picard–Volterra iterates of a constant matrix Hamiltonian `fun _ ↦ C`. -/
theorem picardVolterraTerm_const (C : Matrix (Fin 2) (Fin 2) ℝ) (a : ℝ) (n : ℕ) (t : ℝ) :
    picardVolterraTerm (fun _ ↦ C) a n t =
      ((t - a) ^ n / (n.factorial : ℝ)) • (symplecticJReal * C) ^ n := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [picardVolterraTerm_succ]
    let M : Matrix (Fin 2) (Fin 2) ℝ := (symplecticJReal * C) ^ (n + 1)
    let smulM : ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ := (1 : ℝ →L[ℝ] ℝ).smulRight M
    have hf : IntervalIntegrable (fun s ↦ (s - a) ^ n / (n.factorial : ℝ)) volume a t :=
      (((continuous_id.sub continuous_const).pow n).div_const _).intervalIntegrable a t
    have hcongr : (fun s ↦ (symplecticJReal * C) * picardVolterraTerm (fun _ ↦ C) a n s) =
        fun s ↦ smulM ((s - a) ^ n / (n.factorial : ℝ)) := by
      refine funext fun s ↦ ?_
      dsimp only [smulM]
      rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, ih s, Matrix.mul_smul,
        ← pow_succ']
    have hint : ∫ s in a..t, (s - a) ^ n / (n.factorial : ℝ) =
        (t - a) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      rw [intervalIntegral.integral_div,
        intervalIntegral.integral_comp_sub_right (fun y ↦ y ^ n) a, sub_self, integral_pow,
        zero_pow (Nat.succ_ne_zero n), sub_zero, div_div, Nat.factorial_succ]
      push_cast; ring
    rw [hcongr, ContinuousLinearMap.intervalIntegral_comp_comm smulM hf, hint]
    rfl

/-- Picard–Volterra iterates of the constant identity Hamiltonian `fun _ ↦ 1`. -/
theorem picardVolterraTerm_const_one (a : ℝ) (n : ℕ) (t : ℝ) :
    picardVolterraTerm (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) a n t =
      ((t - a) ^ n / (n.factorial : ℝ)) • symplecticJReal ^ n := by
  simpa using picardVolterraTerm_const (1 : Matrix (Fin 2) (Fin 2) ℝ) a n t

private lemma symplecticJ_pow_even (k : ℕ) :
    symplecticJ ^ (2 * k) = (-1 : ℂ) ^ k • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_add, pow_add, ih, pow_two, symplecticJ_sq, smul_mul_assoc, one_mul, smul_neg,
      ← neg_smul, pow_succ, mul_neg_one]

private lemma symplecticJ_pow_odd (k : ℕ) :
    symplecticJ ^ (2 * k + 1) = (-1 : ℂ) ^ k • symplecticJ := by
  rw [pow_succ, symplecticJ_pow_even, smul_mul_assoc, one_mul]

private lemma tsum_even_eq_cos (w : ℂ) {f : ℕ → ℂ} (hodd : ∀ k, f (2 * k + 1) = 0)
    (heven : ∀ k, f (2 * k) = (-1 : ℂ) ^ k * w ^ (2 * k) / ((2 * k).factorial : ℂ)) :
    ∑' n : ℕ, f n = Complex.cos w := by
  have hsup : Function.support f ⊆ Set.range (fun k : ℕ ↦ 2 * k) := by
    intro n hn; by_contra hne
    have hne' : 2 * (n / 2) ≠ n := fun h ↦ hne ⟨n / 2, h⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    exact hn (hodd k)
  rw [← Function.Injective.tsum_eq (fun _ _ h ↦ by omega) hsup]
  simpa only [heven] using (Complex.hasSum_cos w).tsum_eq

private lemma tsum_odd_eq_sin (w : ℂ) {f : ℕ → ℂ} (heven : ∀ k, f (2 * k) = 0)
    (hodd : ∀ k, f (2 * k + 1) =
      (-1 : ℂ) ^ k * w ^ (2 * k + 1) / ((2 * k + 1).factorial : ℂ)) :
    ∑' n : ℕ, f n = Complex.sin w := by
  have hsup : Function.support f ⊆ Set.range (fun k : ℕ ↦ 2 * k + 1) := by
    intro n hn; by_contra hne
    have hne' : 2 * (n / 2) + 1 ≠ n := fun h ↦ hne ⟨n / 2, h⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    exact hn (heven k)
  rw [← Function.Injective.tsum_eq (fun _ _ h ↦ by omega) hsup]
  simpa only [hodd] using (Complex.hasSum_sin w).tsum_eq

/-- Trigonometric transfer matrix formula for the constant identity Hamiltonian on `[a, x]`. -/
theorem transferMatrix_const_one_eq (a x : ℝ) (z : ℂ) :
    transferMatrix (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) a x z =
      Matrix.of
        ![![Complex.cos (((x - a : ℝ) : ℂ) * z), -Complex.sin (((x - a : ℝ) : ℂ) * z)],
          ![Complex.sin (((x - a : ℝ) : ℂ) * z), Complex.cos (((x - a : ℝ) : ℂ) * z)]] := by
  let w : ℂ := ((x - a : ℝ) : ℂ) * z
  have hterm (n : ℕ) : z ^ n • liftRealMatrix (picardVolterraTerm (fun _ ↦ 1) a n x) =
      (w ^ n / (n.factorial : ℂ)) • symplecticJ ^ n := by
    rw [picardVolterraTerm_const_one, liftRealMatrix_smul, liftRealMatrix_pow,
      liftRealMatrix_symplecticJReal, smul_smul]
    congr 1; simp only [w, mul_pow, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
    ring
  have hsum : Summable (fun n : ℕ ↦ (w ^ n / (n.factorial : ℂ)) • symplecticJ ^ n) := by
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖w‖) fun n ↦ ?_
    rw [norm_smul, norm_div, norm_pow, Complex.norm_natCast]
    have hpow : ‖symplecticJ ^ n‖ ≤ 1 := by
      simpa [l2_opNorm_symplecticJ] using norm_pow_le symplecticJ n
    exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq (mul_one _)
  have hentry (i j : Fin 2) : transferMatrix (fun _ ↦ 1) a x z i j =
      ∑' n : ℕ, (w ^ n / (n.factorial : ℂ)) * (symplecticJ ^ n) i j := by
    rw [transferMatrix_def]; simp_rw [hterm]
    change (entryCLM ℂ i j) (∑' n : ℕ, (w ^ n / (n.factorial : ℂ)) • symplecticJ ^ n) = _
    rw [ContinuousLinearMap.map_tsum _ hsum]; rfl
  apply mat2_ext <;> rw [hentry]
  · exact tsum_even_eq_cos w (fun k ↦ by rw [symplecticJ_pow_odd]; simp)
      (fun k ↦ by rw [symplecticJ_pow_even]; simp; ring)
  · rw [← neg_neg (∑' n : ℕ, _), ← tsum_neg]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, neg_inj]
    exact tsum_odd_eq_sin w (fun k ↦ by rw [symplecticJ_pow_even]; simp)
      (fun k ↦ by rw [symplecticJ_pow_odd]; simp; ring)
  · exact tsum_odd_eq_sin w (fun k ↦ by rw [symplecticJ_pow_even]; simp)
      (fun k ↦ by rw [symplecticJ_pow_odd]; simp; ring)
  · exact tsum_even_eq_cos w (fun k ↦ by rw [symplecticJ_pow_odd]; simp)
      (fun k ↦ by rw [symplecticJ_pow_even]; simp; ring)

/-- Trigonometric transfer matrix formula for the constant identity Hamiltonian on `[0, x]`. -/
theorem transferMatrix_const_one (x : ℝ) (z : ℂ) :
    transferMatrix (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 x z =
      Matrix.of ![![Complex.cos ((x : ℂ) * z), -Complex.sin ((x : ℂ) * z)],
        ![Complex.sin ((x : ℂ) * z), Complex.cos ((x : ℂ) * z)]] := by
  simpa using transferMatrix_const_one_eq 0 x z

end ConstantWitnesses

end PaperLib.CanonicalSystem
