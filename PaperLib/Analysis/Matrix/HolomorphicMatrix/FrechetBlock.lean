module

public import PaperLib.Analysis.Matrix.HolomorphicMatrix.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.ExpTail
public import TauCeti.Analysis.SpecialFunctions.Exponential

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Matrix.Exponential.Block
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Data.Matrix.Block
import TauCeti.Topology.Algebra.Module.Matrix

/-!
# Block Upper-Triangular Functional Calculus and Fréchet Derivatives

For finite square matrices `A, E : Matrix n n ℂ` (or `Matrix n n ℝ` for the matrix exponential
and its order-one remainder `NormedSpace.expTail 1`), this module establishes Higham's block
upper-triangular identity for the Riesz–Dunford holomorphic functional calculus
`PaperLib.Matrix.holoCalc`, the analytic functional calculus `PaperLib.Matrix.analyticCalc`,
polynomial evaluation `Polynomial.aeval`, and the exponential functions `NormedSpace.exp` and
`NormedSpace.expTail 1`:
$$f\left(\begin{bmatrix} A & E \\ 0 & A \end{bmatrix}\right) =
  \begin{bmatrix} f(A) & L_f(A, E) \\ 0 & f(A) \end{bmatrix},$$
where `L_f(A, E)` is the Fréchet derivative of `X ↦ f(X)` at `A` in direction `E`.

## Main definitions

* `PaperLib.Matrix.polyFrechetDeriv`, `PaperLib.Matrix.holoCalcFrechet`,
  `PaperLib.Matrix.analyticCalcFrechet`.

## Main results

* `PaperLib.Matrix.isUnit_det_fromBlocks_zero₂₁`, `PaperLib.Matrix.fromBlocks_zero₂₁_inv`,
  `PaperLib.Matrix.spectrum_fromBlocks_self_zero₂₁_subset`,
  `PaperLib.Matrix.spectrum_fromBlocks_self_zero₂₁`: invertibility, block upper-triangular
  inverse, and spectral invariance `spectrum ℂ (fromBlocks A E 0 A) = spectrum ℂ A`.
* `PaperLib.Matrix.polyFrechetDeriv_def`, `PaperLib.Matrix.polyFrechetDeriv_zero_dir`,
  `PaperLib.Matrix.aeval_fromBlocks_self_zero₂₁`: polynomial Fréchet derivative and block
  upper-triangular identity for `Polynomial.aeval`.
* `PaperLib.Matrix.holoCalcFrechet_zero_dir`, `PaperLib.Matrix.holoCalcFrechet_apply`,
  `PaperLib.Matrix.holoCalc_fromBlocks_zero₂₁`,
  `PaperLib.Matrix.holoCalc_fromBlocks_zero₂₁_of_contDiffOn`: block upper-triangular identity and
  Fréchet operator for `PaperLib.Matrix.holoCalc`.
* `PaperLib.Matrix.analyticCalcFrechet_def`, `PaperLib.Matrix.analyticCalcFrechet_zero_dir`,
  `PaperLib.Matrix.analyticCalc_fromBlocks_zero₂₁`: specializations to
  `PaperLib.Matrix.analyticCalc`.
* `PaperLib.Matrix.exp_fromBlocks_self_zero₂₁`,
  `PaperLib.Matrix.expTail_one_fromBlocks_self_zero₂₁`: block upper-triangular identities for
  `NormedSpace.exp` and `NormedSpace.expTail 1` via `TauCeti.expFDeriv`.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Springer-Verlag, Berlin, 1995.
  DOI: `10.1007/978-3-642-66282-9`.
* R. Mathias, *A Chain Rule for Matrix Functions and Applications*, SIAM J. Matrix Anal. Appl.,
  1996. DOI: `10.1137/s0895479895283409`.
* N. J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, 2008.
  DOI: `10.1137/1.9780898717778`.
* R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press, 1991.
  DOI: `10.1017/cbo9780511840371`.
-/

public section

open Complex Filter Matrix Metric Set Topology TauCeti.Contour
open scoped Polynomial Matrix.Norms.Operator

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Block upper-triangular inverses and spectrum -/

section BlockAlgebra

private lemma fromBlocks_sub_blocks {m n R : Type*} [AddGroup R]
    (A A' : Matrix m m R) (B B' : Matrix m n R)
    (C C' : Matrix n m R) (D D' : Matrix n n R) :
    fromBlocks A B C D - fromBlocks A' B' C' D' =
      fromBlocks (A - A') (B - B') (C - C') (D - D') := by
  rw [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  simp [sub_eq_add_neg]

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {R : Type*} [CommRing R]

/-- A block upper-triangular matrix `fromBlocks A E 0 D` has unit determinant whenever `A` and `D`
have unit determinants. -/
theorem isUnit_det_fromBlocks_zero₂₁ (A : Matrix m m R) (E : Matrix m n R) (D : Matrix n n R)
    (hA : IsUnit A.det) (hD : IsUnit D.det) :
    IsUnit (fromBlocks A E 0 D).det := by
  rw [det_fromBlocks_zero₂₁]
  exact hA.mul hD

/-- Explicit block upper-triangular inverse of `fromBlocks A E 0 D` when `A` and `D` have unit
determinants. -/
theorem fromBlocks_zero₂₁_inv (A : Matrix m m R) (E : Matrix m n R) (D : Matrix n n R)
    (hA : IsUnit A.det) (hD : IsUnit D.det) :
    (fromBlocks A E 0 D)⁻¹ = fromBlocks A⁻¹ (-A⁻¹ * E * D⁻¹) 0 D⁻¹ := by
  refine _root_.Matrix.inv_eq_right_inv ?_
  rw [fromBlocks_multiply, _root_.Matrix.mul_nonsing_inv _ hA, _root_.Matrix.mul_nonsing_inv _ hD]
  simp only [_root_.Matrix.mul_zero, add_zero, _root_.Matrix.zero_mul, zero_add]
  have h12 : A * (-A⁻¹ * E * D⁻¹) + E * D⁻¹ = 0 := by
    calc A * (-A⁻¹ * E * D⁻¹) + E * D⁻¹
        = -((A * A⁻¹) * E * D⁻¹) + E * D⁻¹ := by simp [_root_.Matrix.mul_assoc]
      _ = -((1 : Matrix m m R) * E * D⁻¹) + E * D⁻¹ := by
          rw [_root_.Matrix.mul_nonsing_inv _ hA]
      _ = 0 := by simp
  rw [h12, ← fromBlocks_one]

/-- The complex spectrum of `fromBlocks A E 0 A` is always contained in `spectrum ℂ A`. -/
theorem spectrum_fromBlocks_self_zero₂₁_subset (A E : Matrix n n ℂ) :
    spectrum ℂ (fromBlocks A E 0 A) ⊆ spectrum ℂ A := by
  intro s hs hA
  rw [_root_.spectrum.mem_iff, isUnit_iff_isUnit_det] at hs
  rw [_root_.spectrum.mem_resolventSet_iff, isUnit_iff_isUnit_det] at hA
  apply hs
  have hsub : algebraMap ℂ (Matrix (n ⊕ n) (n ⊕ n) ℂ) s - fromBlocks A E 0 A =
      fromBlocks (s • (1 : Matrix n n ℂ) - A) (-E) 0 (s • (1 : Matrix n n ℂ) - A) := by
    rw [Algebra.algebraMap_eq_smul_one, ← fromBlocks_one, fromBlocks_smul, fromBlocks_sub_blocks]
    simp
  rw [hsub]
  have hA' : IsUnit (s • (1 : Matrix n n ℂ) - A).det := by
    simpa [Algebra.algebraMap_eq_smul_one] using hA
  exact isUnit_det_fromBlocks_zero₂₁ _ _ _ hA' hA'

/-- For any finite index type `n`, `spectrum ℂ (fromBlocks A E 0 A) = spectrum ℂ A`. -/
theorem spectrum_fromBlocks_self_zero₂₁ (A E : Matrix n n ℂ) :
    spectrum ℂ (fromBlocks A E 0 A) = spectrum ℂ A := by
  refine Subset.antisymm (spectrum_fromBlocks_self_zero₂₁_subset A E) fun s hs ↦ ?_
  rw [_root_.spectrum.mem_iff, isUnit_iff_isUnit_det] at hs ⊢
  intro hM
  apply hs
  have hsub : algebraMap ℂ (Matrix (n ⊕ n) (n ⊕ n) ℂ) s - fromBlocks A E 0 A =
      fromBlocks (s • (1 : Matrix n n ℂ) - A) (-E) 0 (s • (1 : Matrix n n ℂ) - A) := by
    rw [Algebra.algebraMap_eq_smul_one, ← fromBlocks_one, fromBlocks_smul, fromBlocks_sub_blocks]
    simp
  rw [hsub, det_fromBlocks_zero₂₁, isUnit_iff_ne_zero, mul_ne_zero_iff] at hM
  rw [Algebra.algebraMap_eq_smul_one, isUnit_iff_ne_zero]
  exact hM.1

end BlockAlgebra

/-! ### Polynomial block functional calculus -/

section PolynomialBlock

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {R : Type*} [CommRing R]

/-- Directional derivative of a matrix polynomial `X ↦ Polynomial.aeval X p` at `A` in direction
`E`. -/
noncomputable def polyFrechetDeriv (p : R[X]) (A E : Matrix n n R) : Matrix n n R :=
  p.sum fun k c ↦ c • ∑ m ∈ Finset.range k, A ^ m * E * A ^ (k - 1 - m)

/-- Unfolding lemma for `PaperLib.Matrix.polyFrechetDeriv`. -/
theorem polyFrechetDeriv_def (p : R[X]) (A E : Matrix n n R) :
    polyFrechetDeriv p A E =
      p.sum fun k c ↦ c • ∑ m ∈ Finset.range k, A ^ m * E * A ^ (k - 1 - m) := by
  rw [polyFrechetDeriv]

@[simp]
theorem polyFrechetDeriv_zero_dir (p : R[X]) (A : Matrix n n R) :
    polyFrechetDeriv p A 0 = 0 := by
  simp [polyFrechetDeriv_def, Polynomial.sum]

/-- **Block upper-triangular polynomial identity:** evaluating a polynomial `p` at
`fromBlocks A E 0 A` yields `fromBlocks (aeval A p) (polyFrechetDeriv p A E) 0 (aeval A p)`. -/
theorem aeval_fromBlocks_self_zero₂₁ (p : R[X]) (A E : Matrix n n R) :
    Polynomial.aeval (fromBlocks A E 0 A) p =
      fromBlocks (Polynomial.aeval A p) (polyFrechetDeriv p A E) 0 (Polynomial.aeval A p) := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum,
    Polynomial.eval₂_eq_sum, polyFrechetDeriv_def]
  induction p using Polynomial.induction_on' with
  | add q r hq hr =>
    have hsum : ∀ (f : ℕ → R → Matrix (n ⊕ n) (n ⊕ n) R),
        (∀ k, f k 0 = 0) → (∀ k a b, f k (a + b) = f k a + f k b) →
        (q + r).sum f = q.sum f + r.sum f :=
      fun f hf0 hfadd ↦ Polynomial.sum_add_index _ _ _ hf0 hfadd
    have hsum1 : ∀ (f : ℕ → R → Matrix n n R),
        (∀ k, f k 0 = 0) → (∀ k a b, f k (a + b) = f k a + f k b) →
        (q + r).sum f = q.sum f + r.sum f :=
      fun f hf0 hfadd ↦ Polynomial.sum_add_index _ _ _ hf0 hfadd
    rw [hsum _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_mul]),
      hsum1 _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_mul]),
      hsum1 _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_smul]),
      hq, hr, fromBlocks_add]
    simp
  | monomial k c =>
    simp only [Polynomial.sum_monomial_index, zero_smul, fromBlocks_zero,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, fromBlocks_zero₂₁_pow,
      fromBlocks_smul, smul_zero]

end PolynomialBlock

/-! ### Holomorphic and analytic block functional calculus and Fréchet derivatives -/

section HolomorphicBlock

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma resolvent_fromBlocks_self_zero₂₁ {s : ℂ} {A : Matrix n n ℂ} (E : Matrix n n ℂ)
    (hs : s ∉ spectrum ℂ A) :
    (s • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) - fromBlocks A E 0 A)⁻¹ =
      fromBlocks ((s • (1 : Matrix n n ℂ) - A)⁻¹)
        ((s • (1 : Matrix n n ℂ) - A)⁻¹ * E * (s • (1 : Matrix n n ℂ) - A)⁻¹)
        0 ((s • (1 : Matrix n n ℂ) - A)⁻¹) := by
  have hsub : s • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) - fromBlocks A E 0 A =
      fromBlocks (s • (1 : Matrix n n ℂ) - A) (-E) 0 (s • (1 : Matrix n n ℂ) - A) := by
    rw [← fromBlocks_one, fromBlocks_smul, fromBlocks_sub_blocks]
    simp
  have hA : IsUnit (s • (1 : Matrix n n ℂ) - A).det := by
    rw [_root_.spectrum.mem_iff, isUnit_iff_isUnit_det] at hs
    simpa [Algebra.algebraMap_eq_smul_one] using hs
  rw [hsub, fromBlocks_zero₂₁_inv _ _ _ hA hA]
  simp [neg_mul, mul_neg]

private noncomputable def symmToEuclideanCLM {k : Type*} [Fintype k] [DecidableEq k] :
    @ContinuousLinearMap ℂ ℂ _ _ (RingHom.id ℂ)
      (EuclideanSpace ℂ k →L[ℂ] EuclideanSpace ℂ k) _ _
      (Matrix k k ℂ) PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ _ _ where
  toLinearMap := (toEuclideanCLM (n := k) (𝕜 := ℂ)).symm.toAlgEquiv.toLinearMap
  cont := continuous_matrix fun i j ↦ by
    have hcont :=
      (toEuclideanCLM (n := k) (𝕜 := ℂ)).symm.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
    exact (continuous_apply j).comp ((continuous_apply i).comp hcont)

private lemma toEuclideanCLM_resolvent_eq {k : Type*} [Fintype k] [DecidableEq k]
    (M : Matrix k k ℂ) {s : ℂ} (hs : s ∉ spectrum ℂ M) :
    (toEuclideanCLM (n := k) (𝕜 := ℂ)).symm
        (_root_.resolvent (toEuclideanCLM (n := k) (𝕜 := ℂ) M) s) =
      (s • (1 : Matrix k k ℂ) - M)⁻¹ := by
  have hu_op : IsUnit (algebraMap ℂ (EuclideanSpace ℂ k →L[ℂ] EuclideanSpace ℂ k) s -
      toEuclideanCLM (n := k) (𝕜 := ℂ) M) := by
    rw [← AlgEquiv.spectrum_eq (toEuclideanCLM (n := k) (𝕜 := ℂ)).toAlgEquiv M,
      _root_.spectrum.mem_iff] at hs
    exact Classical.not_not.mp hs
  refine (_root_.Matrix.inv_eq_right_inv
    (A := s • (1 : Matrix k k ℂ) - M)
    (B := (toEuclideanCLM (n := k) (𝕜 := ℂ)).symm
      (_root_.resolvent (toEuclideanCLM (n := k) (𝕜 := ℂ) M) s)) ?_).symm
  apply EquivLike.injective (toEuclideanCLM (n := k) (𝕜 := ℂ))
  rw [map_mul, map_one, map_sub, map_smul, map_one, StarAlgEquiv.apply_symm_apply]
  change (algebraMap ℂ (EuclideanSpace ℂ k →L[ℂ] EuclideanSpace ℂ k) s -
    toEuclideanCLM (n := k) (𝕜 := ℂ) M) *
    Ring.inverse (algebraMap ℂ (EuclideanSpace ℂ k →L[ℂ] EuclideanSpace ℂ k) s -
      toEuclideanCLM (n := k) (𝕜 := ℂ) M) = 1
  exact Ring.mul_inverse_cancel _ hu_op

private lemma holoCalc_eq_cycle_integral {k : Type*} [Fintype k] [DecidableEq k]
    {U : Set ℂ} {φ : ℂ → ℂ} {M : Matrix k k ℂ} {C : Cycle}
    (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U)
    (hC : ((toEuclideanCLM (n := k) (𝕜 := ℂ) M).toLinearMap.toPMap ⊤).IsSpectralCycle
      (spectrum ℂ (toEuclideanCLM (n := k) (𝕜 := ℂ) M)) C)
    (hCU : C.IsIn U) (hnull : C.IsNullHomologous U) :
    holoCalc U φ M =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        C.integral (fun s ↦ φ s • (s • (1 : Matrix k k ℂ) - M)⁻¹) := by
  let _ : ENormedAddMonoid (Matrix k k ℂ) := NormedAddGroup.toENormedAddMonoid
  rw [holoCalc_def, ContinuousLinearMap.holoCalc_eq_rieszIntegral hU hφ hC hCU hnull,
    LinearPMap.rieszIntegral_def, map_smul]
  congr 1
  let L : (EuclideanSpace ℂ k →L[ℂ] EuclideanSpace ℂ k) →L[ℂ] Matrix k k ℂ :=
    { toLinearMap := (toEuclideanCLM (n := k) (𝕜 := ℂ)).symm.toAlgEquiv.toLinearMap
      cont := continuous_matrix fun i j ↦ by
        have hcont := (toEuclideanCLM (n := k) (𝕜 := ℂ)).symm.toAlgEquiv.toLinearMap
          |>.continuous_of_finiteDimensional
        exact (continuous_apply j).comp ((continuous_apply i).comp hcont) }
  let fop : ℂ → (EuclideanSpace ℂ k →L[ℂ] EuclideanSpace ℂ k) :=
    fun s ↦ φ s • ((toEuclideanCLM (n := k) (𝕜 := ℂ) M).toLinearMap.toPMap ⊤).resolvent s
  have hint : ∀ γ ∈ C.support, IntervalIntegrable
      (fun t ↦ deriv (Function.extend Subtype.val γ.toFun 0) t •
        fop (Function.extend Subtype.val γ.toFun 0 t))
      MeasureTheory.volume γ.a γ.b := by
    intro γ hγ
    refine Cycle.intervalIntegrable_of_mem_support ?_ hγ
    refine (hφ.continuousOn.mono (Cycle.isIn_iff.mp hCU)).smul ?_
    let T := (toEuclideanCLM (n := k) (𝕜 := ℂ) M).toLinearMap.toPMap ⊤
    exact T.analyticOnNhd_resolvent.continuousOn.mono (Cycle.isIn_iff.mp hC.isIn_resolventSet)
  have hcomm : C.integral (fun s ↦ L (fop s)) = L (C.integral fop) :=
    Cycle.integral_comp_comm hint L
  rw [show (toEuclideanCLM (n := k) (𝕜 := ℂ)).symm (C.integral fop) = C.integral (fun s ↦ L (fop s))
    from hcomm.symm]
  refine Cycle.integral_congr fun s hs ↦ ?_
  have hs_res : s ∈ _root_.resolventSet ℂ (toEuclideanCLM (n := k) (𝕜 := ℂ) M) :=
    ((toEuclideanCLM (n := k) (𝕜 := ℂ) M).mem_resolventSet_toPMap_top_iff s).mp
      (Cycle.isIn_iff.mp hC.isIn_resolventSet hs)
  have hsM : s ∉ spectrum ℂ M := by
    rw [_root_.spectrum.mem_resolventSet_iff, ← _root_.spectrum.notMem_iff,
      AlgEquiv.spectrum_eq] at hs_res
    exact hs_res
  simp only [L, fop, ContinuousLinearMap.coe_mk', AlgEquiv.toLinearMap_apply,
    StarAlgEquiv.coe_toAlgEquiv, map_smul,
    (toEuclideanCLM (n := k) (𝕜 := ℂ) M).resolvent_toPMap_top hs_res,
    toEuclideanCLM_resolvent_eq M hsM]

private lemma resolvent_continuousOn_matrix {k : Type*} [Fintype k] [DecidableEq k]
    (M : Matrix k k ℂ) {S : Set ℂ} (hS : ∀ s ∈ S, s ∉ spectrum ℂ M) :
    ContinuousOn (fun s ↦ (s • (1 : Matrix k k ℂ) - M)⁻¹) S := by
  let opM := toEuclideanCLM (n := k) (𝕜 := ℂ) M
  have hcont : ContinuousOn (fun s : ℂ ↦ symmToEuclideanCLM (_root_.resolvent opM s)) S := by
    refine symmToEuclideanCLM.continuous.comp_continuousOn ?_
    refine ((opM.toLinearMap.toPMap ⊤).analyticOnNhd_resolvent.continuousOn.mono ?_).congr
      fun s hs ↦ ?_
    · intro s hs
      rw [opM.mem_resolventSet_toPMap_top_iff, _root_.spectrum.mem_resolventSet_iff,
        ← _root_.spectrum.notMem_iff, AlgEquiv.spectrum_eq]
      exact hS s hs
    · have hs_res : s ∈ _root_.resolventSet ℂ opM := by
        rw [_root_.spectrum.mem_resolventSet_iff, ← _root_.spectrum.notMem_iff,
          AlgEquiv.spectrum_eq]
        exact hS s hs
      exact (opM.resolvent_toPMap_top hs_res).symm
  exact hcont.congr fun s hs ↦ (toEuclideanCLM_resolvent_eq M (hS s hs)).symm

private lemma holoCalc_fromBlocks_parts {U : Set ℂ} {φ : ℂ → ℂ} {A : Matrix n n ℂ}
    (E : Matrix n n ℂ) (hU : IsOpen U) (hAU : spectrum ℂ A ⊆ U) (hφ : DifferentiableOn ℂ φ U) :
    (holoCalc U φ (fromBlocks A E 0 A)).toBlocks₁₁ = holoCalc U φ A ∧
    (holoCalc U φ (fromBlocks A E 0 A)).toBlocks₂₁ = 0 ∧
    (holoCalc U φ (fromBlocks A E 0 A)).toBlocks₂₂ = holoCalc U φ A ∧
    (holoCalc U φ (fromBlocks A E 0 A)).toBlocks₁₂ =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        (ContinuousLinearMap.exists_isSpectralCycle_spectrum
          (T := toEuclideanCLM (n := n) (𝕜 := ℂ) A) hU
          (by rw [AlgEquiv.spectrum_eq]; exact hAU)).choose.integral
          (fun s ↦ φ s •
            ((s • (1 : Matrix n n ℂ) - A)⁻¹ * E * (s • (1 : Matrix n n ℂ) - A)⁻¹)) := by
  let _ : ENormedAddMonoid (Matrix n n ℂ) := NormedAddGroup.toENormedAddMonoid
  let _ : ENormedAddMonoid (Matrix (n ⊕ n) (n ⊕ n) ℂ) := NormedAddGroup.toENormedAddMonoid
  let opA := toEuclideanCLM (n := n) (𝕜 := ℂ) A
  let opM := toEuclideanCLM (n := n ⊕ n) (𝕜 := ℂ) (fromBlocks A E 0 A)
  let C := (ContinuousLinearMap.exists_isSpectralCycle_spectrum (T := opA) hU
    (by rw [AlgEquiv.spectrum_eq]; exact hAU)).choose
  obtain ⟨hCA, hCU, hnull⟩ := (ContinuousLinearMap.exists_isSpectralCycle_spectrum (T := opA) hU
    (by rw [AlgEquiv.spectrum_eq]; exact hAU)).choose_spec
  have hspA : spectrum ℂ opA = spectrum ℂ A := AlgEquiv.spectrum_eq _ A
  have hspM : spectrum ℂ opM = spectrum ℂ opA := by
    rw [AlgEquiv.spectrum_eq, AlgEquiv.spectrum_eq, spectrum_fromBlocks_self_zero₂₁]
  have hA_avoid : ∀ s ∈ C.trace, s ∉ spectrum ℂ A := fun s hs hsA ↦ by
    have hsR := (opA.mem_resolventSet_toPMap_top_iff s).mp
      (Cycle.isIn_iff.mp hCA.isIn_resolventSet hs)
    rw [_root_.spectrum.mem_resolventSet_iff, ← _root_.spectrum.notMem_iff, hspA] at hsR
    exact hsR hsA
  have hCM : (opM.toLinearMap.toPMap ⊤).IsSpectralCycle (spectrum ℂ opM) C := by
    rw [hspM]
    exact
      { isIn_resolventSet := Cycle.isIn_iff.mpr fun s hs ↦ by
          rw [opM.mem_resolventSet_toPMap_top_iff, _root_.spectrum.mem_resolventSet_iff,
            ← _root_.spectrum.notMem_iff, hspM]
          have hsR := (opA.mem_resolventSet_toPMap_top_iff s).mp
            (Cycle.isIn_iff.mp hCA.isIn_resolventSet hs)
          rw [_root_.spectrum.mem_resolventSet_iff, ← _root_.spectrum.notMem_iff] at hsR
          exact hsR
        subset_spectrum := by rw [opM.spectrum_toPMap_top, hspM]
        isCompact := hCA.isCompact
        isClosed_sdiff := by
          have hcl := hCA.isClosed_sdiff
          rw [opA.spectrum_toPMap_top] at hcl
          rw [opM.spectrum_toPMap_top, hspM]
          exact hcl
        windingNumber_eq_one := hCA.windingNumber_eq_one
        windingNumber_eq_zero := fun s hs ↦ by
          rw [opM.spectrum_toPMap_top, hspM] at hs
          nth_rw 1 [← opA.spectrum_toPMap_top] at hs
          exact hCA.windingNumber_eq_zero s hs }
  have hM_eq := holoCalc_eq_cycle_integral hU hφ hCM hCU hnull
  have hA_eq := holoCalc_eq_cycle_integral hU hφ hCA hCU hnull
  let g : ℂ → Matrix (n ⊕ n) (n ⊕ n) ℂ :=
    fun s ↦ φ s • (s • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) - fromBlocks A E 0 A)⁻¹
  have hcont_M : ContinuousOn g C.trace :=
    (hφ.continuousOn.mono (Cycle.isIn_iff.mp hCU)).smul
      (resolvent_continuousOn_matrix _ fun s hs hsM ↦
        hA_avoid s hs (spectrum_fromBlocks_self_zero₂₁_subset A E hsM))
  refine ⟨?_, ?_, ?_, ?_⟩
  · let L : Matrix (n ⊕ n) (n ⊕ n) ℂ →L[ℂ] Matrix n n ℂ :=
      { toLinearMap :=
          { toFun := _root_.Matrix.toBlocks₁₁,
            map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        cont := continuous_matrix fun i j ↦ continuous_id.matrix_elem (Sum.inl i) (Sum.inl j) }
    have hcomm := Cycle.integral_comp_comm (f := g)
      (fun γ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcont_M hγ) L
    rw [show (holoCalc U φ (fromBlocks A E 0 A)).toBlocks₁₁ = L (holoCalc U φ (fromBlocks A E 0 A))
      from rfl, hM_eq, hA_eq, map_smul,
      show L (C.integral _) = C.integral (fun z ↦ L (g z)) from hcomm.symm]
    congr 1
    refine Cycle.integral_congr fun s hs ↦ ?_
    change _root_.Matrix.toBlocks₁₁
      (φ s • (s • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) - fromBlocks A E 0 A)⁻¹) = _
    rw [resolvent_fromBlocks_self_zero₂₁ E (hA_avoid s hs)]
    rfl
  · let L : Matrix (n ⊕ n) (n ⊕ n) ℂ →L[ℂ] Matrix n n ℂ :=
      { toLinearMap :=
          { toFun := _root_.Matrix.toBlocks₂₁,
            map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        cont := continuous_matrix fun i j ↦ continuous_id.matrix_elem (Sum.inr i) (Sum.inl j) }
    have hcomm := Cycle.integral_comp_comm (f := g)
      (fun γ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcont_M hγ) L
    rw [show (holoCalc U φ (fromBlocks A E 0 A)).toBlocks₂₁ = L (holoCalc U φ (fromBlocks A E 0 A))
      from rfl, hM_eq, map_smul,
      show L (C.integral _) = C.integral (fun z ↦ L (g z)) from hcomm.symm]
    have hzero : C.integral (fun s ↦ L (g s)) = C.integral (fun _ ↦ (0 : Matrix n n ℂ)) :=
      Cycle.integral_congr fun s hs ↦ by
        change _root_.Matrix.toBlocks₂₁ (φ s •
          (s • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) - fromBlocks A E 0 A)⁻¹) = 0
        rw [resolvent_fromBlocks_self_zero₂₁ E (hA_avoid s hs)]
        ext i j
        simp [toBlocks₂₁]
    rw [hzero]
    simp [Cycle.integral_eq_sum_support]
  · let L : Matrix (n ⊕ n) (n ⊕ n) ℂ →L[ℂ] Matrix n n ℂ :=
      { toLinearMap :=
          { toFun := _root_.Matrix.toBlocks₂₂,
            map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        cont := continuous_matrix fun i j ↦ continuous_id.matrix_elem (Sum.inr i) (Sum.inr j) }
    have hcomm := Cycle.integral_comp_comm (f := g)
      (fun γ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcont_M hγ) L
    rw [show (holoCalc U φ (fromBlocks A E 0 A)).toBlocks₂₂ = L (holoCalc U φ (fromBlocks A E 0 A))
      from rfl, hM_eq, hA_eq, map_smul,
      show L (C.integral _) = C.integral (fun z ↦ L (g z)) from hcomm.symm]
    congr 1
    refine Cycle.integral_congr fun s hs ↦ ?_
    change _root_.Matrix.toBlocks₂₂
      (φ s • (s • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) - fromBlocks A E 0 A)⁻¹) = _
    rw [resolvent_fromBlocks_self_zero₂₁ E (hA_avoid s hs)]
    rfl
  · let L : Matrix (n ⊕ n) (n ⊕ n) ℂ →L[ℂ] Matrix n n ℂ :=
      { toLinearMap :=
          { toFun := _root_.Matrix.toBlocks₁₂,
            map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        cont := continuous_matrix fun i j ↦ continuous_id.matrix_elem (Sum.inl i) (Sum.inr j) }
    have hcomm := Cycle.integral_comp_comm (f := g)
      (fun γ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcont_M hγ) L
    rw [show (holoCalc U φ (fromBlocks A E 0 A)).toBlocks₁₂ = L (holoCalc U φ (fromBlocks A E 0 A))
      from rfl, hM_eq, map_smul,
      show L (C.integral _) = C.integral (fun z ↦ L (g z)) from hcomm.symm]
    congr 1
    refine Cycle.integral_congr fun s hs ↦ ?_
    change _root_.Matrix.toBlocks₁₂
      (φ s • (s • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) - fromBlocks A E 0 A)⁻¹) = _
    rw [resolvent_fromBlocks_self_zero₂₁ E (hA_avoid s hs)]
    rfl

/-- The **Fréchet derivative** of `X ↦ PaperLib.Matrix.holoCalc U φ X` at `A : Matrix n n ℂ` as a
continuous `ℂ`-linear map `Matrix n n ℂ →L[ℂ] Matrix n n ℂ`, defined via the contour integral of
`φ(s) (s I - A)⁻¹ E (s I - A)⁻¹` along a spectral cycle isolating `spectrum ℂ A` in `U` (and `0`
outside that locus). -/
noncomputable def holoCalcFrechet (U : Set ℂ) (φ : ℂ → ℂ) (A : Matrix n n ℂ) :
    Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
  @dite _ (Nonempty n ∧ IsOpen U ∧ spectrum ℂ A ⊆ U ∧ DifferentiableOn ℂ φ U)
    (Classical.propDecidable _)
    (fun h ↦
      have : Nonempty n := h.1
      LinearMap.toContinuousLinearMap
        { toFun := fun E ↦ (holoCalc U φ (fromBlocks A E 0 A)).toBlocks₁₂
          map_add' := fun E₁ E₂ ↦ by
            obtain ⟨_, _, _, h1⟩ := holoCalc_fromBlocks_parts E₁ h.2.1 h.2.2.1 h.2.2.2
            obtain ⟨_, _, _, h2⟩ := holoCalc_fromBlocks_parts E₂ h.2.1 h.2.2.1 h.2.2.2
            obtain ⟨_, _, _, h12⟩ := holoCalc_fromBlocks_parts (E₁ + E₂) h.2.1 h.2.2.1 h.2.2.2
            rw [h1, h2, h12, ← smul_add]
            congr 1
            let opA := toEuclideanCLM (n := n) (𝕜 := ℂ) A
            let C := (ContinuousLinearMap.exists_isSpectralCycle_spectrum (T := opA) h.2.1
              (by rw [AlgEquiv.spectrum_eq]; exact h.2.2.1)).choose
            obtain ⟨hCA, hCU, _⟩ := (ContinuousLinearMap.exists_isSpectralCycle_spectrum
              (T := opA) h.2.1 (by rw [AlgEquiv.spectrum_eq]; exact h.2.2.1)).choose_spec
            have hA_avoid : ∀ s ∈ C.trace, s ∉ spectrum ℂ A := fun s hs hsA ↦ by
              have hsR := (opA.mem_resolventSet_toPMap_top_iff s).mp
                (Cycle.isIn_iff.mp hCA.isIn_resolventSet hs)
              rw [_root_.spectrum.mem_resolventSet_iff, ← _root_.spectrum.notMem_iff,
                AlgEquiv.spectrum_eq] at hsR
              exact hsR hsA
            have hc : ∀ E, ContinuousOn (fun s ↦ φ s •
                ((s • (1 : Matrix n n ℂ) - A)⁻¹ * E * (s • (1 : Matrix n n ℂ) - A)⁻¹)) C.trace :=
              fun E ↦ (h.2.2.2.continuousOn.mono (Cycle.isIn_iff.mp hCU)).smul
                (((resolvent_continuousOn_matrix A hA_avoid).mul continuousOn_const).mul
                  (resolvent_continuousOn_matrix A hA_avoid))
            rw [← Cycle.integral_add (hc E₁) (hc E₂)]
            refine Cycle.integral_congr fun s _ ↦ ?_
            simp only [_root_.Matrix.mul_add, _root_.Matrix.add_mul, smul_add]
          map_smul' := fun c E ↦ by
            obtain ⟨_, _, _, hE⟩ := holoCalc_fromBlocks_parts E h.2.1 h.2.2.1 h.2.2.2
            obtain ⟨_, _, _, hcE⟩ := holoCalc_fromBlocks_parts (c • E) h.2.1 h.2.2.1 h.2.2.2
            rw [hE, hcE, RingHom.id_apply, smul_comm]
            congr 1
            rw [← Cycle.integral_smul]
            refine Cycle.integral_congr fun s _ ↦ ?_
            simp only [_root_.Matrix.mul_smul, _root_.Matrix.smul_mul, smul_smul, mul_comm] })
    (fun _ ↦ 0)

@[simp]
theorem holoCalcFrechet_zero_dir (U : Set ℂ) (φ : ℂ → ℂ) (A : Matrix n n ℂ) :
    holoCalcFrechet U φ A 0 = 0 :=
  map_zero (holoCalcFrechet U φ A)

/-- Unfolding lemma for `PaperLib.Matrix.holoCalcFrechet` on the holomorphicity locus. -/
theorem holoCalcFrechet_apply {U : Set ℂ} {φ : ℂ → ℂ} {A : Matrix n n ℂ}
    (hU : IsOpen U) (hAU : spectrum ℂ A ⊆ U) (hφ : DifferentiableOn ℂ φ U)
    (E : Matrix n n ℂ) :
    holoCalcFrechet U φ A E = (holoCalc U φ (fromBlocks A E 0 A)).toBlocks₁₂ := by
  by_cases hn : Nonempty n
  · rw [holoCalcFrechet, dite_eq_left ⟨hn, hU, hAU, hφ⟩]
    rfl
  · have : IsEmpty n := not_nonempty_iff.mp hn
    exact Subsingleton.elim _ _

/-- **Higham's block upper-triangular holomorphic functional calculus identity:** for `φ`
holomorphic on an open neighborhood `U` of `spectrum ℂ A`, evaluating `holoCalc U φ` on the block
upper-triangular matrix `fromBlocks A E 0 A` yields `holoCalc U φ A` on the diagonal blocks and
`holoCalcFrechet U φ A E` in the superdiagonal block. -/
theorem holoCalc_fromBlocks_zero₂₁ {U : Set ℂ} {φ : ℂ → ℂ} {A : Matrix n n ℂ}
    (E : Matrix n n ℂ) (hU : IsOpen U) (hAU : spectrum ℂ A ⊆ U) (hφ : DifferentiableOn ℂ φ U) :
    holoCalc U φ (fromBlocks A E 0 A) =
      fromBlocks (holoCalc U φ A) (holoCalcFrechet U φ A E) 0 (holoCalc U φ A) := by
  by_cases hn : Nonempty n
  · obtain ⟨h11, h21, h22, _⟩ := holoCalc_fromBlocks_parts E hU hAU hφ
    rw [holoCalcFrechet_apply hU hAU hφ E]
    conv_lhs => rw [← fromBlocks_toBlocks (holoCalc U φ (fromBlocks A E 0 A)), h11, h21, h22]
  · have : IsEmpty n := not_nonempty_iff.mp hn
    exact Subsingleton.elim _ _

/-- Specialization of `PaperLib.Matrix.holoCalc_fromBlocks_zero₂₁` under `ContDiffOn ℂ k φ U`
with `k ≠ 0` (in particular `k = 2 * Fintype.card n - 1` when `1 ≤ Fintype.card n`). -/
theorem holoCalc_fromBlocks_zero₂₁_of_contDiffOn {U : Set ℂ} {φ : ℂ → ℂ} {A : Matrix n n ℂ}
    (E : Matrix n n ℂ) {k : WithTop ℕ∞} (hk : k ≠ 0)
    (hU : IsOpen U) (hAU : spectrum ℂ A ⊆ U) (hφ : ContDiffOn ℂ k φ U) :
    holoCalc U φ (fromBlocks A E 0 A) =
      fromBlocks (holoCalc U φ A) (holoCalcFrechet U φ A E) 0 (holoCalc U φ A) :=
  holoCalc_fromBlocks_zero₂₁ E hU hAU (hφ.differentiableOn hk)

/-- The **Fréchet derivative** of `X ↦ PaperLib.Matrix.analyticCalc φ X` at
`A : Matrix n n ℂ`. -/
noncomputable def analyticCalcFrechet (φ : ℂ → ℂ) (A : Matrix n n ℂ) :
    Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
  holoCalcFrechet {z : ℂ | AnalyticAt ℂ φ z} φ A

/-- Unfolding lemma for `PaperLib.Matrix.analyticCalcFrechet`. -/
theorem analyticCalcFrechet_def (φ : ℂ → ℂ) (A : Matrix n n ℂ) :
    analyticCalcFrechet φ A = holoCalcFrechet {z : ℂ | AnalyticAt ℂ φ z} φ A := by
  rw [analyticCalcFrechet]

@[simp]
theorem analyticCalcFrechet_zero_dir (φ : ℂ → ℂ) (A : Matrix n n ℂ) :
    analyticCalcFrechet φ A 0 = 0 :=
  map_zero (analyticCalcFrechet φ A)

/-- **Block upper-triangular analytic functional calculus identity:** when `φ` is complex-analytic
at every point of `spectrum ℂ A`, `analyticCalc φ (fromBlocks A E 0 A)` equals
`fromBlocks (analyticCalc φ A) (analyticCalcFrechet φ A E) 0 (analyticCalc φ A)`. -/
theorem analyticCalc_fromBlocks_zero₂₁ {φ : ℂ → ℂ} {A : Matrix n n ℂ} (E : Matrix n n ℂ)
    (hφ : ∀ μ ∈ spectrum ℂ A, AnalyticAt ℂ φ μ) :
    analyticCalc φ (fromBlocks A E 0 A) =
      fromBlocks (analyticCalc φ A) (analyticCalcFrechet φ A E) 0 (analyticCalc φ A) := by
  rw [analyticCalc_def, analyticCalc_def, analyticCalcFrechet_def]
  exact holoCalc_fromBlocks_zero₂₁ E (isOpen_analyticAt ℂ φ) hφ
    fun _ hz ↦ hz.differentiableAt.differentiableWithinAt

end HolomorphicBlock

/-! ### Exponential and order-one exponential remainder block identities -/

section ExponentialBlock

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Block upper-triangular matrix exponential identity:**
`exp (fromBlocks A E 0 A) = fromBlocks (exp A) (TauCeti.expFDeriv ℝ A E) 0 (exp A)`. -/
theorem exp_fromBlocks_self_zero₂₁ (A E : Matrix n n ℝ) :
    NormedSpace.exp (fromBlocks A E 0 A) =
      fromBlocks (NormedSpace.exp A) (TauCeti.expFDeriv ℝ A E) 0 (NormedSpace.exp A) := by
  rw [_root_.Matrix.exp_fromBlocks_zero₂₁, TauCeti.expFDeriv_apply_eq_integral]
  rfl

/-- **Block upper-triangular modified matrix exponential identity:** for `expTail 1 X = exp X - 1`,
`expTail 1 (fromBlocks A E 0 A) = fromBlocks (expTail 1 A) (TauCeti.expFDeriv ℝ A E) 0
(expTail 1 A)`. -/
theorem expTail_one_fromBlocks_self_zero₂₁ (A E : Matrix n n ℝ) :
    NormedSpace.expTail 1 (fromBlocks A E 0 A) =
      fromBlocks (NormedSpace.expTail 1 A) (TauCeti.expFDeriv ℝ A E) 0
        (NormedSpace.expTail 1 A) := by
  rw [NormedSpace.expTail_def, NormedSpace.expTail_def, Finset.sum_range_one,
    Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, one_smul,
    pow_zero, pow_zero, exp_fromBlocks_self_zero₂₁, ← fromBlocks_one, fromBlocks_sub_blocks]
  simp

end ExponentialBlock

/-! ### Private non-vacuity and sharpness witnesses -/

section Witnesses

-- Concrete `Fin 2` non-vacuity and non-commuting witness for `holoCalc_fromBlocks_zero₂₁`
-- with `φ(z) = z ^ 2`: on `A = !![0, 1; 0, 0]` and `E = !![0, 0; 1, 0]`, the `(1, 2)`-block of
-- `(fromBlocks A E 0 A) ^ 2` equals `A * E + E * A = 1 ≠ 2 • A * E = 0`.
private theorem holoCalc_fromBlocks_jordanTwo_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := _root_.Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    let E : Matrix (Fin 2) (Fin 2) ℂ := _root_.Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
    holoCalc Set.univ (fun z ↦ z ^ 2) (fromBlocks A E 0 A) =
      fromBlocks (holoCalc Set.univ (fun z ↦ z ^ 2) A) 1 0
        (holoCalc Set.univ (fun z ↦ z ^ 2) A) ∧
      holoCalcFrechet Set.univ (fun z ↦ z ^ 2) A E = 1 ∧
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 := by
  intro A E
  have hcalc2 : holoCalc Set.univ (fun z ↦ z ^ 2) (fromBlocks A E 0 A) =
      (fromBlocks A E 0 A) ^ 2 :=
    holoCalc_pow isOpen_univ (subset_univ _) 2
  have hAE : A * E + E * A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, E, _root_.Matrix.mul_apply]
  have hblock : (fromBlocks A E 0 A) ^ 2 = fromBlocks (A ^ 2) (A * E + E * A) 0 (A ^ 2) := by
    rw [sq, fromBlocks_multiply]
    simp [sq, add_comm]
  have h12 : holoCalcFrechet Set.univ (fun z ↦ z ^ 2) A E = 1 := by
    rw [holoCalcFrechet_apply isOpen_univ (subset_univ _)
      (differentiable_pow 2).differentiableOn E, hcalc2, hblock, hAE, toBlocks_fromBlocks₁₂]
  refine ⟨?_, h12, one_ne_zero⟩
  rw [holoCalc_fromBlocks_zero₂₁ E isOpen_univ (subset_univ _)
    (differentiable_pow 2).differentiableOn, h12]

-- Concrete `Fin 1` non-vacuity witness for `expTail_one_fromBlocks_self_zero₂₁`:
-- on `A = 0` and `E = 1`, `expTail 1 (fromBlocks 0 1 0 0) = fromBlocks 0 1 0 0`.
private theorem expTail_one_fromBlocks_finOne_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let E : Matrix (Fin 1) (Fin 1) ℝ := 1
    NormedSpace.expTail 1 (fromBlocks A E 0 A) = fromBlocks 0 1 0 0 ∧
      TauCeti.expFDeriv ℝ A E = 1 := by
  intro A E
  have hfd : TauCeti.expFDeriv ℝ A E = 1 := by
    dsimp only [A, E]
    rw [TauCeti.expFDeriv_zero]
    rfl
  refine ⟨?_, hfd⟩
  rw [expTail_one_fromBlocks_self_zero₂₁, hfd]
  simp [A, NormedSpace.expTail_apply_zero_succ]

end Witnesses

end PaperLib.Matrix
