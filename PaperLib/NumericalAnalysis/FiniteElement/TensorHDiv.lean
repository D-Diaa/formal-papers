module
public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import PaperLib.Analysis.Sobolev.GagliardoWsp
public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.ComplexBrezzi
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.LinearAlgebra.Matrix.Trace
import PaperLib.Analysis.EllipticBoundarySystems.BogovskiiGluing
import PaperLib.Analysis.EllipticBoundarySystems.BogovskiiStar
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
/-!
# Row-Wise Tensor `H(div; Ω)` Spaces, Deviatoric Coercivity, and Sesquilinear LBB Stability

Hilbert-space theory over `[RCLike 𝕜]` for row-wise tensor `H(div; Ω; 𝕜^{d×d})` spaces on open
domains `Ω ⊆ ℝ^d`, deviatoric–spherical decompositions, zero-mean trace splitting, Boffi–Brezzi–
Fortin deviatoric–divergence coercivity, sesquilinear LBB stability, and the `H^r(Ω)` scale.

## Main declarations
* `VecL2`, `MatL2`, `matColon`, `vecDot`, `vecDyadic`, `matDev`, `matTraceL`, `diagScalarMatL`,
  `constIdMatL`, `matDevL`, `tensorHDivSubmodule`, `TensorHDiv`, `tensorValL`, `tensorDivL`.
* `mkTensorHDiv`, `TensorHDiv.ext`, `ofRowSobolevH1L`, `ofRealTensorHDivL`, `projTensorHDivL`,
  `ofRowSobolevH1PairL`, `scalarIdTensorHDiv`, `constIdTensorHDivL`, `TensorHDivZero`,
  `tensorHDivZeroProjL`, `exists_deviatoric_div_coercive`,
  `not_deviatoric_div_coercive_on_full_tensorHDiv`, `tensorDivSesqForm`,
  `exists_rowSobolevH1_tensorDivL_eq`, `satisfiesSesqLBB_tensorDivSesqForm`.
* `MemSobolevHs`, `sobolevHsNorm`, `MemVecSobolevHs`, `vecSobolevHsNorm`, `MemMatSobolevHs`,
  `matSobolevHsNorm`, `memSobolevHs_iff_re_im`, `sobolevHsNorm_sq_eq_re_add_im`.
-/
public section
noncomputable section
namespace FiniteElement
open Bornology MeasureTheory Metric Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal
attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace
private abbrev L2Ω (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :=
  Lp 𝕜 2 (volume.restrict (SetLike.coe Ω))
/-! ### 1. Vector and Tensor `L²` Spaces and Deviatoric Algebra -/
/-- Vector-valued Lebesgue space `L²(Ω; 𝕜^d)` equipped with the Euclidean `ℓ²`-product norm. -/
abbrev VecL2 (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :=
  PiLp 2 (fun _ : Fin d ↦ Lp 𝕜 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
/-- Tensor-valued Lebesgue space `L²(Ω; 𝕜^{d×d})` equipped with the Frobenius `ℓ²`-product norm. -/
abbrev MatL2 (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :=
  PiLp 2 fun _ : Fin d ↦ PiLp 2 fun _ : Fin d ↦
    Lp 𝕜 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
section AlgebraAndMatL2
variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
/-- Hermitian Frobenius matrix contraction `A : B = ∑ i, ∑ j, A i j * conj (B i j)`. -/
def matColon (A B : Matrix (Fin d) (Fin d) 𝕜) : 𝕜 :=
  ∑ i : Fin d, ∑ j : Fin d, A i j * starRingEnd 𝕜 (B i j)
/-- Hermitian dot product `s · r = ∑ i, s i * conj (r i)` on `EuclideanSpace 𝕜 (Fin d)`. -/
def vecDot (s r : EuclideanSpace 𝕜 (Fin d)) : 𝕜 := ∑ i : Fin d, s i * starRingEnd 𝕜 (r i)
theorem vecDot_eq_inner (s r : EuclideanSpace 𝕜 (Fin d)) : vecDot s r = ⟪r, s⟫_𝕜 := by
  simp only [vecDot, PiLp.inner_apply, RCLike.inner_apply]
/-- Dyadic outer product `(s ⊗ r) i j = s i * conj (r j)` on `EuclideanSpace 𝕜 (Fin d)`. -/
def vecDyadic (s r : EuclideanSpace 𝕜 (Fin d)) : Matrix (Fin d) (Fin d) 𝕜 :=
  Matrix.of fun i j ↦ s i * starRingEnd 𝕜 (r j)
@[simp, grind =] theorem vecDyadic_apply (s r : EuclideanSpace 𝕜 (Fin d)) (i j : Fin d) :
    vecDyadic s r i j = s i * starRingEnd 𝕜 (r j) := by rfl
/-- Deviatoric part `A^d = A - (d⁻¹ * tr A) • 1` of a `d × d` matrix over `𝕜`. -/
def matDev (A : Matrix (Fin d) (Fin d) 𝕜) : Matrix (Fin d) (Fin d) 𝕜 :=
  A - ((d : 𝕜)⁻¹ * Matrix.trace A) • (1 : Matrix (Fin d) (Fin d) 𝕜)
@[simp, grind =] theorem matDev_apply (A : Matrix (Fin d) (Fin d) 𝕜) (i j : Fin d) :
    matDev A i j = A i j - ((d : 𝕜)⁻¹ * Matrix.trace A) * (1 : Matrix _ _ 𝕜) i j := by simp [matDev]
@[simp, grind =] theorem trace_vecDyadic (s r : EuclideanSpace 𝕜 (Fin d)) :
    Matrix.trace (vecDyadic s r) = vecDot s r := by simp [Matrix.trace, vecDot]
@[simp] theorem trace_matDev (hd : 0 < d) (A : Matrix (Fin d) (Fin d) 𝕜) :
    Matrix.trace (matDev A) = 0 := by
  rw [matDev, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
    mul_comm ((d : 𝕜)⁻¹), mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd.ne'), mul_one,
    sub_self]
@[simp] theorem matDev_idempotent (A : Matrix (Fin d) (Fin d) 𝕜) :
    matDev (matDev A) = matDev A := by
  rcases Nat.eq_zero_or_pos d with rfl | hd; · ext i; exact Fin.elim0 i
  rw [matDev, trace_matDev hd A, mul_zero, zero_smul, sub_zero]
@[simp] theorem matDev_one : matDev (1 : Matrix (Fin d) (Fin d) 𝕜) = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd; · ext i; exact Fin.elim0 i
  rw [matDev, Matrix.trace_one, Fintype.card_fin, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd.ne'),
    one_smul, sub_self]
private lemma matColon_conj_symm (A B : Matrix (Fin d) (Fin d) 𝕜) :
    starRingEnd 𝕜 (matColon A B) = matColon B A := by
  simp only [matColon, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
private lemma matColon_expand_right (A B : Matrix (Fin d) (Fin d) 𝕜) : matColon A (matDev B) =
    matColon A B - (d : 𝕜)⁻¹ * Matrix.trace A * starRingEnd 𝕜 (Matrix.trace B) := by
  have h1 : (∑ i : Fin d, ∑ j : Fin d, A i j * starRingEnd 𝕜 ((1 : Matrix _ _ 𝕜) i j)) = A.trace :=
    by simp [Matrix.one_apply, apply_ite (starRingEnd 𝕜), Matrix.trace]
  simp only [matColon, matDev_apply, map_sub, map_mul, RCLike.conj_inv, RCLike.conj_natCast,
    mul_sub, Finset.sum_sub_distrib]; congr 1
  rw [← h1, mul_assoc, mul_comm (∑ i : Fin d, _), ← mul_assoc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma matColon_expand_left (A B : Matrix (Fin d) (Fin d) 𝕜) : matColon (matDev A) B =
    matColon A B - (d : 𝕜)⁻¹ * Matrix.trace A * starRingEnd 𝕜 (Matrix.trace B) := by
  rw [← matColon_conj_symm B (matDev A), matColon_expand_right B A, map_sub, matColon_conj_symm,
    map_mul, map_mul, RCLike.conj_inv, RCLike.conj_natCast, RingHomCompTriple.comp_apply,
    RingHom.id_apply]; ring
theorem matColon_matDev_right (A B : Matrix (Fin d) (Fin d) 𝕜) :
    matColon A (matDev B) = matColon (matDev A) (matDev B) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd; · simp [matColon]
  rw [matColon_expand_right (matDev A) B, trace_matDev hd A, mul_zero, zero_mul, sub_zero,
    matColon_expand_left A B, matColon_expand_right A B]
theorem matColon_matDev_self (A : Matrix (Fin d) (Fin d) 𝕜) :
    matColon (matDev A) (matDev A) = matColon A (matDev A) := (matColon_matDev_right A A).symm
/-- Pointwise Frobenius Pythagorean identity splitting `A` into `matDev A` and `Matrix.trace A`. -/
theorem sum_norm_sq_eq_matDev_add_trace (hd : 0 < d) (A : Matrix (Fin d) (Fin d) 𝕜) :
    (∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2) =
      (∑ i : Fin d, ∑ j : Fin d, ‖matDev A i j‖ ^ 2) + (d : ℝ)⁻¹ * ‖Matrix.trace A‖ ^ 2 := by
  have hzc : ∀ z : 𝕜, RCLike.re (z * starRingEnd 𝕜 z) = ‖z‖ ^ 2 := fun z ↦ by
    rw [RCLike.mul_conj, sq, ← RCLike.ofReal_mul, RCLike.ofReal_re, ← sq]
  have hsum : ∀ M : Matrix (Fin d) (Fin d) 𝕜, (∑ i, ∑ j, ‖M i j‖ ^ 2) = RCLike.re (matColon M M) :=
    fun M ↦ by simp only [matColon, map_sum, hzc]
  rw [hsum A, hsum (matDev A), matColon_expand_right (matDev A) A, trace_matDev hd A, mul_zero,
    zero_mul, sub_zero, matColon_expand_left A A, map_sub,
    show RCLike.re ((d : 𝕜)⁻¹ * Matrix.trace A * starRingEnd 𝕜 (Matrix.trace A)) =
      (d : ℝ)⁻¹ * ‖Matrix.trace A‖ ^ 2 by
      rw [mul_assoc, ← RCLike.ofReal_natCast, ← RCLike.ofReal_inv, RCLike.mul_re,
        RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero, hzc]]; ring
/-- Continuous linear matrix trace operator `tr : L²(Ω; 𝕜^{d×d}) → L²(Ω; 𝕜)`, `τ ↦ ∑ i, τ i i`. -/
def matTraceL : MatL2 𝕜 d Ω →L[𝕜] Lp 𝕜 2 (volume.restrict (SetLike.coe Ω)) :=
  ∑ i : Fin d, (PiLp.proj 2 (fun _ : Fin d ↦ L2Ω 𝕜 Ω) i).comp
    (PiLp.proj 2 (fun _ : Fin d ↦ PiLp 2 (fun _ : Fin d ↦ L2Ω 𝕜 Ω)) i)
@[grind =] theorem matTraceL_apply (τ : MatL2 𝕜 d Ω) : matTraceL τ = ∑ i : Fin d, τ i i := by
  simp [matTraceL]
private lemma norm_diagRow_sq (f : L2Ω 𝕜 Ω) (i : Fin d) :
    ‖WithLp.toLp 2 (fun j : Fin d ↦ if i = j then f else 0)‖ ^ 2 = ‖f‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji]) (by simp)]
  simp
/-- Spherical diagonal injection `f ↦ f • I_d` from `L²(Ω; 𝕜)` into `L²(Ω; 𝕜^{d×d})`. -/
def diagScalarMatL : Lp 𝕜 2 (volume.restrict (SetLike.coe Ω)) →L[𝕜] MatL2 𝕜 d Ω :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ if i = j then f else 0
      map_add' := fun _ _ ↦ PiLp.ext fun i ↦ PiLp.ext fun j ↦ by by_cases h : i = j <;> simp [h]
      map_smul' := fun _ _ ↦ PiLp.ext fun i ↦ PiLp.ext fun j ↦ by by_cases h : i = j <;> simp [h] }
    (Real.sqrt d) fun f ↦ le_of_sq_le_sq (by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      simp_rw [norm_diagRow_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; exact le_rfl) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f))
@[simp, grind =] theorem diagScalarMatL_apply
    (f : Lp 𝕜 2 (volume.restrict (SetLike.coe Ω))) (i j : Fin d) :
    diagScalarMatL f i j = if i = j then f else 0 := by rfl
private lemma norm_diagScalarMatL_sq (f : L2Ω 𝕜 Ω) :
    ‖diagScalarMatL (Ω := Ω) f‖ ^ 2 = (d : ℝ) * ‖f‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; simp_rw [show ∀ i : Fin d, ‖diagScalarMatL (Ω := Ω) f i‖ ^ 2 = ‖f‖ ^ 2
    from norm_diagRow_sq f, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
@[simp] theorem matTraceL_diagScalarMatL (f : Lp 𝕜 2 (volume.restrict (SetLike.coe Ω))) :
    matTraceL (diagScalarMatL (Ω := Ω) f) = (d : 𝕜) • f := by
  rw [matTraceL_apply]; simp [Nat.cast_smul_eq_nsmul]
theorem inner_diagScalarMatL_right (τ : MatL2 𝕜 d Ω)
    (f : Lp 𝕜 2 (volume.restrict (SetLike.coe Ω))) :
    ⟪τ, diagScalarMatL f⟫_𝕜 = ⟪matTraceL τ, f⟫_𝕜 := by
  rw [matTraceL_apply, sum_inner, PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.inner_apply, Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji]) (by simp)]
  simp
theorem inner_diagScalarMatL_left (f : Lp 𝕜 2 (volume.restrict (SetLike.coe Ω)))
    (τ : MatL2 𝕜 d Ω) : ⟪diagScalarMatL f, τ⟫_𝕜 = ⟪f, matTraceL τ⟫_𝕜 := by
  rw [← inner_conj_symm, inner_diagScalarMatL_right, inner_conj_symm]
private def oneConstLp (hfin : volume (SetLike.coe Ω) < ⊤) : L2Ω 𝕜 Ω :=
  indicatorConstLp 2 MeasurableSet.univ (by simpa using hfin.ne) (1 : 𝕜)
private lemma oneConstLp_ae (hfin : volume (SetLike.coe Ω) < ⊤) :
    ∀ᵐ x ∂volume.restrict (SetLike.coe Ω), oneConstLp (𝕜 := 𝕜) hfin x = 1 := by
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ)
    (hμs := by simpa using hfin.ne) (c := (1 : 𝕜))] with x hx; rw [oneConstLp, hx, indicator_univ]
private lemma inner_oneConstLp_eq_integral (hfin : volume (SetLike.coe Ω) < ⊤) (f : L2Ω 𝕜 Ω) :
    ⟪oneConstLp (𝕜 := 𝕜) hfin, f⟫_𝕜 = ∫ x in SetLike.coe Ω, (f : _ → 𝕜) x := by
  rw [L2.inner_def]; refine integral_congr_ae ?_; filter_upwards [oneConstLp_ae (𝕜 := 𝕜) hfin]
    with x hx; rw [hx, RCLike.inner_apply, map_one, mul_one]
private lemma norm_oneConstLp_sq (hfin : volume (SetLike.coe Ω) < ⊤) :
    ‖oneConstLp (𝕜 := 𝕜) hfin‖ ^ 2 = (volume (SetLike.coe Ω)).toReal := by
  rw [oneConstLp, norm_indicatorConstLp (by norm_num) (by norm_num)]
  simp only [norm_one, one_mul, ENNReal.toReal_ofNat, Measure.real, Measure.restrict_apply_univ]
  rw [← Real.rpow_natCast (_ ^ (1 / (2 : ℝ))) 2, ← Real.rpow_mul ENNReal.toReal_nonneg,
    show (1 / (2 : ℝ)) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
/-- Constant identity tensor map `c ↦ c • I_d` into `L²(Ω; 𝕜^{d×d})` on finite-measure domains. -/
def constIdMatL (hfin : volume (SetLike.coe Ω) < ⊤) : 𝕜 →L[𝕜] MatL2 𝕜 d Ω :=
  diagScalarMatL.comp ((ContinuousLinearMap.id 𝕜 𝕜).smulRight (oneConstLp (𝕜 := 𝕜) hfin))
@[simp, grind =] theorem constIdMatL_apply (hfin : volume (SetLike.coe Ω) < ⊤) (c : 𝕜)
    (i j : Fin d) : constIdMatL hfin c i j = if i = j then
      c • indicatorConstLp 2 MeasurableSet.univ (by simpa using hfin.ne) (1 : 𝕜) else 0 := by rfl
private lemma norm_constIdMatL_sq (hfin : volume (SetLike.coe Ω) < ⊤) (c : 𝕜) :
    ‖constIdMatL (d := d) hfin c‖ ^ 2 = (d : ℝ) * ‖c‖ ^ 2 * (volume (SetLike.coe Ω)).toReal := by
  change ‖diagScalarMatL (c • oneConstLp (𝕜 := 𝕜) hfin)‖ ^ 2 = _
  rw [norm_diagScalarMatL_sq, norm_smul, mul_pow, norm_oneConstLp_sq]; ring
/-- Deviatoric projection operator `τ ↦ τ - d⁻¹ • (tr τ) I_d` on `L²(Ω; 𝕜^{d×d})`. -/
def matDevL : MatL2 𝕜 d Ω →L[𝕜] MatL2 𝕜 d Ω :=
  ContinuousLinearMap.id 𝕜 (MatL2 𝕜 d Ω) - (d : 𝕜)⁻¹ • (diagScalarMatL.comp matTraceL)
@[grind =] theorem matDevL_apply (τ : MatL2 𝕜 d Ω) :
    matDevL τ = τ - (d : 𝕜)⁻¹ • diagScalarMatL (matTraceL τ) := by rfl
@[simp] theorem matTraceL_matDevL (hd : 0 < d) (τ : MatL2 𝕜 d Ω) : matTraceL (matDevL τ) = 0 := by
  rw [matDevL_apply, map_sub, map_smul, matTraceL_diagScalarMatL, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd.ne'), one_smul, sub_self]
@[simp] theorem matDevL_comp_matDevL (hd : 0 < d) :
    (matDevL (𝕜 := 𝕜) (d := d) (Ω := Ω)).comp matDevL = matDevL := by
  ext τ : 1; rw [ContinuousLinearMap.comp_apply, matDevL_apply (matDevL τ), matTraceL_matDevL hd,
    map_zero, smul_zero, sub_zero]
@[simp] theorem matDevL_constIdMatL (hd : 0 < d) (hfin : volume (SetLike.coe Ω) < ⊤) (c : 𝕜) :
    matDevL (constIdMatL hfin c) = 0 := by
  rw [show constIdMatL hfin c = c • diagScalarMatL (oneConstLp (𝕜 := 𝕜) hfin) from
    map_smul diagScalarMatL c _, map_smul, matDevL_apply, matTraceL_diagScalarMatL, map_smul,
    smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd.ne'), one_smul, sub_self, smul_zero]
theorem inner_matDevL_eq_inner_right (hd : 0 < d) (σ τ : MatL2 𝕜 d Ω) :
    ⟪matDevL σ, matDevL τ⟫_𝕜 = ⟪σ, matDevL τ⟫_𝕜 := by
  rw [matDevL_apply σ, inner_sub_left, inner_smul_left, inner_diagScalarMatL_left,
    matTraceL_matDevL hd, inner_zero_right, mul_zero, sub_zero]
/-- Orthogonal `L²` norm decomposition `‖τ‖² = ‖matDevL τ‖² + d⁻¹ * ‖matTraceL τ‖²` (`0 < d`). -/
theorem norm_matL2_sq_eq_matDevL_add_trace (hd : 0 < d) (τ : MatL2 𝕜 d Ω) :
    ‖τ‖ ^ 2 = ‖matDevL τ‖ ^ 2 + (d : ℝ)⁻¹ * ‖matTraceL τ‖ ^ 2 := by
  let s : MatL2 𝕜 d Ω := (d : 𝕜)⁻¹ • diagScalarMatL (matTraceL τ)
  have horth : ⟪matDevL τ, s⟫_𝕜 = 0 := by
    simp only [s, inner_smul_right, inner_diagScalarMatL_right, matTraceL_matDevL hd,
      inner_zero_left, mul_zero]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hs : ‖s‖ ^ 2 = (d : ℝ)⁻¹ * ‖matTraceL τ‖ ^ 2 := by
    dsimp only [s]; rw [norm_smul, mul_pow, norm_diagScalarMatL_sq (matTraceL τ), norm_inv,
      RCLike.norm_natCast]; field_simp [hd_pos.ne']
  have hτ : τ = matDevL τ + s := by dsimp only [s]; rw [matDevL_apply, sub_add_cancel]
  rw [congrArg (‖·‖ ^ 2) hτ, norm_add_sq (𝕜 := 𝕜), horth, map_zero, mul_zero, add_zero, hs]
theorem norm_matDevL_le_one : ‖matDevL (𝕜 := 𝕜) (d := d) (Ω := Ω)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun τ ↦ ?_; rw [one_mul]
  rcases Nat.eq_zero_or_pos d with rfl | hd; · simp [show τ = 0 from PiLp.ext fun i ↦ Fin.elim0 i]
  refine le_of_sq_le_sq ?_ (norm_nonneg τ); rw [norm_matL2_sq_eq_matDevL_add_trace hd τ]
  linarith [mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d)) (sq_nonneg ‖matTraceL τ‖)]
end AlgebraAndMatL2
/-! ### 2. Row-Wise Tensor `H(div; Ω)` Space and Zero-Mean Trace Splitting -/
section TensorHDivTheory
variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
private def ofRealLpL (𝕜 : Type*) [RCLike 𝕜] : L2Ω ℝ Ω →L[ℝ] L2Ω 𝕜 Ω :=
  (RCLike.ofRealCLM (K := 𝕜)).compLpL 2 (volume.restrict (SetLike.coe Ω))
private def projLpL {𝕜 : Type*} [RCLike 𝕜] (φ : 𝕜 →L[ℝ] ℝ) : L2Ω 𝕜 Ω →L[ℝ] L2Ω ℝ Ω :=
  φ.compLpL 2 (volume.restrict (SetLike.coe Ω))
private def ibpRowFunctionalL (𝕜 : Type*) [RCLike 𝕜] (i : Fin d) (w : W1p0 volume Ω 2) :
    WithLp 2 (MatL2 𝕜 d Ω × VecL2 𝕜 d Ω) →L[𝕜] 𝕜 :=
  (∑ j : Fin d, (innerSL 𝕜 (ofRealLpL 𝕜 (w1pPartialDerivL j w.1))).comp
    ((PiLp.proj 2 (fun _ : Fin d ↦ L2Ω 𝕜 Ω) j).comp
      ((PiLp.proj 2 (fun _ : Fin d ↦ PiLp 2 (fun _ : Fin d ↦ L2Ω 𝕜 Ω)) i).comp
        (WithLp.fstL 2 𝕜 (MatL2 𝕜 d Ω) (VecL2 𝕜 d Ω))))) +
  (innerSL 𝕜 (ofRealLpL 𝕜 (W1p.value w.1))).comp
    ((PiLp.proj 2 (fun _ : Fin d ↦ L2Ω 𝕜 Ω) i).comp (WithLp.sndL 2 𝕜 (MatL2 𝕜 d Ω) (VecL2 𝕜 d Ω)))
private lemma ofRealLpL_apply_ae {𝕜 : Type*} [RCLike 𝕜] (f : L2Ω ℝ Ω) :
    ∀ᵐ x ∂volume.restrict (SetLike.coe Ω), ofRealLpL (Ω := Ω) 𝕜 f x = (f x : 𝕜) :=
  (RCLike.ofRealCLM (K := 𝕜)).coeFn_compLpL f
private lemma projLpL_apply_ae {𝕜 : Type*} [RCLike 𝕜] (φ : 𝕜 →L[ℝ] ℝ) (g : L2Ω 𝕜 Ω) :
    ∀ᵐ x ∂volume.restrict (SetLike.coe Ω), projLpL (Ω := Ω) φ g x = φ (g x) := φ.coeFn_compLpL g
private lemma ofRealLpL_real_id (f : L2Ω ℝ Ω) : ofRealLpL (Ω := Ω) ℝ f = f := by
  apply Lp.ext; filter_upwards [ofRealLpL_apply_ae (𝕜 := ℝ) f] with x hx; exact hx
private lemma ofRealLpL_re_add_I_im {𝕜 : Type*} [RCLike 𝕜] (g : L2Ω 𝕜 Ω) :
    ofRealLpL 𝕜 (projLpL (RCLike.reCLM (K := 𝕜)) g) +
      (RCLike.I : 𝕜) • ofRealLpL 𝕜 (projLpL (RCLike.imCLM (K := 𝕜)) g) = g := by
  let reL := RCLike.reCLM (K := 𝕜); let imL := RCLike.imCLM (K := 𝕜)
  let gr := ofRealLpL 𝕜 (projLpL reL g); let gi := ofRealLpL 𝕜 (projLpL imL g)
  apply Lp.ext; filter_upwards [Lp.coeFn_add gr ((RCLike.I : 𝕜) • gi),
    Lp.coeFn_smul (RCLike.I : 𝕜) gi, ofRealLpL_apply_ae (𝕜 := 𝕜) (projLpL reL g),
    ofRealLpL_apply_ae (𝕜 := 𝕜) (projLpL imL g), projLpL_apply_ae reL g, projLpL_apply_ae imL g]
    with x hadd hsmul h1 h2 hre him
  dsimp only [reL, imL, gr, gi] at hadd hsmul h1 h2 hre him
  rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, h1, h2, hre, him,
    RCLike.reCLM_apply, RCLike.imCLM_apply, mul_comm (RCLike.I : 𝕜), RCLike.re_add_im]
private lemma inner_ofRealLpL_eq_integral {𝕜 : Type*} [RCLike 𝕜] (f : L2Ω ℝ Ω) (g : L2Ω 𝕜 Ω) :
    ⟪ofRealLpL 𝕜 f, g⟫_𝕜 = ∫ x in SetLike.coe Ω, (f x : 𝕜) * g x := by
  rw [L2.inner_def]; refine integral_congr_ae ?_; filter_upwards [ofRealLpL_apply_ae (𝕜 := 𝕜) f]
    with x hx; rw [hx, RCLike.inner_apply, RCLike.conj_ofReal, mul_comm]
private lemma inner_ofRealLpL_ofRealLpL {𝕜 : Type*} [RCLike 𝕜] (f₁ f₂ : L2Ω ℝ Ω) :
    ⟪ofRealLpL 𝕜 f₁, ofRealLpL 𝕜 f₂⟫_𝕜 = (⟪f₁, f₂⟫_ℝ : 𝕜) := by
  rw [inner_ofRealLpL_eq_integral, L2.inner_def, ← RCLike.ofRealCLM_apply,
    ← (RCLike.ofRealCLM (K := 𝕜)).integral_comp_comm (L2.integrable_inner f₁ f₂)]
  refine integral_congr_ae ?_; filter_upwards [ofRealLpL_apply_ae (𝕜 := 𝕜) f₂] with x hx
  rw [hx, RCLike.ofRealCLM_apply, RCLike.inner_apply, conj_trivial, RCLike.ofReal_mul, mul_comm]
private lemma norm_ofRealLpL_eq {𝕜 : Type*} [RCLike 𝕜] (f : L2Ω ℝ Ω) : ‖ofRealLpL 𝕜 f‖ = ‖f‖ := by
  have h := congrArg RCLike.re (inner_ofRealLpL_ofRealLpL (𝕜 := 𝕜) f f)
  rw [inner_self_eq_norm_sq, RCLike.ofReal_re, real_inner_self_eq_norm_sq] at h
  exact le_antisymm (le_of_sq_le_sq h.le (norm_nonneg _)) (le_of_sq_le_sq h.ge (norm_nonneg _))
private lemma norm_lp_sq_eq_integral_norm_sq {F : Type*} [RCLike F] (g : L2Ω F Ω) :
    ‖g‖ ^ 2 = ∫ x in SetLike.coe Ω, ‖g x‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := F) g, L2.inner_def, ← RCLike.reCLM_apply,
    ← (RCLike.reCLM (K := F)).integral_comp_comm (L2.integrable_inner g g)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ inner_self_eq_norm_sq (g x))
private lemma norm_lp_sq_eq_re_add_im {𝕜 : Type*} [RCLike 𝕜] (g : L2Ω 𝕜 Ω) : ‖g‖ ^ 2 =
    ‖projLpL (RCLike.reCLM (K := 𝕜)) g‖ ^ 2 + ‖projLpL (RCLike.imCLM (K := 𝕜)) g‖ ^ 2 := by
  rw [norm_lp_sq_eq_integral_norm_sq g, norm_lp_sq_eq_integral_norm_sq,
    norm_lp_sq_eq_integral_norm_sq,
    ← integral_add (Lp.memLp _).norm.integrable_sq (Lp.memLp _).norm.integrable_sq]
  refine integral_congr_ae ?_; filter_upwards [projLpL_apply_ae (RCLike.reCLM (K := 𝕜)) g,
    projLpL_apply_ae (RCLike.imCLM (K := 𝕜)) g] with x hre him
  rw [hre, him, RCLike.reCLM_apply, RCLike.imCLM_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs, RCLike.norm_sq_eq_def]; ring
private lemma continuous_w1p_value : Continuous (fun w₀ : W1p volume Ω 2 ↦ W1p.value w₀) :=
  (W1p.valueL (mu := (volume : Measure _)) (Omega := Ω) (p := 2)).continuous.congr
    fun w ↦ W1p.valueL_apply w
private lemma w1pPartialDerivL_ofTestFunction_ae (j : Fin d) (φ : 𝓓(Ω, ℝ)) :
    ∀ᵐ x ∂volume.restrict (SetLike.coe Ω), w1pPartialDerivL j (W1p.ofTestFunctionₗ volume Ω 2 φ) x =
      fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single j (1 : ℝ)) := by
  filter_upwards [w1pPartialDerivL_apply_ae j (W1p.ofTestFunctionₗ volume Ω 2 φ),
    gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x h1 h2
  rw [h1, W1p.gradient_ofTestFunctionₗ, h2, inner_gradient_left]
private lemma real_ibp_w1p0_w1p (j : Fin d) (w : W1p0 volume Ω 2) (q : W1p volume Ω 2) :
    ⟪w1pPartialDerivL j w.1, W1p.value q⟫_ℝ + ⟪W1p.value w.1, w1pPartialDerivL j q⟫_ℝ = 0 := by
  refine w1p0Submodule_subset_of_isClosed (isClosed_eq
    (((w1pPartialDerivL (Ω := Ω) j).continuous.inner continuous_const).add
      (continuous_w1p_value.inner continuous_const)) continuous_const) (fun φ ↦ ?_) w.property
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
  let φw := W1p.ofTestFunctionₗ volume Ω 2 φ; have hw :=
    ((W1p.hasWeakFDerivOn q).hasWeakLineDerivOn e).integral_lineDeriv_smul_eq_neg_integral_smul φ
  change ⟪w1pPartialDerivL j φw, W1p.value q⟫_ℝ + ⟪W1p.value φw, w1pPartialDerivL j q⟫_ℝ = 0
  rw [L2.inner_def, L2.inner_def]; have hnot : ∀ x, x ∉ SetLike.coe Ω → x ∉ tsupport (φ : _ → ℝ) :=
    fun x hx hmem ↦ hx (φ.tsupport_subset hmem)
  have h1 : (∫ x in SetLike.coe Ω, ⟪w1pPartialDerivL j φw x, W1p.value q x⟫_ℝ) =
      ∫ x, lineDeriv ℝ (φ : _ → ℝ) x e • W1p.value q x :=
    (integral_congr_ae (by
      filter_upwards [w1pPartialDerivL_ofTestFunction_ae j φ] with x hx
      rw [RCLike.inner_apply, conj_trivial, mul_comm, hx,
        (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, smul_eq_mul])).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [lineDeriv_of_notMem_tsupport (hnot x hx) e, zero_smul])
  have h2 : (∫ x in SetLike.coe Ω, ⟪W1p.value φw x, w1pPartialDerivL j q x⟫_ℝ) =
      ∫ x, (φ : _ → ℝ) x • innerSL ℝ (W1p.gradient q x) e :=
    (integral_congr_ae (by
      filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φ,
        w1pPartialDerivL_apply_ae j q] with x hx1 hx2
      rw [RCLike.inner_apply, conj_trivial, mul_comm, hx1, hx2, innerSL_apply_apply,
        smul_eq_mul])).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [show (φ : _ → ℝ) x = 0 by by_contra h; exact hnot _ hx (subset_tsupport _ h),
          zero_smul])
  rw [h1, h2, hw, neg_add_cancel]
end TensorHDivTheory
/-- Submodule of `L²(Ω; 𝕜^{d×d}) ⊕₂ L²(Ω; 𝕜^d)` satisfying weak row-wise IBP against `W^{1,2}_0`. -/
def tensorHDivSubmodule (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Submodule 𝕜 (WithLp 2 (MatL2 𝕜 d Ω × VecL2 𝕜 d Ω)) :=
  ⨅ (i : Fin d) (w : W1p0 volume Ω 2), LinearMap.ker (ibpRowFunctionalL 𝕜 i w).toLinearMap
/-- Row-wise tensor `H(div; Ω; 𝕜^{d×d})` Hilbert space `↥(tensorHDivSubmodule 𝕜 d Ω)`. -/
def TensorHDiv (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Type _ :=
  ↥(tensorHDivSubmodule 𝕜 d Ω)
section TensorHDivSpace
variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
private lemma mem_tensorHDivSubmodule_iff_inner (p : WithLp 2 (MatL2 𝕜 d Ω × VecL2 𝕜 d Ω)) :
    p ∈ tensorHDivSubmodule 𝕜 d Ω ↔ ∀ (i : Fin d) (w : W1p0 volume Ω 2),
      (∑ j : Fin d, ⟪ofRealLpL 𝕜 (w1pPartialDerivL j w.1), p.fst i j⟫_𝕜) +
      ⟪ofRealLpL 𝕜 (W1p.value w.1), p.snd i⟫_𝕜 = 0 := by
  simp [tensorHDivSubmodule, ibpRowFunctionalL]
theorem mem_tensorHDivSubmodule_iff_integral (p : WithLp 2 (MatL2 𝕜 d Ω × VecL2 𝕜 d Ω)) :
    p ∈ tensorHDivSubmodule 𝕜 d Ω ↔ ∀ (i : Fin d) (w : W1p0 volume Ω 2),
      (∑ j : Fin d, ∫ x in SetLike.coe Ω,
        (w1pPartialDerivL j (w : W1p volume Ω 2) x : 𝕜) * p.fst i j x) +
      ∫ x in SetLike.coe Ω, (W1p.value (w : W1p volume Ω 2) x : 𝕜) * p.snd i x = 0 := by
  rw [mem_tensorHDivSubmodule_iff_inner]; simp_rw [inner_ofRealLpL_eq_integral]
/-- Smooth compactly supported test-function (`𝓓(Ω, ℝ)`) characterization of membership. -/
theorem mem_tensorHDivSubmodule_iff_testFunction (p : WithLp 2 (MatL2 𝕜 d Ω × VecL2 𝕜 d Ω)) :
    p ∈ tensorHDivSubmodule 𝕜 d Ω ↔ ∀ (i : Fin d) (φ : 𝓓(Ω, ℝ)),
      (∑ j : Fin d, ∫ x in SetLike.coe Ω,
        (fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single j (1 : ℝ)) : 𝕜) *
          p.fst i j x) +
      ∫ x in SetLike.coe Ω, ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x : 𝕜) * p.snd i x = 0 := by
  rw [mem_tensorHDivSubmodule_iff_inner]; let φw := W1p.ofTestFunctionₗ volume Ω 2
  have hphi_eq : ∀ (i : Fin d) (φ : 𝓓(Ω, ℝ)),
      (∑ j, ⟪ofRealLpL 𝕜 (w1pPartialDerivL j (φw φ)), p.fst i j⟫_𝕜) +
      ⟪ofRealLpL 𝕜 (W1p.value (φw φ)), p.snd i⟫_𝕜 = (∑ j, ∫ x in SetLike.coe Ω,
        (fderiv ℝ (φ : _ → ℝ) x (EuclideanSpace.single j (1 : ℝ)) : 𝕜) * p.fst i j x) +
      ∫ x in SetLike.coe Ω, ((φ : _ → ℝ) x : 𝕜) * p.snd i x := fun i φ ↦ congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun j _ ↦ (inner_ofRealLpL_eq_integral _ _).trans (integral_congr_ae
      (by filter_upwards [w1pPartialDerivL_ofTestFunction_ae j φ] with x hx; rw [hx])))
    ((inner_ofRealLpL_eq_integral _ _).trans (integral_congr_ae (by
      filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φ]
        with x hx; rw [hx])))
  have hcont_sum : ∀ (i : Fin d) (s : Finset (Fin d)), Continuous (fun w₀ : W1p volume Ω 2 ↦
      ∑ j ∈ s, ⟪ofRealLpL 𝕜 (w1pPartialDerivL j w₀), p.fst i j⟫_𝕜) := fun i s ↦ by
    induction s using Finset.cons_induction with
    | empty => simpa only [Finset.sum_empty] using continuous_const
    | cons j s hjs hs =>
      have hj : Continuous (fun w₀ : W1p volume Ω 2 ↦
          ⟪ofRealLpL 𝕜 (w1pPartialDerivL j w₀), p.fst i j⟫_𝕜) :=
        Continuous.inner (𝕜 := 𝕜)
          (((ofRealLpL 𝕜).comp (w1pPartialDerivL (Ω := Ω) j)).continuous) continuous_const
      exact (hj.add hs).congr fun _ ↦ by rw [Pi.add_apply, Finset.sum_cons]
  refine ⟨fun h i φ ↦ (hphi_eq i φ) ▸ h i ⟨φw φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩,
    fun h i w ↦ w1p0Submodule_subset_of_isClosed (isClosed_eq ((hcont_sum i Finset.univ).add
      (Continuous.inner (𝕜 := 𝕜) ((ofRealLpL 𝕜).continuous.comp continuous_w1p_value)
        continuous_const)) continuous_const) (fun φ ↦ ?_) w.property⟩
  change (∑ j, ⟪ofRealLpL 𝕜 (w1pPartialDerivL j (φw φ)), p.fst i j⟫_𝕜) +
    ⟪ofRealLpL 𝕜 (W1p.value (φw φ)), p.snd i⟫_𝕜 = 0; rw [hphi_eq i φ]; exact h i φ
theorem isClosed_tensorHDivSubmodule :
    IsClosed (tensorHDivSubmodule 𝕜 d Ω : Set (WithLp 2 (MatL2 𝕜 d Ω × VecL2 𝕜 d Ω))) := by
  rw [show (tensorHDivSubmodule 𝕜 d Ω : Set _) = ⋂ (i : Fin d) (w : W1p0 volume Ω 2),
    (ibpRowFunctionalL 𝕜 i w) ⁻¹' {0} by ext p; simp [tensorHDivSubmodule]]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun w ↦
    isClosed_singleton.preimage (ibpRowFunctionalL 𝕜 i w).continuous
instance instNormedAddCommGroupTensorHDiv : NormedAddCommGroup (TensorHDiv 𝕜 d Ω) :=
  inferInstanceAs (NormedAddCommGroup ↥(tensorHDivSubmodule 𝕜 d Ω))
instance instInnerProductSpaceTensorHDiv : InnerProductSpace 𝕜 (TensorHDiv 𝕜 d Ω) :=
  inferInstanceAs (InnerProductSpace 𝕜 ↥(tensorHDivSubmodule 𝕜 d Ω))
instance instNormedSpaceRealTensorHDiv : NormedSpace ℝ (TensorHDiv 𝕜 d Ω) :=
  inferInstanceAs (NormedSpace ℝ ↥(tensorHDivSubmodule 𝕜 d Ω))
instance instIsScalarTowerRealTensorHDiv : IsScalarTower ℝ 𝕜 (TensorHDiv 𝕜 d Ω) :=
  inferInstanceAs (IsScalarTower ℝ 𝕜 ↥(tensorHDivSubmodule 𝕜 d Ω))
instance instCompleteSpaceTensorHDiv : CompleteSpace (TensorHDiv 𝕜 d Ω) :=
  isClosed_tensorHDivSubmodule.completeSpace_coe
/-- Continuous `L²` tensor value projection `TensorHDiv 𝕜 d Ω →L[𝕜] MatL2 𝕜 d Ω`. -/
def tensorValL : TensorHDiv 𝕜 d Ω →L[𝕜] MatL2 𝕜 d Ω :=
  (WithLp.fstL 2 𝕜 (MatL2 𝕜 d Ω) (VecL2 𝕜 d Ω)).comp (tensorHDivSubmodule 𝕜 d Ω).subtypeL
/-- Continuous weak row-wise divergence operator `div : TensorHDiv 𝕜 d Ω →L[𝕜] VecL2 𝕜 d Ω`. -/
def tensorDivL : TensorHDiv 𝕜 d Ω →L[𝕜] VecL2 𝕜 d Ω :=
  (WithLp.sndL 2 𝕜 (MatL2 𝕜 d Ω) (VecL2 𝕜 d Ω)).comp (tensorHDivSubmodule 𝕜 d Ω).subtypeL
/-- Construct an element of `TensorHDiv 𝕜 d Ω` from `(M, V)` in `tensorHDivSubmodule 𝕜 d Ω`. -/
def mkTensorHDiv (M : MatL2 𝕜 d Ω) (V : VecL2 𝕜 d Ω)
    (h : WithLp.toLp 2 (M, V) ∈ tensorHDivSubmodule 𝕜 d Ω) : TensorHDiv 𝕜 d Ω :=
  ⟨WithLp.toLp 2 (M, V), h⟩
@[simp, grind =] theorem tensorValL_mkTensorHDiv (M : MatL2 𝕜 d Ω) (V : VecL2 𝕜 d Ω)
    (h : WithLp.toLp 2 (M, V) ∈ tensorHDivSubmodule 𝕜 d Ω) :
    tensorValL (mkTensorHDiv M V h) = M := by rfl
@[simp, grind =] theorem tensorDivL_mkTensorHDiv (M : MatL2 𝕜 d Ω) (V : VecL2 𝕜 d Ω)
    (h : WithLp.toLp 2 (M, V) ∈ tensorHDivSubmodule 𝕜 d Ω) :
    tensorDivL (mkTensorHDiv M V h) = V := by rfl
private alias tensorValL_mk := tensorValL_mkTensorHDiv
private alias tensorDivL_mk := tensorDivL_mkTensorHDiv
/-- Every `τ : TensorHDiv 𝕜 d Ω` has `(tensorValL τ, tensorDivL τ) ∈ tensorHDivSubmodule 𝕜 d Ω`. -/
theorem toLp_tensorValL_tensorDivL_mem (τ : TensorHDiv 𝕜 d Ω) :
    WithLp.toLp 2 (tensorValL τ, tensorDivL τ) ∈ tensorHDivSubmodule 𝕜 d Ω := τ.2
private lemma tensorValL_real_smul (c : ℝ) (τ : TensorHDiv 𝕜 d Ω) :
    tensorValL (c • τ) = c • tensorValL τ := rfl
private lemma tensorHDiv_ibp_inner (τ : TensorHDiv 𝕜 d Ω) (i : Fin d) (w : W1p0 volume Ω 2) :
    (∑ j : Fin d, ⟪ofRealLpL 𝕜 (w1pPartialDerivL j w.1), tensorValL τ i j⟫_𝕜) +
      ⟪ofRealLpL 𝕜 (W1p.value w.1), tensorDivL τ i⟫_𝕜 = 0 :=
  (mem_tensorHDivSubmodule_iff_inner τ.1).mp τ.2 i w
theorem inner_tensorHDiv_eq (σ τ : TensorHDiv 𝕜 d Ω) :
    ⟪σ, τ⟫_𝕜 = ⟪tensorValL σ, tensorValL τ⟫_𝕜 + ⟪tensorDivL σ, tensorDivL τ⟫_𝕜 :=
  WithLp.prod_inner_apply σ.1 τ.1
theorem norm_tensorHDiv_sq_eq (τ : TensorHDiv 𝕜 d Ω) :
    ‖τ‖ ^ 2 = ‖tensorValL τ‖ ^ 2 + ‖tensorDivL τ‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 τ.1
theorem norm_tensorValL_le (τ : TensorHDiv 𝕜 d Ω) : ‖tensorValL τ‖ ≤ ‖τ‖ :=
  le_of_sq_le_sq (by linarith [norm_tensorHDiv_sq_eq τ, sq_nonneg ‖tensorDivL τ‖]) (norm_nonneg τ)
theorem norm_tensorDivL_le (τ : TensorHDiv 𝕜 d Ω) : ‖tensorDivL τ‖ ≤ ‖τ‖ :=
  le_of_sq_le_sq (by linarith [norm_tensorHDiv_sq_eq τ, sq_nonneg ‖tensorValL τ‖]) (norm_nonneg τ)
/-- Uniqueness of weak row-wise divergence on `TensorHDiv 𝕜 d Ω`. -/
@[ext] theorem TensorHDiv.ext {τ₁ τ₂ : TensorHDiv 𝕜 d Ω} (h : tensorValL τ₁ = tensorValL τ₂) :
    τ₁ = τ₂ := by
  have hsub : tensorValL (τ₁ - τ₂) = 0 := by rw [map_sub, h, sub_self]
  have hdiv : tensorDivL (τ₁ - τ₂) = 0 := PiLp.ext fun i ↦ by
    let g : L2Ω 𝕜 Ω := tensorDivL (τ₁ - τ₂) i
    have horth : ∀ f : L2Ω ℝ Ω, ⟪ofRealLpL 𝕜 f, g⟫_𝕜 = 0 := fun f ↦
      W1p0.denseRange_valueL_two.induction_on f
        (isClosed_eq ((ofRealLpL 𝕜).continuous.inner continuous_const) continuous_const) fun w ↦ by
        have hi := tensorHDiv_ibp_inner (τ₁ - τ₂) i w; rw [hsub] at hi
        simpa only [PiLp.zero_apply, inner_zero_right, Finset.sum_const_zero, zero_add,
          W1p0.valueL_apply] using hi
    refine (inner_self_eq_zero (𝕜 := 𝕜)).mp ((congrArg (⟪·, g⟫_𝕜)
      (ofRealLpL_re_add_I_im g).symm).trans ?_)
    rw [inner_add_left, inner_smul_left, horth, horth, mul_zero, add_zero]
  exact sub_eq_zero.mp (Subtype.ext ((WithLp.prodContinuousLinearEquiv 2 𝕜 (MatL2 𝕜 d Ω)
    (VecL2 𝕜 d Ω)).injective (Prod.ext hsub hdiv)))
end TensorHDivSpace

section CanonicalEmbeddings
variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
private abbrev RowH1 (Ω : Opens (EuclideanSpace ℝ (Fin d))) := PiLp 2 fun _ : Fin d ↦ SobolevH1Vec Ω
private lemma ofRowSobolevH1_mem (U : RowH1 Ω) :
    WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ sobolevH1VecValueL (U i)),
      WithLp.toLp 2 (fun i ↦ sobolevDivL (U i))) ∈ tensorHDivSubmodule ℝ d Ω := by
  rw [mem_tensorHDivSubmodule_iff_inner]; intro i w
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, sobolevH1VecValueL_apply, sobolevDivL_apply,
    ofRealLpL_real_id, inner_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ ↦ real_ibp_w1p0_w1p j w (U i j)
private def ofRowSobolevH1Fun (U : RowH1 Ω) : TensorHDiv ℝ d Ω :=
  mkTensorHDiv (WithLp.toLp 2 fun i ↦ sobolevH1VecValueL (U i))
    (WithLp.toLp 2 fun i ↦ sobolevDivL (U i)) (ofRowSobolevH1_mem U)
private lemma norm_ofRowSobolevH1_le (U : RowH1 Ω) :
    ‖ofRowSobolevH1Fun U‖ ≤ Real.sqrt (1 + (d : ℝ)) * ‖U‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg U))
  rw [ofRowSobolevH1Fun, norm_tensorHDiv_sq_eq, tensorValL_mk, tensorDivL_mk, mul_pow,
    Real.sq_sqrt (by positivity), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_; have hval := (norm_sobolevH1Vec_sq_eq (U i)).symm
  have hdiv : ‖sobolevDivL (U i)‖ ^ 2 ≤ (d : ℝ) * ‖sobolevGradL (U i)‖ ^ 2 := by
    rw [sobolevDivL_apply]; have hcs : (∑ j : Fin d, ‖w1pPartialDerivL j (U i j)‖) ^ 2 ≤
        (d : ℝ) * ∑ j : Fin d, ‖w1pPartialDerivL j (U i j)‖ ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun j : Fin d ↦ ‖w1pPartialDerivL j (U i j)‖)
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
      (hcs.trans (mul_le_mul_of_nonneg_left ((norm_sobolevGradL_sq_eq (U i)).symm ▸
        Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _)
          (norm_w1pPartialDerivL_le j (U i j)) 2) (Nat.cast_nonneg d)))
  change ‖sobolevH1VecValueL (U i)‖ ^ 2 + ‖sobolevDivL (U i)‖ ^ 2 ≤ (1 + (d : ℝ)) * ‖U i‖ ^ 2
  nlinarith [sq_nonneg ‖sobolevH1VecValueL (U i)‖, Nat.cast_nonneg (α := ℝ) d]
/-- Continuous embedding of row-wise `H¹` tensor fields into `TensorHDiv ℝ d Ω`. -/
def ofRowSobolevH1L : PiLp 2 (fun _ : Fin d ↦ SobolevH1Vec Ω) →L[ℝ] TensorHDiv ℝ d Ω :=
  LinearMap.mkContinuous
    { toFun := ofRowSobolevH1Fun
      map_add' := fun _ _ ↦ TensorHDiv.ext (PiLp.ext fun _ ↦ PiLp.ext fun _ ↦ by
        simp only [ofRowSobolevH1Fun, tensorValL_mk, PiLp.toLp_apply, PiLp.add_apply, map_add])
      map_smul' := fun _ _ ↦ TensorHDiv.ext (PiLp.ext fun _ ↦ PiLp.ext fun _ ↦ by
        simp only [RingHom.id_apply, tensorValL_real_smul, ofRowSobolevH1Fun, tensorValL_mk,
          PiLp.toLp_apply, PiLp.smul_apply, map_smul]) }
    (Real.sqrt (1 + (d : ℝ))) norm_ofRowSobolevH1_le
@[simp, grind =] theorem tensorValL_ofRowSobolevH1L
    (U : PiLp 2 (fun _ : Fin d ↦ SobolevH1Vec Ω)) (i j : Fin d) :
    tensorValL (ofRowSobolevH1L U) i j = W1p.value (U i j) := sobolevH1VecValueL_apply (U i) j
@[simp, grind =] theorem tensorDivL_ofRowSobolevH1L
    (U : PiLp 2 (fun _ : Fin d ↦ SobolevH1Vec Ω)) (i : Fin d) :
    tensorDivL (ofRowSobolevH1L U) i = sobolevDivL (U i) := by rfl
private lemma ofRealTensorHDiv_mem (𝕜 : Type*) [RCLike 𝕜] (τ : TensorHDiv ℝ d Ω) :
    WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ WithLp.toLp 2 (fun j ↦ ofRealLpL 𝕜 (tensorValL τ i j))),
      WithLp.toLp 2 (fun i ↦ ofRealLpL 𝕜 (tensorDivL τ i))) ∈ tensorHDivSubmodule 𝕜 d Ω := by
  rw [mem_tensorHDivSubmodule_iff_inner]; intro i w
  have hi := tensorHDiv_ibp_inner τ i w; simp only [ofRealLpL_real_id] at hi
  change (∑ j : Fin d, ⟪ofRealLpL 𝕜 (w1pPartialDerivL j w.1), ofRealLpL 𝕜 (tensorValL τ i j)⟫_𝕜) +
    ⟪ofRealLpL 𝕜 (W1p.value w.1), ofRealLpL 𝕜 (tensorDivL τ i)⟫_𝕜 = 0
  simp only [inner_ofRealLpL_ofRealLpL, ← map_sum, ← RCLike.ofReal_add]
  exact RCLike.ofReal_eq_zero.mpr hi
private def ofRealTensorHDivFun (𝕜 : Type*) [RCLike 𝕜] (τ : TensorHDiv ℝ d Ω) : TensorHDiv 𝕜 d Ω :=
  mkTensorHDiv (WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ ofRealLpL 𝕜 (tensorValL τ i j))
    (WithLp.toLp 2 fun i ↦ ofRealLpL 𝕜 (tensorDivL τ i)) (ofRealTensorHDiv_mem 𝕜 τ)
private lemma norm_ofRealTensorHDiv_eq (𝕜 : Type*) [RCLike 𝕜] (τ : TensorHDiv ℝ d Ω) :
    ‖ofRealTensorHDivFun 𝕜 τ‖ = ‖τ‖ := by
  have hsq : ‖ofRealTensorHDivFun 𝕜 τ‖ ^ 2 = ‖τ‖ ^ 2 := by
    rw [ofRealTensorHDivFun, norm_tensorHDiv_sq_eq, norm_tensorHDiv_sq_eq, tensorValL_mk,
      tensorDivL_mk]; congr 1 <;> simp only [PiLp.norm_sq_eq_of_L2]
    · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        congrArg (· ^ 2) (norm_ofRealLpL_eq (tensorValL τ i j))
    · exact Finset.sum_congr rfl fun i _ ↦ congrArg (· ^ 2) (norm_ofRealLpL_eq (tensorDivL τ i))
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _)) (le_of_sq_le_sq hsq.ge (norm_nonneg _))
/-- Isometric `ℝ`-linear scalar extension `TensorHDiv ℝ d Ω →L[ℝ] TensorHDiv 𝕜 d Ω`. -/
def ofRealTensorHDivL (𝕜 : Type*) [RCLike 𝕜] : TensorHDiv ℝ d Ω →L[ℝ] TensorHDiv 𝕜 d Ω :=
  LinearMap.mkContinuous
    { toFun := ofRealTensorHDivFun 𝕜
      map_add' := fun _ _ ↦ TensorHDiv.ext (PiLp.ext fun _ ↦ PiLp.ext fun _ ↦ by
        simp only [ofRealTensorHDivFun, tensorValL_mk, PiLp.toLp_apply, PiLp.add_apply, map_add])
      map_smul' := fun _ _ ↦ TensorHDiv.ext (PiLp.ext fun _ ↦ PiLp.ext fun _ ↦ by
        simp only [RingHom.id_apply, tensorValL_real_smul, ofRealTensorHDivFun, tensorValL_mk,
          PiLp.toLp_apply, PiLp.smul_apply, map_smul]) }
    1 fun τ ↦ le_of_eq ((norm_ofRealTensorHDiv_eq 𝕜 τ).trans (one_mul ‖τ‖).symm)
variable {𝕜 : Type*} [RCLike 𝕜]
@[simp, grind =] theorem tensorValL_ofRealTensorHDivL (τ : TensorHDiv ℝ d Ω) (i j : Fin d) :
    tensorValL (ofRealTensorHDivL 𝕜 τ) i j =
      (RCLike.ofRealCLM (K := 𝕜)).compLpL 2 _ (tensorValL τ i j) := by rfl
@[simp, grind =] theorem tensorDivL_ofRealTensorHDivL (τ : TensorHDiv ℝ d Ω) (i : Fin d) :
    tensorDivL (ofRealTensorHDivL 𝕜 τ) i =
      (RCLike.ofRealCLM (K := 𝕜)).compLpL 2 _ (tensorDivL τ i) := by rfl
theorem norm_ofRealTensorHDivL_eq (τ : TensorHDiv ℝ d Ω) : ‖ofRealTensorHDivL 𝕜 τ‖ = ‖τ‖ :=
  norm_ofRealTensorHDiv_eq 𝕜 τ
private lemma inner_real_projLpL (φ : 𝕜 →L[ℝ] ℝ) (f : L2Ω ℝ Ω) (g : L2Ω 𝕜 Ω) :
    ⟪f, projLpL φ g⟫_ℝ = φ ⟪ofRealLpL 𝕜 f, g⟫_𝕜 := by
  rw [inner_ofRealLpL_eq_integral, L2.inner_def,
    ← φ.integral_comp_comm ((L2.integrable_inner (ofRealLpL 𝕜 f) g).congr (by
      filter_upwards [ofRealLpL_apply_ae (𝕜 := 𝕜) f] with x hx
      rw [hx, RCLike.inner_apply, RCLike.conj_ofReal, mul_comm]))]
  refine integral_congr_ae ?_; filter_upwards [projLpL_apply_ae φ g] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, mul_comm, ← RCLike.real_smul_eq_coe_mul, φ.map_smul,
    smul_eq_mul]
private lemma projTensorHDiv_mem (φ : 𝕜 →L[ℝ] ℝ) (τ : TensorHDiv 𝕜 d Ω) :
    WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ WithLp.toLp 2 (fun j ↦ projLpL φ (tensorValL τ i j))),
      WithLp.toLp 2 (fun i ↦ projLpL φ (tensorDivL τ i))) ∈ tensorHDivSubmodule ℝ d Ω := by
  rw [mem_tensorHDivSubmodule_iff_inner]; intro i w
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, PiLp.toLp_apply, ofRealLpL_real_id,
    inner_real_projLpL, ← map_sum, ← map_add, tensorHDiv_ibp_inner τ i w, map_zero]
private def projTensorHDivFun (φ : 𝕜 →L[ℝ] ℝ) (τ : TensorHDiv 𝕜 d Ω) : TensorHDiv ℝ d Ω :=
  mkTensorHDiv (WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ projLpL φ (tensorValL τ i j))
    (WithLp.toLp 2 fun i ↦ projLpL φ (tensorDivL τ i)) (projTensorHDiv_mem φ τ)
private lemma norm_projTensorHDivFun_le (φ : 𝕜 →L[ℝ] ℝ) (τ : TensorHDiv 𝕜 d Ω) :
    ‖projTensorHDivFun φ τ‖ ≤ ‖φ.compLpL 2 (volume.restrict (SetLike.coe Ω))‖ * ‖τ‖ := by
  let Mφ := ‖φ.compLpL 2 (volume.restrict (SetLike.coe Ω))‖
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg τ))
  rw [projTensorHDivFun, norm_tensorHDiv_sq_eq, tensorValL_mk, tensorDivL_mk,
    mul_pow, norm_tensorHDiv_sq_eq, mul_add]
  refine add_le_add ?_ ?_ <;> simp only [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  · refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      (pow_le_pow_left₀ (norm_nonneg _) ((φ.compLpL 2 _).le_opNorm _) 2).trans_eq (mul_pow Mφ _ 2)
  · refine Finset.sum_le_sum fun i _ ↦
      (pow_le_pow_left₀ (norm_nonneg _) ((φ.compLpL 2 _).le_opNorm _) 2).trans_eq (mul_pow Mφ _ 2)
/-- Componentwise `ℝ`-linear scalar projection (`reCLM` / `imCLM`) on `TensorHDiv`. -/
def projTensorHDivL (φ : 𝕜 →L[ℝ] ℝ) : TensorHDiv 𝕜 d Ω →L[ℝ] TensorHDiv ℝ d Ω :=
  LinearMap.mkContinuous
    { toFun := projTensorHDivFun φ
      map_add' := fun _ _ ↦ TensorHDiv.ext (PiLp.ext fun _ ↦ PiLp.ext fun _ ↦ by
        simp only [projTensorHDivFun, tensorValL_mk, PiLp.toLp_apply, PiLp.add_apply, map_add])
      map_smul' := fun _ _ ↦ TensorHDiv.ext (PiLp.ext fun _ ↦ PiLp.ext fun _ ↦ by
        simp only [RingHom.id_apply, tensorValL_real_smul, projTensorHDivFun, tensorValL_mk,
          PiLp.toLp_apply, PiLp.smul_apply, map_smul]) }
    ‖φ.compLpL 2 (volume.restrict (SetLike.coe Ω))‖ (norm_projTensorHDivFun_le φ)
@[simp, grind =] theorem tensorValL_projTensorHDivL (φ : 𝕜 →L[ℝ] ℝ) (τ : TensorHDiv 𝕜 d Ω)
    (i j : Fin d) : tensorValL (projTensorHDivL φ τ) i j = φ.compLpL 2 _ (tensorValL τ i j) := by
  rfl
@[simp, grind =] theorem tensorDivL_projTensorHDivL (φ : 𝕜 →L[ℝ] ℝ) (τ : TensorHDiv 𝕜 d Ω)
    (i : Fin d) : tensorDivL (projTensorHDivL φ τ) i = φ.compLpL 2 _ (tensorDivL τ i) := by rfl
theorem ofRealTensorHDivL_re_add_I_im (τ : TensorHDiv 𝕜 d Ω) :
    ofRealTensorHDivL 𝕜 (projTensorHDivL (RCLike.reCLM (K := 𝕜)) τ) +
      (RCLike.I : 𝕜) • ofRealTensorHDivL 𝕜 (projTensorHDivL (RCLike.imCLM (K := 𝕜)) τ) = τ :=
  TensorHDiv.ext (PiLp.ext fun i ↦ PiLp.ext fun j ↦ by
    rw [map_add, map_smul, PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
      tensorValL_ofRealTensorHDivL, tensorValL_ofRealTensorHDivL, tensorValL_projTensorHDivL,
      tensorValL_projTensorHDivL]; exact ofRealLpL_re_add_I_im (tensorValL τ i j))
theorem norm_tensorHDiv_sq_eq_re_add_im (τ : TensorHDiv 𝕜 d Ω) : ‖τ‖ ^ 2 =
    ‖projTensorHDivL (RCLike.reCLM (K := 𝕜)) τ‖ ^ 2 +
      ‖projTensorHDivL (RCLike.imCLM (K := 𝕜)) τ‖ ^ 2 := by
  simp only [norm_tensorHDiv_sq_eq, PiLp.norm_sq_eq_of_L2, tensorValL_projTensorHDivL,
    tensorDivL_projTensorHDivL]
  have h1 : (∑ i : Fin d, ∑ j : Fin d, ‖tensorValL τ i j‖ ^ 2) =
      (∑ i : Fin d, ∑ j : Fin d, ‖(RCLike.reCLM (K := 𝕜)).compLpL 2 _ (tensorValL τ i j)‖ ^ 2) +
      (∑ i : Fin d, ∑ j : Fin d, ‖(RCLike.imCLM (K := 𝕜)).compLpL 2 _ (tensorValL τ i j)‖ ^ 2) := by
    simp_rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ norm_lp_sq_eq_re_add_im (tensorValL τ i j)
  have h2 : (∑ i : Fin d, ‖tensorDivL τ i‖ ^ 2) =
      (∑ i : Fin d, ‖(RCLike.reCLM (K := 𝕜)).compLpL 2 _ (tensorDivL τ i)‖ ^ 2) +
      (∑ i : Fin d, ‖(RCLike.imCLM (K := 𝕜)).compLpL 2 _ (tensorDivL τ i)‖ ^ 2) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦
      norm_lp_sq_eq_re_add_im (tensorDivL τ i)
  linarith only [h1, h2]
/-- Continuous `ℝ`-linear embedding `(U_re, U_im) ↦ U_re + I_𝕜 • U_im` into `TensorHDiv 𝕜 d Ω`. -/
def ofRowSobolevH1PairL :
    WithLp 2 (PiLp 2 (fun _ : Fin d ↦ SobolevH1Vec Ω) × PiLp 2 (fun _ : Fin d ↦ SobolevH1Vec Ω))
      →L[ℝ] TensorHDiv 𝕜 d Ω :=
  ((ofRealTensorHDivL 𝕜).comp ofRowSobolevH1L).comp (WithLp.fstL 2 ℝ _ _) +
    ((ContinuousLinearMap.lsmul 𝕜 𝕜 (RCLike.I : 𝕜)).restrictScalars ℝ).comp
      (((ofRealTensorHDivL 𝕜).comp ofRowSobolevH1L).comp (WithLp.sndL 2 ℝ _ _))
@[simp, grind =] theorem tensorValL_ofRowSobolevH1PairL
    (U : WithLp 2 (PiLp 2 (fun _ : Fin d ↦ SobolevH1Vec Ω) ×
      PiLp 2 (fun _ : Fin d ↦ SobolevH1Vec Ω))) (i j : Fin d) :
    tensorValL (ofRowSobolevH1PairL (𝕜 := 𝕜) U) i j =
      (RCLike.ofRealCLM (K := 𝕜)).compLpL 2 _ (W1p.value (U.fst i j)) +
        (RCLike.I : 𝕜) • (RCLike.ofRealCLM (K := 𝕜)).compLpL 2 _ (W1p.value (U.snd i j)) := by
  change tensorValL (ofRealTensorHDivL 𝕜 (ofRowSobolevH1L U.fst) +
      (RCLike.I : 𝕜) • ofRealTensorHDivL 𝕜 (ofRowSobolevH1L U.snd)) i j = _
  rw [map_add, map_smul, PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
    tensorValL_ofRealTensorHDivL, tensorValL_ofRealTensorHDivL,
    tensorValL_ofRowSobolevH1L, tensorValL_ofRowSobolevH1L]
@[simp, grind =] theorem tensorDivL_ofRowSobolevH1PairL
    (U : WithLp 2 (PiLp 2 (fun _ : Fin d ↦ SobolevH1Vec Ω) ×
      PiLp 2 (fun _ : Fin d ↦ SobolevH1Vec Ω))) (i : Fin d) :
    tensorDivL (ofRowSobolevH1PairL (𝕜 := 𝕜) U) i =
      (RCLike.ofRealCLM (K := 𝕜)).compLpL 2 _ (sobolevDivL (U.fst i)) +
        (RCLike.I : 𝕜) • (RCLike.ofRealCLM (K := 𝕜)).compLpL 2 _ (sobolevDivL (U.snd i)) := by
  change tensorDivL (ofRealTensorHDivL 𝕜 (ofRowSobolevH1L U.fst) +
      (RCLike.I : 𝕜) • ofRealTensorHDivL 𝕜 (ofRowSobolevH1L U.snd)) i = _
  rw [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, tensorDivL_ofRealTensorHDivL,
    tensorDivL_ofRealTensorHDivL, tensorDivL_ofRowSobolevH1L, tensorDivL_ofRowSobolevH1L]
private lemma scalarIdTensorHDiv_mem (φ : W1p volume Ω 2) :
    WithLp.toLp 2 (diagScalarMatL (ofRealLpL 𝕜 (W1p.value φ)),
      WithLp.toLp 2 (fun i ↦ ofRealLpL 𝕜 (w1pPartialDerivL i φ))) ∈ tensorHDivSubmodule 𝕜 d Ω := by
  rw [mem_tensorHDivSubmodule_iff_inner]; intro i w
  change (∑ j : Fin d, ⟪ofRealLpL 𝕜 (w1pPartialDerivL j w.1),
      diagScalarMatL (ofRealLpL 𝕜 (W1p.value φ)) i j⟫_𝕜) +
    ⟪ofRealLpL 𝕜 (W1p.value w.1), ofRealLpL 𝕜 (w1pPartialDerivL i φ)⟫_𝕜 = 0
  have hs : (∑ j : Fin d, ⟪ofRealLpL 𝕜 (w1pPartialDerivL j w.1),
      diagScalarMatL (ofRealLpL 𝕜 (W1p.value φ)) i j⟫_𝕜) =
      ⟪ofRealLpL 𝕜 (w1pPartialDerivL i w.1), ofRealLpL 𝕜 (W1p.value φ)⟫_𝕜 := by
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji]) (by simp)]; simp
  rw [hs, inner_ofRealLpL_ofRealLpL, inner_ofRealLpL_ofRealLpL, ← RCLike.ofReal_add,
    real_ibp_w1p0_w1p i w φ, RCLike.ofReal_zero]
private def scalarIdTensorHDivFun (φ : W1p volume Ω 2) : TensorHDiv 𝕜 d Ω :=
  mkTensorHDiv (diagScalarMatL (ofRealLpL 𝕜 (W1p.value φ)))
    (WithLp.toLp 2 fun i ↦ ofRealLpL 𝕜 (w1pPartialDerivL i φ)) (scalarIdTensorHDiv_mem (𝕜 := 𝕜) φ)
/-- Spherical scalar embedding `φ ↦ φ • I_d` from `W^{1,2}(Ω)` into `TensorHDiv 𝕜 d Ω`. -/
def scalarIdTensorHDiv : W1p volume Ω 2 →L[ℝ] TensorHDiv 𝕜 d Ω :=
  LinearMap.mkContinuous
    { toFun := scalarIdTensorHDivFun (𝕜 := 𝕜)
      map_add' := fun _ _ ↦ TensorHDiv.ext (PiLp.ext fun i ↦ PiLp.ext fun j ↦ by
        simp only [map_add, scalarIdTensorHDivFun, tensorValL_mk, PiLp.add_apply,
          diagScalarMatL_apply]
        by_cases hij : i = j <;> simp only [hij, ↓reduceIte, ← W1p.valueL_apply, map_add, add_zero])
      map_smul' := fun _ _ ↦ TensorHDiv.ext (PiLp.ext fun i ↦ PiLp.ext fun j ↦ by
        simp only [RingHom.id_apply, tensorValL_real_smul, scalarIdTensorHDivFun, tensorValL_mk,
          PiLp.smul_apply, diagScalarMatL_apply]
        by_cases hij : i = j <;>
          simp only [hij, ↓reduceIte, ← W1p.valueL_apply, map_smul, smul_zero]) }
    (Real.sqrt (1 + (d : ℝ))) fun φ ↦ le_of_sq_le_sq (by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, scalarIdTensorHDivFun]; rw [
        norm_tensorHDiv_sq_eq, tensorValL_mk, tensorDivL_mk, mul_pow, Real.sq_sqrt (by positivity),
        norm_diagScalarMatL_sq, norm_ofRealLpL_eq,
        show ‖WithLp.toLp 2 (fun i : Fin d ↦ ofRealLpL 𝕜 (w1pPartialDerivL i φ))‖ ^ 2 =
          ‖W1p.gradient φ‖ ^ 2 by
          rw [PiLp.norm_sq_eq_of_L2]; exact (Finset.sum_congr rfl fun _ _ ↦
            congrArg (· ^ 2) (norm_ofRealLpL_eq _)).trans (sum_norm_sq_w1pPartialDerivL_eq φ)]
      have hφ := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq φ
      nlinarith [sq_nonneg ‖W1p.value φ‖, sq_nonneg ‖W1p.gradient φ‖, Nat.cast_nonneg (α := ℝ) d])
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg φ))
@[simp, grind =] theorem tensorValL_scalarIdTensorHDiv (φ : W1p volume Ω 2) :
    tensorValL (scalarIdTensorHDiv (𝕜 := 𝕜) φ) =
      diagScalarMatL ((RCLike.ofRealCLM (K := 𝕜)).compLpL 2 _ (W1p.value φ)) := by rfl
@[simp, grind =] theorem tensorDivL_scalarIdTensorHDiv (φ : W1p volume Ω 2) (i : Fin d) :
    tensorDivL (scalarIdTensorHDiv (𝕜 := 𝕜) φ) i =
      (RCLike.ofRealCLM (K := 𝕜)).compLpL 2 _ (w1pPartialDerivL i φ) := by rfl
private lemma constIdTensorHDiv_mem (hfin : volume (SetLike.coe Ω) < ⊤) (c : 𝕜) :
    WithLp.toLp 2 (constIdMatL hfin c, (0 : VecL2 𝕜 d Ω)) ∈ tensorHDivSubmodule 𝕜 d Ω := by
  have hc1 : oneConstLp (𝕜 := 𝕜) hfin = ofRealLpL 𝕜 (W1p.value (constW1p hfin 1)) := by
    apply Lp.ext; filter_upwards [oneConstLp_ae (𝕜 := 𝕜) hfin,
      ofRealLpL_apply_ae (𝕜 := 𝕜) (W1p.value (constW1p hfin 1)), value_constW1p_ae hfin 1]
      with x hx1 hx2 hx3; rw [hx1, hx2, hx3, RCLike.ofReal_one]
  have heq : WithLp.toLp 2 (constIdMatL hfin c, (0 : VecL2 𝕜 d Ω)) =
      (c • scalarIdTensorHDiv (𝕜 := 𝕜) (constW1p hfin 1)).1 :=
    (WithLp.prodContinuousLinearEquiv 2 𝕜 (MatL2 𝕜 d Ω) (VecL2 𝕜 d Ω)).injective (Prod.ext
      (by change diagScalarMatL (c • oneConstLp (𝕜 := 𝕜) hfin) =
            c • diagScalarMatL (ofRealLpL 𝕜 (W1p.value (constW1p hfin 1))); rw [hc1, map_smul])
      (PiLp.ext fun i ↦ by
        change (0 : L2Ω 𝕜 Ω) = c • ofRealLpL 𝕜 (w1pPartialDerivL i (constW1p hfin 1))
        rw [w1pPartialDerivL_constW1p, map_zero, smul_zero]))
  rw [heq]; exact (c • scalarIdTensorHDiv (𝕜 := 𝕜) (constW1p hfin 1)).2
/-- Constant identity tensor map `c ↦ c • I_d` into `TensorHDiv 𝕜 d Ω` on finite-measure domains. -/
def constIdTensorHDivL (hfin : volume (SetLike.coe Ω) < ⊤) : 𝕜 →L[𝕜] TensorHDiv 𝕜 d Ω :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ mkTensorHDiv (constIdMatL hfin c) 0 (constIdTensorHDiv_mem hfin c)
      map_add' := fun _ _ ↦ TensorHDiv.ext (by simp only [tensorValL_mk, map_add])
      map_smul' := fun _ _ ↦ TensorHDiv.ext (by
        simp only [RingHom.id_apply, tensorValL_mk, map_smul]) }
    ‖constIdMatL (𝕜 := 𝕜) (d := d) hfin‖ fun c ↦ le_of_sq_le_sq (by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [norm_tensorHDiv_sq_eq, tensorValL_mk,
        tensorDivL_mk, norm_zero, zero_pow two_ne_zero, add_zero]
      exact pow_le_pow_left₀ (norm_nonneg _) ((constIdMatL (𝕜 := 𝕜) hfin).le_opNorm c) 2)
      (mul_nonneg (norm_nonneg _) (norm_nonneg c))
@[simp, grind =] theorem tensorValL_constIdTensorHDivL (hfin : volume (SetLike.coe Ω) < ⊤) (c : 𝕜) :
    tensorValL (constIdTensorHDivL hfin c) = constIdMatL hfin c := by rfl
@[simp, grind =] theorem tensorDivL_constIdTensorHDivL (hfin : volume (SetLike.coe Ω) < ⊤) (c : 𝕜) :
    tensorDivL (constIdTensorHDivL hfin c) = 0 := by rfl
theorem matDevL_tensorValL_constIdTensorHDivL (hd : 0 < d) (hfin : volume (SetLike.coe Ω) < ⊤)
    (c : 𝕜) : matDevL (tensorValL (constIdTensorHDivL hfin c)) = 0 := by
  rw [tensorValL_constIdTensorHDivL, matDevL_constIdMatL hd]
theorem norm_constIdTensorHDivL_sq (hfin : volume (SetLike.coe Ω) < ⊤) (c : 𝕜) :
    ‖constIdTensorHDivL (d := d) hfin c‖ ^ 2 =
      (d : ℝ) * ‖c‖ ^ 2 * (volume (SetLike.coe Ω)).toReal := by
  rw [norm_tensorHDiv_sq_eq, tensorValL_constIdTensorHDivL, tensorDivL_constIdTensorHDivL,
    norm_zero, zero_pow two_ne_zero, add_zero, norm_constIdMatL_sq]
theorem constIdTensorHDivL_ne_zero (hd : 0 < d) (hne : (SetLike.coe Ω).Nonempty)
    (hfin : volume (SetLike.coe Ω) < ⊤) {c : 𝕜} (hc : c ≠ 0) : constIdTensorHDivL hfin c ≠ 0 := by
  intro h0; have hn := (norm_constIdTensorHDivL_sq (d := d) hfin c).symm.trans
    (by rw [h0, norm_zero, zero_pow two_ne_zero])
  exact (mul_pos (mul_pos (Nat.cast_pos.mpr hd) (sq_pos_of_pos (norm_pos_iff.mpr hc)))
    (ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne' hfin.ne)).ne' hn
end CanonicalEmbeddings
/-- Zero-mean trace submodule `H₀(div; Ω; 𝕜^{d×d})` of `TensorHDiv 𝕜 d Ω`. -/
def tensorHDivZeroSubmodule (𝕜 : Type*) [RCLike 𝕜] (d : ℕ)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Submodule 𝕜 (TensorHDiv 𝕜 d Ω) where
  carrier := {τ | Integrable (matTraceL (tensorValL τ) : EuclideanSpace ℝ (Fin d) → 𝕜)
      (volume.restrict (SetLike.coe Ω)) ∧
    ∫ x in SetLike.coe Ω, (matTraceL (tensorValL τ) : EuclideanSpace ℝ (Fin d) → 𝕜) x = 0}
  add_mem' := fun ⟨hσI, hσ0⟩ ⟨hτI, hτ0⟩ ↦ ⟨by
      rw [map_add, map_add]; exact (hσI.add hτI).congr (Lp.coeFn_add _ _).symm, by
      rw [map_add, map_add]; exact (integral_congr_ae (Lp.coeFn_add _ _)).trans
        ((integral_add hσI hτI).trans (by rw [hσ0, hτ0, add_zero]))⟩
  zero_mem' := ⟨by
      rw [map_zero, map_zero]; exact (integrable_zero _ _ _).congr (Lp.coeFn_zero 𝕜 2 _).symm, by
      rw [map_zero, map_zero]; exact (integral_congr_ae (Lp.coeFn_zero 𝕜 2 _)).trans (by simp)⟩
  smul_mem' := fun c {_} ⟨hτI, hτ0⟩ ↦ ⟨by
      rw [map_smul, map_smul]; exact (hτI.smul c).congr (Lp.coeFn_smul c _).symm, by
      rw [map_smul, map_smul]; exact (integral_congr_ae (Lp.coeFn_smul c _)).trans
        ((integral_smul c _).trans (by rw [hτ0, smul_zero]))⟩
/-- Zero-mean trace tensor `H₀(div; Ω; 𝕜^{d×d})` space `↥(tensorHDivZeroSubmodule 𝕜 d Ω)`. -/
abbrev TensorHDivZero (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :=
  ↥(tensorHDivZeroSubmodule 𝕜 d Ω)
section ZeroMeanAPI
variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
@[simp, grind =] theorem mem_tensorHDivZeroSubmodule_iff (τ : TensorHDiv 𝕜 d Ω) :
    τ ∈ tensorHDivZeroSubmodule 𝕜 d Ω ↔
      Integrable (matTraceL (tensorValL τ) : EuclideanSpace ℝ (Fin d) → 𝕜)
        (volume.restrict (SetLike.coe Ω)) ∧
      ∫ x in SetLike.coe Ω, (matTraceL (tensorValL τ) : _ → 𝕜) x = 0 := Iff.rfl
theorem mem_tensorHDivZeroSubmodule_iff_of_measure_lt_top (hfin : volume (SetLike.coe Ω) < ⊤)
    (τ : TensorHDiv 𝕜 d Ω) : τ ∈ tensorHDivZeroSubmodule 𝕜 d Ω ↔
      ∫ x in SetLike.coe Ω, (matTraceL (tensorValL τ) : EuclideanSpace ℝ (Fin d) → 𝕜) x = 0 := by
  have : IsFiniteMeasure (volume.restrict (SetLike.coe Ω)) := ⟨by simpa using hfin⟩
  exact and_iff_right ((Lp.memLp (matTraceL (tensorValL τ))).integrable one_le_two)
private def matTraceIntegralL (hfin : volume (SetLike.coe Ω) < ⊤) : TensorHDiv 𝕜 d Ω →L[𝕜] 𝕜 :=
  (innerSL 𝕜 (oneConstLp (𝕜 := 𝕜) hfin)).comp (matTraceL.comp tensorValL)
private lemma matTraceIntegralL_apply (hfin : volume (SetLike.coe Ω) < ⊤) (τ : TensorHDiv 𝕜 d Ω) :
    matTraceIntegralL hfin τ =
      ∫ x in SetLike.coe Ω, (matTraceL (tensorValL τ) : EuclideanSpace ℝ (Fin d) → 𝕜) x :=
  inner_oneConstLp_eq_integral hfin (matTraceL (tensorValL τ))
theorem isClosed_tensorHDivZeroSubmodule (hfin : volume (SetLike.coe Ω) < ⊤) :
    IsClosed (tensorHDivZeroSubmodule 𝕜 d Ω : Set (TensorHDiv 𝕜 d Ω)) := by
  rw [show (tensorHDivZeroSubmodule 𝕜 d Ω : Set (TensorHDiv 𝕜 d Ω)) =
    (matTraceIntegralL hfin) ⁻¹' {0} by
    ext τ; simp [mem_tensorHDivZeroSubmodule_iff_of_measure_lt_top hfin, matTraceIntegralL_apply]]
  exact isClosed_singleton.preimage (matTraceIntegralL hfin).continuous
theorem completeSpace_tensorHDivZero (hfin : volume (SetLike.coe Ω) < ⊤) :
    CompleteSpace (TensorHDivZero 𝕜 d Ω) :=
  (isClosed_tensorHDivZeroSubmodule hfin).completeSpace_coe
instance instCompleteSpaceTensorHDivZero [hfm : IsFiniteMeasure (volume.restrict (SetLike.coe Ω))] :
    CompleteSpace (TensorHDivZero 𝕜 d Ω) :=
  completeSpace_tensorHDivZero (by simpa using hfm.measure_univ_lt_top)
private def meanTraceCoeffL (hfin : volume (SetLike.coe Ω) < ⊤) : TensorHDiv 𝕜 d Ω →L[𝕜] 𝕜 :=
  (((d : ℝ) * (volume (SetLike.coe Ω)).toReal : 𝕜)⁻¹) • matTraceIntegralL hfin
private lemma matTraceIntegralL_constIdTensorHDivL (hfin : volume (SetLike.coe Ω) < ⊤) (c : 𝕜) :
    matTraceIntegralL hfin (constIdTensorHDivL hfin c) =
      ((d : ℝ) * (volume (SetLike.coe Ω)).toReal : 𝕜) * c := by
  change ⟪oneConstLp (𝕜 := 𝕜) hfin,
    matTraceL (diagScalarMatL (c • oneConstLp (𝕜 := 𝕜) hfin))⟫_𝕜 = _
  rw [matTraceL_diagScalarMatL, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
    ← RCLike.ofReal_pow, norm_oneConstLp_sq]; push_cast; ring
private lemma dim_mul_vol_ne_zero (hd : 0 < d) (hpos : 0 < volume (SetLike.coe Ω))
    (hfin : volume (SetLike.coe Ω) < ⊤) : ((d : ℝ) * (volume (SetLike.coe Ω)).toReal : 𝕜) ≠ 0 := by
  simpa [RCLike.ofReal_natCast] using mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne' : (d : 𝕜) ≠ 0)
    (RCLike.ofReal_ne_zero.mpr (ENNReal.toReal_pos hpos.ne' hfin.ne).ne')
private lemma inner_constIdTensorHDivL_zeroMean (hfin : volume (SetLike.coe Ω) < ⊤) (c : 𝕜)
    (τ₀ : TensorHDivZero 𝕜 d Ω) : ⟪constIdTensorHDivL hfin c, τ₀.1⟫_𝕜 = 0 := by
  rw [inner_tensorHDiv_eq, tensorDivL_constIdTensorHDivL, inner_zero_left, add_zero,
    tensorValL_constIdTensorHDivL]; change ⟪diagScalarMatL (c • oneConstLp (𝕜 := 𝕜) hfin), _⟫_𝕜 = 0
  rw [inner_diagScalarMatL_left, inner_smul_left, inner_oneConstLp_eq_integral hfin,
    (mem_tensorHDivZeroSubmodule_iff_of_measure_lt_top hfin _).mp τ₀.2, mul_zero]
/-- Orthogonal `𝕜`-linear projection `P₀ : TensorHDiv 𝕜 d Ω →L[𝕜] TensorHDivZero 𝕜 d Ω`. -/
def tensorHDivZeroProjL (hd : 0 < d) (hpos : 0 < volume (SetLike.coe Ω))
    (hfin : volume (SetLike.coe Ω) < ⊤) : TensorHDiv 𝕜 d Ω →L[𝕜] TensorHDivZero 𝕜 d Ω :=
  (ContinuousLinearMap.id 𝕜 (TensorHDiv 𝕜 d Ω) -
    (constIdTensorHDivL hfin).comp (meanTraceCoeffL hfin)).codRestrict
    (tensorHDivZeroSubmodule 𝕜 d Ω) fun τ ↦ by
      rw [mem_tensorHDivZeroSubmodule_iff_of_measure_lt_top hfin, ← matTraceIntegralL_apply hfin]
      change matTraceIntegralL hfin (τ - constIdTensorHDivL hfin (meanTraceCoeffL hfin τ)) = 0
      rw [map_sub, matTraceIntegralL_constIdTensorHDivL]; change matTraceIntegralL hfin τ -
        ((d : ℝ) * (volume (SetLike.coe Ω)).toReal : 𝕜) *
          ((((d : ℝ) * (volume (SetLike.coe Ω)).toReal : 𝕜)⁻¹) * matTraceIntegralL hfin τ) = 0
      rw [← mul_assoc, mul_inv_cancel₀ (dim_mul_vol_ne_zero (𝕜 := 𝕜) hd hpos hfin), one_mul,
        sub_self]
theorem tensorHDivZeroProjL_decomp (hd : 0 < d) (hpos : 0 < volume (SetLike.coe Ω))
    (hfin : volume (SetLike.coe Ω) < ⊤) (τ : TensorHDiv 𝕜 d Ω) :
    τ = (tensorHDivZeroProjL hd hpos hfin τ : TensorHDiv 𝕜 d Ω) +
      constIdTensorHDivL hfin ((((d : ℝ) * (volume (SetLike.coe Ω)).toReal : 𝕜)⁻¹) *
        ∫ x in SetLike.coe Ω, (matTraceL (tensorValL τ) : EuclideanSpace ℝ (Fin d) → 𝕜) x) := by
  rw [show (((d : ℝ) * (volume (SetLike.coe Ω)).toReal : 𝕜)⁻¹) *
    (∫ x in SetLike.coe Ω, (matTraceL (tensorValL τ) : _ → 𝕜) x) = meanTraceCoeffL hfin τ by
    simp [meanTraceCoeffL, matTraceIntegralL_apply]]
  exact (sub_add_cancel τ (constIdTensorHDivL hfin (meanTraceCoeffL hfin τ))).symm
theorem tensorHDivZeroProjL_decomp_unique (hd : 0 < d) (hpos : 0 < volume (SetLike.coe Ω))
    (hfin : volume (SetLike.coe Ω) < ⊤) (τ : TensorHDiv 𝕜 d Ω) (τ₀ : TensorHDivZero 𝕜 d Ω) (c : 𝕜)
    (h : τ = (τ₀ : TensorHDiv 𝕜 d Ω) + constIdTensorHDivL hfin c) :
    c = (((d : ℝ) * (volume (SetLike.coe Ω)).toReal : 𝕜)⁻¹) *
      ∫ x in SetLike.coe Ω, (matTraceL (tensorValL τ) : EuclideanSpace ℝ (Fin d) → 𝕜) x := by
  have h1 := congrArg (matTraceIntegralL hfin) h; rw [map_add, matTraceIntegralL_constIdTensorHDivL,
    matTraceIntegralL_apply hfin τ, matTraceIntegralL_apply hfin τ₀.1,
    (mem_tensorHDivZeroSubmodule_iff_of_measure_lt_top hfin _).mp τ₀.2, zero_add] at h1
  rw [h1, ← mul_assoc, inv_mul_cancel₀ (dim_mul_vol_ne_zero (𝕜 := 𝕜) hd hpos hfin), one_mul]
@[simp] theorem tensorDivL_tensorHDivZeroProjL (hd : 0 < d) (hpos : 0 < volume (SetLike.coe Ω))
    (hfin : volume (SetLike.coe Ω) < ⊤) (τ : TensorHDiv 𝕜 d Ω) :
    tensorDivL (tensorHDivZeroProjL hd hpos hfin τ : TensorHDiv 𝕜 d Ω) = tensorDivL τ := by
  change tensorDivL (τ - constIdTensorHDivL hfin (meanTraceCoeffL hfin τ)) = tensorDivL τ
  rw [map_sub, tensorDivL_constIdTensorHDivL, sub_zero]
@[simp] theorem matDevL_tensorValL_tensorHDivZeroProjL (hd : 0 < d)
    (hpos : 0 < volume (SetLike.coe Ω)) (hfin : volume (SetLike.coe Ω) < ⊤) (τ : TensorHDiv 𝕜 d Ω) :
    matDevL (tensorValL (tensorHDivZeroProjL hd hpos hfin τ : TensorHDiv 𝕜 d Ω)) =
      matDevL (tensorValL τ) := by
  change matDevL (tensorValL (τ - constIdTensorHDivL hfin (meanTraceCoeffL hfin τ))) = _
  rw [map_sub, map_sub, matDevL_tensorValL_constIdTensorHDivL hd, sub_zero]
theorem norm_coe_tensorHDivZeroProjL_le (hd : 0 < d) (hpos : 0 < volume (SetLike.coe Ω))
    (hfin : volume (SetLike.coe Ω) < ⊤) (τ : TensorHDiv 𝕜 d Ω) :
    ‖(tensorHDivZeroProjL hd hpos hfin τ : TensorHDiv 𝕜 d Ω)‖ ≤ ‖τ‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg τ); let τ₀ := tensorHDivZeroProjL hd hpos hfin τ
  let c := (((d : ℝ) * (volume (SetLike.coe Ω)).toReal : 𝕜)⁻¹) *
    ∫ x in SetLike.coe Ω, (matTraceL (tensorValL τ) : _ → 𝕜) x
  have horth : ⟪τ₀.1, constIdTensorHDivL hfin c⟫_𝕜 = 0 := by
    rw [← inner_conj_symm, inner_constIdTensorHDivL_zeroMean hfin c τ₀, map_zero]
  have hpyth := congrArg (‖·‖ ^ 2) (tensorHDivZeroProjL_decomp hd hpos hfin τ)
  rw [norm_add_sq (𝕜 := 𝕜), horth, map_zero, mul_zero, add_zero] at hpyth
  linarith [sq_nonneg ‖constIdTensorHDivL hfin c‖]
theorem norm_tensorHDivZeroProjL_le_one (hd : 0 < d) (hpos : 0 < volume (SetLike.coe Ω))
    (hfin : volume (SetLike.coe Ω) < ⊤) : ‖tensorHDivZeroProjL (𝕜 := 𝕜) hd hpos hfin‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun τ ↦
    (norm_coe_tensorHDivZeroProjL_le hd hpos hfin τ).trans_eq (one_mul ‖τ‖).symm
end ZeroMeanAPI

/-! ### 3. Deviatoric–Divergence Coercivity and Continuous Sesquilinear LBB -/

section CoercivityAndLBB
variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
private def liftGradK (𝕜 : Type*) [RCLike 𝕜] (v : SobolevH10Vec Ω) : MatL2 𝕜 d Ω :=
  WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ ofRealLpL 𝕜 (w1pPartialDerivL j (v i).1)
private def liftValK (𝕜 : Type*) [RCLike 𝕜] (v : SobolevH10Vec Ω) : VecL2 𝕜 d Ω :=
  WithLp.toLp 2 fun i ↦ ofRealLpL 𝕜 (W1p.value (v i).1)
variable {𝕜 : Type*} [RCLike 𝕜]
private lemma inner_liftGradK_add_liftValK (v : SobolevH10Vec Ω) (τ : TensorHDiv 𝕜 d Ω) :
    ⟪liftGradK 𝕜 v, tensorValL τ⟫_𝕜 + ⟪liftValK 𝕜 v, tensorDivL τ⟫_𝕜 = 0 := by
  rw [PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [PiLp.inner_apply]; exact tensorHDiv_ibp_inner τ i (v i)
private lemma matTraceL_liftGradK (v : SobolevH10Vec Ω) :
    matTraceL (liftGradK 𝕜 v) = ofRealLpL 𝕜 (sobolevDivH10L v) := by
  rw [matTraceL_apply, sobolevDivH10L_apply, sobolevDivL_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [sobolevH10VecInclL_apply]; rfl
private lemma add_le_sqrt_two_mul_of_sq_eq {a b c : ℝ} (hc : 0 ≤ c) (h : c ^ 2 = a ^ 2 + b ^ 2) :
    a + b ≤ Real.sqrt 2 * c := le_of_sq_le_sq
  (by rw [mul_pow, Real.sq_sqrt two_pos.le, h]; nlinarith [sq_nonneg (a - b)])
  (mul_nonneg (Real.sqrt_nonneg 2) hc)
private lemma inv_dim_sq_coercive_bound (hd : 0 < d) {M t a b : ℝ} (hM : 0 < M) (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hlin : (d : ℝ)⁻¹ * t ^ 2 ≤ Real.sqrt 2 * M * t * (a + b)) :
    (1 + 4 * (d : ℝ) * M ^ 2)⁻¹ * (a ^ 2 + (d : ℝ)⁻¹ * t ^ 2 + b ^ 2) ≤ a ^ 2 + b ^ 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hK : 0 < 1 + 4 * (d : ℝ) * M ^ 2 := by positivity
  have ht_bound : t ≤ Real.sqrt 2 * (d : ℝ) * M * (a + b) := by
    rcases eq_or_lt_of_le ht with rfl | htpos; · positivity
    have hs := mul_le_mul_of_nonneg_left hlin hd_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul] at hs
    exact le_of_mul_le_mul_right (by linarith only [hs]) htpos
  have hp := pow_le_pow_left₀ ht ht_bound 2; rw [mul_pow, mul_pow, mul_pow,
    Real.sq_sqrt two_pos.le] at hp
  have hsq1 : t ^ 2 ≤ 4 * (d : ℝ) ^ 2 * M ^ 2 * (a ^ 2 + b ^ 2) := hp.trans
    ((mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (a - b)] :
      (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2)) (by positivity)).trans_eq (by ring))
  have htr_sq : (d : ℝ)⁻¹ * t ^ 2 ≤ 4 * (d : ℝ) * M ^ 2 * (a ^ 2 + b ^ 2) :=
    (mul_le_mul_of_nonneg_left hsq1 (inv_nonneg.mpr hd_pos.le)).trans_eq
      (by field_simp [hd_pos.ne'])
  have hfin := mul_le_mul_of_nonneg_left (by linarith only [htr_sq] :
    a ^ 2 + (d : ℝ)⁻¹ * t ^ 2 + b ^ 2 ≤ (1 + 4 * (d : ℝ) * M ^ 2) * (a ^ 2 + b ^ 2))
    (inv_pos.mpr hK).le; rwa [← mul_assoc, inv_mul_cancel₀ hK.ne', one_mul] at hfin
private lemma norm_liftGradK_le (v : SobolevH10Vec Ω) : ‖liftGradK 𝕜 v‖ ≤ ‖v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg v)
  have h1 : ‖liftGradK 𝕜 v‖ ^ 2 = ‖sobolevGradL (sobolevH10VecInclL v)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sobolevGradL_apply, sobolevH10VecInclL_apply]; exact congrArg (· ^ 2) (norm_ofRealLpL_eq _)
  rw [h1, ← norm_sobolevH10VecInclL v, norm_sobolevH1Vec_sq_eq]
  exact le_add_of_nonneg_left (sq_nonneg _)
private lemma norm_liftValK_le (v : SobolevH10Vec Ω) : ‖liftValK 𝕜 v‖ ≤ ‖v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg v)
  have h1 : ‖liftValK 𝕜 v‖ ^ 2 = ‖sobolevH1VecValueL (sobolevH10VecInclL v)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sobolevH1VecValueL_apply, sobolevH10VecInclL_apply]
    exact congrArg (· ^ 2) (norm_ofRealLpL_eq _)
  rw [h1, ← norm_sobolevH10VecInclL v, norm_sobolevH1Vec_sq_eq]
  exact le_add_of_nonneg_right (sq_nonneg _)
private lemma complex_bogovskii_pair_props {C : ℝ} (τH : TensorHDiv 𝕜 d Ω)
    (vre vim : SobolevH10Vec Ω) (hsum : ‖vre‖ + ‖vim‖ ≤ C) :
    ⟪liftGradK 𝕜 vre + (RCLike.I : 𝕜) • liftGradK 𝕜 vim, tensorValL τH⟫_𝕜 +
      ⟪liftValK 𝕜 vre + (RCLike.I : 𝕜) • liftValK 𝕜 vim, tensorDivL τH⟫_𝕜 = 0 ∧
    ‖liftGradK 𝕜 vre + (RCLike.I : 𝕜) • liftGradK 𝕜 vim‖ ≤ C ∧
    ‖liftValK 𝕜 vre + (RCLike.I : 𝕜) • liftValK 𝕜 vim‖ ≤ C := by
  have hI_le : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by rw [RCLike.norm_I (K := 𝕜)]; split_ifs <;> norm_num
  refine ⟨by rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
    eq_neg_of_add_eq_zero_left (inner_liftGradK_add_liftValK vre τH),
    eq_neg_of_add_eq_zero_left (inner_liftGradK_add_liftValK vim τH)]; ring, ?_, ?_⟩
  · refine (norm_add_le _ _).trans (le_trans ?_ hsum); rw [norm_smul, ← one_mul ‖vim‖]
    exact add_le_add (norm_liftGradK_le vre)
      (mul_le_mul hI_le (norm_liftGradK_le vim) (norm_nonneg _) zero_le_one)
  · refine (norm_add_le _ _).trans (le_trans ?_ hsum); rw [norm_smul, ← one_mul ‖vim‖]
    exact add_le_add (norm_liftValK_le vre)
      (mul_le_mul hI_le (norm_liftValK_le vim) (norm_nonneg _) zero_le_one)
private lemma trace_sq_lin_bound_of_ibp {M : ℝ} (τH : TensorHDiv 𝕜 d Ω) (G : MatL2 𝕜 d Ω)
    (V : VecL2 𝕜 d Ω) (hibp : ⟪G, tensorValL τH⟫_𝕜 + ⟪V, tensorDivL τH⟫_𝕜 = 0)
    (htrG : matTraceL G = matTraceL (tensorValL τH))
    (hG : ‖G‖ ≤ Real.sqrt 2 * M * ‖matTraceL (tensorValL τH)‖)
    (hV : ‖V‖ ≤ Real.sqrt 2 * M * ‖matTraceL (tensorValL τH)‖) :
    (d : ℝ)⁻¹ * ‖matTraceL (tensorValL τH)‖ ^ 2 ≤ Real.sqrt 2 * M *
      ‖matTraceL (tensorValL τH)‖ * (‖matDevL (tensorValL τH)‖ + ‖tensorDivL τH‖) := by
  let T := matTraceL (tensorValL τH); let D := matDevL (tensorValL τH)
  have hdec : tensorValL τH = D + (d : 𝕜)⁻¹ • diagScalarMatL T := by
    dsimp only [D, T]; rw [matDevL_apply, sub_add_cancel]
  have hdiag_re : RCLike.re ⟪G, (d : 𝕜)⁻¹ • diagScalarMatL T⟫_𝕜 = (d : ℝ)⁻¹ * ‖T‖ ^ 2 := by
    rw [inner_smul_right, inner_diagScalarMatL_right, htrG, ← RCLike.ofReal_natCast,
      ← RCLike.ofReal_inv, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero,
      inner_self_eq_norm_sq]
  have hre0 := congrArg RCLike.re hibp; rw [hdec, inner_add_right, map_add, map_add, hdiag_re,
    RCLike.zero_re] at hre0
  have hcs1 : -RCLike.re ⟪G, D⟫_𝕜 ≤ Real.sqrt 2 * M * ‖T‖ * ‖D‖ :=
    (neg_le_abs _).trans ((RCLike.abs_re_le_norm _).trans
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hG (norm_nonneg _))))
  have hcs2 : -RCLike.re ⟪V, tensorDivL τH⟫_𝕜 ≤ Real.sqrt 2 * M * ‖T‖ * ‖tensorDivL τH‖ :=
    (neg_le_abs _).trans ((RCLike.abs_re_le_norm _).trans
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hV (norm_nonneg _))))
  linarith only [hre0, hcs1, hcs2]
private lemma projLpL_mem_l2ZeroMean (hfin : volume (SetLike.coe Ω) < ⊤) (φ : 𝕜 →L[ℝ] ℝ)
    (T : L2Ω 𝕜 Ω) (hT_int : Integrable (T : _ → 𝕜) (volume.restrict (SetLike.coe Ω)))
    (hT_zero : ∫ x in SetLike.coe Ω, (T : _ → 𝕜) x = 0) : projLpL φ T ∈ l2ZeroMeanSubmodule Ω :=
  (mem_l2ZeroMeanSubmodule_iff_of_measure_lt_top hfin _).mpr
    ((integral_congr_ae (projLpL_apply_ae φ T)).trans
      ((φ.integral_comp_comm hT_int).trans (by rw [hT_zero, map_zero])))
private lemma bogovskii_re_im_sum_le (B : l2ZeroMeanSubmodule Ω →L[ℝ] SobolevH10Vec Ω)
    {M : ℝ} (hM_pos : 0 < M) (hBM : ‖B‖ ≤ M) (T : L2Ω 𝕜 Ω) (tr_re tr_im : l2ZeroMeanSubmodule Ω)
    (hre_val : (tr_re : L2Ω ℝ Ω) = projLpL (RCLike.reCLM (K := 𝕜)) T)
    (him_val : (tr_im : L2Ω ℝ Ω) = projLpL (RCLike.imCLM (K := 𝕜)) T) :
    ‖B tr_re‖ + ‖B tr_im‖ ≤ Real.sqrt 2 * M * ‖T‖ := by
  have hsum_coe : ‖(tr_re : L2Ω ℝ Ω)‖ + ‖(tr_im : L2Ω ℝ Ω)‖ ≤ Real.sqrt 2 * ‖T‖ :=
    hre_val ▸ him_val ▸ add_le_sqrt_two_mul_of_sq_eq (norm_nonneg T) (norm_lp_sq_eq_re_add_im T)
  have hsum_T : ‖tr_re‖ + ‖tr_im‖ ≤ Real.sqrt 2 * ‖T‖ := by
    rwa [Submodule.norm_coe, Submodule.norm_coe] at hsum_coe
  have h1 : ‖B tr_re‖ ≤ M * ‖tr_re‖ :=
    (B.le_opNorm tr_re).trans (mul_le_mul_of_nonneg_right hBM (norm_nonneg tr_re))
  have h2 : ‖B tr_im‖ ≤ M * ‖tr_im‖ :=
    (B.le_opNorm tr_im).trans (mul_le_mul_of_nonneg_right hBM (norm_nonneg tr_im))
  exact ((add_le_add h1 h2).trans_eq (mul_add M _ _).symm).trans
    ((mul_le_mul_of_nonneg_left hsum_T hM_pos.le).trans_eq
      (by rw [← mul_assoc, mul_comm M (Real.sqrt 2)]))
private lemma matTraceL_complex_liftGradK (B : l2ZeroMeanSubmodule Ω →L[ℝ] SobolevH10Vec Ω)
    (hB_div : ∀ f : l2ZeroMeanSubmodule Ω, sobolevDivH10L (B f) = (f : L2Ω ℝ Ω))
    (T : L2Ω 𝕜 Ω) (tr_re tr_im : l2ZeroMeanSubmodule Ω)
    (hre_val : (tr_re : L2Ω ℝ Ω) = projLpL (RCLike.reCLM (K := 𝕜)) T)
    (him_val : (tr_im : L2Ω ℝ Ω) = projLpL (RCLike.imCLM (K := 𝕜)) T) :
    matTraceL (liftGradK 𝕜 (B tr_re) + (RCLike.I : 𝕜) • liftGradK 𝕜 (B tr_im)) = T := by
  have h1 := (matTraceL_liftGradK (B tr_re)).trans (congrArg (ofRealLpL 𝕜)
    ((hB_div tr_re).trans hre_val))
  have h2 := (matTraceL_liftGradK (B tr_im)).trans (congrArg (ofRealLpL 𝕜)
    ((hB_div tr_im).trans him_val))
  exact (matTraceL.map_add _ _).trans ((congrArg₂ (· + ·) h1
    ((matTraceL.map_smul _ _).trans (congrArg ((RCLike.I : 𝕜) • ·) h2))).trans
    (ofRealLpL_re_add_I_im T))
private lemma exists_bogovskii_for_T (hfin : volume (SetLike.coe Ω) < ⊤)
    (B : l2ZeroMeanSubmodule Ω →L[ℝ] SobolevH10Vec Ω)
    (hB_div : ∀ f : l2ZeroMeanSubmodule Ω, sobolevDivH10L (B f) = (f : L2Ω ℝ Ω))
    {M : ℝ} (hM_pos : 0 < M) (hBM : ‖B‖ ≤ M) (τH : TensorHDiv 𝕜 d Ω) (T : L2Ω 𝕜 Ω)
    (hT_int : Integrable (T : _ → 𝕜) (volume.restrict (SetLike.coe Ω)))
    (hT_zero : ∫ x in SetLike.coe Ω, (T : _ → 𝕜) x = 0) : ∃ (G : MatL2 𝕜 d Ω) (V : VecL2 𝕜 d Ω),
      ⟪G, tensorValL τH⟫_𝕜 + ⟪V, tensorDivL τH⟫_𝕜 = 0 ∧ matTraceL G = T ∧
      ‖G‖ ≤ Real.sqrt 2 * M * ‖T‖ ∧ ‖V‖ ≤ Real.sqrt 2 * M * ‖T‖ := by
  obtain ⟨hibp, hG, hV⟩ := complex_bogovskii_pair_props τH
    (B ⟨_, projLpL_mem_l2ZeroMean hfin (RCLike.reCLM (K := 𝕜)) T hT_int hT_zero⟩)
    (B ⟨_, projLpL_mem_l2ZeroMean hfin (RCLike.imCLM (K := 𝕜)) T hT_int hT_zero⟩)
    (bogovskii_re_im_sum_le B hM_pos hBM T _ _ rfl rfl)
  exact ⟨_, _, hibp, matTraceL_complex_liftGradK B hB_div T _ _ rfl rfl, hG, hV⟩
/-- **Deviatoric–divergence coercivity** on `H₀(div; Ω; 𝕜^{d×d})` on bounded Lipschitz `Ω`. -/
theorem exists_deviatoric_div_coercive (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ τ : TensorHDivZero 𝕜 d Ω, c₁ * ‖τ‖ ^ 2 ≤
      ‖matDevL (tensorValL (τ : TensorHDiv 𝕜 d Ω))‖ ^ 2 +
        ‖tensorDivL (τ : TensorHDiv 𝕜 d Ω)‖ ^ 2 := by
  have hfin : volume (SetLike.coe Ω) < ⊤ := (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top
  obtain ⟨B, hB_div, _⟩ := exists_bogovskii_boundedLipschitz hd hΩ hconn
  obtain ⟨M, hM_pos, hBM⟩ : ∃ M : ℝ, 0 < M ∧ ‖B‖ ≤ M :=
    ⟨max ‖B‖ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), le_max_left _ _⟩
  refine ⟨(1 + 4 * (d : ℝ) * M ^ 2)⁻¹, inv_pos.mpr (by positivity), fun τ ↦ ?_⟩
  obtain ⟨G, V, hibp, htrG, hG, hV⟩ := exists_bogovskii_for_T hfin B hB_div hM_pos hBM τ.1
    (matTraceL (tensorValL τ.1)) ((mem_tensorHDivZeroSubmodule_iff _).mp τ.2).1
    ((mem_tensorHDivZeroSubmodule_iff_of_measure_lt_top hfin _).mp τ.2)
  have hlin := trace_sq_lin_bound_of_ibp τ.1 G V hibp htrG hG hV
  have hnorm_eq : ‖τ‖ ^ 2 = ‖matDevL (tensorValL τ.1)‖ ^ 2 +
      (d : ℝ)⁻¹ * ‖matTraceL (tensorValL τ.1)‖ ^ 2 + ‖tensorDivL τ.1‖ ^ 2 := by
    change ‖τ.1‖ ^ 2 = _; rw [norm_tensorHDiv_sq_eq, norm_matL2_sq_eq_matDevL_add_trace hd]
  rw [hnorm_eq]; exact inv_dim_sq_coercive_bound hd hM_pos (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) hlin
/-- **Sharpness counterexample**: deviatoric–div coercivity fails on full `TensorHDiv 𝕜 d Ω`. -/
theorem not_deviatoric_div_coercive_on_full_tensorHDiv (hd : 0 < d)
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    ¬ ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ τ : TensorHDiv 𝕜 d Ω,
      c₁ * ‖τ‖ ^ 2 ≤ ‖matDevL (tensorValL τ)‖ ^ 2 + ‖tensorDivL τ‖ ^ 2 := by
  rintro ⟨c₁, hc₁, h⟩; have hle := h (constIdTensorHDivL hfin (1 : 𝕜))
  rw [matDevL_tensorValL_constIdTensorHDivL hd hfin (1 : 𝕜),
    tensorDivL_constIdTensorHDivL hfin (1 : 𝕜), norm_zero, norm_zero, zero_pow two_ne_zero,
    add_zero] at hle
  linarith only [hle, mul_pos hc₁ (sq_pos_of_pos
    (norm_pos_iff.mpr (constIdTensorHDivL_ne_zero hd hne hfin (one_ne_zero : (1 : 𝕜) ≠ 0))))]
/-- Sesquilinear divergence coupling `b(τ, v) = ⟪v, div τ⟫_𝕜` on `TensorHDivZero × VecL2`. -/
def tensorDivSesqForm : TensorHDivZero 𝕜 d Ω →L[𝕜] VecL2 𝕜 d Ω →L⋆[𝕜] 𝕜 :=
  (innerSL 𝕜 (E := VecL2 𝕜 d Ω)).flip.comp
    (tensorDivL.comp (tensorHDivZeroSubmodule 𝕜 d Ω).subtypeL)
@[simp, grind =] theorem tensorDivSesqForm_apply (τ : TensorHDivZero 𝕜 d Ω) (v : VecL2 𝕜 d Ω) :
    tensorDivSesqForm τ v = ⟪v, tensorDivL (τ : TensorHDiv 𝕜 d Ω)⟫_𝕜 := by rfl
theorem norm_tensorDivSesqForm_le_one : ‖tensorDivSesqForm (𝕜 := 𝕜) (d := d) (Ω := Ω)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun τ ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      rw [one_mul, tensorDivSesqForm_apply]; exact (norm_inner_le_norm v _).trans
        ((mul_le_mul_of_nonneg_left (norm_tensorDivL_le τ.1) (norm_nonneg v)).trans_eq
          (mul_comm ..))
private lemma exists_ball_superset_pos_diff (hd : 0 < d) (hbdd : IsBounded (SetLike.coe Ω)) :
    ∃ (B : Opens (EuclideanSpace ℝ (Fin d))) (R : ℝ), 0 < R ∧ SetLike.coe B = Metric.ball 0 R ∧
      Ω ≤ B ∧ 0 < volume (SetLike.coe B \ SetLike.coe Ω) := by
  obtain ⟨R₀, hR₀⟩ := hbdd.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  let R₁ : ℝ := max R₀ 1; let R : ℝ := R₁ + 2
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let B : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  have hΩB : Ω ≤ B := fun _ hx ↦ Metric.ball_subset_ball (by linarith [le_max_left R₀ 1]) (hR₀ hx)
  let c : EuclideanSpace ℝ (Fin d) := (R₁ + 1) • EuclideanSpace.single ⟨0, hd⟩ 1
  have hc_norm : ‖c‖ = R₁ + 1 := by
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one,
      Real.norm_of_nonneg (by linarith only [hR₁_pos])]
  have hsub_diff : Metric.ball c (1 / 2) ⊆ SetLike.coe B \ SetLike.coe Ω := fun x hx ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hx; refine ⟨?_, fun hxΩ ↦ ?_⟩
    · change x ∈ Metric.ball 0 R; rw [Metric.mem_ball, dist_zero_right]
      linarith only [hx, hc_norm, show ‖x‖ ≤ ‖x - c‖ + ‖c‖ by simpa using norm_add_le (x - c) c]
    · have hx1 := lt_of_lt_of_le (by simpa [Metric.mem_ball] using hR₀ hxΩ) (le_max_left R₀ 1)
      linarith only [hx, hc_norm, hx1,
        show ‖c‖ ≤ ‖x - c‖ + ‖x‖ by simpa [norm_sub_rev] using norm_add_le (c - x) x]
  exact ⟨B, R, by linarith only [hR₁_pos], rfl, hΩB, lt_of_lt_of_le
    (Metric.isOpen_ball.measure_pos volume ⟨c, Metric.mem_ball_self (by norm_num)⟩)
    (measure_mono hsub_diff)⟩
private lemma exists_zeroMean_extension_ball {B : Opens (EuclideanSpace ℝ (Fin d))} (hΩB : Ω ≤ B)
    (hfin_B : volume (SetLike.coe B) < ⊤) (hpos_S : 0 < volume (SetLike.coe B \ SetLike.coe Ω)) :
    ∃ K : ℝ, 0 < K ∧ ∀ f : L2Ω ℝ Ω, ∃ g : L2Ω ℝ B, (∫ x in SetLike.coe B, (g : _ → ℝ) x = 0) ∧
      (g : _ → ℝ) =ᵐ[volume.restrict (SetLike.coe Ω)] (f : _ → ℝ) ∧ ‖g‖ ≤ K * ‖f‖ := by
  have hsub : SetLike.coe Ω ⊆ SetLike.coe B := SetLike.coe_subset_coe.mpr hΩB
  have hΩm := Ω.isOpen.measurableSet; let S : Set _ := SetLike.coe B \ SetLike.coe Ω
  have hS_meas := B.isOpen.measurableSet.diff hΩm; have hS_sub : S ⊆ _ := Set.sdiff_subset
  have hfin_Ω : volume (SetLike.coe Ω) < ⊤ := lt_of_le_of_lt (measure_mono hsub) hfin_B
  have hS_lt_top : volume.restrict (SetLike.coe B) S < ⊤ := by
    rw [Measure.restrict_apply hS_meas, Set.inter_eq_left.mpr hS_sub]
    exact lt_of_le_of_lt (measure_mono hS_sub) hfin_B
  have hS_pos_r : 0 < (volume S).toReal :=
    ENNReal.toReal_pos hpos_S.ne' (lt_of_le_of_lt (measure_mono hS_sub) hfin_B).ne
  have hΩB_le : (volume : Measure _).restrict (SetLike.coe Ω) ≤ volume.restrict (SetLike.coe B) :=
    Measure.restrict_mono hsub le_rfl
  let indS : L2Ω ℝ B := indicatorConstLp 2 hS_meas hS_lt_top.ne (1 : ℝ)
  have hindS_int : ∫ x in SetLike.coe B, (indS : _ → ℝ) x = (volume S).toReal := by
    rw [integral_congr_ae indicatorConstLp_coeFn, integral_indicator hS_meas,
      Measure.restrict_restrict hS_meas, Set.inter_eq_left.mpr hS_sub, setIntegral_const,
      smul_eq_mul, mul_one, Measure.real_def]
  let K : ℝ := 1 + ‖oneConstLp (𝕜 := ℝ) hfin_Ω‖ / (volume S).toReal * ‖indS‖
  refine ⟨K, by positivity, fun f ↦ ?_⟩
  let f0 : L2Ω ℝ B := extendByZeroLpₗᵢ ℝ volume hΩm.nullMeasurableSet hsub f
  have hf0_int : ∫ x in SetLike.coe B, (f0 : _ → ℝ) x = ∫ x in SetLike.coe Ω, (f : _ → ℝ) x := by
    rw [integral_congr_ae
        (coeFn_extendByZeroLpₗᵢ (𝕜 := ℝ) (μ := volume) hΩm.nullMeasurableSet hsub f),
      integral_indicator hΩm, Measure.restrict_restrict hΩm, Set.inter_eq_left.mpr hsub]
  let α : ℝ := (∫ x in SetLike.coe Ω, (f : _ → ℝ) x) / (volume S).toReal
  refine ⟨f0 - α • indS, ?_, ?_, ?_⟩
  · rw [← inner_oneConstLp_eq_integral hfin_B (f0 - α • indS), inner_sub_right,
      real_inner_smul_right, inner_oneConstLp_eq_integral hfin_B f0,
      inner_oneConstLp_eq_integral hfin_B indS, hf0_int, hindS_int,
      div_mul_cancel₀ _ hS_pos_r.ne', sub_self]
  · filter_upwards [ae_mono hΩB_le (Lp.coeFn_sub f0 (α • indS)),
      ae_mono hΩB_le (Lp.coeFn_smul α indS),
      coeFn_extendByZeroLpₗᵢ_restrict (𝕜 := ℝ) (μ := volume) hΩm.nullMeasurableSet hsub f,
      ae_mono hΩB_le (indicatorConstLp_coeFn (p := 2) (hs := hS_meas) (hμs := hS_lt_top.ne)
        (c := (1 : ℝ))), ae_restrict_mem hΩm] with x hsub' hsm hf0x hSx hxΩ
    rw [hsub', Pi.sub_apply, hsm, Pi.smul_apply, hf0x, show (indS : _ → ℝ) x = 0 by
      rw [hSx, Set.indicator_of_notMem (fun h : x ∈ S ↦ h.2 hxΩ)], smul_zero, sub_zero]
  · have hα_le : |α| * ‖indS‖ ≤
        ‖oneConstLp (𝕜 := ℝ) hfin_Ω‖ / (volume S).toReal * ‖f‖ * ‖indS‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg indS)
      rw [abs_div, abs_of_pos hS_pos_r, ← inner_oneConstLp_eq_integral hfin_Ω f, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) hS_pos_r.le
    calc ‖f0 - α • indS‖ ≤ ‖f‖ + |α| * ‖indS‖ := (norm_sub_le f0 _).trans_eq (by
            rw [(extendByZeroLpₗᵢ ..).norm_map f, norm_smul, Real.norm_eq_abs])
      _ ≤ K * ‖f‖ := (add_le_add_right hα_le _).trans_eq (by dsimp only [K]; ring)
private lemma restrictSobolevH10Rows {B : Opens (EuclideanSpace ℝ (Fin d))} (hΩB : Ω ≤ B)
    (V : Fin d → SobolevH10Vec B) : ∃ U : PiLp 2 (fun _ : Fin d ↦ SobolevH1Vec Ω),
      (∀ i j : Fin d, U i j = W1p.restrictL hΩB (V i j).1) ∧ ‖U‖ ^ 2 ≤ ∑ i : Fin d, ‖V i‖ ^ 2 := by
  refine ⟨WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ W1p.restrictL hΩB (V i j).1,
    fun _ _ ↦ rfl, ?_⟩; rw [PiLp.norm_sq_eq_of_L2]; refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2, ← norm_sobolevH10VecInclL, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_le_sum fun j _ ↦ by
    rw [sobolevH10VecInclL_apply]
    exact pow_le_pow_left₀ (norm_nonneg _) (W1p.norm_restrictL_le hΩB (V i j).1) 2
private lemma sobolevDivL_restrictSobolevH10Row_ae {B : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩB : Ω ≤ B) {u : SobolevH1Vec Ω} {v : SobolevH10Vec B}
    (hu : ∀ j : Fin d, u j = W1p.restrictL hΩB (v j).1) : ∀ᵐ x ∂volume.restrict (SetLike.coe Ω),
      (sobolevDivL (Ω := Ω) u : _ → ℝ) x = (sobolevDivH10L (Ω := B) v : _ → ℝ) x := by
  have hΩB_le : (volume : Measure _).restrict (SetLike.coe Ω) ≤ volume.restrict (SetLike.coe B) :=
    Measure.restrict_mono (SetLike.coe_subset_coe.mpr hΩB) le_rfl
  have hpart_ae : ∀ j : Fin d, ∀ᵐ x ∂volume.restrict (SetLike.coe Ω),
      w1pPartialDerivL (Ω := Ω) j (u j) x = w1pPartialDerivL (Ω := B) j (v j).1 x := fun j ↦ by
    have hgrad_ae : W1p.gradient (u j) =ᵐ[volume.restrict (SetLike.coe Ω)]
        W1p.gradient (v j).1 := by
      rw [hu j, W1p.gradient_restrictL]
      exact Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top (by rwa [one_smul]) _
    filter_upwards [w1pPartialDerivL_apply_ae j (u j),
      ae_mono hΩB_le (w1pPartialDerivL_apply_ae j (v j).1), hgrad_ae] with x h1 h2 h3
    rw [h1, h2, h3]
  rw [sobolevDivL_apply, sobolevDivH10L_apply, sobolevDivL_apply]
  simp_rw [sobolevH10VecInclL_apply]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j ↦ w1pPartialDerivL (Ω := Ω) j (u j)),
    ae_mono hΩB_le (Lp.coeFn_fun_finsetSum Finset.univ
      (fun j ↦ w1pPartialDerivL (Ω := B) j (v j).1)), ae_all_iff.mpr hpart_ae] with x hs1 hs2 hpt
  rw [hs1, Finset.sum_congr rfl (fun j _ ↦ hpt j), ← hs2]
/-- Row-wise `H¹(Ω)` right inverse of `tensorDivL` on bounded open sets `Ω ⊆ ℝ^d` (`0 < d`):
every `q ∈ L²(Ω; ℝ^d)` is the weak divergence of `ofRowSobolevH1L U` with `‖U‖ ≤ C * ‖q‖`. -/
theorem exists_rowSobolevH1_tensorDivL_eq (hd : 0 < d)
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : VecL2 ℝ d Ω, ∃ U : PiLp 2 (fun _ : Fin d ↦ SobolevH1Vec Ω),
      tensorDivL (ofRowSobolevH1L U) = q ∧ ‖U‖ ≤ C * ‖q‖ := by
  obtain ⟨B, R, hR_pos, hBeq, hΩB, hpos_S⟩ := exists_ball_superset_pos_diff hd hbdd
  have hbdd_B : IsBounded (SetLike.coe B) := hBeq ▸ Metric.isBounded_ball
  have hstar_B : IsStarShapedWrtBall (SetLike.coe B) 0 (R / 2) := hBeq ▸ isStarShapedWrtBall_iff.mpr
    ⟨by linarith only [hR_pos], Metric.ball_subset_ball (by linarith only [hR_pos]),
      fun y hy z hz t ht ↦ convex_ball 0 R hy
        (Metric.ball_subset_ball (by linarith only [hR_pos]) hz) (sub_nonneg.mpr ht.2) ht.1
        (sub_add_cancel 1 t)⟩
  obtain ⟨B0, _, hB0_div, _⟩ := exists_bogovskii_starShaped hd hbdd_B hstar_B
  obtain ⟨K_ext, hK_ext_pos, h_ext⟩ :=
    exists_zeroMean_extension_ball hΩB hbdd_B.measure_lt_top hpos_S
  obtain ⟨mB, hmB_nn, hB0_op⟩ :
      ∃ mB : ℝ, 0 ≤ mB ∧ ∀ f : Lp ℝ 2 (volume.restrict (SetLike.coe B)), ‖B0 f‖ ≤ mB * ‖f‖ :=
    ⟨‖B0‖, norm_nonneg B0, B0.le_opNorm⟩
  obtain ⟨M0, hM0_eq⟩ : ∃ M0 : ℝ, M0 = (mB + 1) * K_ext := ⟨(mB + 1) * K_ext, rfl⟩
  have hM0_pos : 0 < M0 := hM0_eq ▸ mul_pos (by linarith only [hmB_nn]) hK_ext_pos
  refine ⟨M0, hM0_pos, fun q ↦ ?_⟩; choose g hg_int hg_ae hg_norm using fun i : Fin d ↦ h_ext (q i)
  obtain ⟨U, hU_ij, hU_sq⟩ := restrictSobolevH10Rows hΩB (fun i ↦ B0 (g i))
  refine ⟨U, PiLp.ext fun i ↦ ?_, ?_⟩
  · rw [tensorDivL_ofRowSobolevH1L]; apply Lp.ext
    filter_upwards [sobolevDivL_restrictSobolevH10Row_ae hΩB (hU_ij i), hg_ae i] with x hdiv hgx
    rw [hdiv, hB0_div (g i) (hg_int i), hgx]
  · have hrow : ∀ i : Fin d, ‖B0 (g i)‖ ≤ M0 * ‖q i‖ := fun i ↦
      ((hB0_op (g i)).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))).trans
        (by rw [hM0_eq, mul_assoc]
            exact mul_le_mul_of_nonneg_left (hg_norm i) (by linarith only [hmB_nn]))
    have hsum_le : ∑ i : Fin d, ‖B0 (g i)‖ ^ 2 ≤ ∑ i : Fin d, (M0 * ‖q i‖) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hrow i) 2
    have hq_sum : ∑ i : Fin d, (M0 * ‖q i‖) ^ 2 = (M0 * ‖q‖) ^ 2 := by
      rw [show (∑ i : Fin d, (M0 * ‖q i‖) ^ 2) = M0 ^ 2 * ∑ i : Fin d, ‖q i‖ ^ 2 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ mul_pow M0 ‖q i‖ 2,
        ← PiLp.norm_sq_eq_of_L2, ← mul_pow]
    exact le_of_sq_le_sq (hU_sq.trans (hsum_le.trans_eq hq_sum))
      (mul_nonneg hM0_pos.le (norm_nonneg q))
private lemma exists_tensorHDivZero_div_eq_real (hd : 0 < d) (hne : (SetLike.coe Ω).Nonempty)
    (hbdd : IsBounded (SetLike.coe Ω)) : ∃ C : ℝ, 0 < C ∧ ∀ q : VecL2 ℝ d Ω,
      ∃ τ : TensorHDivZero ℝ d Ω, tensorDivL (τ : TensorHDiv ℝ d Ω) = q ∧ ‖τ‖ ≤ C * ‖q‖ := by
  have hpos_Ω := Ω.isOpen.measure_pos volume hne; have hfin_Ω := hbdd.measure_lt_top (μ := volume)
  obtain ⟨M0, hM0_pos, hU_ex⟩ := exists_rowSobolevH1_tensorDivL_eq (Ω := Ω) hd hbdd
  refine ⟨Real.sqrt (1 + (d : ℝ)) * M0, mul_pos (Real.sqrt_pos.mpr (by positivity)) hM0_pos,
    fun q ↦ ?_⟩; obtain ⟨U, hU_div, hU_norm⟩ := hU_ex q
  refine ⟨tensorHDivZeroProjL hd hpos_Ω hfin_Ω (ofRowSobolevH1L U), ?_, ?_⟩
  · rw [tensorDivL_tensorHDivZeroProjL, hU_div]
  · rw [← Submodule.norm_coe]
    exact (norm_coe_tensorHDivZeroProjL_le hd hpos_Ω hfin_Ω (ofRowSobolevH1L U)).trans
      (((norm_ofRowSobolevH1_le U).trans (mul_le_mul_of_nonneg_left hU_norm
        (Real.sqrt_nonneg _))).trans_eq (mul_assoc _ M0 ‖q‖).symm)
/-- **Continuous sesquilinear LBB stability** of `tensorDivSesqForm` on nonempty bounded `Ω`. -/
theorem satisfiesSesqLBB_tensorDivSesqForm (hd : 0 < d)
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ γ : ℝ, (tensorDivSesqForm (𝕜 := 𝕜) (d := d) (Ω := Ω)).SatisfiesSesqLBB γ := by
  have hfin : volume (SetLike.coe Ω) < ⊤ := hbdd.measure_lt_top
  obtain ⟨C, hC_pos, hreal⟩ := exists_tensorHDivZero_div_eq_real hd hne hbdd
  let γ : ℝ := (Real.sqrt 2 * C)⁻¹
  have hγ_pos : 0 < γ := inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr two_pos) hC_pos)
  refine ⟨γ, ContinuousLinearMap.satisfiesSesqLBB_of_exists_rightInverse hγ_pos
    (D := fun τ : TensorHDivZero 𝕜 d Ω ↦ tensorDivL τ.1) (fun _ _ ↦ rfl) fun q ↦ ?_⟩
  let qre : VecL2 ℝ d Ω := WithLp.toLp 2 fun i ↦ projLpL (RCLike.reCLM (K := 𝕜)) (q i)
  let qim : VecL2 ℝ d Ω := WithLp.toLp 2 fun i ↦ projLpL (RCLike.imCLM (K := 𝕜)) (q i)
  obtain ⟨τre, hdiv_re, hnorm_re⟩ := hreal qre; obtain ⟨τim, hdiv_im, hnorm_im⟩ := hreal qim
  let τK : TensorHDiv 𝕜 d Ω :=
    ofRealTensorHDivL 𝕜 τre.1 + (RCLike.I : 𝕜) • ofRealTensorHDivL 𝕜 τim.1
  have hmem_ofReal : ∀ σ : TensorHDivZero ℝ d Ω,
      ofRealTensorHDivL 𝕜 σ.1 ∈ tensorHDivZeroSubmodule 𝕜 d Ω := fun σ ↦ by
    rw [mem_tensorHDivZeroSubmodule_iff_of_measure_lt_top hfin]
    let f : L2Ω ℝ Ω := matTraceL (tensorValL σ.1)
    have htr : matTraceL (tensorValL (ofRealTensorHDivL 𝕜 σ.1)) = ofRealLpL 𝕜 f := by
      dsimp only [f]; rw [matTraceL_apply, matTraceL_apply, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ tensorValL_ofRealTensorHDivL σ.1 i i
    rw [htr]; exact (integral_congr_ae ((RCLike.ofRealCLM (K := 𝕜)).coeFn_compLpL f)).trans
      (((RCLike.ofRealCLM (K := 𝕜)).integral_comp_comm
        ((mem_tensorHDivZeroSubmodule_iff _).mp σ.2).1).trans (by
        rw [(mem_tensorHDivZeroSubmodule_iff_of_measure_lt_top hfin _).mp σ.2, map_zero]))
  have hτK_mem : τK ∈ tensorHDivZeroSubmodule 𝕜 d Ω :=
    Submodule.add_mem _ (hmem_ofReal τre) (Submodule.smul_mem _ _ (hmem_ofReal τim))
  refine ⟨⟨τK, hτK_mem⟩, PiLp.ext fun i ↦ ?_, ?_⟩
  · change tensorDivL τK i = q i; dsimp only [τK]
    rw [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, tensorDivL_ofRealTensorHDivL,
      tensorDivL_ofRealTensorHDivL, hdiv_re, hdiv_im]; exact ofRealLpL_re_add_I_im (q i)
  · have hq_sq : ‖q‖ ^ 2 = ‖qre‖ ^ 2 + ‖qim‖ ^ 2 := by
      simp only [PiLp.norm_sq_eq_of_L2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ norm_lp_sq_eq_re_add_im (q i)
    have hI_le : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by rw [RCLike.norm_I (K := 𝕜)]; split_ifs <;> norm_num
    have hτK_norm : ‖τK‖ ≤ ‖τre‖ + ‖τim‖ := (norm_add_le _ _).trans (by
      rw [norm_smul, show ‖ofRealTensorHDivL 𝕜 τre.1‖ = ‖τre‖ from norm_ofRealTensorHDiv_eq 𝕜 τre.1,
        show ‖ofRealTensorHDivL 𝕜 τim.1‖ = ‖τim‖ from norm_ofRealTensorHDiv_eq 𝕜 τim.1]
      exact add_le_add_right
        ((mul_le_mul_of_nonneg_right hI_le (norm_nonneg _)).trans_eq (one_mul _)) _)
    have hsum_q := add_le_sqrt_two_mul_of_sq_eq (norm_nonneg q) hq_sq
    have hτ_le : ‖(⟨τK, hτK_mem⟩ : TensorHDivZero 𝕜 d Ω)‖ ≤ Real.sqrt 2 * C * ‖q‖ :=
      hτK_norm.trans ((add_le_add hnorm_re hnorm_im).trans
        ((le_of_eq (by ring : C * ‖qre‖ + C * ‖qim‖ = C * (‖qre‖ + ‖qim‖))).trans
          ((mul_le_mul_of_nonneg_left hsum_q hC_pos.le).trans_eq (by ring))))
    have hmul := mul_le_mul_of_nonneg_left hτ_le hγ_pos.le
    rwa [← mul_assoc, inv_mul_cancel₀ (mul_pos (Real.sqrt_pos.mpr two_pos) hC_pos).ne',
      one_mul] at hmul
end CoercivityAndLBB
/-! ### 4. Real-Order Slobodeckij–Sobolev Scale `H^r(Ω)` -/
section SlobodeckijPrivate
variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
private def normedGagliardoEnergy2 (Ω : Opens (EuclideanSpace ℝ (Fin d))) {F : Type*}
    [NormedAddCommGroup F] (θ : ℝ) (u : EuclideanSpace ℝ (Fin d) → F) : ℝ≥0∞ :=
  ∫⁻ x in SetLike.coe Ω, ∫⁻ y in SetLike.coe Ω,
    ‖u x - u y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((d : ℝ) + 2 * θ) ∂volume ∂volume
private lemma normedGagliardoEnergy2_eq_gagliardoEnergy (θ : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    normedGagliardoEnergy2 Ω θ u = gagliardoEnergy 2 θ Ω u := by
  simp [normedGagliardoEnergy2, gagliardoEnergy_def]
private lemma normedGagliardoEnergy2_eq_zero_of_ae_zero {F : Type*} [NormedAddCommGroup F] (θ : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → F} (hu : u =ᵐ[volume.restrict (SetLike.coe Ω)] 0) :
    normedGagliardoEnergy2 Ω θ u = 0 := by
  unfold normedGagliardoEnergy2; refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [hu] with x hx; refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [hu] with y hy; rw [hx, hy, Pi.zero_apply, Pi.zero_apply, sub_self, eNorm_zero,
    ENNReal.zero_rpow_of_pos two_pos, ENNReal.zero_div]
private def wkpHighestGagliardoEnergy : (m : ℕ) → ℝ → Wkp volume Ω 2 m → ℝ≥0∞
  | 0, θ, w => normedGagliardoEnergy2 Ω θ (Wkp.value 0 w)
  | k + 1, θ, w => normedGagliardoEnergy2 Ω θ (Wkp.iteratedGradient k w)
private def wkpCast {m n : ℕ} (h : m = n) (w : Wkp volume Ω 2 m) : Wkp volume Ω 2 n := h ▸ w
private lemma value_wkpCast {m n : ℕ} (h : m = n) (w : Wkp volume Ω 2 m) :
    Wkp.value n (wkpCast h w) = Wkp.value m w := by subst h; rfl
private lemma norm_wkpCast {m n : ℕ} (h : m = n) (w : Wkp volume Ω 2 m) :
    ‖wkpCast h w‖ = ‖w‖ := by subst h; rfl
private lemma wkpHighestGagliardoEnergy_wkpCast {m n : ℕ} (h : m = n) (θ : ℝ)
    (w : Wkp volume Ω 2 m) :
    wkpHighestGagliardoEnergy n θ (wkpCast h w) = wkpHighestGagliardoEnergy m θ w := by subst h; rfl
private abbrev MemRealSobolevHs (r : ℝ) (f : L2Ω ℝ Ω) : Prop :=
  ∃ w : Wkp volume Ω 2 ⌊r⌋₊, Wkp.value ⌊r⌋₊ w = f ∧
    (0 < r - (⌊r⌋₊ : ℝ) → wkpHighestGagliardoEnergy ⌊r⌋₊ (r - (⌊r⌋₊ : ℝ)) w ≠ ⊤)
private def realSobolevHsNormSq (r : ℝ) (f : L2Ω ℝ Ω) : ℝ := by
  classical exact if h : MemRealSobolevHs r f then ‖h.choose‖ ^ 2 + if 0 < r - (⌊r⌋₊ : ℝ) then
    (wkpHighestGagliardoEnergy ⌊r⌋₊ (r - (⌊r⌋₊ : ℝ)) h.choose).toReal else 0 else 0
private lemma realSobolevHsNormSq_nonneg (r : ℝ) (f : L2Ω ℝ Ω) : 0 ≤ realSobolevHsNormSq r f := by
  classical unfold realSobolevHsNormSq; split_ifs <;> positivity
private lemma realSobolevHsNormSq_eq_of_wkp {r : ℝ} {f : L2Ω ℝ Ω} {w : Wkp volume Ω 2 ⌊r⌋₊}
    (hw : Wkp.value ⌊r⌋₊ w = f)
    (hfrac : 0 < r - (⌊r⌋₊ : ℝ) → wkpHighestGagliardoEnergy ⌊r⌋₊ (r - (⌊r⌋₊ : ℝ)) w ≠ ⊤) :
    realSobolevHsNormSq r f = ‖w‖ ^ 2 + if 0 < r - (⌊r⌋₊ : ℝ) then
      (wkpHighestGagliardoEnergy ⌊r⌋₊ (r - (⌊r⌋₊ : ℝ)) w).toReal else 0 := by
  have hmem : MemRealSobolevHs r f := ⟨w, hw, hfrac⟩
  simp only [realSobolevHsNormSq, hmem, ↓reduceDIte,
    show hmem.choose = w from Wkp.ext ⌊r⌋₊ (hmem.choose_spec.1.trans hw.symm)]
private lemma wkpHighestGagliardoEnergy_zero (m : ℕ) (θ : ℝ) :
    wkpHighestGagliardoEnergy m θ (0 : Wkp volume Ω 2 m) = 0 := by
  cases m <;> refine normedGagliardoEnergy2_eq_zero_of_ae_zero θ ?_
  · rw [← Wkp.valueL_apply, map_zero]; exact Lp.coeFn_zero ℝ 2 _
  · rw [← Wkp.iteratedGradientL_apply, map_zero]; exact Lp.coeFn_zero _ 2 _
private lemma wkp_value_zero_elem (m : ℕ) : Wkp.value m (0 : Wkp volume Ω 2 m) = 0 := by
  rw [← Wkp.valueL_apply]; exact map_zero _
private lemma reLpL_real_id (f : L2Ω ℝ Ω) : projLpL (Ω := Ω) (RCLike.reCLM (K := ℝ)) f = f := by
  apply Lp.ext; filter_upwards [projLpL_apply_ae (RCLike.reCLM (K := ℝ)) f] with x hx; exact hx
private lemma imLpL_real_zero (f : L2Ω ℝ Ω) : projLpL (Ω := Ω) (RCLike.imCLM (K := ℝ)) f = 0 := by
  apply Lp.ext; filter_upwards [projLpL_apply_ae (RCLike.imCLM (K := ℝ)) f,
    Lp.coeFn_zero ℝ 2 _] with x hx hz; rw [hx, hz]; rfl
private lemma memRealSobolevHs_zero_fun (r : ℝ) : MemRealSobolevHs (Ω := Ω) r 0 :=
  ⟨0, wkp_value_zero_elem ⌊r⌋₊, fun _ ↦ by rw [wkpHighestGagliardoEnergy_zero]; simp⟩
private lemma realSobolevHsNormSq_zero_fun (r : ℝ) : realSobolevHsNormSq (Ω := Ω) r 0 = 0 := by
  rw [realSobolevHsNormSq_eq_of_wkp (w := 0) (wkp_value_zero_elem ⌊r⌋₊)
    (fun _ ↦ by rw [wkpHighestGagliardoEnergy_zero]; simp), norm_zero, zero_pow two_ne_zero,
    zero_add, wkpHighestGagliardoEnergy_zero, ENNReal.toReal_zero]; simp
private lemma memRealSobolevHs_zero_order (f : L2Ω ℝ Ω) : MemRealSobolevHs 0 f :=
  ⟨wkpCast Nat.floor_zero.symm f, (value_wkpCast _ _).trans (Wkp.value_zero _), by simp⟩
private lemma wkpHighestGagliardoEnergy_of_lt_one {r : ℝ} (hr1 : r < 1) {u : L2Ω ℝ Ω}
    {w : Wkp volume Ω 2 ⌊r⌋₊} (hw : Wkp.value ⌊r⌋₊ w = u) :
    wkpHighestGagliardoEnergy ⌊r⌋₊ (r - (⌊r⌋₊ : ℝ)) w = gagliardoEnergy 2 r (SetLike.coe Ω) u := by
  have h0 : ⌊r⌋₊ = 0 := Nat.floor_eq_zero.mpr hr1
  rw [show r - (⌊r⌋₊ : ℝ) = r by simp [h0], ← wkpHighestGagliardoEnergy_wkpCast h0 r w]
  exact (congrArg (normedGagliardoEnergy2 Ω r ∘ (↑))
    ((value_wkpCast h0 w).trans hw)).trans (normedGagliardoEnergy2_eq_gagliardoEnergy r _)
private lemma exists_w1p_of_memRealSobolevHs_one_add {s : ℝ} (hs : 0 ≤ s) {f : L2Ω ℝ Ω}
    (hf : MemRealSobolevHs (1 + s) f) :
    ∃ w : W1p volume Ω 2, W1p.value w = f ∧ ‖w‖ ^ 2 ≤ realSobolevHsNormSq (1 + s) f := by
  have hm1 : 1 ≤ ⌊1 + s⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith)
  obtain ⟨w_m, hw_val, hw_frac⟩ := hf; refine ⟨wkpCastLEL (Ω := Ω) hm1 w_m,
    by simpa [Wkp.value_one] using (value_wkpCastLEL (Ω := Ω) hm1 w_m).trans hw_val, ?_⟩
  rw [realSobolevHsNormSq_eq_of_wkp hw_val hw_frac]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_wkpCastLEL_le hm1 w_m) 2).trans
    (le_add_of_nonneg_right (by split_ifs <;> positivity))
end SlobodeckijPrivate
section SlobodeckijScale
variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
/-- Real-order Slobodeckij–Sobolev membership `u ∈ H^r(Ω; 𝕜)` via `⌊r⌋₊` and Gagliardo energy. -/
def MemSobolevHs (Ω : Opens (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (u : Lp 𝕜 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) : Prop :=
  MemRealSobolevHs r (projLpL (RCLike.reCLM (K := 𝕜)) u) ∧
    MemRealSobolevHs r (projLpL (RCLike.imCLM (K := 𝕜)) u)
/-- Real-order Slobodeckij–Sobolev norm `‖u‖_{H^r(Ω)}` on `Lp 𝕜 2 (volume.restrict Ω)`. -/
def sobolevHsNorm (Ω : Opens (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (u : Lp 𝕜 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) : ℝ :=
  Real.sqrt (realSobolevHsNormSq r (projLpL (RCLike.reCLM (K := 𝕜)) u) +
    realSobolevHsNormSq r (projLpL (RCLike.imCLM (K := 𝕜)) u))
/-- Componentwise real-order Sobolev membership `u ∈ H^r(Ω; 𝕜^d)` on `VecL2 𝕜 d Ω`. -/
def MemVecSobolevHs (Ω : Opens (EuclideanSpace ℝ (Fin d))) (r : ℝ) (u : VecL2 𝕜 d Ω) : Prop :=
  ∀ i : Fin d, MemSobolevHs Ω r (u i)
/-- Componentwise `ℓ²` real-order Sobolev norm `‖u‖_{H^r(Ω; 𝕜^d)}` on `VecL2 𝕜 d Ω`. -/
def vecSobolevHsNorm (Ω : Opens (EuclideanSpace ℝ (Fin d))) (r : ℝ) (u : VecL2 𝕜 d Ω) : ℝ :=
  Real.sqrt (∑ i : Fin d, sobolevHsNorm Ω r (u i) ^ 2)
/-- Entrywise real-order Sobolev membership `τ ∈ H^r(Ω; 𝕜^{d×d})` on `MatL2 𝕜 d Ω`. -/
def MemMatSobolevHs (Ω : Opens (EuclideanSpace ℝ (Fin d))) (r : ℝ) (τ : MatL2 𝕜 d Ω) : Prop :=
  ∀ i j : Fin d, MemSobolevHs Ω r (τ i j)
/-- Entrywise Frobenius `ℓ²` real-order Sobolev norm `‖τ‖_{H^r(Ω; 𝕜^{d×d})}` on `MatL2 𝕜 d Ω`. -/
def matSobolevHsNorm (Ω : Opens (EuclideanSpace ℝ (Fin d))) (r : ℝ) (τ : MatL2 𝕜 d Ω) : ℝ :=
  Real.sqrt (∑ i : Fin d, ∑ j : Fin d, sobolevHsNorm Ω r (τ i j) ^ 2)
theorem sobolevHsNorm_nonneg (Ω : Opens (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (u : Lp 𝕜 2 (volume.restrict (SetLike.coe Ω))) : 0 ≤ sobolevHsNorm Ω r u := Real.sqrt_nonneg _
theorem vecSobolevHsNorm_nonneg (Ω : Opens (EuclideanSpace ℝ (Fin d))) (r : ℝ) (u : VecL2 𝕜 d Ω) :
    0 ≤ vecSobolevHsNorm Ω r u := Real.sqrt_nonneg _
theorem matSobolevHsNorm_nonneg (Ω : Opens (EuclideanSpace ℝ (Fin d))) (r : ℝ) (τ : MatL2 𝕜 d Ω) :
    0 ≤ matSobolevHsNorm Ω r τ := Real.sqrt_nonneg _
@[simp, grind =] theorem memVecSobolevHs_iff (Ω : Opens (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (u : VecL2 𝕜 d Ω) : MemVecSobolevHs Ω r u ↔ ∀ i : Fin d, MemSobolevHs Ω r (u i) := Iff.rfl
@[simp, grind =] theorem memMatSobolevHs_iff (Ω : Opens (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (τ : MatL2 𝕜 d Ω) : MemMatSobolevHs Ω r τ ↔ ∀ i j : Fin d, MemSobolevHs Ω r (τ i j) := Iff.rfl
theorem vecSobolevHsNorm_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (r : ℝ) (u : VecL2 𝕜 d Ω) :
    vecSobolevHsNorm Ω r u = Real.sqrt (∑ i : Fin d, sobolevHsNorm Ω r (u i) ^ 2) := by rfl
theorem matSobolevHsNorm_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (r : ℝ) (τ : MatL2 𝕜 d Ω) :
    matSobolevHsNorm Ω r τ = Real.sqrt (∑ i, ∑ j, sobolevHsNorm Ω r (τ i j) ^ 2) := by rfl
theorem memSobolevHs_iff_re_im (Ω : Opens (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (u : Lp 𝕜 2 (volume.restrict (SetLike.coe Ω))) : MemSobolevHs Ω r u ↔
      MemSobolevHs Ω r ((RCLike.reCLM (K := 𝕜)).compLpL 2 _ u) ∧
      MemSobolevHs Ω r ((RCLike.imCLM (K := 𝕜)).compLpL 2 _ u) := by
  simp only [MemSobolevHs, reLpL_real_id, imLpL_real_zero]
  exact ⟨fun ⟨hre, him⟩ ↦ ⟨⟨hre, memRealSobolevHs_zero_fun r⟩, ⟨him, memRealSobolevHs_zero_fun r⟩⟩,
    fun ⟨⟨hre, _⟩, ⟨him, _⟩⟩ ↦ ⟨hre, him⟩⟩
theorem sobolevHsNorm_sq_eq_re_add_im (Ω : Opens (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (u : Lp 𝕜 2 (volume.restrict (SetLike.coe Ω))) : sobolevHsNorm Ω r u ^ 2 =
      sobolevHsNorm Ω r ((RCLike.reCLM (K := 𝕜)).compLpL 2 _ u) ^ 2 +
      sobolevHsNorm Ω r ((RCLike.imCLM (K := 𝕜)).compLpL 2 _ u) ^ 2 := by
  simp only [sobolevHsNorm, reLpL_real_id, imLpL_real_zero, realSobolevHsNormSq_zero_fun, add_zero]
  rw [Real.sq_sqrt (add_nonneg (realSobolevHsNormSq_nonneg _ _) (realSobolevHsNormSq_nonneg _ _)),
    Real.sq_sqrt (realSobolevHsNormSq_nonneg _ _), Real.sq_sqrt (realSobolevHsNormSq_nonneg _ _)]
  rfl
@[simp] theorem memSobolevHs_zero (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : Lp 𝕜 2 (volume.restrict (SetLike.coe Ω))) : MemSobolevHs Ω 0 u ↔ True :=
  iff_true_intro ⟨memRealSobolevHs_zero_order _, memRealSobolevHs_zero_order _⟩
@[simp] theorem sobolevHsNorm_zero (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : Lp 𝕜 2 (volume.restrict (SetLike.coe Ω))) : sobolevHsNorm Ω 0 u = ‖u‖ := by
  have hpart : ∀ f : L2Ω ℝ Ω, realSobolevHsNormSq 0 f = ‖f‖ ^ 2 := fun f ↦ by
    rw [realSobolevHsNormSq_eq_of_wkp (w := wkpCast Nat.floor_zero.symm f)
      ((value_wkpCast _ _).trans (Wkp.value_zero _)) (by simp), norm_wkpCast]; simp
  rw [sobolevHsNorm, hpart, hpart, ← norm_lp_sq_eq_re_add_im, Real.sqrt_sq (norm_nonneg u)]
theorem memSobolevHs_one_iff (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : Lp ℝ 2 (volume.restrict (SetLike.coe Ω))) :
    MemSobolevHs Ω 1 u ↔ ∃ w : W1p volume Ω 2, W1p.value w = u := by
  have h1 : ⌊(1 : ℝ)⌋₊ = 1 := Nat.floor_one; rw [MemSobolevHs, reLpL_real_id, imLpL_real_zero]
  exact ⟨fun ⟨⟨w, hw, _⟩, _⟩ ↦ ⟨wkpCast h1 w, by rw [← Wkp.value_one, value_wkpCast, hw]⟩,
    fun ⟨w, hw⟩ ↦ ⟨⟨wkpCast h1.symm (w : Wkp volume Ω 2 1),
      (value_wkpCast h1.symm _).trans ((Wkp.value_one w).trans hw), by simp⟩,
      memRealSobolevHs_zero_fun 1⟩⟩
theorem sobolevHsNorm_one_value (Ω : Opens (EuclideanSpace ℝ (Fin d))) (w : W1p volume Ω 2) :
    sobolevHsNorm Ω 1 (W1p.value w) = ‖w‖ := by
  let w' : Wkp volume Ω 2 1 := w; rw [sobolevHsNorm, reLpL_real_id, imLpL_real_zero,
    realSobolevHsNormSq_zero_fun, add_zero, realSobolevHsNormSq_eq_of_wkp
      (w := wkpCast Nat.floor_one.symm w') ((value_wkpCast _ w').trans (Wkp.value_one w))
      (by simp), norm_wkpCast, ite_eq_right_iff.mpr (by simp), add_zero,
    Real.sqrt_sq (norm_nonneg w')]; rfl
theorem memVecSobolevHs_one_iff (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u : VecL2 ℝ d Ω) :
    MemVecSobolevHs Ω 1 u ↔ ∃ w : SobolevH1Vec Ω, sobolevH1VecValueL w = u := by
  rw [memVecSobolevHs_iff]; refine ⟨fun h ↦ ?_, fun ⟨w, hw⟩ i ↦ (memSobolevHs_one_iff Ω (u i)).mpr
    ⟨w i, by rw [← hw, sobolevH1VecValueL_apply]⟩⟩
  choose w hw using fun i : Fin d ↦ (memSobolevHs_one_iff Ω (u i)).mp (h i)
  exact ⟨WithLp.toLp 2 w, PiLp.ext fun i ↦ by rw [sobolevH1VecValueL_apply]; exact hw i⟩
theorem vecSobolevHsNorm_one_sobolevH1VecValueL (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (w : SobolevH1Vec Ω) : vecSobolevHsNorm Ω 1 (sobolevH1VecValueL w) = ‖w‖ := by
  have hsum : (∑ i : Fin d, sobolevHsNorm Ω 1 (sobolevH1VecValueL w i) ^ 2) = ‖w‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [sobolevH1VecValueL_apply, sobolevHsNorm_one_value]
  rw [vecSobolevHsNorm, hsum, Real.sqrt_sq (norm_nonneg w)]
theorem memSobolevHs_iff_memWsp (Ω : Opens (EuclideanSpace ℝ (Fin d))) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (u : Lp ℝ 2 (volume.restrict (SetLike.coe Ω))) :
    MemSobolevHs Ω r u ↔ MemWsp 2 r (SetLike.coe Ω) (u : _ → ℝ) := by
  have h0 : ⌊r⌋₊ = 0 := Nat.floor_eq_zero.mpr hr1; have hθ : r - (⌊r⌋₊ : ℝ) = r := by simp [h0]
  rw [MemSobolevHs, reLpL_real_id, imLpL_real_zero, memWsp_iff]
  refine ⟨fun ⟨⟨w, hw, hg⟩, _⟩ ↦ ⟨by simpa using Lp.memLp u,
      wkpHighestGagliardoEnergy_of_lt_one hr1 hw ▸ hg (by rwa [hθ])⟩,
    fun ⟨_, hg⟩ ↦ ⟨⟨wkpCast h0.symm u, (value_wkpCast h0.symm u).trans (Wkp.value_zero u),
      fun _ ↦ by rwa [wkpHighestGagliardoEnergy_of_lt_one hr1
        ((value_wkpCast h0.symm u).trans (Wkp.value_zero u))]⟩, memRealSobolevHs_zero_fun r⟩⟩
theorem sobolevHsNorm_eq_wspNorm (Ω : Opens (EuclideanSpace ℝ (Fin d))) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) {u : Lp ℝ 2 (volume.restrict (SetLike.coe Ω))} (hu : MemSobolevHs Ω r u) :
    sobolevHsNorm Ω r u = wspNorm 2 r (SetLike.coe Ω) (u : _ → ℝ) := by
  have h0 : ⌊r⌋₊ = 0 := Nat.floor_eq_zero.mpr hr1; have hθ : r - (⌊r⌋₊ : ℝ) = r := by simp [h0]
  have huWsp := (memSobolevHs_iff_memWsp Ω hr0 hr1 u).mp hu
  have hval := (value_wkpCast h0.symm u).trans (Wkp.value_zero u)
  have hge := wkpHighestGagliardoEnergy_of_lt_one hr1 hval
  have hsq : realSobolevHsNormSq r u = ‖u‖ ^ 2 + (gagliardoEnergy 2 r Ω u).toReal := by
    rw [realSobolevHsNormSq_eq_of_wkp hval (fun _ ↦ hge ▸ huWsp.gagliardoEnergy_ne_top),
      norm_wkpCast, ite_eq_left_iff.mpr (fun h ↦ absurd (by rwa [hθ]) h), hge]
  have hlp : (∫⁻ x in SetLike.coe Ω, ‖(u : _ → ℝ) x‖ₑ ^ (2 : ℝ) ∂volume) = .ofReal (‖u‖ ^ 2) := by
    rw [norm_lp_sq_eq_integral_norm_sq u, ofReal_integral_eq_lintegral_ofReal
      (Lp.memLp u).norm.integrable_sq (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun x ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) two_pos.le, Real.rpow_two]
  rw [sobolevHsNorm, reLpL_real_id, imLpL_real_zero, realSobolevHsNormSq_zero_fun, add_zero, hsq,
    wspNorm_def, Real.sqrt_eq_rpow, ENNReal.toReal_add (hlp ▸ ENNReal.ofReal_ne_top)
      huWsp.gagliardoEnergy_ne_top, hlp, ENNReal.toReal_ofReal (sq_nonneg _)]
/-- Shifted-order embedding `H^{1+s}(Ω; ℝ^d) ↪ H¹(Ω; ℝ^d)` (`0 ≤ s`). -/
theorem exists_sobolevH1Vec_of_memVecSobolevHs_one_add (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {s : ℝ} (hs : 0 ≤ s) {u : VecL2 ℝ d Ω} (hu : MemVecSobolevHs Ω (1 + s) u) :
    ∃ w : SobolevH1Vec Ω, sobolevH1VecValueL w = u ∧ ‖w‖ ≤ vecSobolevHsNorm Ω (1 + s) u := by
  choose w hw hnw using fun i : Fin d ↦ exists_w1p_of_memRealSobolevHs_one_add hs
    (by simpa [MemSobolevHs, reLpL_real_id] using (hu i).1)
  refine ⟨WithLp.toLp 2 w, PiLp.ext fun i ↦ by rw [sobolevH1VecValueL_apply]; exact hw i, ?_⟩
  rw [vecSobolevHsNorm]; refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Finset.sum_le_sum fun i _ ↦ (hnw i).trans_eq (by
    rw [sobolevHsNorm, reLpL_real_id, imLpL_real_zero, realSobolevHsNormSq_zero_fun, add_zero,
      Real.sq_sqrt (realSobolevHsNormSq_nonneg _ _)])
/-- Shifted-order embedding `H^{1+s}(Ω; 𝕜^d) ↪ H¹(Ω; ℝ^d) ⊕₂ H¹(Ω; ℝ^d)` (`0 ≤ s`). -/
theorem exists_sobolevH1Vec_pair_of_memVecSobolevHs_one_add (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {s : ℝ} (hs : 0 ≤ s) {u : VecL2 𝕜 d Ω} (hu : MemVecSobolevHs Ω (1 + s) u) :
    ∃ (w_re w_im : SobolevH1Vec Ω), (∀ i : Fin d,
        (RCLike.ofRealCLM (K := 𝕜)).compLpL 2 _ (W1p.value (w_re i)) +
          (RCLike.I : 𝕜) • (RCLike.ofRealCLM (K := 𝕜)).compLpL 2 _ (W1p.value (w_im i)) = u i) ∧
      ‖w_re‖ ^ 2 + ‖w_im‖ ^ 2 ≤ vecSobolevHsNorm Ω (1 + s) u ^ 2 := by
  choose wr hwr hnr using fun i ↦ exists_w1p_of_memRealSobolevHs_one_add hs (hu i).1
  choose wi hwi hni using fun i ↦ exists_w1p_of_memRealSobolevHs_one_add hs (hu i).2
  refine ⟨WithLp.toLp 2 wr, WithLp.toLp 2 wi, fun i ↦ by
    change ofRealLpL 𝕜 (W1p.value (wr i)) + (RCLike.I : 𝕜) • ofRealLpL 𝕜 (W1p.value (wi i)) = u i
    rw [hwr i, hwi i]; exact ofRealLpL_re_add_I_im (u i), ?_⟩
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, ← Finset.sum_add_distrib, vecSobolevHsNorm,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Finset.sum_le_sum fun i _ ↦ (add_le_add (hnr i) (hni i)).trans_eq (by
    rw [sobolevHsNorm, Real.sq_sqrt (add_nonneg (realSobolevHsNormSq_nonneg _ _)
      (realSobolevHsNormSq_nonneg _ _))])
/-- Extraction of the `W^{⌊r⌋₊,2}` representative and top-order Gagliardo energy bound. -/
theorem exists_wkp_of_memSobolevHs (Ω : Opens (EuclideanSpace ℝ (Fin d))) {r : ℝ}
    {u : Lp ℝ 2 (volume.restrict (SetLike.coe Ω))} (hu : MemSobolevHs Ω r u) :
    ∃ w : Wkp volume Ω 2 ⌊r⌋₊, Wkp.value ⌊r⌋₊ w = u ∧ ‖w‖ ^ 2 ≤ sobolevHsNorm Ω r u ^ 2 ∧
      ∀ (j : ℕ) (hj : ⌊r⌋₊ = j + 1), 0 < r - (⌊r⌋₊ : ℝ) →
        (∫⁻ x in Ω, ∫⁻ y in Ω, ‖(Wkp.iteratedGradient j (hj ▸ w) : _ → _) x -
            (Wkp.iteratedGradient j (hj ▸ w) : _ → _) y‖ₑ ^ (2 : ℝ) /
            ‖x - y‖ₑ ^ ((d : ℝ) + 2 * (r - (⌊r⌋₊ : ℝ))) ∂volume ∂volume) ≤
        ENNReal.ofReal (sobolevHsNorm Ω r u ^ 2) := by
  obtain ⟨⟨w, hw, hfrac⟩, _⟩ := by simpa [MemSobolevHs, reLpL_real_id] using hu
  have hsq : sobolevHsNorm Ω r u ^ 2 = ‖w‖ ^ 2 + if 0 < r - (⌊r⌋₊ : ℝ) then
      (wkpHighestGagliardoEnergy ⌊r⌋₊ (r - (⌊r⌋₊ : ℝ)) w).toReal else 0 := by
    rw [sobolevHsNorm, reLpL_real_id, imLpL_real_zero, realSobolevHsNormSq_zero_fun, add_zero,
      Real.sq_sqrt (realSobolevHsNormSq_nonneg _ _), realSobolevHsNormSq_eq_of_wkp hw hfrac]
  refine ⟨w, hw, hsq ▸ le_add_of_nonneg_right (by split_ifs <;> positivity), fun j hj hθ ↦ ?_⟩
  change wkpHighestGagliardoEnergy (j + 1) (r - (⌊r⌋₊ : ℝ)) (wkpCast hj w) ≤ _
  rw [wkpHighestGagliardoEnergy_wkpCast hj, ← ENNReal.ofReal_toReal (hfrac hθ)]
  exact ENNReal.ofReal_le_ofReal (by simp [hsq, hθ])
end SlobodeckijScale
end FiniteElement
