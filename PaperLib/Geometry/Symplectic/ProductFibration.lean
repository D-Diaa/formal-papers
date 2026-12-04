module

public import PaperLib.Geometry.SymplecticFloer.ComplexCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Symplectic.Complex.Line
public import TauCeti.Geometry.Symplectic.Liouville.Radial

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Geometry.Manifold.ContMDiffMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Product-Type Lefschetz Fibrations, Horizontal Monodromy, and the Fubini–Study Ball

This module develops the symplectic and complex-differential geometry of the standard product-type
Lefschetz/Auroux fibration $\pi_m \colon \mathbb{C}^n \to \mathbb{C}$,
$\pi_m(z_1, \dots, z_n) = \prod_{i=1}^n z_i$, on `EuclideanSpace ℂ (Fin n)`:

1. **Standard complex Euclidean symplectic form & radial primitive**:
   `TauCeti.stdComplexEuclideanSymplecticForm` packages $\omega_0(u, v) = \mathrm{Im}\langle u, v
   \rangle = \mathrm{Re}\langle i u, v \rangle = \sum_j \omega_{\mathbb{C}}(u_j, v_j)$, bridging
   `TauCeti.realInnerC`, `TauCeti.stdComplexSymplecticForm`, and
   `TauCeti.SymplecticForm.radialPrimitive`.
2. **Product map, Fréchet differential & critical loci**: `TauCeti.productFibration` is smooth
   (`ContDiff ℂ ⊤` and `ContDiff ℝ ⊤`), with explicit complex Fréchet derivative
   $d\pi_m(z)(v) = \sum_{k=1}^n v_k \prod_{j \neq k} z_j$. Its critical locus
   `TauCeti.productCriticalLocus` consists for $n \ge 1$ of points with at least two vanishing
   coordinates (empty for $n = 1$) and is contained in the critical level
   `TauCeti.productCriticalLevel` ($\pi_m(z) = 0$).
3. **Vertical and symplectic-horizontal splitting**: away from `productCriticalLevel`, the
   vertical subspace `TauCeti.productVerticalSubspace` ($\ker d\pi_m(z)$) and the real
   two-dimensional horizontal subspace `TauCeti.productHorizontalSubspace` spanned by
   `TauCeti.productHorizontalVec` ($(\overline{z}_i)^{-1} = z_i / \|z_i\|^2$) and $i$ times it are
   symplectically and Euclidean orthogonal, form a complementary direct-sum splitting (`IsCompl`),
   and admit the explicit horizontal lift `TauCeti.productHorizontalLift`.
4. **Symplectic $T^{n-1}$-torus action, equinorm fiber & horizontal monodromy**: the subgroup
   `TauCeti.unitaryProductOneSubgroup` ($\{\zeta \in (S^1)^n \mid \prod_i \zeta_i = 1\}$) acts
   isometrically on $\mathbb{C}^n$, preserving coordinate norms, $\omega_0$, the radial primitive
   $\lambda_0$, and $\pi_m$. It preserves and acts transitively on the equinorm fiber
   `TauCeti.equinormFiber`. Along the horizontal monodromy curve `TauCeti.monodromyCurve`,
   $\gamma(\theta) = e^{i\theta/n} \cdot z_0$, one has $\pi_m(\gamma(\theta)) = e^{i\theta} w$,
   $\gamma'(\theta)$ is horizontal with
   $d\pi_m(\gamma(\theta))(\gamma'(\theta)) = i\pi_m(\gamma(\theta))$,
   and $\gamma(2\pi) = e^{2\pi i / n} \cdot z_0$.
5. **Fubini–Study open unit ball equivalence**: `TauCeti.fubiniStudyBallRescale` and
   `TauCeti.fubiniStudyBallRescaleInv` give a smooth diffeomorphism $B(0, 1) \leftrightarrow
   \mathbb{C}^n$ satisfying $\pi_m(\phi_{\mathrm{FS}}(z)) = (1 - \|z\|^2)^{-n/2} \pi_m(z)$ and the
   exact Kähler-primitive pullback identity $\lambda_{\mathrm{FS}}(\phi_{\mathrm{FS}}(z))
   (d\phi_{\mathrm{FS}}(z)(v)) = \lambda_0(z)(v)$.

## Main declarations

- `TauCeti.stdComplexEuclideanSymplecticForm`, `TauCeti.stdComplexEuclideanSymplecticForm_apply`,
  `TauCeti.radialPrimitive_stdComplexEuclideanSymplecticForm_apply`
- `TauCeti.productFibration`, `TauCeti.contDiff_productFibration`,
  `TauCeti.hasFDerivAt_productFibration`, `TauCeti.fderiv_productFibration_apply`,
  `TauCeti.productCriticalLocus`, `TauCeti.mem_productCriticalLocus_iff_exists_ne_zero`,
  `TauCeti.productCriticalLevel`
- `TauCeti.productVerticalSubspace`, `TauCeti.productHorizontalVec`,
  `TauCeti.productHorizontalSubspace`, `TauCeti.productHorizontalLift`,
  `TauCeti.realInnerC_I_smul_productHorizontalVec_eq_zero`,
  `TauCeti.isCompl_productVerticalSubspace_productHorizontalSubspace`
- `TauCeti.unitaryProductOneSubgroup`, `TauCeti.equinormFiber`,
  `TauCeti.equinormFiber_smul_mem`, `TauCeti.exists_mem_unitaryProductOneSubgroup_smul_eq`,
  `TauCeti.monodromyCurve`, `TauCeti.deriv_monodromyCurve_mem_productHorizontalSubspace`
- `TauCeti.fubiniStudyBallRescale`, `TauCeti.fubiniStudyBallRescaleInv`,
  `TauCeti.fubiniStudyPrimitive`, `TauCeti.productFibration_fubiniStudyBallRescale`,
  `TauCeti.fubiniStudyPrimitive_pullback_fubiniStudyBallRescale`
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ContDiff InnerProductSpace Manifold

namespace TauCeti

/-! ### 1. Standard Complex Euclidean Symplectic Form and Radial Primitive -/

section ComplexEuclideanSymplectic

/-- The standard symplectic form $\omega_0(u, v) = \mathrm{Re}\langle i u, v \rangle =
\mathrm{Im}\langle u, v \rangle = \sum_j \omega_{\mathbb{C}}(u_j, v_j)$ on
`EuclideanSpace ℂ (Fin n)`. -/
def stdComplexEuclideanSymplecticForm (n : ℕ) : SymplecticForm (EuclideanSpace ℂ (Fin n)) where
  toBilinForm :=
    LinearMap.mk₂ ℝ (fun u v ↦ realInnerC (Complex.I • u) v)
      (fun u₁ u₂ v ↦ by simp [smul_add])
      (fun a u v ↦ by
        have h : Complex.I • (a • u) = a • (Complex.I • u) := smul_comm Complex.I a u
        simp [h])
      (fun u v₁ v₂ ↦ by simp)
      (fun a u v ↦ by simp)
  isAlt u := realInnerC_I_smul_self u
  nondegenerate := by
    have halt : (LinearMap.mk₂ ℝ (fun u v : EuclideanSpace ℂ (Fin n) ↦
        realInnerC (Complex.I • u) v)
        (fun u₁ u₂ v ↦ by simp [smul_add])
        (fun a u v ↦ by
          have h : Complex.I • (a • u) = a • (Complex.I • u) := smul_comm Complex.I a u
          simp [h])
        (fun u v₁ v₂ ↦ by simp)
        (fun a u v ↦ by simp)).IsAlt := fun u ↦ realInnerC_I_smul_self u
    refine halt.isRefl.nondegenerate_iff_separatingLeft.mpr fun u hu ↦ ?_
    have h0 : realInnerC (Complex.I • u) (Complex.I • u) = 0 := hu (Complex.I • u)
    rw [realInnerC_self, norm_smul, Complex.norm_I, one_mul, sq_eq_zero_iff, norm_eq_zero] at h0
    exact h0

/-- Defining evaluation of `stdComplexEuclideanSymplecticForm` via `realInnerC`. -/
@[simp, grind =]
theorem stdComplexEuclideanSymplecticForm_apply {n : ℕ}
    (u v : EuclideanSpace ℂ (Fin n)) :
    stdComplexEuclideanSymplecticForm n u v = realInnerC (Complex.I • u) v :=
  rfl

private lemma realInnerC_eq_re_inner {n : ℕ} (u v : EuclideanSpace ℂ (Fin n)) :
    realInnerC u v = (inner ℂ u v).re := by
  rw [realInnerC_eq_sum, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.star_apply, RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Compatibility with `inner ℂ`:
$\omega_0(u, v) = \mathrm{Im}\langle u, v \rangle_{\mathbb{C}}$. -/
theorem stdComplexEuclideanSymplecticForm_eq_im_inner {n : ℕ}
    (u v : EuclideanSpace ℂ (Fin n)) :
    stdComplexEuclideanSymplecticForm n u v = (inner ℂ u v).im := by
  rw [stdComplexEuclideanSymplecticForm_apply, realInnerC_eq_sum,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [PiLp.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Pi.star_apply, RCLike.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Coordinatewise decomposition of `stdComplexEuclideanSymplecticForm` in terms of
`TauCeti.stdComplexSymplecticForm`. -/
theorem stdComplexEuclideanSymplecticForm_eq_sum_stdComplexSymplecticForm {n : ℕ}
    (u v : EuclideanSpace ℂ (Fin n)) :
    stdComplexEuclideanSymplecticForm n u v =
      ∑ j : Fin n, stdComplexSymplecticForm (u j) (v j) := by
  rw [stdComplexEuclideanSymplecticForm_apply, realInnerC_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [PiLp.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, stdComplexSymplecticForm_apply]
  ring

/-- Relation between `realInnerC` and `stdComplexEuclideanSymplecticForm` upon multiplying the
second argument by `I`: $\omega_0(u, i v) = \langle u, v \rangle_{\mathbb{R}}$. -/
theorem stdComplexEuclideanSymplecticForm_I_smul_right {n : ℕ}
    (u v : EuclideanSpace ℂ (Fin n)) :
    stdComplexEuclideanSymplecticForm n u (Complex.I • v) = realInnerC u v := by
  rw [stdComplexEuclideanSymplecticForm_eq_im_inner, inner_smul_right, Complex.mul_im,
    Complex.I_re, Complex.I_im, realInnerC_eq_re_inner]
  ring

/-- Evaluation of the radial primitive $\lambda_0$ of `stdComplexEuclideanSymplecticForm n`. -/
@[simp]
theorem radialPrimitive_stdComplexEuclideanSymplecticForm_apply {n : ℕ}
    (z v : EuclideanSpace ℂ (Fin n)) :
    (stdComplexEuclideanSymplecticForm n).radialPrimitive.1 z ![v] =
      2⁻¹ * realInnerC (Complex.I • z) v :=
  (SymplecticForm.radialPrimitive_apply (stdComplexEuclideanSymplecticForm n) z v).trans
    (congrArg (2⁻¹ * ·) (stdComplexEuclideanSymplecticForm_apply z v))

end ComplexEuclideanSymplectic

/-! ### 2. Product Fibration, Fréchet Derivative, and Critical Loci -/

section ProductFibrationAndCritical

/-- The product-type Lefschetz/Auroux fibration $\pi_m \colon \mathbb{C}^n \to \mathbb{C}$,
$\pi_m(z_1, \dots, z_n) = \prod_{i=1}^n z_i$. -/
def productFibration (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ∏ i : Fin n, z i

/-- Definitional formula for `productFibration`. -/
theorem productFibration_def (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    productFibration n z = ∏ i : Fin n, z i :=
  rfl

@[simp, grind =]
theorem productFibration_smul {n : ℕ} (c : ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    productFibration n (c • z) = c ^ n * productFibration n z := by
  simp [productFibration, Finset.prod_mul_distrib]

@[simp]
theorem productFibration_real_smul {n : ℕ} (r : ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    productFibration n (r • z) = (r : ℂ) ^ n * productFibration n z := by
  rw [← Complex.coe_smul, productFibration_smul]

@[simp]
theorem productFibration_zero {n : ℕ} (hn : 1 ≤ n) :
    productFibration n 0 = 0 := by
  rw [productFibration]
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩) (by simp)

@[simp]
theorem productFibration_fin_zero (z : EuclideanSpace ℂ (Fin 0)) :
    productFibration 0 z = 1 := by
  simp [productFibration]

@[simp]
theorem productFibration_fin_one (z : EuclideanSpace ℂ (Fin 1)) :
    productFibration 1 z = z 0 := by
  simp [productFibration]

@[simp]
theorem productFibration_fin_two (z : EuclideanSpace ℂ (Fin 2)) :
    productFibration 2 z = z 0 * z 1 := by
  simp [productFibration, Fin.prod_univ_two]

/-- Coordinate projection on `EuclideanSpace ℂ (Fin n)` as a `ℂ`-continuous linear map. -/
def productCoordCLM (n : ℕ) (i : Fin n) : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i).comp
    (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).toContinuousLinearEquiv.toContinuousLinearMap

@[simp]
theorem productCoordCLM_apply {n : ℕ} (i : Fin n) (z : EuclideanSpace ℂ (Fin n)) :
    productCoordCLM n i z = z i :=
  rfl

/-- `productFibration n` is $C^\infty$ complex-smooth on `EuclideanSpace ℂ (Fin n)`. -/
theorem contDiff_productFibration {n : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℂ k (productFibration n) := by
  have h : productFibration n = fun z ↦ ∏ i ∈ Finset.univ, productCoordCLM n i z := by
    ext z
    rfl
  rw [h]
  exact contDiff_prod fun i _ ↦ (productCoordCLM n i).contDiff

/-- `productFibration n` is $C^\infty$ real-smooth on `EuclideanSpace ℂ (Fin n)`. -/
theorem contDiff_real_productFibration {n : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (productFibration n) :=
  contDiff_productFibration.restrict_scalars ℝ

/-- `productFibration n` is everywhere complex-differentiable. -/
theorem differentiable_productFibration (n : ℕ) :
    Differentiable ℂ (productFibration n) :=
  (contDiff_productFibration (k := ⊤)).differentiable (by simp)

/-- `productFibration n` is everywhere real-differentiable. -/
theorem differentiable_real_productFibration (n : ℕ) :
    Differentiable ℝ (productFibration n) :=
  (differentiable_productFibration n).restrictScalars ℝ

/-- Explicit complex Fréchet derivative of `productFibration n` at `z`:
$d\pi_m(z)(v) = \sum_{k=1}^n v_k \prod_{j \neq k} z_j$. -/
theorem hasFDerivAt_productFibration (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    HasFDerivAt (productFibration n)
      (∑ k : Fin n, (∏ j ∈ Finset.univ.erase k, z j) • productCoordCLM n k) z := by
  change HasFDerivAt (fun w ↦ ∏ k ∈ Finset.univ, productCoordCLM n k w) _ z
  exact HasFDerivAt.finsetProd fun k _ ↦ (productCoordCLM n k).hasFDerivAt

/-- Evaluation of the complex Fréchet derivative `fderiv ℂ (productFibration n) z v`. -/
@[simp, grind =]
theorem fderiv_productFibration_apply (n : ℕ) (z v : EuclideanSpace ℂ (Fin n)) :
    fderiv ℂ (productFibration n) z v =
      ∑ k : Fin n, v k * ∏ j ∈ Finset.univ.erase k, z j := by
  rw [(hasFDerivAt_productFibration n z).fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, productCoordCLM_apply, smul_eq_mul, mul_comm]

/-- Evaluation of the real Fréchet derivative `fderiv ℝ (productFibration n) z v`. -/
@[simp]
theorem fderiv_real_productFibration_apply (n : ℕ) (z v : EuclideanSpace ℂ (Fin n)) :
    fderiv ℝ (productFibration n) z v =
      ∑ k : Fin n, v k * ∏ j ∈ Finset.univ.erase k, z j := by
  have hr : fderiv ℝ (productFibration n) z =
      (fderiv ℂ (productFibration n) z).restrictScalars ℝ :=
    (differentiable_productFibration n z).fderiv_restrictScalars ℝ
  rw [hr]
  exact fderiv_productFibration_apply n z v

/-- Away from the zero level $\pi_m(z) = 0$, the complex derivative factors as
$d\pi_m(z)(v) = \pi_m(z) \sum_{k=1}^n v_k / z_k$. -/
theorem fderiv_productFibration_apply_of_ne_zero {n : ℕ} {z : EuclideanSpace ℂ (Fin n)}
    (hz : productFibration n z ≠ 0) (v : EuclideanSpace ℂ (Fin n)) :
    fderiv ℂ (productFibration n) z v =
      productFibration n z * ∑ k : Fin n, v k / z k := by
  have hcoord : ∀ j : Fin n, z j ≠ 0 := by
    intro j hj
    exact hz (Finset.prod_eq_zero (Finset.mem_univ j) hj)
  rw [fderiv_productFibration_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmul : z k * ∏ j ∈ Finset.univ.erase k, z j = productFibration n z :=
    Finset.mul_prod_erase Finset.univ z (Finset.mem_univ k)
  have hk : z k ≠ 0 := hcoord k
  calc
    v k * ∏ j ∈ Finset.univ.erase k, z j
        = v k * (productFibration n z / z k) := by
          rw [← hmul, mul_div_cancel_left₀ _ hk]
    _ = productFibration n z * (v k / z k) := by ring

/-- The critical locus $\mathrm{Crit}(\pi_m) = \{z \in \mathbb{C}^n \mid d\pi_m(z) = 0\}$. -/
def productCriticalLocus (n : ℕ) : Set (EuclideanSpace ℂ (Fin n)) :=
  {z | fderiv ℂ (productFibration n) z = 0}

/-- Membership characterization for `productCriticalLocus`. -/
theorem mem_productCriticalLocus_iff (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    z ∈ productCriticalLocus n ↔ fderiv ℂ (productFibration n) z = 0 :=
  Iff.rfl

/-- Coordinate-product characterization of `productCriticalLocus`. -/
theorem mem_productCriticalLocus_iff_forall_prod_erase_eq_zero (n : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) :
    z ∈ productCriticalLocus n ↔ ∀ k : Fin n, ∏ j ∈ Finset.univ.erase k, z j = 0 := by
  rw [mem_productCriticalLocus_iff]
  constructor
  · intro h k
    have hk := congrArg (fun L : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ ↦
      L (EuclideanSpace.single k (1 : ℂ))) h
    rw [fderiv_productFibration_apply, zero_apply] at hk
    have hsingle : ∀ i : Fin n,
        (EuclideanSpace.single k (1 : ℂ) : EuclideanSpace ℂ (Fin n)) i =
          if i = k then 1 else 0 := fun i ↦ by
      simp [PiLp.single_apply]
    simp only [hsingle, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hk
    exact hk
  · intro h
    ext v
    simp [fderiv_productFibration_apply, h]

/-- For $n \ge 1$, the critical locus of $\pi_m$ consists precisely of points with at least two
vanishing coordinates. -/
theorem mem_productCriticalLocus_iff_exists_ne_zero {n : ℕ} (hn : 1 ≤ n)
    (z : EuclideanSpace ℂ (Fin n)) :
    z ∈ productCriticalLocus n ↔ ∃ i j : Fin n, i ≠ j ∧ z i = 0 ∧ z j = 0 := by
  rw [mem_productCriticalLocus_iff_forall_prod_erase_eq_zero]
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp (h ⟨0, hn⟩)
    obtain ⟨j, hj_mem, hj⟩ := Finset.prod_eq_zero_iff.mp (h i)
    exact ⟨i, j, (Finset.mem_erase.mp hj_mem).1.symm, hi, hj⟩
  · rintro ⟨i, j, hij, hi, hj⟩ k
    by_cases hki : k = i
    · subst hki
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩) hj
    · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hki, Finset.mem_univ i⟩) hi

/-- When $n = 1$, $\pi_m(z) = z_0$ has no critical points. -/
@[simp]
theorem productCriticalLocus_fin_one :
    productCriticalLocus 1 = ∅ := by
  ext z
  simp [mem_productCriticalLocus_iff_exists_ne_zero (le_refl 1)]

/-- The critical level $\pi_m^{-1}(0) = \{z \in \mathbb{C}^n \mid \pi_m(z) = 0\}$. -/
def productCriticalLevel (n : ℕ) : Set (EuclideanSpace ℂ (Fin n)) :=
  {z | productFibration n z = 0}

/-- Membership characterization for `productCriticalLevel`. -/
theorem mem_productCriticalLevel_iff (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    z ∈ productCriticalLevel n ↔ productFibration n z = 0 :=
  Iff.rfl

/-- Coordinate characterization of `productCriticalLevel`. -/
theorem mem_productCriticalLevel_iff_exists_eq_zero (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    z ∈ productCriticalLevel n ↔ ∃ i : Fin n, z i = 0 := by
  rw [mem_productCriticalLevel_iff, productFibration, Finset.prod_eq_zero_iff]
  simp

/-- For $n \ge 1$, the critical locus is contained in the critical level $\pi_m^{-1}(0)$. -/
theorem productCriticalLocus_subset_productCriticalLevel {n : ℕ} (hn : 1 ≤ n) :
    productCriticalLocus n ⊆ productCriticalLevel n := by
  intro z hz
  obtain ⟨i, _, _, hi, _⟩ := (mem_productCriticalLocus_iff_exists_ne_zero hn z).mp hz
  exact (mem_productCriticalLevel_iff_exists_eq_zero n z).mpr ⟨i, hi⟩

/-- For $n = 0$, the critical level $\pi_m^{-1}(0)$ is empty. -/
@[simp]
theorem productCriticalLevel_fin_zero :
    productCriticalLevel 0 = ∅ := by
  ext z
  simp [mem_productCriticalLevel_iff]

end ProductFibrationAndCritical

/-! ### 3. Vertical and Symplectic-Horizontal Splitting Away from the Critical Level -/

section VerticalAndHorizontalSplitting

/-- The vertical tangent subspace $V_z = \ker(d\pi_m(z)) \le \mathbb{C}^n$ viewed as a real
subspace. -/
def productVerticalSubspace (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    Submodule ℝ (EuclideanSpace ℂ (Fin n)) :=
  LinearMap.ker (fderiv ℝ (productFibration n) z).toLinearMap

/-- Membership characterization of `productVerticalSubspace` via `fderiv ℝ`. -/
@[simp, grind =]
theorem mem_productVerticalSubspace_iff {n : ℕ} (z v : EuclideanSpace ℂ (Fin n)) :
    v ∈ productVerticalSubspace n z ↔ fderiv ℝ (productFibration n) z v = 0 :=
  Iff.rfl

/-- Membership characterization of `productVerticalSubspace` via `fderiv ℂ`. -/
theorem mem_productVerticalSubspace_iff_fderiv_complex {n : ℕ}
    (z v : EuclideanSpace ℂ (Fin n)) :
    v ∈ productVerticalSubspace n z ↔ fderiv ℂ (productFibration n) z v = 0 := by
  simp [productVerticalSubspace]

/-- Away from `productCriticalLevel`, $v \in V_z$ iff $\sum_k v_k / z_k = 0$. -/
theorem mem_productVerticalSubspace_iff_sum_div {n : ℕ} {z : EuclideanSpace ℂ (Fin n)}
    (hz : productFibration n z ≠ 0) (v : EuclideanSpace ℂ (Fin n)) :
    v ∈ productVerticalSubspace n z ↔ ∑ k : Fin n, v k / z k = 0 := by
  rw [mem_productVerticalSubspace_iff_fderiv_complex,
    fderiv_productFibration_apply_of_ne_zero hz v, mul_eq_zero, or_iff_right hz]

/-- `productVerticalSubspace` is invariant under multiplication by `Complex.I`. -/
theorem I_smul_mem_productVerticalSubspace {n : ℕ} {z v : EuclideanSpace ℂ (Fin n)}
    (hv : v ∈ productVerticalSubspace n z) :
    Complex.I • v ∈ productVerticalSubspace n z := by
  rw [mem_productVerticalSubspace_iff_fderiv_complex] at hv ⊢
  rw [map_smul, hv, smul_zero]

/-- The fundamental horizontal vector $h(z) \in \mathbb{C}^n$ with coordinates
$h(z)_i = (\overline{z}_i)^{-1} = z_i / |z_i|^2$ (totalized to $0$ when $z_i = 0$). -/
def productHorizontalVec (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ (star (z i))⁻¹

/-- Coordinate formula for `productHorizontalVec`. -/
@[simp, grind =]
theorem productHorizontalVec_apply {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    productHorizontalVec n z i = (star (z i))⁻¹ :=
  rfl

/-- Equivalent coordinate formula $h(z)_i = z_i / \|z_i\|^2$. -/
theorem productHorizontalVec_apply_eq_div_norm_sq {n : ℕ}
    (z : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    productHorizontalVec n z i = z i / ((‖z i‖ ^ 2 : ℝ) : ℂ) := by
  rw [productHorizontalVec_apply]
  by_cases hi : z i = 0
  · simp [hi]
  · have hns : star (z i) * z i = ((‖z i‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
    calc
      (star (z i))⁻¹ = z i / (star (z i) * z i) := by
        rw [div_mul_cancel_right₀ hi]
      _ = z i / ((‖z i‖ ^ 2 : ℝ) : ℂ) := by rw [hns]

/-- The real two-dimensional horizontal subspace
$H_z = \mathrm{span}_{\mathbb{R}}\{h(z), i h(z)\}$. -/
def productHorizontalSubspace (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    Submodule ℝ (EuclideanSpace ℂ (Fin n)) :=
  Submodule.span ℝ {productHorizontalVec n z, Complex.I • productHorizontalVec n z}

/-- Definitional characterization of `productHorizontalSubspace`. -/
theorem productHorizontalSubspace_def (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    productHorizontalSubspace n z =
      Submodule.span ℝ {productHorizontalVec n z, Complex.I • productHorizontalVec n z} :=
  rfl

private lemma complex_smul_decomp {n : ℕ} (c : ℂ) (u : EuclideanSpace ℂ (Fin n)) :
    c • u = c.re • u + c.im • (Complex.I • u) := by
  rw [← Complex.coe_smul c.re, ← Complex.coe_smul c.im, smul_smul, ← add_smul,
    Complex.re_add_im]

/-- Every complex scalar multiple of `productHorizontalVec n z` lies in
`productHorizontalSubspace n z`. -/
theorem smul_productHorizontalVec_mem_productHorizontalSubspace {n : ℕ}
    (z : EuclideanSpace ℂ (Fin n)) (c : ℂ) :
    c • productHorizontalVec n z ∈ productHorizontalSubspace n z := by
  rw [complex_smul_decomp c (productHorizontalVec n z), productHorizontalSubspace]
  refine Submodule.add_mem _ (Submodule.smul_mem _ c.re ?_) (Submodule.smul_mem _ c.im ?_)
  · exact Submodule.subset_span (by simp)
  · exact Submodule.subset_span (by simp)

/-- Every element of `productHorizontalSubspace n z` is a complex scalar multiple of
`productHorizontalVec n z`. -/
theorem mem_productHorizontalSubspace_iff {n : ℕ} (z u : EuclideanSpace ℂ (Fin n)) :
    u ∈ productHorizontalSubspace n z ↔ ∃ c : ℂ, u = c • productHorizontalVec n z := by
  constructor
  · intro hu
    rw [productHorizontalSubspace, Submodule.mem_span_pair] at hu
    obtain ⟨a, b, rfl⟩ := hu
    refine ⟨(a : ℂ) + (b : ℂ) * Complex.I, ?_⟩
    rw [add_smul, ← Complex.coe_smul a, ← Complex.coe_smul b, smul_smul,
      mul_comm (b : ℂ) Complex.I]
  · rintro ⟨c, rfl⟩
    exact smul_productHorizontalVec_mem_productHorizontalSubspace z c

/-- Away from `productCriticalLevel`, the complex inner product with `productHorizontalVec n z`
recovers the normalized derivative:
$d\pi_m(z)(v) = \pi_m(z) \langle h(z), v \rangle_{\mathbb{C}}$. -/
theorem fderiv_productFibration_eq_mul_inner {n : ℕ} {z : EuclideanSpace ℂ (Fin n)}
    (hz : productFibration n z ≠ 0) (v : EuclideanSpace ℂ (Fin n)) :
    fderiv ℂ (productFibration n) z v =
      productFibration n z * inner ℂ (productHorizontalVec n z) v := by
  rw [fderiv_productFibration_apply_of_ne_zero hz v, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.star_apply, productHorizontalVec_apply, star_inv₀, star_star, div_eq_mul_inv,
    mul_comm]

/-- Away from `productCriticalLevel`, `productHorizontalVec n z` is nonzero whenever $n \ge 1$. -/
theorem productHorizontalVec_ne_zero {n : ℕ} (hn : 1 ≤ n) {z : EuclideanSpace ℂ (Fin n)}
    (hz : productFibration n z ≠ 0) :
    productHorizontalVec n z ≠ 0 := by
  intro h0
  have hcoord : z ⟨0, hn⟩ ≠ 0 := fun h ↦
    hz (Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩) h)
  have h0' := congrArg (fun u : EuclideanSpace ℂ (Fin n) ↦ u ⟨0, hn⟩) h0
  simp only [productHorizontalVec_apply, PiLp.zero_apply, inv_eq_zero, star_eq_zero] at h0'
  exact hcoord h0'

/-- Complex-derivative formula on `productHorizontalVec n z` away from `productCriticalLevel`. -/
theorem fderiv_productFibration_productHorizontalVec {n : ℕ} {z : EuclideanSpace ℂ (Fin n)}
    (hz : productFibration n z ≠ 0) :
    fderiv ℂ (productFibration n) z (productHorizontalVec n z) =
      productFibration n z * ((‖productHorizontalVec n z‖ ^ 2 : ℝ) : ℂ) := by
  rw [fderiv_productFibration_eq_mul_inner hz, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- Away from `productCriticalLevel`, `productHorizontalVec n z` is Euclidean-orthogonal to
`productVerticalSubspace n z`. -/
theorem realInnerC_productHorizontalVec_eq_zero {n : ℕ} {z : EuclideanSpace ℂ (Fin n)}
    (hz : productFibration n z ≠ 0) {v : EuclideanSpace ℂ (Fin n)}
    (hv : v ∈ productVerticalSubspace n z) :
    realInnerC (productHorizontalVec n z) v = 0 := by
  have hfd : fderiv ℂ (productFibration n) z v = 0 :=
    (mem_productVerticalSubspace_iff_fderiv_complex z v).mp hv
  rw [fderiv_productFibration_eq_mul_inner hz v, mul_eq_zero] at hfd
  have hinn : inner ℂ (productHorizontalVec n z) v = 0 := hfd.resolve_left hz
  rw [realInnerC_eq_re_inner, hinn, Complex.zero_re]

/-- Away from `productCriticalLevel`, `productHorizontalVec n z` is symplectically orthogonal
(`realInnerC (Complex.I • h(z)) v = 0`) to every vertical vector
`v ∈ productVerticalSubspace n z`. -/
theorem realInnerC_I_smul_productHorizontalVec_eq_zero {n : ℕ} {z : EuclideanSpace ℂ (Fin n)}
    (hz : productFibration n z ≠ 0) {v : EuclideanSpace ℂ (Fin n)}
    (hv : v ∈ productVerticalSubspace n z) :
    realInnerC (Complex.I • productHorizontalVec n z) v = 0 := by
  have hfd : fderiv ℂ (productFibration n) z v = 0 :=
    (mem_productVerticalSubspace_iff_fderiv_complex z v).mp hv
  rw [fderiv_productFibration_eq_mul_inner hz v, mul_eq_zero] at hfd
  have hinn : inner ℂ (productHorizontalVec n z) v = 0 := hfd.resolve_left hz
  rw [← stdComplexEuclideanSymplecticForm_apply, stdComplexEuclideanSymplecticForm_eq_im_inner,
    hinn, Complex.zero_im]

/-- Away from `productCriticalLevel`, `Complex.I • productHorizontalVec n z` is also symplectically
orthogonal to every vertical vector `v ∈ productVerticalSubspace n z`. -/
theorem realInnerC_I_smul_I_productHorizontalVec_eq_zero {n : ℕ} {z : EuclideanSpace ℂ (Fin n)}
    (hz : productFibration n z ≠ 0) {v : EuclideanSpace ℂ (Fin n)}
    (hv : v ∈ productVerticalSubspace n z) :
    realInnerC (Complex.I • (Complex.I • productHorizontalVec n z)) v = 0 := by
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, realInnerC_neg_left,
    realInnerC_productHorizontalVec_eq_zero hz hv, neg_zero]

/-- Away from `productCriticalLevel`, the entire horizontal subspace `productHorizontalSubspace n z`
is symplectically orthogonal to `productVerticalSubspace n z`. -/
theorem stdComplexEuclideanSymplecticForm_eq_zero_of_mem_horizontal_of_mem_vertical {n : ℕ}
    {z : EuclideanSpace ℂ (Fin n)} (hz : productFibration n z ≠ 0)
    {u v : EuclideanSpace ℂ (Fin n)} (hu : u ∈ productHorizontalSubspace n z)
    (hv : v ∈ productVerticalSubspace n z) :
    stdComplexEuclideanSymplecticForm n u v = 0 := by
  obtain ⟨c, rfl⟩ := (mem_productHorizontalSubspace_iff z u).mp hu
  rw [stdComplexEuclideanSymplecticForm_apply, smul_smul,
    complex_smul_decomp (Complex.I * c) (productHorizontalVec n z),
    realInnerC_add_left, realInnerC_real_smul_left, realInnerC_real_smul_left,
    realInnerC_productHorizontalVec_eq_zero hz hv,
    realInnerC_I_smul_productHorizontalVec_eq_zero hz hv]
  ring

/-- The explicit symplectic-horizontal lift of a base tangent vector `w : ℂ` at `z`:
$\mathrm{lift}_z(w) = \frac{w}{\pi_m(z) \|h(z)\|^2} h(z)$. -/
def productHorizontalLift (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) (w : ℂ) :
    EuclideanSpace ℂ (Fin n) :=
  (w / (productFibration n z * ((‖productHorizontalVec n z‖ ^ 2 : ℝ) : ℂ))) •
    productHorizontalVec n z

/-- Definitional formula for `productHorizontalLift`. -/
theorem productHorizontalLift_def (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) (w : ℂ) :
    productHorizontalLift n z w =
      (w / (productFibration n z * ((‖productHorizontalVec n z‖ ^ 2 : ℝ) : ℂ))) •
        productHorizontalVec n z :=
  rfl

/-- `productHorizontalLift n z w` always lies in `productHorizontalSubspace n z`. -/
theorem productHorizontalLift_mem_productHorizontalSubspace (n : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) (w : ℂ) :
    productHorizontalLift n z w ∈ productHorizontalSubspace n z :=
  smul_productHorizontalVec_mem_productHorizontalSubspace z _

/-- For $n \ge 1$ and $z$ away from `productCriticalLevel`, `productHorizontalLift n z w` maps
under $d\pi_m(z)$ to `w`. -/
theorem fderiv_real_productFibration_productHorizontalLift {n : ℕ} (hn : 1 ≤ n)
    {z : EuclideanSpace ℂ (Fin n)} (hz : productFibration n z ≠ 0) (w : ℂ) :
    fderiv ℝ (productFibration n) z (productHorizontalLift n z w) = w := by
  have hr : fderiv ℝ (productFibration n) z =
      (fderiv ℂ (productFibration n) z).restrictScalars ℝ :=
    (differentiable_productFibration n z).fderiv_restrictScalars ℝ
  rw [hr]
  change fderiv ℂ (productFibration n) z (productHorizontalLift n z w) = w
  rw [productHorizontalLift, map_smul, smul_eq_mul,
    fderiv_productFibration_productHorizontalVec hz]
  have hnorm : ((‖productHorizontalVec n z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    norm_cast
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (productHorizontalVec_ne_zero hn hz))
  have hden : productFibration n z * ((‖productHorizontalVec n z‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero hz hnorm
  exact div_mul_cancel₀ w hden

/-- For $n \ge 1$ and $z$ away from `productCriticalLevel`, the vertical and horizontal subspaces
form a complementary direct-sum decomposition $\mathbb{C}^n = V_z \oplus H_z$. -/
theorem isCompl_productVerticalSubspace_productHorizontalSubspace {n : ℕ} (hn : 1 ≤ n)
    {z : EuclideanSpace ℂ (Fin n)} (hz : productFibration n z ≠ 0) :
    IsCompl (productVerticalSubspace n z) (productHorizontalSubspace n z) := by
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    intro v ⟨hvV, hvH⟩
    obtain ⟨c, rfl⟩ := (mem_productHorizontalSubspace_iff z v).mp hvH
    have hfd : fderiv ℂ (productFibration n) z (c • productHorizontalVec n z) = 0 :=
      (mem_productVerticalSubspace_iff_fderiv_complex z _).mp hvV
    rw [map_smul, smul_eq_mul, fderiv_productFibration_productHorizontalVec hz] at hfd
    have hnorm : ((‖productHorizontalVec n z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      norm_cast
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (productHorizontalVec_ne_zero hn hz))
    have hc : c = 0 := (mul_eq_zero.mp hfd).resolve_right (mul_ne_zero hz hnorm)
    simp [hc]
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro v
    let vH := productHorizontalLift n z (fderiv ℝ (productFibration n) z v)
    let vV := v - vH
    have hvV : vV ∈ productVerticalSubspace n z := by
      rw [mem_productVerticalSubspace_iff, map_sub,
        fderiv_real_productFibration_productHorizontalLift hn hz, sub_self]
    have hvH : vH ∈ productHorizontalSubspace n z :=
      productHorizontalLift_mem_productHorizontalSubspace n z _
    have hsum : vV + vH = v := sub_add_cancel v vH
    rw [← hsum]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hvV) (Submodule.mem_sup_right hvH)

end VerticalAndHorizontalSplitting

/-! ### 4. Symplectic $T^{n-1}$-Torus Action, Equinorm Fiber, and Horizontal Monodromy -/

section TorusActionAndMonodromy

/-- Coordinatewise action of `Fin n → Circle` on `EuclideanSpace ℂ (Fin n)`:
$(\zeta \cdot z)_i = \zeta_i z_i$. -/
instance instDistribMulActionCirclePi (n : ℕ) :
    DistribMulAction (Fin n → Circle) (EuclideanSpace ℂ (Fin n)) where
  smul ζ z := WithLp.toLp 2 fun i ↦ (ζ i : ℂ) * z i
  one_smul z := by
    ext i
    change ((1 : Fin n → Circle) i : ℂ) * z i = z i
    simp
  mul_smul ζ₁ ζ₂ z := by
    ext i
    change ((ζ₁ * ζ₂) i : ℂ) * z i = (ζ₁ i : ℂ) * ((ζ₂ i : ℂ) * z i)
    simp [mul_assoc]
  smul_zero ζ := by
    ext i
    change (ζ i : ℂ) * (0 : EuclideanSpace ℂ (Fin n)) i = (0 : EuclideanSpace ℂ (Fin n)) i
    simp
  smul_add ζ u v := by
    ext i
    change (ζ i : ℂ) * (u + v) i = (ζ i : ℂ) * u i + (ζ i : ℂ) * v i
    simp [mul_add]

/-- Coordinate evaluation of `(ζ : Fin n → Circle) • z`. -/
@[simp, grind =]
theorem circlePi_smul_apply {n : ℕ} (ζ : Fin n → Circle)
    (z : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    (ζ • z) i = (ζ i : ℂ) * z i :=
  rfl

/-- Commutativity of `Fin n → Circle` action with scalar multiplication by `Complex.I`. -/
theorem circlePi_smul_I_smul {n : ℕ} (ζ : Fin n → Circle)
    (z : EuclideanSpace ℂ (Fin n)) :
    ζ • (Complex.I • z) = Complex.I • (ζ • z) := by
  ext i
  simp only [circlePi_smul_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The action of `Fin n → Circle` preserves every coordinate norm. -/
theorem norm_circlePi_smul_apply {n : ℕ} (ζ : Fin n → Circle)
    (z : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    ‖(ζ • z) i‖ = ‖z i‖ := by
  rw [circlePi_smul_apply, norm_mul, Circle.norm_coe, one_mul]

/-- The action of `Fin n → Circle` is isometric on `EuclideanSpace ℂ (Fin n)`. -/
@[simp]
theorem norm_circlePi_smul {n : ℕ} (ζ : Fin n → Circle)
    (z : EuclideanSpace ℂ (Fin n)) :
    ‖ζ • z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp only [norm_circlePi_smul_apply]

/-- The action of `Fin n → Circle` preserves `realInnerC`. -/
@[simp]
theorem realInnerC_circlePi_smul {n : ℕ} (ζ : Fin n → Circle)
    (u v : EuclideanSpace ℂ (Fin n)) :
    realInnerC (ζ • u) (ζ • v) = realInnerC u v := by
  rw [realInnerC_eq_re_inner, realInnerC_eq_re_inner]
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hunit : (ζ j : ℂ) * conj (ζ j : ℂ) = 1 := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  change (ζ j : ℂ) * v j * conj ((ζ j : ℂ) * u j) = v j * conj (u j)
  rw [map_mul]
  calc
    (ζ j : ℂ) * v j * (conj (ζ j : ℂ) * conj (u j))
        = ((ζ j : ℂ) * conj (ζ j : ℂ)) * (v j * conj (u j)) := by ring
    _ = v j * conj (u j) := by rw [hunit, one_mul]

/-- The action of `Fin n → Circle` is symplectic for `stdComplexEuclideanSymplecticForm n`. -/
theorem stdComplexEuclideanSymplecticForm_circlePi_smul {n : ℕ} (ζ : Fin n → Circle)
    (u v : EuclideanSpace ℂ (Fin n)) :
    stdComplexEuclideanSymplecticForm n (ζ • u) (ζ • v) =
      stdComplexEuclideanSymplecticForm n u v := by
  rw [stdComplexEuclideanSymplecticForm_apply, stdComplexEuclideanSymplecticForm_apply,
    ← circlePi_smul_I_smul, realInnerC_circlePi_smul]

/-- The action of `Fin n → Circle` preserves the radial Liouville primitive $\lambda_0$. -/
theorem radialPrimitive_circlePi_smul {n : ℕ} (ζ : Fin n → Circle)
    (z v : EuclideanSpace ℂ (Fin n)) :
    (stdComplexEuclideanSymplecticForm n).radialPrimitive.1 (ζ • z) ![ζ • v] =
      (stdComplexEuclideanSymplecticForm n).radialPrimitive.1 z ![v] := by
  rw [radialPrimitive_stdComplexEuclideanSymplecticForm_apply,
    radialPrimitive_stdComplexEuclideanSymplecticForm_apply,
    ← circlePi_smul_I_smul, realInnerC_circlePi_smul]

/-- Diagonal `Circle` scalar multiplication coincides with the constant-tuple action of
`Fin n → Circle`. -/
theorem circle_smul_eq_const_circlePi_smul {n : ℕ} (c : Circle)
    (z : EuclideanSpace ℂ (Fin n)) :
    c • z = (fun _ : Fin n ↦ c) • z := by
  ext i
  rfl

/-- Behavior of `productFibration` under the `Fin n → Circle` action. -/
theorem productFibration_circlePi_smul {n : ℕ} (ζ : Fin n → Circle)
    (z : EuclideanSpace ℂ (Fin n)) :
    productFibration n (ζ • z) = (∏ i : Fin n, (ζ i : ℂ)) * productFibration n z := by
  simp [productFibration, Finset.prod_mul_distrib]

/-- The torus $T^{n-1} = \{\zeta \in (S^1)^n \mid \prod_{i=1}^n \zeta_i = 1\}$ as a subgroup of
`Fin n → Circle`. -/
def unitaryProductOneSubgroup (n : ℕ) : Subgroup (Fin n → Circle) where
  carrier := {ζ | ∏ i : Fin n, ζ i = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change ∏ i : Fin n, (a * b) i = 1
    simp only [Pi.mul_apply, Finset.prod_mul_distrib]
    rw [ha, hb, mul_one]
  inv_mem' {a} ha := by
    change ∏ i : Fin n, a⁻¹ i = 1
    simp only [Pi.inv_apply, Finset.prod_inv_distrib]
    rw [ha, inv_one]

/-- Membership in `unitaryProductOneSubgroup n` expressed in `ℂ`. -/
theorem mem_unitaryProductOneSubgroup_iff {n : ℕ} (ζ : Fin n → Circle) :
    ζ ∈ unitaryProductOneSubgroup n ↔ ∏ i : Fin n, (ζ i : ℂ) = 1 := by
  change (∏ i : Fin n, ζ i = 1) ↔ ∏ i : Fin n, (ζ i : ℂ) = 1
  rw [← Circle.coe_eq_one]
  congr! 1
  exact map_prod Circle.coeHom ζ Finset.univ

/-- The subgroup `unitaryProductOneSubgroup n` preserves `productFibration n`. -/
@[simp]
theorem productFibration_unitaryProductOneSubgroup_smul {n : ℕ}
    (ζ : unitaryProductOneSubgroup n) (z : EuclideanSpace ℂ (Fin n)) :
    productFibration n (ζ • z) = productFibration n z := by
  change productFibration n ((ζ : Fin n → Circle) • z) = productFibration n z
  rw [productFibration_circlePi_smul,
    (mem_unitaryProductOneSubgroup_iff (ζ : Fin n → Circle)).mp ζ.2, one_mul]

/-- The equinorm fiber over `w : ℂ`: points $z \in \pi_m^{-1}(w)$ whose coordinates all have
equal Euclidean modulus. -/
def equinormFiber (n : ℕ) (w : ℂ) : Set (EuclideanSpace ℂ (Fin n)) :=
  {z | productFibration n z = w ∧ ∀ i j : Fin n, ‖z i‖ = ‖z j‖}

/-- Membership characterization for `equinormFiber`. -/
theorem mem_equinormFiber_iff (n : ℕ) (w : ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    z ∈ equinormFiber n w ↔ productFibration n z = w ∧ ∀ i j : Fin n, ‖z i‖ = ‖z j‖ :=
  Iff.rfl

/-- `equinormFiber n w` is invariant under the action of `unitaryProductOneSubgroup n`. -/
theorem equinormFiber_smul_mem {n : ℕ} {w : ℂ} (ζ : unitaryProductOneSubgroup n)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ equinormFiber n w) :
    ζ • z ∈ equinormFiber n w := by
  refine ⟨?_, fun i j ↦ ?_⟩
  · rw [productFibration_unitaryProductOneSubgroup_smul]
    exact hz.1
  · change ‖((ζ : Fin n → Circle) • z) i‖ = ‖((ζ : Fin n → Circle) • z) j‖
    rw [norm_circlePi_smul_apply, norm_circlePi_smul_apply]
    exact hz.2 i j

/-- For $n \ge 1$ and $z \in \mathrm{equinormFiber}\,n\,w$, every coordinate satisfies
$\|z_i\|^n = \|w\|$. -/
theorem norm_pow_of_mem_equinormFiber {n : ℕ} {w : ℂ} {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ equinormFiber n w) (i : Fin n) :
    ‖z i‖ ^ n = ‖w‖ := by
  have hprod : ∏ j : Fin n, ‖z j‖ = ‖w‖ := by
    rw [← hz.1, productFibration, norm_prod]
  have hconst : ∏ j : Fin n, ‖z j‖ = ∏ _j : Fin n, ‖z i‖ :=
    Finset.prod_congr rfl fun j _ ↦ hz.2 j i
  rw [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
  exact hprod

/-- The torus `unitaryProductOneSubgroup n` acts transitively on `equinormFiber n w` for every
`w ≠ 0`. -/
theorem exists_mem_unitaryProductOneSubgroup_smul_eq {n : ℕ} {w : ℂ} (hw : w ≠ 0)
    {z₁ z₂ : EuclideanSpace ℂ (Fin n)}
    (hz₁ : z₁ ∈ equinormFiber n w) (hz₂ : z₂ ∈ equinormFiber n w) :
    ∃ ζ ∈ unitaryProductOneSubgroup n, ζ • z₁ = z₂ := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, one_mem _, ?_⟩
    ext i
    exact Fin.elim0 i
  · have hnz : ∀ i : Fin n, z₁ i ≠ 0 := fun i hi ↦
      hw (hz₁.1 ▸ Finset.prod_eq_zero (Finset.mem_univ i) hi)
    have hnorm_eq : ∀ i : Fin n, ‖z₂ i‖ = ‖z₁ i‖ := by
      intro i
      have h1 : ‖z₁ i‖ ^ n = ‖w‖ := norm_pow_of_mem_equinormFiber hz₁ i
      have h2 : ‖z₂ i‖ ^ n = ‖w‖ := norm_pow_of_mem_equinormFiber hz₂ i
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hn).mp (h2.trans h1.symm)
    let ζ : Fin n → Circle := fun i ↦
      ⟨z₂ i / z₁ i, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_div, hnorm_eq i, div_self (norm_ne_zero_iff.mpr (hnz i))])⟩
    refine ⟨ζ, (mem_unitaryProductOneSubgroup_iff ζ).mpr ?_, ?_⟩
    · have hprod : ∏ i : Fin n, (ζ i : ℂ) = (∏ i : Fin n, z₂ i) / (∏ i : Fin n, z₁ i) := by
        simp [ζ, Finset.prod_div_distrib]
      rw [hprod, ← productFibration_def, ← productFibration_def, hz₁.1, hz₂.1, div_self hw]
    · ext i
      change (ζ i : ℂ) * z₁ i = z₂ i
      simp only [ζ]
      exact div_mul_cancel₀ (z₂ i) (hnz i)

/-- The horizontal monodromy curve $\gamma(\theta) = e^{i\theta/n} \cdot z_0$ lifting the
unit-circle loop $w \mapsto e^{i\theta} w$. -/
def monodromyCurve (n : ℕ) (z₀ : EuclideanSpace ℂ (Fin n)) (θ : ℝ) :
    EuclideanSpace ℂ (Fin n) :=
  Circle.exp (θ / n) • z₀

/-- Definitional formula for `monodromyCurve`. -/
theorem monodromyCurve_def (n : ℕ) (z₀ : EuclideanSpace ℂ (Fin n)) (θ : ℝ) :
    monodromyCurve n z₀ θ = Circle.exp (θ / n) • z₀ :=
  rfl

/-- Projection of `monodromyCurve` under $\pi_m$: $\pi_m(\gamma(\theta)) = e^{i\theta} \pi_m(z_0)$
for $n \ge 1$. -/
@[simp]
theorem productFibration_monodromyCurve {n : ℕ} (hn : 1 ≤ n)
    (z₀ : EuclideanSpace ℂ (Fin n)) (θ : ℝ) :
    productFibration n (monodromyCurve n z₀ θ) =
      Complex.exp (Complex.I * θ) * productFibration n z₀ := by
  rw [monodromyCurve, circle_smul_eq_const_circlePi_smul, productFibration_circlePi_smul]
  congr 1
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Circle.coe_exp,
    ← Complex.exp_nat_mul]
  congr 1
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp [hn0]

/-- Explicit derivative of the monodromy curve: $\gamma'(\theta) = (i / n) \cdot \gamma(\theta)$
for $n \ge 1$. -/
theorem hasDerivAt_monodromyCurve {n : ℕ} (hn : 1 ≤ n) (z₀ : EuclideanSpace ℂ (Fin n)) (θ : ℝ) :
    HasDerivAt (monodromyCurve n z₀)
      ((Complex.I / (n : ℂ)) • monodromyCurve n z₀ θ) θ := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hofReal : HasDerivAt ((↑) : ℝ → ℂ) 1 θ :=
    Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) / (n : ℂ) * Complex.I)
      ((1 : ℂ) / (n : ℂ) * Complex.I) θ :=
    (hofReal.div_const (n : ℂ)).mul_const Complex.I
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) / (n : ℂ) * Complex.I))
      (Complex.exp ((θ : ℂ) / (n : ℂ) * Complex.I) * ((1 : ℂ) / (n : ℂ) * Complex.I)) θ :=
    hlin.cexp
  have hcurve : (fun s : ℝ ↦ Complex.exp ((s : ℂ) / (n : ℂ) * Complex.I) • z₀) =
      monodromyCurve n z₀ := by
    ext s i
    change Complex.exp ((s : ℂ) / (n : ℂ) * Complex.I) * z₀ i = (Circle.exp (s / n) : ℂ) * z₀ i
    rw [Circle.coe_exp, Complex.ofReal_div, Complex.ofReal_natCast]
  have hsmul : HasDerivAt (monodromyCurve n z₀)
      ((Complex.exp ((θ : ℂ) / (n : ℂ) * Complex.I) * ((1 : ℂ) / (n : ℂ) * Complex.I)) • z₀)
      θ :=
    hcurve ▸ hexp.smul_const z₀
  convert hsmul using 1
  rw [monodromyCurve]
  ext i
  change (Complex.I / (n : ℂ)) * ((Circle.exp (θ / n) : ℂ) * z₀ i) =
    (Complex.exp ((θ : ℂ) / (n : ℂ) * Complex.I) * ((1 : ℂ) / (n : ℂ) * Complex.I)) * z₀ i
  rw [Circle.coe_exp, Complex.ofReal_div, Complex.ofReal_natCast]
  field_simp [hn0]

/-- On `equinormFiber n w` ($w \neq 0$, $n \ge 1$), every velocity vector $\gamma'(\theta)$ of the
monodromy curve lies in `productHorizontalSubspace n (γ θ)`. -/
theorem deriv_monodromyCurve_mem_productHorizontalSubspace {n : ℕ} (hn : 1 ≤ n)
    {w : ℂ} (hw : w ≠ 0) {z₀ : EuclideanSpace ℂ (Fin n)}
    (hz₀ : z₀ ∈ equinormFiber n w) (θ : ℝ) :
    deriv (monodromyCurve n z₀) θ ∈ productHorizontalSubspace n (monodromyCurve n z₀ θ) := by
  rw [(hasDerivAt_monodromyCurve hn z₀ θ).deriv]
  have heq : monodromyCurve n z₀ θ ∈ equinormFiber n (Complex.exp (Complex.I * θ) * w) := by
    refine ⟨?_, fun i j ↦ ?_⟩
    · rw [productFibration_monodromyCurve hn, hz₀.1]
    · rw [monodromyCurve, circle_smul_eq_const_circlePi_smul, norm_circlePi_smul_apply,
        norm_circlePi_smul_apply]
      exact hz₀.2 i j
  let i₀ : Fin n := ⟨0, hn⟩
  let r : ℝ := ‖monodromyCurve n z₀ θ i₀‖
  have hr_pos : 0 < r := by
    rw [norm_pos_iff]
    intro h0
    have hprod := productFibration_monodromyCurve hn z₀ θ
    have h0' : productFibration n (monodromyCurve n z₀ θ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) h0
    rw [h0', hz₀.1] at hprod
    exact mul_ne_zero (Complex.exp_ne_zero _) hw hprod.symm
  have hvec : monodromyCurve n z₀ θ =
      ((r ^ 2 : ℝ) : ℂ) • productHorizontalVec n (monodromyCurve n z₀ θ) := by
    ext i
    rw [PiLp.smul_apply, smul_eq_mul, productHorizontalVec_apply_eq_div_norm_sq, heq.2 i i₀]
    change monodromyCurve n z₀ θ i =
      ((r ^ 2 : ℝ) : ℂ) * (monodromyCurve n z₀ θ i / ((r ^ 2 : ℝ) : ℂ))
    have hr2 : ((r ^ 2 : ℝ) : ℂ) ≠ 0 := by
      norm_cast
      exact pow_ne_zero 2 hr_pos.ne'
    exact (mul_div_cancel₀ _ hr2).symm
  have hmem : (Complex.I / (n : ℂ)) • monodromyCurve n z₀ θ =
      ((Complex.I / (n : ℂ)) * ((r ^ 2 : ℝ) : ℂ)) •
        productHorizontalVec n (monodromyCurve n z₀ θ) := by
    nth_rw 1 [hvec]
    rw [smul_smul]
  rw [hmem]
  exact smul_productHorizontalVec_mem_productHorizontalSubspace _ _

/-- Horizontal lift differential identity along `monodromyCurve`:
$d\pi_m(\gamma(\theta))(\gamma'(\theta)) = i \pi_m(\gamma(\theta))$ for $n \ge 1$. -/
theorem fderiv_real_productFibration_deriv_monodromyCurve {n : ℕ} (hn : 1 ≤ n)
    (z₀ : EuclideanSpace ℂ (Fin n)) (θ : ℝ) :
    fderiv ℝ (productFibration n) (monodromyCurve n z₀ θ) (deriv (monodromyCurve n z₀) θ) =
      Complex.I * productFibration n (monodromyCurve n z₀ θ) := by
  rw [(hasDerivAt_monodromyCurve hn z₀ θ).deriv]
  have hr : fderiv ℝ (productFibration n) (monodromyCurve n z₀ θ) =
      (fderiv ℂ (productFibration n) (monodromyCurve n z₀ θ)).restrictScalars ℝ :=
    (differentiable_productFibration n _).fderiv_restrictScalars ℝ
  rw [hr]
  change fderiv ℂ (productFibration n) (monodromyCurve n z₀ θ)
      ((Complex.I / (n : ℂ)) • monodromyCurve n z₀ θ) =
    Complex.I * productFibration n (monodromyCurve n z₀ θ)
  rw [map_smul, smul_eq_mul, fderiv_productFibration_apply]
  have hterm : ∀ k : Fin n,
      monodromyCurve n z₀ θ k * ∏ j ∈ Finset.univ.erase k, monodromyCurve n z₀ θ j =
        productFibration n (monodromyCurve n z₀ θ) := fun k ↦
    Finset.mul_prod_erase Finset.univ (monodromyCurve n z₀ θ) (Finset.mem_univ k)
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]

/-- Monodromy at $\theta = 2\pi$: $\gamma(2\pi) = e^{2\pi i / n} \cdot z_0$, implemented by the
element $i \mapsto e^{2\pi i / n}$ of `unitaryProductOneSubgroup n`. -/
theorem monodromyCurve_two_pi (n : ℕ) (z₀ : EuclideanSpace ℂ (Fin n)) :
    monodromyCurve n z₀ (2 * Real.pi) = Circle.exp (2 * Real.pi / n) • z₀ :=
  rfl

/-- For $n \ge 1$, the monodromy rotation tuple $i \mapsto e^{2\pi i / n}$ belongs to
`unitaryProductOneSubgroup n`. -/
theorem const_circle_exp_two_pi_div_mem_unitaryProductOneSubgroup {n : ℕ} (hn : 1 ≤ n) :
    (fun _ : Fin n ↦ Circle.exp (2 * Real.pi / n)) ∈ unitaryProductOneSubgroup n := by
  rw [mem_unitaryProductOneSubgroup_iff]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Circle.coe_exp,
    ← Complex.exp_nat_mul]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : (n : ℂ) * (((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
      2 * Real.pi * Complex.I := by
    push_cast
    field_simp [hn0]
  rw [harg, Complex.exp_two_pi_mul_I]

end TorusActionAndMonodromy

/-! ### 5. Fubini–Study Open Unit Ball Equivalence -/

section FubiniStudyBall

/-- The radial Fubini–Study rescaling map $\phi_{\mathrm{FS}} \colon B(0, 1) \to \mathbb{C}^n$,
$\phi_{\mathrm{FS}}(z) = (1 - \|z\|^2)^{-1/2} z$. -/
def fubiniStudyBallRescale (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) :=
  ((1 - ‖z‖ ^ 2) ^ (-(1 / 2 : ℝ))) • z

/-- Definitional formula for `fubiniStudyBallRescale`. -/
theorem fubiniStudyBallRescale_def (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    fubiniStudyBallRescale n z = ((1 - ‖z‖ ^ 2) ^ (-(1 / 2 : ℝ))) • z :=
  rfl

/-- Inverse Fubini–Study rescaling map $\psi_{\mathrm{FS}} \colon \mathbb{C}^n \to B(0, 1)$,
$\psi_{\mathrm{FS}}(w) = (1 + \|w\|^2)^{-1/2} w$. -/
def fubiniStudyBallRescaleInv (n : ℕ) (w : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) :=
  ((1 + ‖w‖ ^ 2) ^ (-(1 / 2 : ℝ))) • w

/-- Definitional formula for `fubiniStudyBallRescaleInv`. -/
theorem fubiniStudyBallRescaleInv_def (n : ℕ) (w : EuclideanSpace ℂ (Fin n)) :
    fubiniStudyBallRescaleInv n w = ((1 + ‖w‖ ^ 2) ^ (-(1 / 2 : ℝ))) • w :=
  rfl

private lemma one_sub_norm_sq_pos {n : ℕ} {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    0 < 1 - ‖z‖ ^ 2 := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  nlinarith [norm_nonneg z]

private lemma one_add_norm_sq_pos {n : ℕ} (w : EuclideanSpace ℂ (Fin n)) :
    0 < 1 + ‖w‖ ^ 2 := by
  positivity

/-- Squared norm under `fubiniStudyBallRescale` on the open unit ball:
$\|\phi_{\mathrm{FS}}(z)\|^2 = \|z\|^2 / (1 - \|z\|^2)$. -/
theorem norm_sq_fubiniStudyBallRescale {n : ℕ} {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    ‖fubiniStudyBallRescale n z‖ ^ 2 = ‖z‖ ^ 2 / (1 - ‖z‖ ^ 2) := by
  have hs : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos hz
  rw [fubiniStudyBallRescale, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hs _), mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]
  norm_num
  rw [Real.rpow_neg_one, inv_mul_eq_div]

/-- Radial weight identity $1 + \|\phi_{\mathrm{FS}}(z)\|^2 = (1 - \|z\|^2)^{-1}$ on
`Metric.ball 0 1`. -/
@[simp]
theorem one_add_norm_sq_fubiniStudyBallRescale {n : ℕ} {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    1 + ‖fubiniStudyBallRescale n z‖ ^ 2 = (1 - ‖z‖ ^ 2)⁻¹ := by
  have hs : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos hz
  rw [norm_sq_fubiniStudyBallRescale hz, one_add_div hs.ne']
  field_simp [hs.ne']
  ring

/-- `fubiniStudyBallRescaleInv n w` always lies in the open unit ball `Metric.ball 0 1`. -/
theorem fubiniStudyBallRescaleInv_mem_ball (n : ℕ) (w : EuclideanSpace ℂ (Fin n)) :
    fubiniStudyBallRescaleInv n w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
  have hpos : 0 < 1 + ‖w‖ ^ 2 := one_add_norm_sq_pos w
  rw [Metric.mem_ball, dist_zero_right]
  have hsq : ‖fubiniStudyBallRescaleInv n w‖ ^ 2 = ‖w‖ ^ 2 / (1 + ‖w‖ ^ 2) := by
    rw [fubiniStudyBallRescaleInv, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hpos _), mul_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul hpos.le]
    norm_num
    rw [Real.rpow_neg_one, inv_mul_eq_div]
  have hlt : ‖fubiniStudyBallRescaleInv n w‖ ^ 2 < 1 := by
    rw [hsq, div_lt_one hpos]
    linarith
  nlinarith [norm_nonneg (fubiniStudyBallRescaleInv n w)]

/-- Weight identity $1 - \|\psi_{\mathrm{FS}}(w)\|^2 = (1 + \|w\|^2)^{-1}$. -/
@[simp]
theorem one_sub_norm_sq_fubiniStudyBallRescaleInv (n : ℕ) (w : EuclideanSpace ℂ (Fin n)) :
    1 - ‖fubiniStudyBallRescaleInv n w‖ ^ 2 = (1 + ‖w‖ ^ 2)⁻¹ := by
  have hpos : 0 < 1 + ‖w‖ ^ 2 := one_add_norm_sq_pos w
  rw [fubiniStudyBallRescaleInv, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hpos _), mul_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul hpos.le]
  norm_num
  rw [Real.rpow_neg_one, inv_mul_eq_div]
  field_simp [hpos.ne']
  ring

/-- Left-inverse identity on the open unit ball: $\psi_{\mathrm{FS}}(\phi_{\mathrm{FS}}(z)) = z$. -/
theorem fubiniStudyBallRescaleInv_fubiniStudyBallRescale {n : ℕ}
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    fubiniStudyBallRescaleInv n (fubiniStudyBallRescale n z) = z := by
  have hs : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos hz
  rw [fubiniStudyBallRescaleInv, one_add_norm_sq_fubiniStudyBallRescale hz,
    fubiniStudyBallRescale, smul_smul, Real.inv_rpow hs.le, Real.rpow_neg hs.le, inv_inv,
    ← Real.rpow_neg hs.le, ← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero, one_smul]

/-- Right-inverse identity on $\mathbb{C}^n$: $\phi_{\mathrm{FS}}(\psi_{\mathrm{FS}}(w)) = w$. -/
theorem fubiniStudyBallRescale_fubiniStudyBallRescaleInv (n : ℕ)
    (w : EuclideanSpace ℂ (Fin n)) :
    fubiniStudyBallRescale n (fubiniStudyBallRescaleInv n w) = w := by
  have hpos : 0 < 1 + ‖w‖ ^ 2 := one_add_norm_sq_pos w
  rw [fubiniStudyBallRescale, one_sub_norm_sq_fubiniStudyBallRescaleInv,
    fubiniStudyBallRescaleInv, smul_smul, Real.inv_rpow hpos.le, Real.rpow_neg hpos.le, inv_inv,
    ← Real.rpow_neg hpos.le, ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, one_smul]

/-- `fubiniStudyBallRescale n` is $C^\infty$ real-smooth on `Metric.ball 0 1`. -/
theorem contDiffOn_fubiniStudyBallRescale (n : ℕ) {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (fubiniStudyBallRescale n) (Metric.ball 0 1) := by
  have hbase : ContDiffOn ℝ k (fun z : EuclideanSpace ℂ (Fin n) ↦ 1 - ‖z‖ ^ 2)
      (Metric.ball 0 1) :=
    contDiffOn_const.sub (contDiff_norm_sq ℝ).contDiffOn
  have hrpow : ContDiffOn ℝ k
      (fun z : EuclideanSpace ℂ (Fin n) ↦ (1 - ‖z‖ ^ 2) ^ (-(1 / 2 : ℝ)))
      (Metric.ball 0 1) :=
    hbase.rpow_const_of_ne fun z hz ↦ (one_sub_norm_sq_pos hz).ne'
  exact hrpow.smul contDiffOn_id

/-- `fubiniStudyBallRescaleInv n` is $C^\infty$ real-smooth on all of
`EuclideanSpace ℂ (Fin n)`. -/
theorem contDiff_fubiniStudyBallRescaleInv (n : ℕ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fubiniStudyBallRescaleInv n) := by
  have hbase : ContDiff ℝ k (fun w : EuclideanSpace ℂ (Fin n) ↦ 1 + ‖w‖ ^ 2) :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  have hrpow : ContDiff ℝ k
      (fun w : EuclideanSpace ℂ (Fin n) ↦ (1 + ‖w‖ ^ 2) ^ (-(1 / 2 : ℝ))) :=
    hbase.rpow_const_of_ne fun w ↦ (one_add_norm_sq_pos w).ne'
  exact hrpow.smul contDiff_id

/-- Equivariance of `productFibration` under `fubiniStudyBallRescale` on `Metric.ball 0 1`:
$\pi_m(\phi_{\mathrm{FS}}(z)) = (1 - \|z\|^2)^{-n/2} \pi_m(z)$. -/
theorem productFibration_fubiniStudyBallRescale {n : ℕ} {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    productFibration n (fubiniStudyBallRescale n z) =
      ((1 - ‖z‖ ^ 2) ^ (-(n : ℝ) / 2) : ℝ) • productFibration n z := by
  have hs : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos hz
  have hpow : ((1 - ‖z‖ ^ 2) ^ (-(1 / 2 : ℝ))) ^ n = (1 - ‖z‖ ^ 2) ^ (-(n : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le,
      show -(1 / 2 : ℝ) * (n : ℝ) = -(n : ℝ) / 2 by ring]
  rw [fubiniStudyBallRescale, productFibration_real_smul, Complex.real_smul,
    ← Complex.ofReal_pow, hpow]

/-- The smooth radial Fubini–Study weight $(1 + \|w\|^2)^{-1}$ on `EuclideanSpace ℂ (Fin n)`. -/
def fubiniStudyWeight (n : ℕ) :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℂ (Fin n)), EuclideanSpace ℂ (Fin n); ℝ⟯ :=
  ⟨fun w ↦ (1 + ‖w‖ ^ 2)⁻¹,
    ((contDiff_const.add (contDiff_norm_sq ℝ)).inv fun w ↦
      (by positivity : (1 + ‖w‖ ^ 2) ≠ 0)).contMDiff⟩

/-- The Fubini–Study Kähler primitive $\lambda_{\mathrm{FS}}(w)(u) =
\frac{1}{1 + \|w\|^2} \lambda_0(w)(u)$ as a smooth one-form on `EuclideanSpace ℂ (Fin n)`. -/
def fubiniStudyPrimitive (n : ℕ) :
    SmoothForm 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n)) ℝ 1 :=
  SmoothForm.funSMulₗ (fubiniStudyWeight n) (stdComplexEuclideanSymplecticForm n).radialPrimitive

/-- Pointwise evaluation of `fubiniStudyPrimitive`:
$\lambda_{\mathrm{FS}}(w)(u) = (1 + \|w\|^2)^{-1} \lambda_0(w)(u)$. -/
@[simp]
theorem fubiniStudyPrimitive_apply (n : ℕ) (w u : EuclideanSpace ℂ (Fin n)) :
    (fubiniStudyPrimitive n).1 w ![u] =
      (1 + ‖w‖ ^ 2)⁻¹ * ((stdComplexEuclideanSymplecticForm n).radialPrimitive.1 w ![u]) := by
  change (SmoothForm.funSMulₗ (fubiniStudyWeight n)
      (stdComplexEuclideanSymplecticForm n).radialPrimitive).1 w ![u] = _
  rw [SmoothForm.coe_funSMulₗ]
  rfl

/-- Explicit real Fréchet derivative of `fubiniStudyBallRescale` at `z ∈ Metric.ball 0 1`. -/
theorem hasFDerivAt_fubiniStudyBallRescale {n : ℕ} {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    HasFDerivAt (fubiniStudyBallRescale n)
      (((1 - ‖z‖ ^ 2) ^ (-(1 / 2 : ℝ))) • ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin n)) +
        (((1 - ‖z‖ ^ 2) ^ (-(3 / 2 : ℝ))) • realInnerCLM z).smulRight z) z := by
  have hs : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos hz
  have hnormsq : HasFDerivAt (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ 2)
      ((2 : ℝ) • realInnerCLM z) z := by
    have h1 := (hasStrictFDerivAt_norm_sq z).hasFDerivAt
    refine h1.congr_fderiv ?_
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, realInnerCLM_apply,
      innerSL_apply_apply]
    have hinner : ⟪z, v⟫_ℝ = realInnerC z v := by
      have hre := norm_add_sq_real z v
      have hrc := norm_sq_add_realInnerC z v
      linarith
    rw [hinner, nsmul_eq_mul, Nat.cast_ofNat]
  have hs_fd : HasFDerivAt (fun w : EuclideanSpace ℂ (Fin n) ↦ 1 - ‖w‖ ^ 2)
      (-((2 : ℝ) • realInnerCLM z)) z := by
    have hsub := (hasFDerivAt_const (1 : ℝ) z).sub hnormsq
    convert hsub using 1
    ext v
    simp
  have hf_fd : HasFDerivAt (fun w : EuclideanSpace ℂ (Fin n) ↦ (1 - ‖w‖ ^ 2) ^ (-(1 / 2 : ℝ)))
      ((-(1 / 2 : ℝ) * (1 - ‖z‖ ^ 2) ^ (-(1 / 2 : ℝ) - 1)) • (-((2 : ℝ) • realInnerCLM z))) z :=
    hs_fd.rpow_const (Or.inl hs.ne')
  have hf_fd' : HasFDerivAt (fun w : EuclideanSpace ℂ (Fin n) ↦ (1 - ‖w‖ ^ 2) ^ (-(1 / 2 : ℝ)))
      (((1 - ‖z‖ ^ 2) ^ (-(3 / 2 : ℝ))) • realInnerCLM z) z := by
    refine hf_fd.congr_fderiv ?_
    ext v
    simp only [FunLike.coe_smul, neg_apply, Pi.smul_apply, smul_eq_mul, realInnerCLM_apply]
    have hpow : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
    rw [hpow]
    ring
  have hprod := hf_fd'.smul (hasFDerivAt_id z)
  refine hprod.congr_fderiv ?_
  ext v
  simp [add_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, add_comm]

/-- **Kähler-primitive pullback identity**: on `Metric.ball 0 1`, `fubiniStudyBallRescale` pulls
back `fubiniStudyPrimitive n` exactly to `(stdComplexEuclideanSymplecticForm n).radialPrimitive`:
$\lambda_{\mathrm{FS}}(\phi_{\mathrm{FS}}(z))(d\phi_{\mathrm{FS}}(z)(v)) = \lambda_0(z)(v)$. -/
theorem fubiniStudyPrimitive_pullback_fubiniStudyBallRescale {n : ℕ}
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    (v : EuclideanSpace ℂ (Fin n)) :
    (fubiniStudyPrimitive n).1 (fubiniStudyBallRescale n z)
        ![fderiv ℝ (fubiniStudyBallRescale n) z v] =
      (stdComplexEuclideanSymplecticForm n).radialPrimitive.1 z ![v] := by
  have hs : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos hz
  rw [fubiniStudyPrimitive_apply, one_add_norm_sq_fubiniStudyBallRescale hz, inv_inv,
    radialPrimitive_stdComplexEuclideanSymplecticForm_apply,
    radialPrimitive_stdComplexEuclideanSymplecticForm_apply,
    (hasFDerivAt_fubiniStudyBallRescale hz).fderiv]
  simp only [fubiniStudyBallRescale_def, add_apply, FunLike.coe_smul,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, Pi.smul_apply,
    smul_eq_mul, realInnerCLM_apply]
  have hI : Complex.I • (((1 - ‖z‖ ^ 2) ^ (-(1 / 2 : ℝ))) • z) =
      ((1 - ‖z‖ ^ 2) ^ (-(1 / 2 : ℝ))) • (Complex.I • z) :=
    smul_comm Complex.I _ z
  rw [hI]
  simp only [realInnerC_add_right, realInnerC_real_smul_left, realInnerC_real_smul_right,
    realInnerC_I_smul_self, mul_zero, add_zero]
  have hpow : (1 - ‖z‖ ^ 2) ^ (-(1 / 2 : ℝ)) * (1 - ‖z‖ ^ 2) ^ (-(1 / 2 : ℝ)) =
      (1 - ‖z‖ ^ 2)⁻¹ := by
    rw [← Real.rpow_add hs, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  calc
    (1 - ‖z‖ ^ 2) * (2⁻¹ * ((1 - ‖z‖ ^ 2) ^ (-(1 / 2 : ℝ)) *
        ((1 - ‖z‖ ^ 2) ^ (-(1 / 2 : ℝ)) * realInnerC (Complex.I • z) v)))
        = (1 - ‖z‖ ^ 2) * (((1 - ‖z‖ ^ 2) ^ (-(1 / 2 : ℝ)) *
            (1 - ‖z‖ ^ 2) ^ (-(1 / 2 : ℝ))) * (2⁻¹ * realInnerC (Complex.I • z) v)) := by ring
    _ = (1 - ‖z‖ ^ 2) * ((1 - ‖z‖ ^ 2)⁻¹ * (2⁻¹ * realInnerC (Complex.I • z) v)) := by rw [hpow]
    _ = 2⁻¹ * realInnerC (Complex.I • z) v := by rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]

end FubiniStudyBall

/-! ### 6. Concrete `[Nontrivial]` Witnesses on $\mathbb{C}^2$ -/

section Witnesses

/-- Standard non-critical equinorm point `(1, 1) ∈ ℂ²`. -/
def fin2OneOne : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![(1 : ℂ), (1 : ℂ)]

/-- Critical-level non-critical-locus point `(1, 0) ∈ ℂ²`. -/
def fin2OneZero : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![(1 : ℂ), (0 : ℂ)]

/-- Ball point `(1/2, 1/2) ∈ ℂ²` of squared norm `1/2`. -/
def fin2HalfHalf : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![(1 / 2 : ℂ), (1 / 2 : ℂ)]

/-- Non-vacuity witness: on `EuclideanSpace ℂ (Fin 2)`, `π₂(1, 1) = 1`. -/
theorem productFibration_fin2_one_one :
    productFibration 2 fin2OneOne = 1 := by
  simp [fin2OneOne]

/-- `(1, 1) ∈ equinormFiber 2 1` and lies outside `productCriticalLevel 2`. -/
theorem notMem_productCriticalLevel_fin2_one_one :
    fin2OneOne ∉ productCriticalLevel 2 ∧ fin2OneOne ∈ equinormFiber 2 1 := by
  refine ⟨?_, productFibration_fin2_one_one, fun i j ↦ ?_⟩
  · rw [mem_productCriticalLevel_iff, productFibration_fin2_one_one]
    exact one_ne_zero
  · fin_cases i <;> fin_cases j <;> simp [fin2OneOne]

/-- `(0, 0) ∈ productCriticalLocus 2` (and hence `∈ productCriticalLevel 2`). -/
theorem mem_productCriticalLocus_fin2_zero :
    (0 : EuclideanSpace ℂ (Fin 2)) ∈ productCriticalLocus 2 := by
  rw [mem_productCriticalLocus_iff_exists_ne_zero (by omega)]
  exact ⟨0, 1, by decide, by simp, by simp⟩

/-- Separation witness between the critical locus and critical level: `(1, 0)` lies in
`productCriticalLevel 2` but not in `productCriticalLocus 2`. -/
theorem mem_productCriticalLevel_notMem_productCriticalLocus_fin2_one_zero :
    fin2OneZero ∈ productCriticalLevel 2 ∧ fin2OneZero ∉ productCriticalLocus 2 := by
  refine ⟨?_, ?_⟩
  · rw [mem_productCriticalLevel_iff]
    simp [fin2OneZero]
  · rw [mem_productCriticalLocus_iff_exists_ne_zero (by omega)]
    rintro ⟨i, j, hij, hi, hj⟩
    fin_cases i <;> fin_cases j <;> simp_all [fin2OneZero]

/-- Explicit horizontal lift and vertical complement witness at `(1, 1) ∈ ℂ²`:
$\mathrm{lift}_{(1, 1)}(1) = (\frac{1}{2}, \frac{1}{2})$ satisfies
$d\pi_2(1, 1)(\mathrm{lift}_{(1, 1)}(1)) = 1$, while $(1, -1) \neq 0$ lies in the vertical
subspace $V_{(1, 1)}$. -/
theorem productHorizontalLift_fin2_one_one :
    productHorizontalLift 2 fin2OneOne 1 = fin2HalfHalf ∧
      fderiv ℝ (productFibration 2) fin2OneOne (productHorizontalLift 2 fin2OneOne 1) = 1 ∧
      WithLp.toLp 2 ![(1 : ℂ), (-1 : ℂ)] ∈ productVerticalSubspace 2 fin2OneOne ∧
      WithLp.toLp 2 ![(1 : ℂ), (-1 : ℂ)] ≠ 0 := by
  have hvec : productHorizontalVec 2 fin2OneOne = fin2OneOne := by
    ext i
    fin_cases i <;> simp [fin2OneOne]
  have hnorm : ‖productHorizontalVec 2 fin2OneOne‖ ^ 2 = 2 := by
    rw [hvec, EuclideanSpace.norm_sq_eq]
    simp [fin2OneOne, Fin.sum_univ_two]
    norm_num
  have hlift : productHorizontalLift 2 fin2OneOne 1 = fin2HalfHalf := by
    rw [productHorizontalLift_def, productFibration_fin2_one_one, one_mul, hnorm, hvec]
    ext i
    fin_cases i <;> simp [fin2OneOne, fin2HalfHalf]
  refine ⟨hlift, ?_, ?_, ?_⟩
  · exact fderiv_real_productFibration_productHorizontalLift (by omega)
      (by rw [productFibration_fin2_one_one]; exact one_ne_zero) 1
  · rw [mem_productVerticalSubspace_iff, fderiv_real_productFibration_apply, Fin.sum_univ_two]
    have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    rw [he0, he1]
    simp [fin2OneOne]
  · intro h
    have h0 := congrArg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u 0) h
    simp at h0

/-- Explicit Fubini–Study rescaling norm check on `EuclideanSpace ℂ (Fin 2)`:
for $z = (\frac{1}{2}, \frac{1}{2}) \in B(0, 1)$ ($\|z\|^2 = \frac{1}{2}$),
$\|\phi_{\mathrm{FS}}(z)\| = 1$ and $\pi_2(\phi_{\mathrm{FS}}(z)) = 2 \pi_2(z) = \frac{1}{2}$. -/
theorem norm_fubiniStudyBallRescale_fin2_half :
    fin2HalfHalf ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1 ∧
      ‖fin2HalfHalf‖ ^ 2 = 1 / 2 ∧
      ‖fubiniStudyBallRescale 2 fin2HalfHalf‖ = 1 ∧
      productFibration 2 (fubiniStudyBallRescale 2 fin2HalfHalf) = 1 / 2 := by
  have hsq : ‖fin2HalfHalf‖ ^ 2 = 1 / 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [fin2HalfHalf, Fin.sum_univ_two]
    norm_num
  have hball : fin2HalfHalf ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    nlinarith [norm_nonneg fin2HalfHalf]
  have hnorm_fs : ‖fubiniStudyBallRescale 2 fin2HalfHalf‖ = 1 := by
    have hsq_fs := norm_sq_fubiniStudyBallRescale hball
    rw [hsq] at hsq_fs
    norm_num at hsq_fs
    have hnn := norm_nonneg (fubiniStudyBallRescale 2 fin2HalfHalf)
    rcases hsq_fs with h | h
    · exact h
    · linarith
  have hprod_fs : productFibration 2 (fubiniStudyBallRescale 2 fin2HalfHalf) = 1 / 2 := by
    rw [productFibration_fubiniStudyBallRescale hball, hsq]
    have hpow : (1 - (1 / 2 : ℝ)) ^ (-(2 : ℕ) / 2 : ℝ) = 2 := by
      rw [show (1 - (1 / 2 : ℝ)) = (2 : ℝ)⁻¹ by norm_num,
        show (-(2 : ℕ) / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, inv_inv]
    rw [show -((2 : ℕ) : ℝ) / 2 = -(2 : ℕ) / 2 by rfl, hpow]
    simp [fin2HalfHalf, Complex.real_smul]
  exact ⟨hball, hsq, hnorm_fs, hprod_fs⟩

end Witnesses

end TauCeti

end
